#![forbid(unsafe_code)]

use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use axiom_ffi::{
    CapabilitySandboxPolicy, FfiError, SandboxPolicyError, WasiCapabilityHost, WitHost, CAP_CLOCK,
    CAP_FS_READ, CAP_FS_WRITE, CAP_IO, CAP_NET_HTTP, HARD_MAX_FILE_BYTES,
    HARD_MAX_HTTP_RESPONSE_BYTES, HARD_MAX_HTTP_TIMEOUT_MS,
};

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(label: &str) -> Self {
        static COUNTER: AtomicUsize = AtomicUsize::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "axiom_v70_wasi_test_{label}_{}_{}_{}",
            std::process::id(),
            nanos,
            id
        ));
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn read_http_request(stream: &mut std::net::TcpStream) -> (String, String, String) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let header_end;
    loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = pos;
            break;
        }
        let n = stream.read(&mut tmp).unwrap_or(0);
        if n == 0 {
            header_end = buf.len();
            break;
        }
        buf.extend_from_slice(&tmp[..n]);
    }
    let header_str = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = header_str.split("\r\n");
    let req_line = lines.next().unwrap_or("");
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let target = parts.next().unwrap_or("/").to_string();

    let mut content_len = 0usize;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = if buf.len() > header_end + 4 {
        buf[header_end + 4..].to_vec()
    } else {
        Vec::new()
    };
    while body.len() < content_len {
        let n = stream.read(&mut tmp).unwrap_or(0);
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(content_len);
    (method, target, String::from_utf8_lossy(&body).to_string())
}

type RecordedRequests = Arc<Mutex<Vec<(String, String, String)>>>;

fn spawn_loopback_http_server(
    expected_requests: usize,
    redirect_escape_port: u16,
) -> (u16, RecordedRequests, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral loopback port");
    let port = listener.local_addr().expect("local_addr").port();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_bg = Arc::clone(&seen);

    let handle = thread::spawn(move || {
        for _ in 0..expected_requests {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let (method, path, body) = read_http_request(&mut stream);
            seen_bg
                .lock()
                .expect("lock")
                .push((method.clone(), path.clone(), body.clone()));

            let resp = match (method.as_str(), path.as_str()) {
                ("GET", "/health") => {
                    let payload = r#"{"status":"ok","service":"axiom-loopback"}"#;
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("POST", "/telemetry") => {
                    let payload = format!(r#"{{"accepted":true,"echo":{body}}}"#);
                    format!(
                        "HTTP/1.1 201 Created\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("GET", "/chunked") => {
                    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n"
                        .to_string()
                }
                ("GET", "/local-redirect") => {
                    "HTTP/1.1 302 Found\r\nLocation: /health\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                ("GET", "/escape-host") => format!(
                    "HTTP/1.1 302 Found\r\nLocation: http://127.0.0.1:{redirect_escape_port}/secret\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                ),
                ("GET", "/escape-proto-rel") => {
                    "HTTP/1.1 307 Temporary Redirect\r\nLocation: //169.254.169.254/latest/meta-data/\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                ("GET", "/escape-scheme") => {
                    "HTTP/1.1 301 Moved Permanently\r\nLocation: https://evil.example/steal\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                ("GET", "/big") => {
                    let payload = "A".repeat(4096);
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                _ => {
                    let payload = "not found";
                    format!(
                        "HTTP/1.1 404 Not Found\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
            };
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
        }
    });

    (port, seen, handle)
}

#[test]
fn test_v70_http_loopback_get_post_chunked_and_allowlist_and_redirect_escape_rejection() {
    let disallowed_listener = TcpListener::bind("127.0.0.1:0").expect("bind disallowed port");
    let disallowed_port = disallowed_listener.local_addr().unwrap().port();
    drop(disallowed_listener);

    // 8 requests hit our allowlisted loopback server:
    // 1. GET /health
    // 2. POST /telemetry
    // 3. GET /chunked
    // 4-5. GET /local-redirect -> GET /health
    // 6. GET /escape-host (302 to disallowed port)
    // 7. GET /escape-proto-rel (307 to //169.254.169.254/...)
    // 8. GET /escape-scheme (301 to https://evil.example/...)
    // 9. GET /big (exceeds custom 1024-byte response cap)
    let (port, seen, server_handle) = spawn_loopback_http_server(9, disallowed_port);
    let allow_host = format!("127.0.0.1:{port}");

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host(&allow_host)
        .with_http_timeout_ms(5_000)
        .with_max_http_response_bytes(1024);
    let mut host = WasiCapabilityHost::new(policy);

    // 1. Allowed loopback GET
    let get_body = host
        .http_get(&format!("http://{allow_host}/health"))
        .expect("allowlisted loopback GET must succeed");
    assert_eq!(get_body, r#"{"status":"ok","service":"axiom-loopback"}"#);

    // 2. Allowed loopback POST
    let post_body = host
        .http_post(
            &format!("http://{allow_host}/telemetry"),
            r#"{"events":42,"errors":0}"#,
        )
        .expect("allowlisted loopback POST must succeed");
    assert_eq!(
        post_body,
        r#"{"accepted":true,"echo":{"events":42,"errors":0}}"#
    );

    // 3. Chunked transfer-encoding decoded safely
    let chunked = host
        .http_get(&format!("http://{allow_host}/chunked"))
        .expect("chunked loopback GET must succeed");
    assert_eq!(chunked, "hello world");

    // 4. Same-host relative 302 redirect stays inside allow_hosts -> succeeds!
    let redir_resp = host
        .http_get_response(&format!("http://{allow_host}/local-redirect"))
        .expect("same-host redirect inside allow_hosts must succeed");
    assert_eq!(redir_resp.status, 200);
    assert_eq!(redir_resp.redirects_followed, 1);
    assert_eq!(
        redir_resp.body,
        r#"{"status":"ok","service":"axiom-loopback"}"#
    );

    // 5. Non-allowlisted hosts MUST fail closed BEFORE connecting
    let err_other_port = host
        .http_get(&format!("http://127.0.0.1:{disallowed_port}/health"))
        .expect_err("non-allowlisted loopback port must be rejected");
    assert!(matches!(
        err_other_port,
        SandboxPolicyError::HostNotAllowed { .. }
    ));

    let err_external = host
        .http_get("http://example.com:80/")
        .expect_err("external non-allowlisted host must be rejected");
    assert!(matches!(
        err_external,
        SandboxPolicyError::HostNotAllowed { .. }
    ));

    let err_userinfo = host
        .http_get(&format!("http://{allow_host}@evil.invalid/"))
        .expect_err("userinfo '@' authority confusion must be rejected");
    assert!(matches!(err_userinfo, SandboxPolicyError::InvalidUrl { .. }));

    // 6. 3xx redirect pointing to disallowed host:port MUST be rejected (no redirect host escape!)
    let err_redir_port = host
        .http_get(&format!("http://{allow_host}/escape-host"))
        .expect_err("302 redirect to non-allowlisted host:port must be rejected");
    assert!(
        matches!(
            err_redir_port,
            SandboxPolicyError::RedirectHostNotAllowed { ref target_host, .. }
                if target_host == &format!("127.0.0.1:{disallowed_port}")
        ),
        "Expected RedirectHostNotAllowed for disallowed port, got: {err_redir_port:?}"
    );

    // 7. Protocol-relative 307 redirect `//169.254.169.254/...` MUST be rejected
    let err_proto_rel = host
        .http_get(&format!("http://{allow_host}/escape-proto-rel"))
        .expect_err("protocol-relative redirect to metadata IP must be rejected");
    assert!(matches!(
        err_proto_rel,
        SandboxPolicyError::RedirectHostNotAllowed { .. }
    ));

    // 8. Scheme-switching 301 redirect `https://evil.example/...` MUST be rejected
    let err_scheme = host
        .http_get(&format!("http://{allow_host}/escape-scheme"))
        .expect_err("https redirect escape must be rejected");
    assert!(matches!(
        err_scheme,
        SandboxPolicyError::RedirectHostNotAllowed { .. }
    ));

    // 9. Oversized response (> max_http_response_bytes = 1024) MUST be rejected
    let err_big = host
        .http_get(&format!("http://{allow_host}/big"))
        .expect_err("response exceeding max_http_response_bytes must be rejected");
    assert!(matches!(
        err_big,
        SandboxPolicyError::ResponseTooLarge { .. }
    ));

    server_handle.join().expect("server thread cleanly joined");
    assert_eq!(seen.lock().unwrap().len(), 9);

    // 10. Default-deny policy rejects ALL hosts when allow_hosts is empty
    let mut default_deny_http =
        WasiCapabilityHost::new(CapabilitySandboxPolicy::deny_all().with_capability(CAP_NET_HTTP));
    assert!(matches!(
        default_deny_http.http_get(&format!("http://{allow_host}/health")),
        Err(SandboxPolicyError::HostNotAllowed { .. })
    ));
}

#[test]
fn test_v70_http_timeout_and_hard_ceiling_clamps() {
    // Hard ceiling clamps: cannot exceed 16 MiB file, 10 s HTTP timeout, 4 MiB HTTP response
    let clamped = CapabilitySandboxPolicy::deny_all()
        .with_max_file_bytes(usize::MAX)
        .with_http_timeout_ms(u64::MAX)
        .with_max_http_response_bytes(usize::MAX);
    assert_eq!(clamped.effective_max_file_bytes(), HARD_MAX_FILE_BYTES);
    assert_eq!(
        clamped.effective_http_timeout(),
        Duration::from_millis(HARD_MAX_HTTP_TIMEOUT_MS)
    );
    assert_eq!(
        clamped.effective_max_http_response_bytes(),
        HARD_MAX_HTTP_RESPONSE_BYTES
    );

    // Stalled loopback server must hit HttpTimeout strictly within configured timeout
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind stall server");
    let port = listener.local_addr().unwrap().port();
    let stall_thread = thread::spawn(move || {
        if let Ok((_stream, _)) = listener.accept() {
            thread::sleep(Duration::from_millis(700));
        }
    });

    let mut host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capability(CAP_NET_HTTP)
            .with_allow_host(format!("127.0.0.1:{port}"))
            .with_http_timeout_ms(150),
    );
    let err = host
        .http_get(&format!("http://127.0.0.1:{port}/slow"))
        .expect_err("stalled server must time out");
    assert!(
        matches!(err, SandboxPolicyError::HttpTimeout { .. }),
        "Expected HttpTimeout, got {err:?}"
    );
    let _ = stall_thread.join();
}

#[test]
fn test_v70_fs_jail_read_write_traversal_absolute_symlink_junction_and_limits() {
    let root_guard = TempDirGuard::new("fs_jail");
    let jail_dir = root_guard.path().join("jail");
    let outside_dir = root_guard.path().join("outside");
    fs::create_dir_all(&jail_dir).unwrap();
    fs::create_dir_all(&outside_dir).unwrap();

    let outside_secret = outside_dir.join("secret.txt");
    fs::write(&outside_secret, "TOP_SECRET_OUTSIDE_JAIL").unwrap();

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_allow_dir(&jail_dir)
        .with_capabilities([CAP_FS_READ, CAP_FS_WRITE])
        .with_max_file_bytes(1024);
    let mut host = WasiCapabilityHost::new(policy);

    // 1. Relative jailed write + read (with nested subdir creation)
    let written = host
        .fs_write_str("logs/run_01.jsonl", "{\"latency_ms\":12}\n")
        .expect("jailed write must succeed");
    assert_eq!(written, 18);
    let read_back = host
        .fs_read_str("logs/run_01.jsonl")
        .expect("jailed read must succeed");
    assert_eq!(read_back, "{\"latency_ms\":12}\n");

    // 2. Canonical absolute path INSIDE jail succeeds
    let abs_inside = jail_dir.join("logs").join("run_01.jsonl");
    let abs_read = host
        .fs_read_str(&abs_inside.to_string_lossy())
        .expect("absolute path strictly inside allow_dirs must succeed");
    assert_eq!(abs_read, "{\"latency_ms\":12}\n");

    // 3. `..` traversal attacks MUST be rejected on both read & write
    for bad_path in [
        "../outside/secret.txt",
        "..\\outside\\secret.txt",
        "logs/../../outside/secret.txt",
        "logs/./../outside/secret.txt",
        "foo/bar/../../../etc/passwd",
    ] {
        assert!(
            matches!(
                host.fs_read_str(bad_path),
                Err(SandboxPolicyError::PathEscape { .. })
            ),
            "Expected PathEscape on read '{bad_path}'"
        );
        assert!(
            matches!(
                host.fs_write_str(bad_path, "pwn"),
                Err(SandboxPolicyError::PathEscape { .. })
            ),
            "Expected PathEscape on write '{bad_path}'"
        );
    }

    // 4. Absolute path OUTSIDE jail + rooted `/etc/passwd` + UNC + ADS MUST be rejected
    let outside_str = outside_secret.to_string_lossy().to_string();
    for bad_abs in [
        outside_str.as_str(),
        "/etc/passwd",
        "\\\\server\\share\\file.txt",
        "file.txt:hidden_stream",
    ] {
        assert!(
            matches!(
                host.fs_read_str(bad_abs),
                Err(SandboxPolicyError::PathEscape { .. })
            ),
            "Expected PathEscape on absolute/special read '{bad_abs}'"
        );
        assert!(
            matches!(
                host.fs_write_str(bad_abs, "pwn"),
                Err(SandboxPolicyError::PathEscape { .. })
            ),
            "Expected PathEscape on absolute/special write '{bad_abs}'"
        );
    }

    // 5. Symlink / Windows NTFS junction inside jail pointing outside MUST be rejected!
    let escape_link = jail_dir.join("escape_link");
    let link_created = {
        #[cfg(windows)]
        {
            std::process::Command::new("cmd")
                .args([
                    "/C",
                    "mklink",
                    "/J",
                    &escape_link.to_string_lossy(),
                    &outside_dir.to_string_lossy(),
                ])
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        }
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&outside_dir, &escape_link).is_ok()
        }
    };
    assert!(
        link_created,
        "Test environment must create NTFS junction / symlink to verify escape rejection"
    );
    assert!(
        matches!(
            host.fs_read_str("escape_link/secret.txt"),
            Err(SandboxPolicyError::PathEscape { .. })
        ),
        "Reading through escaping symlink/NTFS junction must fail with PathEscape"
    );
    assert!(
        matches!(
            host.fs_write_str("escape_link/pwned.txt", "escape"),
            Err(SandboxPolicyError::PathEscape { .. })
        ),
        "Writing through escaping symlink/NTFS junction must fail with PathEscape"
    );
    assert!(
        !outside_dir.join("pwned.txt").exists(),
        "Escaping write must never create a file outside jail"
    );

    // 6. File size cap (`max_file_bytes = 1024`) enforced on write & read
    let huge_str = "x".repeat(2048);
    assert!(matches!(
        host.fs_write_str("too_big.txt", &huge_str),
        Err(SandboxPolicyError::FileTooLarge { .. })
    ));
    fs::write(jail_dir.join("existing_big.txt"), &huge_str).unwrap();
    assert!(matches!(
        host.fs_read_str("existing_big.txt"),
        Err(SandboxPolicyError::FileTooLarge { .. })
    ));

    // 7. Non-UTF-8 file rejected cleanly on `fs_read_str`
    fs::write(jail_dir.join("bad_utf8.bin"), [0xFFu8, 0xFE, 0xFD, 0x80]).unwrap();
    assert!(matches!(
        host.fs_read_str("bad_utf8.bin"),
        Err(SandboxPolicyError::InvalidUtf8 { .. })
    ));
}

#[test]
fn test_v70_stdio_monotonic_clock_and_unauthorized_capability_rejection() {
    let jail_guard = TempDirGuard::new("cap_gate");
    fs::write(jail_guard.path().join("ok.txt"), "hello").unwrap();

    // 1. Even with allow_dirs and allow_hosts configured, missing manifest capabilities MUST fail closed!
    let no_caps_policy = CapabilitySandboxPolicy::deny_all()
        .with_allow_dir(jail_guard.path())
        .with_allow_host("127.0.0.1:8080");
    let mut locked = WasiCapabilityHost::new(no_caps_policy);

    assert!(matches!(
        locked.fs_read_str("ok.txt"),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_FS_READ
    ));
    assert!(matches!(
        locked.fs_write_str("out.txt", "x"),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_FS_WRITE
    ));
    assert!(matches!(
        locked.http_get("http://127.0.0.1:8080/health"),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_NET_HTTP
    ));
    assert!(matches!(
        locked.http_post("http://127.0.0.1:8080/telemetry", "{}"),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_NET_HTTP
    ));
    assert!(matches!(
        locked.io_print("hello"),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_IO
    ));
    assert!(matches!(
        locked.io_read_line(),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_IO
    ));
    assert!(matches!(
        locked.clock_now_ms(),
        Err(SandboxPolicyError::UnauthorizedCapability { ref capability }) if capability == CAP_CLOCK
    ));

    // Error conversion preserves E0302_UNAUTHORIZED_CAPABILITY / -32003
    let ffi_err: FfiError = SandboxPolicyError::UnauthorizedCapability {
        capability: CAP_NET_HTTP.into(),
    }
    .into();
    assert_eq!(ffi_err.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(ffi_err.jsonrpc_code(), -32003);

    // Untrusted/malformed TCB bundle JSON fails closed in `from_verified_bundle_json`
    assert!(matches!(
        CapabilitySandboxPolicy::from_verified_bundle_json("{}"),
        Err(FfiError::UntrustedModuleCertificate(_))
    ));

    // 2. Stdio capture & deterministic monotonic clock when capabilities are granted
    let mut io_clock_host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capabilities([CAP_IO, CAP_CLOCK])
            .with_deterministic_clock(1_700_000_000_000, 25),
    );
    io_clock_host.extend_stdin_lines(["line-1", "line-2"]);

    assert_eq!(io_clock_host.io_print("boot ok").unwrap(), 7);
    assert_eq!(io_clock_host.io_print("metrics sent").unwrap(), 12);
    assert_eq!(io_clock_host.captured_stdout(), &["boot ok", "metrics sent"]);
    assert_eq!(io_clock_host.io_read_line().unwrap(), "line-1");
    assert_eq!(io_clock_host.io_read_line().unwrap(), "line-2");
    assert!(matches!(
        io_clock_host.io_read_line(),
        Err(SandboxPolicyError::StdinEof)
    ));

    assert_eq!(io_clock_host.clock_now_ms().unwrap(), 1_700_000_000_000);
    assert_eq!(io_clock_host.clock_now_ms().unwrap(), 1_700_000_000_025);
    assert_eq!(io_clock_host.clock_now_ms().unwrap(), 1_700_000_000_050);

    // 3. Real monotonic clock never decreases
    let mut real_clock = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all().with_capability(CAP_CLOCK),
    );
    let t0 = real_clock.clock_now_ms().unwrap();
    let t1 = real_clock.clock_now_ms().unwrap();
    assert!(t1 >= t0, "Real monotonic clock went backwards: {t1} < {t0}");
}

#[test]
fn test_v70_wasmi_guest_axiom_wasi_host_imports_and_capability_trap() {
    let jail_guard = TempDirGuard::new("wasm_guest");
    let (port, _seen, server_handle) = spawn_loopback_http_server(1, 1);
    let url = format!("http://127.0.0.1:{port}/health");

    let wat = format!(
        r#"(module
          (import "axiom_wasi" "clock_now_ms" (func $clock (result i64)))
          (import "axiom_wasi" "io_print" (func $print (param i32 i32) (result i64)))
          (import "axiom_wasi" "fs_write_str" (func $fs_write (param i32 i32 i32 i32) (result i64)))
          (import "axiom_wasi" "fs_read_str" (func $fs_read (param i32 i32 i32 i32) (result i64)))
          (import "axiom_wasi" "http_get" (func $http_get (param i32 i32 i32 i32) (result i64)))
          (memory (export "memory") 2)
          (data (i32.const 0) "note.txt")
          (data (i32.const 32) "hello_axiom_v70")
          (data (i32.const 64) "../escape.txt")
          (data (i32.const 128) "{url}")

          (func (export "run_allowed") (result i64)
            ;; write note.txt
            (drop (call $fs_write (i32.const 0) (i32.const 8) (i32.const 32) (i32.const 15)))
            ;; read note.txt into offset 512 (cap 256) and print it
            (call $print (i32.const 512) (i32.wrap_i64 (call $fs_read (i32.const 0) (i32.const 8) (i32.const 512) (i32.const 256))))
            drop
            ;; HTTP GET into offset 1024 (cap 512)
            (drop (call $http_get (i32.const 128) (i32.const {url_len}) (i32.const 1024) (i32.const 512)))
            ;; return monotonic clock timestamp
            (call $clock)
          )

          (func (export "try_traversal") (result i64)
            (call $fs_read (i32.const 64) (i32.const 13) (i32.const 512) (i32.const 256))
          )

          (func (export "try_clock") (result i64)
            (call $clock)
          )
        )"#,
        url = url,
        url_len = url.len(),
    );

    // 1. Authorized policy allows FS + HTTP + IO + Clock inside wasmi sandbox
    let allowed_policy = CapabilitySandboxPolicy::deny_all()
        .with_allow_dir(jail_guard.path())
        .with_allow_host(format!("127.0.0.1:{port}"))
        .with_capabilities([CAP_FS_READ, CAP_FS_WRITE, CAP_NET_HTTP, CAP_IO, CAP_CLOCK])
        .with_deterministic_clock(42_000, 10);

    let mut host = WitHost::from_wat_with_policy(&wat, 1_000_000, allowed_policy)
        .expect("instantiate Wasm guest with axiom_wasi policy");
    let (outs, _stats) = host
        .instance_mut()
        .unwrap()
        .invoke("run_allowed", &[], None)
        .expect("authorized Wasm guest call must succeed");
    assert_eq!(outs[0].i64(), Some(42_000));
    assert_eq!(host.captured_stdout(), &["hello_axiom_v70"]);

    // Traversal inside guest returns negative error code (-2 == PathEscape) and records PathEscape
    let (trav_outs, _) = host
        .instance_mut()
        .unwrap()
        .invoke("try_traversal", &[], None)
        .expect("traversal returns structured negative error code");
    assert_eq!(trav_outs[0].i64(), Some(-2));
    assert!(matches!(
        host.wasi_host().and_then(WasiCapabilityHost::last_error),
        Some(SandboxPolicyError::PathEscape { .. })
    ));

    server_handle.join().expect("server thread finished");

    // 2. Unauthorized capability (`clock` omitted) MUST trap fail-closed as MissingCapability (`E0302`)
    let denied_policy = CapabilitySandboxPolicy::deny_all();
    let mut denied_host = WitHost::from_wat_with_policy(&wat, 1_000_000, denied_policy)
        .expect("instantiate Wasm guest with empty capability policy");
    let err = denied_host
        .instance_mut()
        .unwrap()
        .invoke("try_clock", &[], None)
        .expect_err("unauthorized capability inside Wasm guest must fail closed");
    assert!(
        matches!(err, FfiError::MissingCapability { ref interface, .. } if interface == CAP_CLOCK),
        "Expected MissingCapability for 'clock', got: {err:?}"
    );
    assert_eq!(err.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
}

// ============================================================================
// Lane A1: Pure-Rust TLS 1.3, Fine-Grained Route Allowlists, SSRF & DNS-Rebinding
// Guard, and Zero-Secret Host Credential Broker Tests
// ============================================================================

#[derive(Debug, Clone)]
struct RecordedTlsRequest {
    method: String,
    path: String,
    headers: std::collections::BTreeMap<String, String>,
    body: String,
    tls_version: Option<rustls::ProtocolVersion>,
}

struct EphemeralTlsCaAndServer {
    ca_pem: Vec<u8>,
    server_config: Arc<rustls::ServerConfig>,
}

fn generate_ephemeral_tls13_ca_and_server() -> EphemeralTlsCaAndServer {
    use rcgen::{BasicConstraints, CertificateParams, DistinguishedName, IsCa, KeyPair, KeyUsagePurpose};
    use rustls::pki_types::PrivateKeyDer;

    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    ca_params.distinguished_name = DistinguishedName::new();
    let ca_key = KeyPair::generate().expect("generate CA keypair");
    let ca_cert = ca_params.self_signed(&ca_key).expect("self-sign root CA");
    let ca_pem = ca_cert.pem().into_bytes();

    let mut leaf_params = CertificateParams::new(vec![
        "localhost".to_string(),
        "127.0.0.1".to_string(),
        "::1".to_string(),
    ])
    .expect("leaf cert params");
    leaf_params.is_ca = IsCa::NoCa;
    let leaf_key = KeyPair::generate().expect("generate leaf keypair");
    let leaf_cert = leaf_params
        .signed_by(&leaf_key, &ca_cert, &ca_key)
        .expect("sign leaf cert with root CA");

    let cert_chain = vec![leaf_cert.der().clone(), ca_cert.der().clone()];
    let priv_key = PrivateKeyDer::try_from(leaf_key.serialize_der()).expect("leaf private key DER");

    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let server_config = rustls::ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("configure TLS 1.3 server versions")
        .with_no_client_auth()
        .with_single_cert(cert_chain, priv_key)
        .expect("build TLS 1.3 ServerConfig");

    EphemeralTlsCaAndServer {
        ca_pem,
        server_config: Arc::new(server_config),
    }
}

fn read_http_request_from_reader<R: Read>(
    stream: &mut R,
) -> (String, String, std::collections::BTreeMap<String, String>, String) {
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let header_end;
    loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = pos;
            break;
        }
        let n = stream.read(&mut tmp).unwrap_or(0);
        if n == 0 {
            header_end = buf.len();
            break;
        }
        buf.extend_from_slice(&tmp[..n]);
    }
    let header_str = String::from_utf8_lossy(&buf[..header_end]).to_string();
    let mut lines = header_str.split("\r\n");
    let req_line = lines.next().unwrap_or("");
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let target = parts.next().unwrap_or("/").to_string();

    let mut headers = std::collections::BTreeMap::new();
    let mut content_len = 0usize;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            let key = k.trim().to_ascii_lowercase();
            let val = v.trim().to_string();
            if key == "content-length" {
                content_len = val.parse().unwrap_or(0);
            }
            headers.insert(key, val);
        }
    }

    let mut body = if buf.len() > header_end + 4 {
        buf[header_end + 4..].to_vec()
    } else {
        Vec::new()
    };
    while body.len() < content_len {
        let n = stream.read(&mut tmp).unwrap_or(0);
        if n == 0 {
            break;
        }
        body.extend_from_slice(&tmp[..n]);
    }
    body.truncate(content_len);
    (
        method,
        target,
        headers,
        String::from_utf8_lossy(&body).to_string(),
    )
}

fn spawn_loopback_tls13_server(
    server_config: Arc<rustls::ServerConfig>,
    expected_connections: usize,
) -> (
    u16,
    Arc<Mutex<Vec<RecordedTlsRequest>>>,
    thread::JoinHandle<()>,
) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral TLS 1.3 loopback port");
    let port = listener.local_addr().expect("local_addr").port();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let seen_bg = Arc::clone(&seen);

    let handle = thread::spawn(move || {
        for _ in 0..expected_connections {
            let Ok((tcp_stream, _)) = listener.accept() else {
                break;
            };
            let _ = tcp_stream.set_read_timeout(Some(Duration::from_secs(3)));
            let _ = tcp_stream.set_write_timeout(Some(Duration::from_secs(3)));
            let Ok(conn) = rustls::ServerConnection::new(Arc::clone(&server_config)) else {
                continue;
            };
            let mut tls = rustls::StreamOwned::new(conn, tcp_stream);
            while tls.conn.is_handshaking() {
                if tls.conn.complete_io(&mut tls.sock).is_err() {
                    break;
                }
            }
            if tls.conn.is_handshaking() {
                // Handshake rejected by client (e.g., untrusted CA test); move to next connection.
                continue;
            }
            let tls_version = tls.conn.protocol_version();
            let (method, path, headers, body) = read_http_request_from_reader(&mut tls);
            let had_auth = headers.contains_key("authorization");
            seen_bg.lock().expect("lock").push(RecordedTlsRequest {
                method: method.clone(),
                path: path.clone(),
                headers,
                body: body.clone(),
                tls_version,
            });

            let resp = match (method.as_str(), path.as_str()) {
                ("GET", "/v1/health") => {
                    let payload = r#"{"tls":"1.3","ok":true}"#;
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("POST", "/v1/refunds") | ("POST", "/v1/refunds/re_123") => {
                    let payload = format!(r#"{{"refunded":true,"authed":{had_auth},"echo":{body}}}"#);
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("GET", p) if p.starts_with("/v1/refunds") && !p.contains("downgrade") && !p.contains("redirect") => {
                    let payload = format!(r#"{{"items":[],"path":"{p}"}}"#);
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("GET", "/v1/other") => {
                    let payload = format!(r#"{{"route":"other","authed":{had_auth}}}"#);
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
                ("POST", "/v1/refunds/redirect-to-other") => {
                    "HTTP/1.1 302 Found\r\nLocation: /v1/other\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                ("GET", "/v1/refunds/downgrade") => format!(
                    "HTTP/1.1 302 Found\r\nLocation: http://127.0.0.1:{port}/v1/other\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                ),
                ("GET", "/v1/refunds/redirect-forbidden") => {
                    "HTTP/1.1 302 Found\r\nLocation: /v1/admin\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                ("GET", "/v1/refunds/redirect-traversal") => {
                    "HTTP/1.1 302 Found\r\nLocation: /v1/refunds/../admin\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        .to_string()
                }
                _ => {
                    let payload = r#"{"error":"not_found"}"#;
                    format!(
                        "HTTP/1.1 404 Not Found\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
                        payload.len()
                    )
                }
            };
            let _ = tls.write_all(resp.as_bytes());
            let _ = tls.flush();
            tls.conn.send_close_notify();
            let _ = tls.flush();
        }
    });

    (port, seen, handle)
}

#[test]
fn test_v70_tls13_https_get_post_and_untrusted_ca_rejection() {
    let tls_env = generate_ephemeral_tls13_ca_and_server();
    // 3 connections: GET /v1/health, POST /v1/refunds, and 1 rejected handshake (no custom CA)
    let (port, seen, server_handle) = spawn_loopback_tls13_server(tls_env.server_config, 3);
    let host_port = format!("127.0.0.1:{port}");

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host(&host_port)
        .with_custom_ca_pem(tls_env.ca_pem)
        .with_http_timeout_ms(5_000);
    let mut host = WasiCapabilityHost::new(policy);

    let get_resp = host
        .http_get_response(&format!("https://{host_port}/v1/health"))
        .expect("live TLS 1.3 HTTPS GET must succeed");
    assert_eq!(get_resp.status, 200);
    assert_eq!(get_resp.final_host_port, host_port);
    assert_eq!(get_resp.body, r#"{"tls":"1.3","ok":true}"#);

    let post_body = host
        .http_post(
            &format!("https://{host_port}/v1/refunds"),
            r#"{"charge_id":"ch_001","amount_cents":2500}"#,
        )
        .expect("live TLS 1.3 HTTPS POST must succeed");
    assert_eq!(
        post_body,
        r#"{"refunded":true,"authed":false,"echo":{"charge_id":"ch_001","amount_cents":2500}}"#
    );

    // Untrusted CA (no custom_ca_pem) MUST fail closed during TLS handshake!
    let mut untrusted_host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capability(CAP_NET_HTTP)
            .with_allow_host(&host_port)
            .with_http_timeout_ms(5_000),
    );
    let err_untrusted = untrusted_host
        .http_get(&format!("https://{host_port}/v1/health"))
        .expect_err("self-signed CA without custom_ca_pem must fail TLS verification");
    assert!(
        matches!(err_untrusted, SandboxPolicyError::HttpTransportError { .. }),
        "Expected HttpTransportError on untrusted CA, got: {err_untrusted:?}"
    );

    // Invalid custom_ca_pem MUST fail closed!
    let mut bad_ca_host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capability(CAP_NET_HTTP)
            .with_allow_host(&host_port)
            .with_custom_ca_pem(b"NOT A PEM CERT".to_vec()),
    );
    let err_bad_ca = bad_ca_host
        .http_get(&format!("https://{host_port}/v1/health"))
        .expect_err("invalid custom_ca_pem must fail closed");
    assert!(matches!(
        err_bad_ca,
        SandboxPolicyError::HttpTransportError { .. }
    ));

    server_handle.join().expect("TLS 1.3 server thread joined");
    let recorded = seen.lock().unwrap();
    assert_eq!(recorded.len(), 2);
    assert_eq!(recorded[0].method, "GET");
    assert_eq!(recorded[0].body, "");
    assert_eq!(recorded[1].method, "POST");
    assert_eq!(
        recorded[1].body,
        r#"{"charge_id":"ch_001","amount_cents":2500}"#
    );
    assert!(recorded
        .iter()
        .all(|r| r.tls_version == Some(rustls::ProtocolVersion::TLSv1_3)));
}

#[test]
fn test_v70_zero_secret_credential_broker_scoping_redirect_and_redaction() {
    use axiom_ffi::{AllowedHttpRoute, SecretHeaderBinding};

    const ENV_GOOD: &str = "AXIOM_TEST_STRIPE_KEY_LANE_A1_BROKER";
    const ENV_CRLF: &str = "AXIOM_TEST_CRLF_SECRET_LANE_A1_BROKER";
    const ENV_MISSING: &str = "AXIOM_TEST_MISSING_SECRET_LANE_A1_NEVER_SET";
    const SECRET_VAL: &str = "sk_test_axiom_994422_zero_leak_token";
    const BAD_CRLF_VAL: &str = "secret_head\r\nX-Injected: pwned";

    std::env::set_var(ENV_GOOD, SECRET_VAL);
    std::env::set_var(ENV_CRLF, BAD_CRLF_VAL);
    std::env::remove_var(ENV_MISSING);

    let tls_env = generate_ephemeral_tls13_ca_and_server();
    // 5 connections:
    // 1. POST /v1/refunds (matches secret binding -> Authorization injected)
    // 2. GET /v1/other (does NOT match /v1/refunds -> NO Authorization)
    // 3-4. POST /v1/refunds/redirect-to-other (302 -> /v1/other; 1st hop authed, 2nd hop NOT authed)
    // 5. Handshake rejection (untrusted CA -> secret MUST NOT be sent or audited)
    let (port, seen, server_handle) = spawn_loopback_tls13_server(tls_env.server_config, 5);
    let host_port = format!("127.0.0.1:{port}");

    let binding = SecretHeaderBinding::new(
        "https",
        &host_port,
        "/v1/refunds",
        "Authorization",
        ENV_GOOD,
        "Bearer ",
    );
    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_routes([
            AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds"),
            AllowedHttpRoute::new("https", "GET", &host_port, "/v1/other"),
        ])
        .with_secret_binding(binding.clone())
        .with_custom_ca_pem(tls_env.ca_pem.clone())
        .with_http_timeout_ms(5_000);
    let mut host = WasiCapabilityHost::new(policy);

    // 1. Exact /v1/refunds route receives injected Authorization header
    let resp_refund = host
        .http_post_response(
            &format!("https://{host_port}/v1/refunds"),
            r#"{"amount":500}"#,
        )
        .expect("authorized POST /v1/refunds must succeed");
    assert_eq!(resp_refund.status, 200);
    assert!(resp_refund.body.contains(r#""authed":true"#));
    assert_eq!(
        host.audit_secret_bindings_applied(),
        &[format!("Authorization via env:{ENV_GOOD}")]
    );

    // 2. Non-matching /v1/other route MUST NOT receive Authorization header
    let resp_other = host
        .http_get_response(&format!("https://{host_port}/v1/other"))
        .expect("GET /v1/other must succeed without secret");
    assert_eq!(resp_other.status, 200);
    assert!(resp_other.body.contains(r#""authed":false"#));
    assert_eq!(host.audit_secret_bindings_applied().len(), 1);

    // 3. Cross-path 302 redirect from /v1/refunds/redirect-to-other -> /v1/other MUST NOT leak secret
    let resp_redir = host
        .http_post_response(
            &format!("https://{host_port}/v1/refunds/redirect-to-other"),
            r#"{"id":"re_9"}"#,
        )
        .expect("302 redirect to allowed /v1/other must succeed");
    assert_eq!(resp_redir.status, 200);
    assert_eq!(resp_redir.redirects_followed, 1);
    assert!(
        resp_redir.body.contains(r#""authed":false"#),
        "Redirect target /v1/other MUST NOT receive Authorization header: {}",
        resp_redir.body
    );

    // 4. Secret value MUST NEVER appear in Debug formatting, HttpResponse, or audit labels
    let host_dbg = format!("{host:?}");
    let binding_dbg = format!("{binding:?}");
    let resp_dbg = format!("{resp_refund:?}{resp_other:?}{resp_redir:?}");
    assert!(!host_dbg.contains(SECRET_VAL));
    assert!(!binding_dbg.contains(SECRET_VAL));
    assert!(!binding_dbg.contains("Bearer "));
    assert!(!resp_dbg.contains(SECRET_VAL));
    assert!(host
        .audit_secret_bindings_applied()
        .iter()
        .all(|label| !label.contains(SECRET_VAL)));

    // 5. Untrusted TLS peer fails handshake BEFORE transmitting or auditing secrets
    let mut untrusted_secret_host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capability(CAP_NET_HTTP)
            .with_allow_route(AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds"))
            .with_secret_binding(binding),
    );
    let tls_err = untrusted_secret_host
        .http_post(&format!("https://{host_port}/v1/refunds"), "{}")
        .expect_err("untrusted TLS cert must fail before injecting secrets");
    assert!(matches!(tls_err, SandboxPolicyError::HttpTransportError { .. }));
    assert!(untrusted_secret_host.audit_secret_bindings_applied().is_empty());
    assert!(!format!("{tls_err:?}{tls_err}").contains(SECRET_VAL));

    // 6. CR/LF injection in env var value MUST fail closed and NEVER leak value into error text
    let mut crlf_host = WasiCapabilityHost::new(
        CapabilitySandboxPolicy::deny_all()
            .with_capability(CAP_NET_HTTP)
            .with_allow_route(AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds"))
            .with_secret_binding(SecretHeaderBinding::new(
                "https",
                &host_port,
                "/v1/refunds",
                "Authorization",
                ENV_CRLF,
                "Bearer ",
            ))
            .with_custom_ca_pem(tls_env.ca_pem.clone()),
    );
    let crlf_err = crlf_host
        .http_post(&format!("https://{host_port}/v1/refunds"), "{}")
        .expect_err("CR/LF in secret env var must be rejected");
    assert!(matches!(crlf_err, SandboxPolicyError::HttpTransportError { .. }));
    let crlf_err_text = format!("{crlf_err} {crlf_err:?}");
    assert!(!crlf_err_text.contains("secret_head"));
    assert!(!crlf_err_text.contains("X-Injected"));
    assert!(crlf_host.audit_secret_bindings_applied().is_empty());

    // 7. CR/LF in header_name, reserved Host header, and missing env var MUST fail closed
    for (bad_hdr, env_name) in [
        ("Authorization\r\nX-Evil", ENV_GOOD),
        ("Host", ENV_GOOD),
        ("Authorization", ENV_MISSING),
    ] {
        let mut bad_host = WasiCapabilityHost::new(
            CapabilitySandboxPolicy::deny_all()
                .with_capability(CAP_NET_HTTP)
                .with_allow_route(AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds"))
                .with_secret_binding(SecretHeaderBinding::new(
                    "https",
                    &host_port,
                    "/v1/refunds",
                    bad_hdr,
                    env_name,
                    "Bearer ",
                ))
                .with_custom_ca_pem(tls_env.ca_pem.clone()),
        );
        let err = bad_host
            .http_post(&format!("https://{host_port}/v1/refunds"), "{}")
            .expect_err("invalid header_name / reserved header / missing env must fail closed");
        assert!(matches!(err, SandboxPolicyError::HttpTransportError { .. }));
        assert!(!format!("{err} {err:?}").contains(SECRET_VAL));
        assert!(bad_host.audit_secret_bindings_applied().is_empty());
    }

    server_handle.join().expect("TLS 1.3 server thread joined");
    let recorded = seen.lock().unwrap();
    assert_eq!(recorded.len(), 4);
    assert_eq!(
        recorded[0].headers.get("authorization").map(String::as_str),
        Some("Bearer sk_test_axiom_994422_zero_leak_token")
    );
    assert_eq!(recorded[1].path, "/v1/other");
    assert!(!recorded[1].headers.contains_key("authorization"));
    assert_eq!(recorded[2].path, "/v1/refunds/redirect-to-other");
    assert_eq!(
        recorded[2].headers.get("authorization").map(String::as_str),
        Some("Bearer sk_test_axiom_994422_zero_leak_token")
    );
    assert_eq!(recorded[3].path, "/v1/other");
    assert!(
        !recorded[3].headers.contains_key("authorization"),
        "Redirected /v1/other request must NEVER carry Authorization header"
    );

    std::env::remove_var(ENV_GOOD);
    std::env::remove_var(ENV_CRLF);
}

#[test]
fn test_v70_allow_routes_boundary_traversal_size_and_https_downgrade_rejection() {
    use axiom_ffi::AllowedHttpRoute;

    let tls_env = generate_ephemeral_tls13_ca_and_server();
    // 6 connections:
    // 1. POST /v1/refunds (allowed)
    // 2. POST /v1/refunds/re_123 (allowed clean `/` boundary)
    // 3. GET /v1/refunds?limit=5 (allowed exact boundary before `?`)
    // 4. GET /v1/refunds/downgrade (302 -> http://... rejected as RedirectHostNotAllowed!)
    // 5. GET /v1/refunds/redirect-forbidden (302 -> /v1/admin rejected as RouteNotAllowed!)
    // 6. GET /v1/refunds/redirect-traversal (302 -> /v1/refunds/../admin rejected as RouteNotAllowed!)
    let (port, seen, server_handle) = spawn_loopback_tls13_server(tls_env.server_config, 6);
    let host_port = format!("127.0.0.1:{port}");

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_routes([
            AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds")
                .with_max_request_bytes(64),
            AllowedHttpRoute::new("https", "GET", &host_port, "/v1/refunds"),
            // Even if an http route existed, https -> http redirect downgrade MUST be rejected!
            AllowedHttpRoute::new("http", "GET", &host_port, "/v1/other"),
        ])
        .with_custom_ca_pem(tls_env.ca_pem)
        .with_http_timeout_ms(5_000);
    let mut host = WasiCapabilityHost::new(policy);

    // 1-3. Allowed exact, child-slash, and query-boundary requests succeed
    assert!(host
        .http_post(&format!("https://{host_port}/v1/refunds"), r#"{"a":1}"#)
        .is_ok());
    assert!(host
        .http_post(&format!("https://{host_port}/v1/refunds/re_123"), r#"{"a":2}"#)
        .is_ok());
    assert!(host
        .http_get(&format!("https://{host_port}/v1/refunds?limit=5"))
        .is_ok());

    // 4. Path-prefix boundary, traversal, percent-encoded `..`, backslash, and size violations rejected
    for disallowed_url in [
        format!("https://{host_port}/v1/refunds_evil"),
        format!("https://{host_port}/v1/refunds.json"),
        format!("https://{host_port}/v1/refunds/../admin"),
        format!("https://{host_port}/v1/refunds/%2e%2e/admin"),
        format!("https://{host_port}/v1/refunds/%2E%2e/admin"),
        format!("https://{host_port}/v1/refunds/..%2fadmin"),
        format!("https://{host_port}/v1/refunds\\..\\admin"),
        format!("https://{host_port}/v1/other"),
        format!("http://{host_port}/v1/refunds"),
    ] {
        let err = host
            .http_get(&disallowed_url)
            .expect_err(&format!("URL '{disallowed_url}' must be rejected by allow_routes"));
        assert!(
            matches!(err, SandboxPolicyError::RouteNotAllowed { .. }),
            "Expected RouteNotAllowed for '{disallowed_url}', got: {err:?}"
        );
        assert_eq!(err.error_code(), 17);
        assert_eq!(err.diagnostic_code(), "E0727_SANDBOX_ROUTE_NOT_ALLOWED");
    }

    // Request body exceeding route `max_request_bytes = 64` rejected with RouteNotAllowed
    let oversized_body = "x".repeat(128);
    let err_body_size = host
        .http_post(&format!("https://{host_port}/v1/refunds"), &oversized_body)
        .expect_err("POST exceeding route max_request_bytes must fail closed");
    assert!(matches!(
        err_body_size,
        SandboxPolicyError::RouteNotAllowed { .. }
    ));

    // 5. `https -> http` scheme downgrade redirect MUST be rejected as RedirectHostNotAllowed!
    let err_downgrade = host
        .http_get(&format!("https://{host_port}/v1/refunds/downgrade"))
        .expect_err("https -> http downgrade redirect must be rejected");
    assert!(
        matches!(err_downgrade, SandboxPolicyError::RedirectHostNotAllowed { .. }),
        "Expected RedirectHostNotAllowed on https->http downgrade, got: {err_downgrade:?}"
    );
    assert_eq!(err_downgrade.error_code(), 7);
    assert_eq!(err_downgrade.diagnostic_code(), "E0717_SANDBOX_REDIRECT_ESCAPE");

    // 6. `3xx` redirects targeting disallowed routes or traversal paths MUST be rejected!
    let err_redir_forbidden = host
        .http_get(&format!("https://{host_port}/v1/refunds/redirect-forbidden"))
        .expect_err("302 redirect to disallowed /v1/admin must be rejected");
    assert!(matches!(
        err_redir_forbidden,
        SandboxPolicyError::RouteNotAllowed { .. }
    ));

    let err_redir_trav = host
        .http_get(&format!("https://{host_port}/v1/refunds/redirect-traversal"))
        .expect_err("302 redirect to /v1/refunds/../admin must be rejected");
    assert!(matches!(
        err_redir_trav,
        SandboxPolicyError::RouteNotAllowed { .. }
    ));

    server_handle.join().expect("TLS 1.3 server thread joined");
    assert_eq!(seen.lock().unwrap().len(), 6);
}

#[test]
fn test_v70_ssrf_block_private_ips_ipv4_ipv6_mapped_and_serde_backcompat() {
    use axiom_ffi::is_private_or_internal_ip;
    use std::net::IpAddr;

    // 1. Default policy keeps block_private_ips=false; production_deny_all enables it!
    assert!(!CapabilitySandboxPolicy::deny_all().block_private_ips);
    assert!(CapabilitySandboxPolicy::production_deny_all().block_private_ips);

    // 2. Unit verification of private/internal vs public IP classification
    for private_ip in [
        "127.0.0.1",
        "127.255.255.254",
        "10.0.0.1",
        "172.16.0.1",
        "172.31.255.254",
        "192.168.1.1",
        "169.254.169.254",
        "0.0.0.0",
        "0.1.2.3",
        "100.64.0.1",
        "100.127.255.254",
        "224.0.0.1",
        "255.255.255.255",
        "::1",
        "::",
        "fc00::1",
        "fd12:3456::1",
        "fe80::1",
        "ff02::1",
        "::ffff:127.0.0.1",
        "::ffff:169.254.169.254",
        "::ffff:10.0.0.1",
        "64:ff9b::169.254.169.254",
    ] {
        let ip: IpAddr = private_ip.parse().expect("valid IP literal");
        assert!(
            is_private_or_internal_ip(ip),
            "Expected '{private_ip}' to be classified as private/internal"
        );
    }
    for public_ip in [
        "1.1.1.1",
        "8.8.8.8",
        "93.184.216.34",
        "2606:4700:4700::1111",
        "::ffff:1.1.1.1",
    ] {
        let ip: IpAddr = public_ip.parse().expect("valid public IP literal");
        assert!(
            !is_private_or_internal_ip(ip),
            "Expected public IP '{public_ip}' NOT to be blocked"
        );
    }

    // 3. End-to-end SSRF blocking even when hosts are explicitly allowlisted
    let ssrf_targets = [
        ("127.0.0.1:80", "http://127.0.0.1:80/"),
        ("169.254.169.254:80", "http://169.254.169.254/latest/meta-data/"),
        ("10.0.0.1:80", "http://10.0.0.1:80/internal"),
        ("172.16.0.1:80", "http://172.16.0.1:80/internal"),
        ("192.168.1.1:80", "http://192.168.1.1:80/router"),
        ("100.64.0.1:80", "http://100.64.0.1:80/cgnat"),
        ("0.0.0.0:80", "http://0.0.0.0:80/"),
        ("[::1]:80", "http://[::1]:80/"),
        ("[::ffff:127.0.0.1]:80", "http://[::ffff:127.0.0.1]:80/"),
        (
            "[::ffff:169.254.169.254]:80",
            "http://[::ffff:169.254.169.254]:80/latest/meta-data/",
        ),
        ("localhost:80", "http://localhost:80/"),
    ];
    let mut policy = CapabilitySandboxPolicy::production_deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_http_timeout_ms(1_000);
    for (hp, _) in &ssrf_targets {
        policy = policy.with_allow_host(*hp);
    }
    let mut host = WasiCapabilityHost::new(policy);

    for (_, url) in &ssrf_targets {
        let err = host
            .http_get(url)
            .expect_err(&format!("SSRF target '{url}' must be blocked"));
        assert!(
            matches!(err, SandboxPolicyError::PrivateIpBlocked { .. }),
            "Expected PrivateIpBlocked for '{url}', got: {err:?}"
        );
        assert_eq!(err.error_code(), 16);
        assert_eq!(err.diagnostic_code(), "E0726_SANDBOX_PRIVATE_IP_BLOCKED");
    }

    // 4. Serde backward compatibility: legacy policy JSON without new fields deserializes cleanly
    let legacy_json = r#"{
        "allow_dirs": [],
        "allow_hosts": ["127.0.0.1:8080"],
        "manifest_allowed_capabilities": ["net.http"],
        "max_file_bytes": 1024,
        "http_timeout_ms": 5000,
        "max_http_response_bytes": 4096,
        "max_http_redirects": 3,
        "max_stdio_bytes": 1024,
        "deterministic_clock_start_ms": null,
        "deterministic_clock_step_ms": 1
    }"#;
    let decoded: CapabilitySandboxPolicy =
        serde_json::from_str(legacy_json).expect("legacy policy JSON must deserialize cleanly");
    assert!(decoded.allow_routes.is_empty());
    assert!(!decoded.block_private_ips);
    assert!(decoded.secret_bindings.is_empty());
    assert!(decoded.custom_ca_pem.is_none());
}

#[test]
fn test_v70_wasmi_guest_tls13_zero_secret_broker_and_route_denial() {
    use axiom_ffi::{AllowedHttpRoute, SecretHeaderBinding};

    const ENV_WASM_SECRET: &str = "AXIOM_TEST_WASM_ZERO_SECRET_LANE_A1";
    const SECRET_BYTES: &str = "sk_wasm_never_in_guest_linear_mem_777";
    std::env::set_var(ENV_WASM_SECRET, SECRET_BYTES);

    let tls_env = generate_ephemeral_tls13_ca_and_server();
    let (port, seen, server_handle) = spawn_loopback_tls13_server(tls_env.server_config, 1);
    let host_port = format!("127.0.0.1:{port}");
    let allowed_url = format!("https://{host_port}/v1/refunds");
    let blocked_url = format!("https://{host_port}/v1/refunds_evil");
    let req_body = r#"{"order":42}"#;
    let req_body_wat = req_body.replace('"', "\\\"");

    let wat = format!(
        r#"(module
          (import "axiom_wasi" "http_post" (func $http_post (param i32 i32 i32 i32 i32 i32) (result i64)))
          (memory (export "memory") 2)
          (data (i32.const 0) "{allowed_url}")
          (data (i32.const 128) "{blocked_url}")
          (data (i32.const 256) "{req_body_wat}")

          (func (export "call_allowed") (result i64)
            (call $http_post
              (i32.const 0) (i32.const {allowed_len})
              (i32.const 256) (i32.const {body_len})
              (i32.const 512) (i32.const 512))
          )

          (func (export "call_blocked_route") (result i64)
            (call $http_post
              (i32.const 128) (i32.const {blocked_len})
              (i32.const 256) (i32.const {body_len})
              (i32.const 512) (i32.const 512))
          )
        )"#,
        allowed_url = allowed_url,
        allowed_len = allowed_url.len(),
        blocked_url = blocked_url,
        blocked_len = blocked_url.len(),
        req_body_wat = req_body_wat,
        body_len = req_body.len(),
    );

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_route(AllowedHttpRoute::new("https", "POST", &host_port, "/v1/refunds"))
        .with_secret_binding(SecretHeaderBinding::new(
            "https",
            &host_port,
            "/v1/refunds",
            "Authorization",
            ENV_WASM_SECRET,
            "Bearer ",
        ))
        .with_custom_ca_pem(tls_env.ca_pem);

    let mut host = WitHost::from_wat_with_policy(&wat, 1_000_000, policy)
        .expect("instantiate Wasm guest with TLS 1.3 + Zero-Secret policy");

    let (outs, _) = host
        .instance_mut()
        .unwrap()
        .invoke("call_allowed", &[], None)
        .expect("Wasm TLS 1.3 POST with host-side secret injection must succeed");
    let resp_len = outs[0].i64().expect("i64 len");
    assert!(resp_len > 0, "expected positive response length, got {resp_len}");

    // Verify guest linear memory NEVER contains the host secret bytes!
    let inst = host.instance().unwrap();
    let mem = inst.memory().expect("guest memory");
    let full_mem = mem
        .read_bytes(&inst.store, 0, mem.byte_size(&inst.store))
        .expect("read guest linear memory");
    assert!(
        !full_mem
            .windows(SECRET_BYTES.len())
            .any(|w| w == SECRET_BYTES.as_bytes()),
        "Host secret MUST NEVER appear anywhere in Wasm guest linear memory"
    );
    assert_eq!(
        host.wasi_host()
            .unwrap()
            .audit_secret_bindings_applied(),
        &[format!("Authorization via env:{ENV_WASM_SECRET}")]
    );

    // Disallowed route returns -17 (`RouteNotAllowed`) cleanly without trapping host
    let (blk_outs, _) = host
        .instance_mut()
        .unwrap()
        .invoke("call_blocked_route", &[], None)
        .expect("blocked route returns structured negative error code");
    assert_eq!(blk_outs[0].i64(), Some(-17));
    assert!(matches!(
        host.wasi_host().and_then(WasiCapabilityHost::last_error),
        Some(SandboxPolicyError::RouteNotAllowed { .. })
    ));

    server_handle.join().expect("TLS 1.3 server thread joined");
    let recorded = seen.lock().unwrap();
    assert_eq!(recorded.len(), 1);
    assert_eq!(
        recorded[0].headers.get("authorization").map(String::as_str),
        Some("Bearer sk_wasm_never_in_guest_linear_mem_777")
    );
    assert_eq!(recorded[0].tls_version, Some(rustls::ProtocolVersion::TLSv1_3));

    std::env::remove_var(ENV_WASM_SECRET);
}
