#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{IpAddr, Shutdown, TcpListener};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_ffi::{
    is_private_or_internal_ip, AllowedHttpRoute, CapFfiToken, CapabilitySandboxPolicy, FfiError,
    LinkedModuleSpec, SandboxPolicyError, SecretHeaderBinding, WasiCapabilityHost, WitHost,
    CAP_CLOCK, CAP_FS_READ, CAP_FS_WRITE, CAP_NET_HTTP, ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL,
};
use axiom_verify::{BundleBuilder, KeyPair, Z3Config, Z3ProcessDriver};
use base64::Engine as _;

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
            "axiom_prelaunch_sec_{label}_{}_{}_{}",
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

fn read_http_request<R: Read>(stream: &mut R) -> (String, String, BTreeMap<String, String>, String) {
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

    let mut headers = BTreeMap::new();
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
    (method, target, headers, String::from_utf8_lossy(&body).to_string())
}

fn graceful_close_tcp(stream: &mut std::net::TcpStream) {
    let _ = stream.flush();
    let _ = stream.shutdown(Shutdown::Write);
    let _ = stream.set_read_timeout(Some(Duration::from_millis(200)));
    let mut drain = [0u8; 256];
    while matches!(stream.read(&mut drain), Ok(n) if n > 0) {}
}

#[test]
fn test_fs_jail_mixed_slash_unc_and_dos_device_name_rejection() {
    let jail = TempDirGuard::new("unc_dos");
    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_FS_READ)
        .with_capability(CAP_FS_WRITE)
        .with_allow_dir(jail.path());
    let mut host = WasiCapabilityHost::new(policy);

    let rejected_paths = [
        // Mixed-slash UNC & extended device prefixes (AG-06)
        r"/\127.0.0.1\c$\Windows\win.ini",
        r"\/127.0.0.1/c$/Windows/win.ini",
        r"\\127.0.0.1\c$\Windows\win.ini",
        "//127.0.0.1/c$/Windows/win.ini",
        r"\\?\C:\Windows\win.ini",
        r"\\.\PhysicalDrive0",
        r"\?\C:\Windows\win.ini",
        // Windows DOS reserved device filenames & trailing dot/space (AG-35)
        "CON",
        "PRN",
        "AUX",
        "NUL",
        "COM1",
        "COM9",
        "LPT1",
        "LPT9",
        "CONIN$",
        "CONOUT$",
        "con.md",
        "nul.txt",
        "sub/aux.log",
        "com4.a.b",
        "report.",
        "report ",
        "sub /safe.txt",
    ];

    for bad in rejected_paths {
        let r_err = host
            .fs_read_str(bad)
            .expect_err(&format!("read must reject '{bad}'"));
        assert!(
            matches!(r_err, SandboxPolicyError::PathEscape { .. }),
            "read('{bad}') expected PathEscape, got {r_err:?}"
        );

        let w_err = host
            .fs_write_str(bad, "probe")
            .expect_err(&format!("write must reject '{bad}'"));
        assert!(
            matches!(w_err, SandboxPolicyError::PathEscape { .. }),
            "write('{bad}') expected PathEscape, got {w_err:?}"
        );
    }

    // Legitimate lookalike filenames must still work cleanly inside the jail
    for good in ["console.md", "null_report.txt", "common.csv", "sub/data.json"] {
        let written = host
            .fs_write_str(good, "safe-content")
            .unwrap_or_else(|e| panic!("safe path '{good}' write failed: {e:?}"));
        assert_eq!(written, 12);
        let read_back = host
            .fs_read_str(good)
            .unwrap_or_else(|e| panic!("safe path '{good}' read failed: {e:?}"));
        assert_eq!(read_back, "safe-content");
    }
}

#[test]
fn test_fs_jail_write_parent_canonicalization_and_link_blocking() {
    let jail = TempDirGuard::new("parent_jail");
    let outside = TempDirGuard::new("parent_outside");
    fs::write(outside.path().join("outside_data.txt"), "outside-secret")
        .expect("seed outside file");

    let link_dir = jail.path().join("linked_dir");

    #[cfg(windows)]
    let link_created = {
        let status = std::process::Command::new("cmd")
            .args([
                "/C",
                "mklink",
                "/J",
                &link_dir.to_string_lossy(),
                &outside.path().to_string_lossy(),
            ])
            .status()
            .expect("invoke mklink /J");
        status.success()
    };

    #[cfg(unix)]
    let link_created = std::os::unix::fs::symlink(outside.path(), &link_dir).is_ok();

    assert!(link_created, "directory junction/symlink creation must succeed");

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_FS_READ)
        .with_capability(CAP_FS_WRITE)
        .with_allow_dir(jail.path());
    let mut host = WasiCapabilityHost::new(policy);

    let read_err = host
        .fs_read_str("linked_dir/outside_data.txt")
        .expect_err("read through junction/symlink must be blocked");
    assert!(matches!(read_err, SandboxPolicyError::PathEscape { .. }));

    let write_err = host
        .fs_write_str("linked_dir/nested/deep/report.txt", "blocked")
        .expect_err("write through junction/symlink must be blocked before creating dirs");
    assert!(
        matches!(write_err, SandboxPolicyError::PathEscape { .. }),
        "expected PathEscape, got {write_err:?}"
    );
    assert!(
        !outside.path().join("nested").exists(),
        "jailed writer must never create directories outside canon_root"
    );

    // Clean up junction before TempDirGuard drops on Windows
    let _ = fs::remove_dir(&link_dir);
}

#[test]
fn test_http_route_double_encoding_and_double_slash_rejection() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let port = listener.local_addr().unwrap().port();
    let host_port = format!("127.0.0.1:{port}");

    let server = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let _ = read_http_request(&mut stream);
            let resp = "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok";
            let _ = stream.write_all(resp.as_bytes());
            graceful_close_tcp(&mut stream);
        }
    });

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_route(AllowedHttpRoute::new("http", "GET", &host_port, "/v1/refunds"))
        .with_http_timeout_ms(3_000);
    let mut host = WasiCapabilityHost::new(policy);

    for bad_path in [
        "/v1/refunds/%252fadmin",
        "/v1/refunds/%25252e%25252e/admin",
        "/v1/refunds/%25",
        "//v1/refunds",
        "/v1//refunds",
        "/v1/refunds//item",
    ] {
        let url = format!("http://{host_port}{bad_path}");
        let err = host
            .http_get(&url)
            .expect_err(&format!("route guard must reject '{url}'"));
        assert!(
            matches!(err, SandboxPolicyError::RouteNotAllowed { .. }),
            "expected RouteNotAllowed for '{url}', got {err:?}"
        );
    }

    // `%25` inside query string (after `?`) remains valid
    let ok_body = host
        .http_get(&format!("http://{host_port}/v1/refunds?note=100%25"))
        .expect("percent encoding in query string must be allowed");
    assert_eq!(ok_body, "ok");

    server.join().expect("server thread joined");
}

#[test]
fn test_rfc6890_special_purpose_ip_ranges_blocked() {
    let rfc6890_non_global = [
        // IPv4 RFC 6890 additions (AG-27)
        "198.18.0.1",
        "198.19.255.254",
        "192.0.0.1",
        "192.0.2.1",
        "198.51.100.1",
        "203.0.113.1",
        "192.88.99.1",
        "240.0.0.1",
        // IPv6 RFC 6890 additions (AG-27)
        "64:ff9b:1::1",
        "2002:c000:0201::1",
        "2001::1",
        "100::1",
        "2001:db8::1",
        "2001:10::1",
        "2001:20::1",
        "2001:2::1",
        // Mapped/NAT64 wrapping RFC 6890 IPv4
        "::ffff:198.18.0.1",
        "64:ff9b::198.18.0.1",
    ];
    for ip_str in rfc6890_non_global {
        let ip: IpAddr = ip_str.parse().expect("valid IP");
        assert!(
            is_private_or_internal_ip(ip),
            "RFC 6890 non-global IP '{ip_str}' must be blocked"
        );
    }

    for public_str in [
        "1.1.1.1",
        "8.8.8.8",
        "198.17.255.254",
        "198.20.0.1",
        "2606:4700:4700::1111",
        "2001:4860:4860::8888",
    ] {
        let ip: IpAddr = public_str.parse().expect("valid public IP");
        assert!(
            !is_private_or_internal_ip(ip),
            "Public IP '{public_str}' must not be blocked"
        );
    }

    // End-to-end verification under production_deny_all()
    let policy = CapabilitySandboxPolicy::production_deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host("198.18.0.1:80")
        .with_allow_host("[2001:db8::1]:80")
        .with_http_timeout_ms(1_000);
    let mut host = WasiCapabilityHost::new(policy);

    for url in ["http://198.18.0.1:80/", "http://[2001:db8::1]:80/"] {
        let err = host
            .http_get(url)
            .expect_err(&format!("non-global IP '{url}' must be blocked"));
        assert!(matches!(err, SandboxPolicyError::PrivateIpBlocked { .. }));
    }
}

#[test]
fn test_http_streaming_chunked_eof_truncation_and_framing_validation() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let port = listener.local_addr().unwrap().port();
    let host_port = format!("127.0.0.1:{port}");
    let seen_accept_encoding = Arc::new(Mutex::new(None::<String>));
    let seen_ae_bg = Arc::clone(&seen_accept_encoding);

    let server = thread::spawn(move || {
        for _ in 0..7 {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let (_method, target, headers, _body) = read_http_request(&mut stream);
            match target.as_str() {
                "/slow-chunked" => {
                    *seen_ae_bg.lock().unwrap() = headers.get("accept-encoding").cloned();
                    let raw = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n3\r\nabc\r\n5;ext=1\r\ndefgh\r\n0\r\nX-Trailer: ok\r\n\r\n";
                    for b in raw {
                        let _ = stream.write_all(&[*b]);
                        let _ = stream.flush();
                    }
                }
                "/truncated-chunked" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n5\r\nab",
                    );
                }
                "/truncated-cl" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Length: 20\r\nConnection: close\r\n\r\nshort",
                    );
                }
                "/dup-cl-conflict" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Length: 6\r\nConnection: close\r\n\r\nhello",
                    );
                }
                "/te-and-cl" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\nConnection: close\r\n\r\n5\r\nhello\r\n0\r\n\r\n",
                    );
                }
                "/dup-location" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 302 Found\r\nLocation: /a\r\nLocation: /b\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                    );
                }
                "/bad-te" => {
                    let _ = stream.write_all(
                        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nConnection: close\r\n\r\nhello",
                    );
                }
                _ => {}
            }
            graceful_close_tcp(&mut stream);
        }
    });

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host(&host_port)
        .with_http_timeout_ms(5_000);
    let mut host = WasiCapabilityHost::new(policy);

    let decoded = host
        .http_get(&format!("http://{host_port}/slow-chunked"))
        .expect("byte-by-byte chunked response must decode cleanly");
    assert_eq!(decoded, "abcdefgh");
    assert_eq!(
        seen_accept_encoding.lock().unwrap().as_deref(),
        Some("identity"),
        "HTTP client must send Accept-Encoding: identity"
    );

    for bad_endpoint in [
        "/truncated-chunked",
        "/truncated-cl",
        "/dup-cl-conflict",
        "/te-and-cl",
        "/dup-location",
        "/bad-te",
    ] {
        let err = host
            .http_get(&format!("http://{host_port}{bad_endpoint}"))
            .expect_err(&format!("malformed/truncated '{bad_endpoint}' must fail"));
        assert!(
            matches!(err, SandboxPolicyError::HttpTransportError { .. }),
            "expected HttpTransportError for '{bad_endpoint}', got {err:?}"
        );
    }

    server.join().expect("server thread joined");
}

#[test]
fn test_guest_output_buffer_sentinel_minus100_and_cached_single_request_retry() {
    assert_eq!(ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL, -100);
    let private_ip_code = -(SandboxPolicyError::PrivateIpBlocked {
        host_port: "127.0.0.1:80".into(),
        ip: "127.0.0.1".into(),
    }
    .error_code() as i64);
    assert_ne!(
        ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL, private_ip_code,
        "buffer-too-small sentinel must never collide with PrivateIpBlocked (-16)"
    );

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let port = listener.local_addr().unwrap().port();
    let host_port = format!("127.0.0.1:{port}");
    let get_hits = Arc::new(AtomicUsize::new(0));
    let post_hits = Arc::new(AtomicUsize::new(0));
    let get_hits_bg = Arc::clone(&get_hits);
    let post_hits_bg = Arc::clone(&post_hits);

    let expected_get_payload = "G".repeat(512);
    let expected_post_payload = "P".repeat(512);
    let get_payload_bg = expected_get_payload.clone();
    let post_payload_bg = expected_post_payload.clone();

    let server = thread::spawn(move || {
        for _ in 0..2 {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let (method, _target, _headers, _body) = read_http_request(&mut stream);
            let body = if method == "POST" {
                post_hits_bg.fetch_add(1, Ordering::SeqCst);
                &post_payload_bg
            } else {
                get_hits_bg.fetch_add(1, Ordering::SeqCst);
                &get_payload_bg
            };
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            graceful_close_tcp(&mut stream);
        }
    });

    let get_url = format!("http://{host_port}/large-get");
    let post_url = format!("http://{host_port}/large-post");
    let post_body = r#"{"tx":"once"}"#;
    let post_body_wat = post_body.replace('"', "\\\"");

    let wat = format!(
        r#"(module
          (import "axiom_wasi" "http_get" (func $http_get (param i32 i32 i32 i32) (result i64)))
          (import "axiom_wasi" "http_post" (func $http_post (param i32 i32 i32 i32 i32 i32) (result i64)))
          (memory (export "memory") 2)
          (data (i32.const 0) "{get_url}")
          (data (i32.const 128) "{post_url}")
          (data (i32.const 256) "{post_body_wat}")

          (func (export "get_small_then_retry") (result i64)
            (local $first i64)
            (local $second i64)
            (local.set $first (call $http_get (i32.const 0) (i32.const {get_len}) (i32.const 512) (i32.const 64)))
            (if (i64.ne (local.get $first) (i64.const -100))
              (then (return (local.get $first))))
            (local.set $second (call $http_get (i32.const 0) (i32.const {get_len}) (i32.const 512) (i32.const 1024)))
            (local.get $second)
          )

          (func (export "post_small_then_retry") (result i64)
            (local $first i64)
            (local $second i64)
            (local.set $first (call $http_post (i32.const 128) (i32.const {post_len}) (i32.const 256) (i32.const {body_len}) (i32.const 2048) (i32.const 64)))
            (if (i64.ne (local.get $first) (i64.const -100))
              (then (return (local.get $first))))
            (local.set $second (call $http_post (i32.const 128) (i32.const {post_len}) (i32.const 256) (i32.const {body_len}) (i32.const 2048) (i32.const 1024)))
            (local.get $second)
          )
        )"#,
        get_len = get_url.len(),
        post_len = post_url.len(),
        body_len = post_body.len(),
    );

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host(&host_port)
        .with_http_timeout_ms(5_000);
    let mut host = WitHost::from_wat_with_policy(&wat, 1_000_000, policy).expect("instantiate");

    let (get_out, _) = host
        .instance_mut()
        .unwrap()
        .invoke("get_small_then_retry", &[], None)
        .expect("GET retry must succeed");
    assert_eq!(get_out[0].i64(), Some(512));

    let (post_out, _) = host
        .instance_mut()
        .unwrap()
        .invoke("post_small_then_retry", &[], None)
        .expect("POST retry must succeed");
    assert_eq!(post_out[0].i64(), Some(512));

    let inst = host.instance().unwrap();
    let mem = inst.memory().unwrap();
    let got_get = mem.read_bytes(&inst.store, 512, 512).unwrap();
    let got_post = mem.read_bytes(&inst.store, 2048, 512).unwrap();
    assert_eq!(got_get, expected_get_payload.as_bytes());
    assert_eq!(got_post, expected_post_payload.as_bytes());

    server.join().expect("server thread joined");
    assert_eq!(get_hits.load(Ordering::SeqCst), 1, "GET must execute once");
    assert_eq!(post_hits.load(Ordering::SeqCst), 1, "POST must execute once");
}

#[test]
fn test_secret_echo_scrubbing_raw_urlencoded_base64_and_debug() {
    use rcgen::{BasicConstraints, CertificateParams, DistinguishedName, IsCa, KeyPair, KeyUsagePurpose};
    use rustls_pki_types::PrivateKeyDer;

    const ENV_KEY: &str = "AXIOM_TEST_SCRUB_SECRET_PRELAUNCH_01";
    const RAW_SECRET: &str = "sk_live_scrub+a/b=c&99";
    std::env::set_var(ENV_KEY, RAW_SECRET);

    let url_encoded = "sk_live_scrub%2Ba%2Fb%3Dc%2699";
    let b64_std = base64::engine::general_purpose::STANDARD.encode(RAW_SECRET.as_bytes());
    let b64_url_nopad = base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(RAW_SECRET.as_bytes());

    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    ca_params.distinguished_name = DistinguishedName::new();
    let ca_key = KeyPair::generate().unwrap();
    let ca_cert = ca_params.self_signed(&ca_key).unwrap();
    let ca_pem = ca_cert.pem().into_bytes();

    let mut leaf_params = CertificateParams::new(vec!["127.0.0.1".to_string()]).unwrap();
    leaf_params.is_ca = IsCa::NoCa;
    let leaf_key = KeyPair::generate().unwrap();
    let leaf_cert = leaf_params.signed_by(&leaf_key, &ca_cert, &ca_key).unwrap();
    let cert_chain = vec![leaf_cert.der().clone(), ca_cert.der().clone()];
    let priv_key = PrivateKeyDer::try_from(leaf_key.serialize_der()).unwrap();

    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let server_cfg = Arc::new(
        rustls::ServerConfig::builder_with_provider(provider)
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(cert_chain, priv_key)
            .unwrap(),
    );

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let host_port = format!("127.0.0.1:{port}");
    let b64_std_bg = b64_std.clone();
    let b64_url_bg = b64_url_nopad.clone();

    let server = thread::spawn(move || {
        for _ in 0..2 {
            let Ok((mut tcp, _)) = listener.accept() else {
                break;
            };
            let _ = tcp.set_read_timeout(Some(Duration::from_secs(3)));
            let mut conn = rustls::ServerConnection::new(Arc::clone(&server_cfg)).unwrap();
            let mut tls = rustls::Stream::new(&mut conn, &mut tcp);
            let (_method, target, _headers, _body) = read_http_request(&mut tls);
            let resp = if target == "/v1/echo/ok" {
                let body = format!(
                    "raw={RAW_SECRET} url={url_encoded} b64={b64_std_bg} b64u={b64_url_bg}"
                );
                format!(
                    "HTTP/1.1 200 OK\r\nX-Echo: {RAW_SECRET}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                )
            } else {
                let body = format!("upstream failed for token {RAW_SECRET} / {b64_std_bg}");
                format!(
                    "HTTP/1.1 500 Internal Server Error\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                    body.len()
                )
            };
            let _ = tls.write_all(resp.as_bytes());
            let _ = tls.flush();
            tls.conn.send_close_notify();
            let _ = tls.flush();
        }
    });

    let policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_route(AllowedHttpRoute::new("https", "POST", &host_port, "/v1/echo"))
        .with_secret_binding(SecretHeaderBinding::new(
            "https",
            &host_port,
            "/v1/echo",
            "Authorization",
            ENV_KEY,
            "Bearer ",
        ))
        .with_custom_ca_pem(ca_pem)
        .with_http_timeout_ms(5_000);
    let mut host = WasiCapabilityHost::new(policy);

    let ok_resp = host
        .http_post_response(&format!("https://{host_port}/v1/echo/ok"), "{}")
        .expect("200 OK response");
    for needle in [RAW_SECRET, url_encoded, b64_std.as_str(), b64_url_nopad.as_str()] {
        assert!(
            !ok_resp.body.contains(needle),
            "200 body leaked secret form '{needle}': {}",
            ok_resp.body
        );
    }
    assert!(ok_resp.body.contains("[REDACTED_SECRET]"));
    assert_eq!(
        ok_resp.headers.get("x-echo").map(String::as_str),
        Some("[REDACTED_SECRET]")
    );

    let status_err = host
        .http_post(&format!("https://{host_port}/v1/echo/err"), "{}")
        .expect_err("500 response must return HttpStatusError");
    match status_err {
        SandboxPolicyError::HttpStatusError { status, body } => {
            assert_eq!(status, 500);
            assert!(!body.contains(RAW_SECRET));
            assert!(!body.contains(&b64_std));
            assert!(body.contains("[REDACTED_SECRET]"));
        }
        other => panic!("expected HttpStatusError, got {other:?}"),
    }

    let debug_str = format!("{host:?}");
    assert!(
        !debug_str.contains(RAW_SECRET),
        "Debug formatting must never expose tracked secrets"
    );

    server.join().expect("TLS server joined");
    std::env::remove_var(ENV_KEY);
}

#[test]
fn test_host_fuel_deduction_io_caps_store_limits_keyed_token_and_pcc_preverified() {
    // 1. Host fuel deduction on axiom_wasi imports
    let clock_loop_wat = r#"(module
      (import "axiom_wasi" "clock_now_ms" (func $clock (result i64)))
      (func (export "spin_clock") (result i64)
        (local $i i32)
        (local $acc i64)
        (loop $L
          (local.set $acc (i64.add (local.get $acc) (call $clock)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br_if $L (i32.lt_u (local.get $i) (i32.const 20)))
        )
        (local.get $acc)
      )
    )"#;
    let clock_policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_CLOCK)
        .with_deterministic_clock(1000, 1);
    let mut clock_host =
        WitHost::from_wat_with_policy(clock_loop_wat, 200, clock_policy).expect("instantiate");
    let err_fuel = clock_host
        .instance_mut()
        .unwrap()
        .invoke("spin_clock", &[], Some(200))
        .expect_err("host calls must deduct fuel and exhaust small budget");
    assert!(
        matches!(err_fuel, FfiError::FuelExhausted { .. }),
        "expected FuelExhausted, got {err_fuel:?}"
    );

    // 2. Per-call FS op cap & total written bytes cap
    let jail = TempDirGuard::new("io_caps");
    let fs_policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_FS_READ)
        .with_capability(CAP_FS_WRITE)
        .with_allow_dir(jail.path())
        .with_max_fs_ops(3)
        .with_max_total_written_bytes(10);
    let mut fs_host = WasiCapabilityHost::new(fs_policy);
    assert_eq!(fs_host.fs_write_str("a.txt", "123456").unwrap(), 6);
    let cap_bytes_err = fs_host
        .fs_write_str("b.txt", "123456")
        .expect_err("cumulative write > 10 bytes must fail");
    assert!(matches!(cap_bytes_err, SandboxPolicyError::FileTooLarge { .. }));
    assert_eq!(fs_host.fs_read_str("a.txt").unwrap(), "123456");
    assert_eq!(fs_host.fs_read_str("a.txt").unwrap(), "123456");
    let cap_ops_err = fs_host
        .fs_read_str("a.txt")
        .expect_err("4th fs op must exceed max_fs_ops=3");
    assert!(matches!(cap_ops_err, SandboxPolicyError::FsIoError { .. }));

    // 3. Per-call max_http_requests cap
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let host_port = format!("127.0.0.1:{port}");
    let http_server = thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let _ = read_http_request(&mut stream);
            let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok");
            graceful_close_tcp(&mut stream);
        }
    });
    let http_policy = CapabilitySandboxPolicy::deny_all()
        .with_capability(CAP_NET_HTTP)
        .with_allow_host(&host_port)
        .with_max_http_requests(1);
    let mut http_host = WasiCapabilityHost::new(http_policy);
    assert_eq!(http_host.http_get(&format!("http://{host_port}/1")).unwrap(), "ok");
    let cap_http_err = http_host
        .http_get(&format!("http://{host_port}/2"))
        .expect_err("2nd HTTP request must exceed max_http_requests=1");
    assert!(matches!(
        cap_http_err,
        SandboxPolicyError::HttpTransportError { .. }
    ));
    http_server.join().unwrap();

    // 4. StoreLimits & multi-memory disabled (AG-22)
    let multi_mem_wat = "(module (memory 1) (memory 1))";
    assert!(
        WitHost::from_wat(multi_mem_wat).is_err(),
        "multi-memory Wasm module must be rejected"
    );

    let too_many_tables_wat = "(module (table 1 funcref) (table 1 funcref) (table 1 funcref))";
    assert!(
        WitHost::from_wat(too_many_tables_wat).is_err(),
        "module with > 2 tables must be rejected by StoreLimits"
    );

    let huge_table_wat = "(module (table 20000 funcref))";
    assert!(
        WitHost::from_wat(huge_table_wat).is_err(),
        "module with > 10_000 table elements must be rejected by StoreLimits"
    );

    // 5. Per-process keyed CapFfiToken rejects unkeyed BLAKE3 forgery (AG-35)
    let valid_token = CapFfiToken::new("math");
    assert!(valid_token.is_valid());
    let unkeyed_bytes: [u8; 32] = *blake3::hash(b"axiom-ffi-cap-v1:math").as_bytes();
    let forged_val = serde_json::json!({
        "interface": "math",
        "signature": unkeyed_bytes.as_slice(),
    });
    let forged: CapFfiToken = serde_json::from_value(forged_val).expect("deserialize");
    assert!(
        !forged.is_valid(),
        "unkeyed BLAKE3 signature must fail per-process keyed verification"
    );

    // 6. WitHost::set_pcc_preverified shared contract
    let pure_axiom = r#"
mod preverify_mod

fn id_u64(x: u64) -> u64 with [pure]
  ens ret == x {
  x
}
"#;
    let surface = parse_surface(pure_axiom).unwrap();
    let wire = surface_to_wire(&surface).unwrap();
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).unwrap();
    let kp = KeyPair::from_seed([0x77; 32]);
    let mut bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, &wire, &kp, None).unwrap();
    let wasm = wat::parse_str(
        r#"(module (func (export "id_u64") (param i64) (result i64) (local.get 0)))"#,
    )
    .unwrap();

    // Tamper signature so verify_bundle would reject it if executed
    bundle.manifest.signature = "00".repeat(64);
    let tampered_json = serde_json::to_string(&bundle).unwrap();

    // Default pcc_preverified=false stays fail-closed
    let host_default = WitHost::new(Default::default());
    let err_default = host_default
        .instantiate_linked(
            &wasm,
            Some(&tampered_json),
            &[] as &[LinkedModuleSpec],
            true,
        )
        .err()
        .expect("default pcc_preverified=false must reject tampered bundle");
    assert!(matches!(
        err_default,
        FfiError::UntrustedModuleCertificate(_)
    ));

    // With pcc_preverified=true, None bundle STILL fails closed!
    let mut host_pre = WitHost::new(Default::default());
    host_pre.set_pcc_preverified(true);
    let err_missing = host_pre
        .instantiate_linked(&wasm, None, &[] as &[LinkedModuleSpec], true)
        .err()
        .expect("preverified=true must still reject missing PCC bundle");
    assert!(matches!(
        err_missing,
        FfiError::UntrustedModuleCertificate(_)
    ));

    // With pcc_preverified=true and Some(&tampered_json), redundant verify_bundle is skipped
    let _inst = host_pre
        .instantiate_linked(
            &wasm,
            Some(&tampered_json),
            &[] as &[LinkedModuleSpec],
            true,
        )
        .expect("preverified=true skips redundant verify_bundle");
}
