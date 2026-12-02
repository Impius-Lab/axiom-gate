#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_ffi::{FfiError, LinkedModuleSpec, WasmVal, WitHost};
use axiom_verify::{BundleBuilder, KeyPair, Z3Config, Z3ProcessDriver};
use std::process::Command;

fn mint_pcc_bundle_json(axiom_src: &str, seed_byte: u8) -> String {
    let surface = parse_surface(axiom_src).expect("Surface AXIOM must parse");
    let wire = surface_to_wire(&surface).expect("Surface-to-Wire must succeed");
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let kp = KeyPair::from_seed([seed_byte; 32]);
    let bundle = BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, &wire, &kp, None)
        .expect("Tier 3 PCC bundle must synthesize and pass TCB");
    serde_json::to_string(&bundle).expect("PCC bundle JSON must serialize")
}

#[test]
fn test_v05_three_module_dag_linking_and_verified_pcc_gate() {
    // 1. Mint genuine Ed25519-signed Tier 3 PCC bundles for 3 library modules + 1 root caller module
    let std_axiom = r#"
mod axiom_std

fn clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  if x < lo then {
    lo
  } else {
    if x > hi then {
      hi
    } else {
      x
    }
  }
}
"#;

    let geom_axiom = r#"
mod geom_math

fn axiom_std__clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  extern_import()
}

fn aabb_clamped_min(a: u64, b: u64, hi: u64) -> u64 with [pure]
  ens ret <= hi {
  let ca = axiom_std__clamp_u64(a, 0, hi);
  let cb = axiom_std__clamp_u64(b, 0, hi);
  if ca <= cb then {
    ca
  } else {
    cb
  }
}
"#;

    let crypto_axiom = r#"
mod crypto_math

fn fnv1a_step(hash: u64, byte_val: u64) -> u64 with [pure]
  ens ret == (hash ^ byte_val) * 1099511628211 {
  (hash ^ byte_val) * 1099511628211
}
"#;

    let root_axiom = r#"
mod spatial_hash_app

fn geom_math__aabb_clamped_min(a: u64, b: u64, hi: u64) -> u64 with [pure]
  ens ret <= hi {
  extern_import()
}

fn crypto_math__fnv1a_step(hash: u64, byte_val: u64) -> u64 with [pure]
  ens ret == (hash ^ byte_val) * 1099511628211 {
  extern_import()
}

fn hash_box_corner(a: u64, b: u64) -> u64 with [pure] {
  let edge = geom_math__aabb_clamped_min(a, b, 255);
  crypto_math__fnv1a_step(14695981039346656037, edge)
}
"#;

    let std_pcc = mint_pcc_bundle_json(std_axiom, 0x11);
    let geom_pcc = mint_pcc_bundle_json(geom_axiom, 0x22);
    let crypto_pcc = mint_pcc_bundle_json(crypto_axiom, 0x33);
    let root_pcc = mint_pcc_bundle_json(root_axiom, 0x44);

    // 2. Compile matching WebAssembly modules (including transitive `geom_math -> axiom_std` import)
    let std_wasm = wat::parse_str(
        r#"(module
          (func $clamp_u64 (export "clamp_u64") (param $x i64) (param $lo i64) (param $hi i64) (result i64)
            (if (result i64) (i64.lt_u (local.get $x) (local.get $lo))
              (then (local.get $lo))
              (else
                (if (result i64) (i64.gt_u (local.get $x) (local.get $hi))
                  (then (local.get $hi))
                  (else (local.get $x))))))
        )"#,
    )
    .unwrap();

    let geom_wasm = wat::parse_str(
        r#"(module
          (import "axiom_std" "clamp_u64" (func $axiom_std__clamp_u64 (param i64 i64 i64) (result i64)))
          (func $aabb_clamped_min (export "aabb_clamped_min") (param $a i64) (param $b i64) (param $hi i64) (result i64)
            (local $ca i64)
            (local $cb i64)
            (local.set $ca (call $axiom_std__clamp_u64 (local.get $a) (i64.const 0) (local.get $hi)))
            (local.set $cb (call $axiom_std__clamp_u64 (local.get $b) (i64.const 0) (local.get $hi)))
            (if (result i64) (i64.le_u (local.get $ca) (local.get $cb))
              (then (local.get $ca))
              (else (local.get $cb))))
        )"#,
    )
    .unwrap();

    let crypto_wasm = wat::parse_str(
        r#"(module
          (func $fnv1a_step (export "fnv1a_step") (param $h i64) (param $b i64) (result i64)
            (i64.mul (i64.xor (local.get $h) (local.get $b)) (i64.const 1099511628211)))
        )"#,
    )
    .unwrap();

    let root_wasm = wat::parse_str(
        r#"(module
          (import "geom_math" "aabb_clamped_min" (func $geom_math__aabb_clamped_min (param i64 i64 i64) (result i64)))
          (import "crypto_math" "fnv1a_step" (func $crypto_math__fnv1a_step (param i64 i64) (result i64)))
          (memory (export "memory") 1)
          (func $hash_box_corner (export "hash_box_corner") (param $a i64) (param $b i64) (result i64)
            (local $edge i64)
            (local.set $edge (call $geom_math__aabb_clamped_min (local.get $a) (local.get $b) (i64.const 255)))
            (call $crypto_math__fnv1a_step (i64.const -3750763034362895579) (local.get $edge)))
        )"#,
    )
    .unwrap();

    let deps = [
        LinkedModuleSpec {
            module_name: "axiom_std",
            wasm_bytes: &std_wasm,
            pcc_bundle_json: Some(&std_pcc),
        },
        LinkedModuleSpec {
            module_name: "geom_math",
            wasm_bytes: &geom_wasm,
            pcc_bundle_json: Some(&geom_pcc),
        },
        LinkedModuleSpec {
            module_name: "crypto_math",
            wasm_bytes: &crypto_wasm,
            pcc_bundle_json: Some(&crypto_pcc),
        },
    ];

    let mut host =
        WitHost::from_linked_with_fuel(&root_wasm, Some(&root_pcc), &deps, true, 500_000)
            .expect("Pre-link TCB PCC gate must accept 4 verified Tier 3 bundles");

    let inst = host.instance_mut().unwrap();
    // a=999 -> clamped to 255; b=77 -> clamped to 77; min(255, 77) = 77
    let (outs, stats) = inst
        .invoke("hash_box_corner", &[WasmVal::I64(999), WasmVal::I64(77)], Some(250_000))
        .expect("Linked 4-module execution should succeed");

    let expected = (14695981039346656037_u64 ^ 77_u64).wrapping_mul(1099511628211_u64);
    assert_eq!(outs[0].i64().unwrap() as u64, expected);
    assert!(stats.fuel_consumed > 0 && stats.fuel_remaining < 250_000);
}

#[test]
fn test_v05_shared_fuel_exhaustion_across_cross_module_calls() {
    let worker_wasm = wat::parse_str(
        r#"(module
          (func $spin_work (export "spin_work") (param $iters i64) (result i64)
            (local $i i64)
            (local $acc i64)
            (block $brk
              (loop $lp
                (br_if $brk (i64.ge_u (local.get $i) (local.get $iters)))
                (local.set $acc (i64.add (local.get $acc) (i64.const 3)))
                (local.set $i (i64.add (local.get $i) (i64.const 1)))
                (br $lp)))
            (local.get $acc))
        )"#,
    )
    .unwrap();

    let caller_wasm = wat::parse_str(
        r#"(module
          (import "worker_mod" "spin_work" (func $worker_mod__spin_work (param i64) (result i64)))
          (func $entry (export "entry") (param $n i64) (result i64)
            (call $worker_mod__spin_work (local.get $n)))
        )"#,
    )
    .unwrap();

    let deps = [LinkedModuleSpec {
        module_name: "worker_mod",
        wasm_bytes: &worker_wasm,
        pcc_bundle_json: None,
    }];

    // Small budget succeeds for 5 iterations
    let mut host = WitHost::from_linked_with_fuel(&caller_wasm, None, &deps, false, 1_000).unwrap();
    let (ok_out, ok_stats) = host
        .instance_mut()
        .unwrap()
        .invoke("entry", &[WasmVal::I64(5)], Some(500))
        .expect("5 cross-module loop iterations fit inside 500 fuel");
    assert_eq!(ok_out[0].i64(), Some(15));
    assert!(ok_stats.fuel_consumed > 0);

    // 100,000 iterations inside the linked dependency exhausts the shared Store's 200-fuel budget!
    let err = host
        .instance_mut()
        .unwrap()
        .invoke("entry", &[WasmVal::I64(100_000)], Some(200))
        .expect_err("Cross-module infinite/heavy loop must exhaust shared Store fuel");
    assert!(
        matches!(err, FfiError::FuelExhausted { gas_budget: 200 }),
        "Expected FuelExhausted(200), got: {err:?}"
    );
}

#[test]
fn test_v05_pre_link_rejection_of_missing_and_tampered_pcc_before_wasm_instantiation() {
    let valid_src = r#"
mod dep_mod

fn id_u64(x: u64) -> u64 with [pure]
  ens ret == x {
  x
}
"#;
    let valid_pcc = mint_pcc_bundle_json(valid_src, 0x99);

    // Deliberately supply invalid Wasm garbage bytes: if pre-link TCB rejection runs BEFORE Wasm
    // compilation/instantiation, we MUST get `UntrustedModuleCertificate` (NOT `InstantiationError`!).
    let unparseable_wasm_garbage = b"\x00\xFF\xFE\xFDnot_valid_wasm";

    // Case A: Missing PCC bundle when `require_pcc == true`
    let missing_deps = [LinkedModuleSpec {
        module_name: "dep_mod",
        wasm_bytes: unparseable_wasm_garbage,
        pcc_bundle_json: None,
    }];
    let missing_err = WitHost::from_linked_with_fuel(
        unparseable_wasm_garbage,
        Some(&valid_pcc),
        &missing_deps,
        true,
        10_000,
    )
    .err()
    .expect("Missing dependency PCC bundle must be rejected pre-link");
    assert!(
        matches!(missing_err, FfiError::UntrustedModuleCertificate(_)),
        "Expected UntrustedModuleCertificate before Wasm parsing, got: {missing_err:?}"
    );
    assert_eq!(
        missing_err.diagnostic_code(),
        "E0711_UNTRUSTED_MODULE_CERTIFICATE"
    );
    assert_eq!(missing_err.jsonrpc_code(), -32003);

    // Case B: 1-byte tampered Ed25519 signature inside `.pcc.json`
    let mut bundle_val: serde_json::Value = serde_json::from_str(&valid_pcc).unwrap();
    let orig_sig = bundle_val["manifest"]["signature"]
        .as_str()
        .unwrap()
        .to_string();
    let mut sig_chars: Vec<char> = orig_sig.chars().collect();
    let last_idx = sig_chars.len() - 1;
    sig_chars[last_idx] = if sig_chars[last_idx] == 'a' { 'b' } else { 'a' };
    bundle_val["manifest"]["signature"] =
        serde_json::Value::String(sig_chars.into_iter().collect());
    let tampered_pcc = serde_json::to_string(&bundle_val).unwrap();

    let tampered_deps = [LinkedModuleSpec {
        module_name: "dep_mod",
        wasm_bytes: unparseable_wasm_garbage,
        pcc_bundle_json: Some(&tampered_pcc),
    }];
    let tampered_err = WitHost::from_linked_with_fuel(
        unparseable_wasm_garbage,
        Some(&valid_pcc),
        &tampered_deps,
        true,
        10_000,
    )
    .err()
    .expect("Tampered PCC signature must be rejected pre-link before Wasm parsing");
    assert!(
        matches!(tampered_err, FfiError::UntrustedModuleCertificate(_)),
        "Expected UntrustedModuleCertificate on tampered PCC, got: {tampered_err:?}"
    );
}

#[test]
fn test_v05_cli_ffi_call_multimodule_link_and_pcc_gate() {
    let workspace_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    if !workspace_root.join("crates").join("axiom-cli").is_dir() {
        // Standalone AXIOM Gate mirror excludes the monorepo umbrella `axiom-cli`;
        // multi-module DAG + PCC linking is verified directly by the non-CLI tests above.
        return;
    }
    let bin_name = if cfg!(windows) { "axiom.exe" } else { "axiom" };
    let debug_bin = workspace_root.join("target").join("debug").join(bin_name);
    let release_bin = workspace_root.join("target").join("release").join(bin_name);
    let axiom_bin = if debug_bin.exists() {
        debug_bin
    } else {
        release_bin
    };
    assert!(
        axiom_bin.exists(),
        "Expected built axiom CLI binary at {}",
        axiom_bin.display()
    );

    let tmp_dir = std::env::temp_dir().join(format!("axiom_v05_p3_cli_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).unwrap();

    let dep_src = r#"
mod math_dep

fn scale_add(x: u64, y: u64) -> u64 with [pure]
  ens ret == x + y {
  x + y
}
"#;
    let root_src = r#"
mod root_app

fn math_dep__scale_add(x: u64, y: u64) -> u64 with [pure]
  ens ret == x + y {
  extern_import()
}

fn entry_calc(a: u64, b: u64) -> u64 with [pure]
  ens ret == a + b {
  math_dep__scale_add(a, b)
}
"#;

    let dep_pcc = mint_pcc_bundle_json(dep_src, 0xA1);
    let root_pcc = mint_pcc_bundle_json(root_src, 0xB2);

    let dep_wat = r#"(module
      (func $scale_add (export "scale_add") (param i64 i64) (result i64)
        (i64.add (local.get 0) (local.get 1)))
    )"#;
    let root_wat = r#"(module
      (import "math_dep" "scale_add" (func $math_dep__scale_add (param i64 i64) (result i64)))
      (func $entry_calc (export "entry_calc") (param i64 i64) (result i64)
        (call $math_dep__scale_add (local.get 0) (local.get 1)))
    )"#;

    let dep_wat_path = tmp_dir.join("math_dep.wat");
    let root_wat_path = tmp_dir.join("root_app.wat");
    let dep_pcc_path = tmp_dir.join("math_dep.pcc.json");
    let root_pcc_path = tmp_dir.join("root_app.pcc.json");

    std::fs::write(&dep_wat_path, dep_wat).unwrap();
    std::fs::write(&root_wat_path, root_wat).unwrap();
    std::fs::write(&dep_pcc_path, &dep_pcc).unwrap();
    std::fs::write(&root_pcc_path, &root_pcc).unwrap();

    // 1. Valid PCC-gated CLI invocation succeeds
    let output = Command::new(&axiom_bin)
        .args([
            "ffi-call",
            "--wasm",
            root_wat_path.to_str().unwrap(),
            "--pcc",
            root_pcc_path.to_str().unwrap(),
            "--link",
            &format!("math_dep={}", dep_wat_path.display()),
            "--link-pcc",
            &format!("math_dep={}", dep_pcc_path.display()),
            "--require-pcc",
            "--invoke",
            "entry_calc",
            "--arg",
            "19",
            "--arg",
            "23",
        ])
        .output()
        .expect("axiom ffi-call command should execute");
    assert!(
        output.status.success(),
        "CLI ffi-call failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("CLI output must be valid JSON");
    assert_eq!(report["status"], "SUCCESS");
    assert_eq!(report["return_value"], 42);
    assert_eq!(report["tcb_verification_status"], "VERIFIED");
    assert!(report["fuel_consumed"].as_u64().unwrap() > 0);

    // 2. Missing `--link-pcc` with `--require-pcc` fails closed with E0711_UNTRUSTED_MODULE_CERTIFICATE
    let fail_output = Command::new(&axiom_bin)
        .args([
            "ffi-call",
            "--wasm",
            root_wat_path.to_str().unwrap(),
            "--pcc",
            root_pcc_path.to_str().unwrap(),
            "--link",
            &format!("math_dep={}", dep_wat_path.display()),
            "--require-pcc",
            "--invoke",
            "entry_calc",
            "--arg",
            "19",
            "--arg",
            "23",
        ])
        .output()
        .expect("axiom ffi-call command should execute");
    assert!(!fail_output.status.success());
    let fail_report: serde_json::Value = serde_json::from_slice(&fail_output.stdout).unwrap();
    assert_eq!(fail_report["status"], "ERROR");
    assert_eq!(
        fail_report["error_code"],
        "E0711_UNTRUSTED_MODULE_CERTIFICATE"
    );
    assert_eq!(fail_report["tcb_verification_status"], "REJECTED");

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
