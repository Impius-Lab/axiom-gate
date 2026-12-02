#![forbid(unsafe_code)]

//! AXIOM v2.5.0 Wave 1 (Component 2 Core) — Shared-Memory Tiled CUDA `sm_86` Tensor PTX 8.0 Suite.
//!
//! Verifies:
//! 1. Standalone `compile_cuda_tensor_ptx_library()` emission of valid PTX ISA 8.0 targeting `sm_86`
//!    across all 20 `.visible .entry` kernels (`f32` & `f64` forward + backward for `matmul`,
//!    `rmsnorm`, `softmax`, and `swiglu`) with exact parameter orders and `@axiom.entry_sig` metadata.
//! 2. Shared-memory tiling (`tile_A[256]`, `tile_B[256]`), `.f64` tree reductions (`smem_red[256]`),
//!    barrier discipline (`bar.sync 0;`), and full 53-bit Cody-Waite + degree-11 Horner `.f64` `exp`.
//! 3. `append_tensor_ptx_kernels(base_ptx)` clean single-header composition with `.axiom` modules
//!    compiled via `compile_cuda_ptx`, plus idempotency and optional artifact materialization for
//!    the live RTX 3060 `nvcuda.dll` hardware execution suite (`tests/test_v25_cuda_tensor_kernels.py`).

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_mlir::{
    append_tensor_ptx_kernels, compile_cuda_ptx, compile_cuda_tensor_ptx_library,
    TENSOR_PTX_ENTRY_NAMES,
};
use std::fs;
use std::path::PathBuf;

fn extract_entry_header_and_body<'a>(ptx: &'a str, entry_name: &str) -> (&'a str, &'a str) {
    let marker = format!(".visible .entry {entry_name}(");
    let start = ptx
        .find(&marker)
        .unwrap_or_else(|| panic!("Missing `{marker}` in PTX"));
    let rest = &ptx[start..];
    let close_paren = rest
        .find(')')
        .unwrap_or_else(|| panic!("Unclosed parameter list for `{entry_name}`"));
    let params_str = &rest[marker.len()..close_paren];

    let open_brace = rest[close_paren..]
        .find('{')
        .map(|off| close_paren + off)
        .unwrap_or_else(|| panic!("Missing body `{{` for `{entry_name}`"));
    let mut depth = 0usize;
    let mut close_brace = rest.len();
    for (idx, ch) in rest[open_brace..].char_indices() {
        if ch == '{' {
            depth += 1;
        } else if ch == '}' {
            depth -= 1;
            if depth == 0 {
                close_brace = open_brace + idx;
                break;
            }
        }
    }
    let body_str = &rest[open_brace + 1..close_brace];
    (params_str, body_str)
}

fn parse_param_decls(params_str: &str) -> Vec<(String, String)> {
    params_str
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|decl| {
            let parts: Vec<&str> = decl.split_whitespace().collect();
            assert_eq!(
                parts.len(),
                3,
                "Expected `.param .<ty> <name>`, got: `{decl}`"
            );
            assert_eq!(parts[0], ".param");
            (parts[1].to_string(), parts[2].to_string())
        })
        .collect()
}

#[test]
fn test_v25_tensor_ptx_library_all_20_entries_and_exact_param_orders() {
    let ptx = compile_cuda_tensor_ptx_library();

    assert_eq!(ptx.matches(".version 8.0").count(), 1);
    assert_eq!(ptx.matches(".target sm_86").count(), 1);
    assert_eq!(ptx.matches(".address_size 64").count(), 1);
    assert_eq!(TENSOR_PTX_ENTRY_NAMES.len(), 20);

    for &entry in &TENSOR_PTX_ENTRY_NAMES {
        assert!(
            ptx.contains(&format!("// @axiom.entry_sig {entry} params=[")),
            "Missing @axiom.entry_sig comment for {entry}"
        );
    }

    for sfx in ["f32", "f64"] {
        let ptx_flt = format!(".{sfx}");

        // 1. Matmul forward + backward dA + backward dB
        let (p_mm, b_mm) = extract_entry_header_and_body(&ptx, &format!("tensor_matmul_tiled_{sfx}"));
        assert_eq!(
            parse_param_decls(p_mm),
            vec![
                (".u32".into(), "param_M".into()),
                (".u32".into(), "param_N".into()),
                (".u32".into(), "param_K".into()),
                (".u64".into(), "ptr_A".into()),
                (".u64".into(), "ptr_B".into()),
                (".u64".into(), "ptr_C".into()),
            ]
        );
        assert!(b_mm.contains(&format!(".shared .align 16 {ptx_flt} tile_A[256];")));
        assert!(b_mm.contains(&format!(".shared .align 16 {ptx_flt} tile_B[256];")));
        assert!(b_mm.contains("bar.sync 0;"));
        assert!(b_mm.contains(&format!("fma.rn.{sfx}")));

        let (p_da, b_da) =
            extract_entry_header_and_body(&ptx, &format!("tensor_matmul_bwd_da_{sfx}"));
        assert_eq!(
            parse_param_decls(p_da),
            vec![
                (".u32".into(), "param_M".into()),
                (".u32".into(), "param_N".into()),
                (".u32".into(), "param_K".into()),
                (".u64".into(), "ptr_dC".into()),
                (".u64".into(), "ptr_B".into()),
                (".u64".into(), "ptr_dA".into()),
            ]
        );
        assert!(b_da.contains("tile_A[256]") && b_da.contains("tile_B[256]"));
        assert!(b_da.contains("bar.sync 0;"));

        let (p_db, b_db) =
            extract_entry_header_and_body(&ptx, &format!("tensor_matmul_bwd_db_{sfx}"));
        assert_eq!(
            parse_param_decls(p_db),
            vec![
                (".u32".into(), "param_M".into()),
                (".u32".into(), "param_N".into()),
                (".u32".into(), "param_K".into()),
                (".u64".into(), "ptr_A".into()),
                (".u64".into(), "ptr_dC".into()),
                (".u64".into(), "ptr_dB".into()),
            ]
        );
        assert!(b_db.contains("tile_A[256]") && b_db.contains("tile_B[256]"));
        assert!(b_db.contains("bar.sync 0;"));

        // 2. RMSNorm forward + bwd_dx + bwd_dw
        let (p_rf, b_rf) =
            extract_entry_header_and_body(&ptx, &format!("tensor_rmsnorm_fwd_{sfx}"));
        assert_eq!(
            parse_param_decls(p_rf),
            vec![
                (".u32".into(), "param_R".into()),
                (".u32".into(), "param_D".into()),
                (ptx_flt.clone(), "param_eps".into()),
                (".u64".into(), "ptr_X".into()),
                (".u64".into(), "ptr_W".into()),
                (".u64".into(), "ptr_Y".into()),
                (".u64".into(), "ptr_inv_rms".into()),
            ]
        );
        assert!(b_rf.contains(".shared .align 8 .f64 smem_red[256];"));
        assert!(b_rf.contains("sqrt.rn.f64"));
        assert!(b_rf.contains("div.rn.f64"));

        let (p_rdx, b_rdx) =
            extract_entry_header_and_body(&ptx, &format!("tensor_rmsnorm_bwd_dx_{sfx}"));
        assert_eq!(
            parse_param_decls(p_rdx),
            vec![
                (".u32".into(), "param_R".into()),
                (".u32".into(), "param_D".into()),
                (".u64".into(), "ptr_dY".into()),
                (".u64".into(), "ptr_X".into()),
                (".u64".into(), "ptr_W".into()),
                (".u64".into(), "ptr_inv_rms".into()),
                (".u64".into(), "ptr_dX".into()),
            ]
        );
        assert!(b_rdx.contains(".shared .align 8 .f64 smem_red[256];"));

        let (p_rdw, b_rdw) =
            extract_entry_header_and_body(&ptx, &format!("tensor_rmsnorm_bwd_dw_{sfx}"));
        assert_eq!(
            parse_param_decls(p_rdw),
            vec![
                (".u32".into(), "param_R".into()),
                (".u32".into(), "param_D".into()),
                (".u64".into(), "ptr_dY".into()),
                (".u64".into(), "ptr_X".into()),
                (".u64".into(), "ptr_inv_rms".into()),
                (".u64".into(), "ptr_dW".into()),
            ]
        );
        assert!(b_rdw.contains("fma.rn.f64"));

        // 3. Softmax forward + backward (full 53-bit .f64 Cody-Waite + degree-11 Horner exp)
        let (p_sf, b_sf) =
            extract_entry_header_and_body(&ptx, &format!("tensor_softmax_fwd_{sfx}"));
        assert_eq!(
            parse_param_decls(p_sf),
            vec![
                (".u32".into(), "param_R".into()),
                (".u32".into(), "param_D".into()),
                (".u64".into(), "ptr_X".into()),
                (".u64".into(), "ptr_P".into()),
            ]
        );
        assert!(b_sf.contains(".shared .align 8 .f64 smem_red[256];"));
        assert!(b_sf.contains("cvt.rni.f64.f64"));
        assert!(b_sf.contains("0d3FF71547652B82FE")); // LOG2E
        assert!(b_sf.contains("0d3FE62E42FEE00000")); // LN2_HI
        assert!(b_sf.contains("0d3DEA39EF35793C76")); // LN2_LO
        assert!(b_sf.contains("0d3E5AE64567F544E4")); // 1 / 39916800 (1/11!)
        assert!(b_sf.contains("shl.b64") && b_sf.contains(", 52;"));
        assert!(!b_sf.contains("ex2.approx.f32"));

        let (p_sb, b_sb) =
            extract_entry_header_and_body(&ptx, &format!("tensor_softmax_bwd_{sfx}"));
        assert_eq!(
            parse_param_decls(p_sb),
            vec![
                (".u32".into(), "param_R".into()),
                (".u32".into(), "param_D".into()),
                (".u64".into(), "ptr_dP".into()),
                (".u64".into(), "ptr_P".into()),
                (".u64".into(), "ptr_dX".into()),
            ]
        );
        assert!(b_sb.contains(".shared .align 8 .f64 smem_red[256];"));

        // 4. SwiGLU forward + backward
        let (p_swf, b_swf) =
            extract_entry_header_and_body(&ptx, &format!("tensor_swiglu_fwd_{sfx}"));
        assert_eq!(
            parse_param_decls(p_swf),
            vec![
                (".u32".into(), "param_N".into()),
                (".u64".into(), "ptr_gate".into()),
                (".u64".into(), "ptr_up".into()),
                (".u64".into(), "ptr_Y".into()),
            ]
        );
        assert!(b_swf.contains("abs.f64") && b_swf.contains("cvt.rni.f64.f64"));

        let (p_swb, b_swb) =
            extract_entry_header_and_body(&ptx, &format!("tensor_swiglu_bwd_{sfx}"));
        assert_eq!(
            parse_param_decls(p_swb),
            vec![
                (".u32".into(), "param_N".into()),
                (".u64".into(), "ptr_dY".into()),
                (".u64".into(), "ptr_gate".into()),
                (".u64".into(), "ptr_up".into()),
                (".u64".into(), "ptr_dGate".into()),
                (".u64".into(), "ptr_dUp".into()),
            ]
        );
        assert!(b_swb.contains("abs.f64") && b_swb.contains("fma.rn.f64"));
    }
}

#[test]
fn test_v25_append_tensor_ptx_kernels_single_header_composition_and_materialization() {
    let src = r#"mod v25_tensor_host_guard

fn clip_grad_norm_scale(norm_sq: f64, max_norm_sq: f64) -> f64 with [div] {
  if norm_sq <= max_norm_sq then {
    1.0
  } else {
    max_norm_sq / norm_sq
  }
}
"#;
    let parsed = parse_surface(src).expect("surface should parse");
    let wire = surface_to_wire(&parsed).expect("surface_to_wire should succeed");
    let base_ptx = compile_cuda_ptx(&wire).expect("base CUDA PTX should compile");

    let combined = append_tensor_ptx_kernels(&base_ptx);
    assert_eq!(combined.matches(".version 8.0").count(), 1);
    assert_eq!(combined.matches(".target sm_86").count(), 1);
    assert_eq!(combined.matches(".address_size 64").count(), 1);
    assert!(combined.contains(".visible .entry clip_grad_norm_scale("));
    assert!(combined.contains(".visible .entry batch__clip_grad_norm_scale("));
    for &entry in &TENSOR_PTX_ENTRY_NAMES {
        assert!(
            combined.contains(&format!(".visible .entry {entry}(")),
            "Combined PTX missing {entry}"
        );
    }

    // Idempotency & empty-base fallback
    assert_eq!(append_tensor_ptx_kernels(&combined), combined);
    let standalone_from_empty = append_tensor_ptx_kernels("");
    assert_eq!(standalone_from_empty.matches(".version 8.0").count(), 1);
    assert!(standalone_from_empty.contains(".visible .entry tensor_matmul_tiled_f64("));

    // Optional PTX artifact materialization for live RTX 3060 Python pytest suite
    if let Ok(out_dir_raw) = std::env::var("AXIOM_V25_TENSOR_PTX_OUT_DIR") {
        let out_dir = PathBuf::from(out_dir_raw);
        fs::create_dir_all(&out_dir).expect("create AXIOM_V25_TENSOR_PTX_OUT_DIR");
        fs::write(
            out_dir.join("tensor_library.ptx"),
            compile_cuda_tensor_ptx_library(),
        )
        .expect("write tensor_library.ptx");

        let host_base = if let Ok(base_in) = std::env::var("AXIOM_V25_BASE_PTX_IN") {
            fs::read_to_string(base_in).expect("read AXIOM_V25_BASE_PTX_IN")
        } else {
            base_ptx
        };
        fs::write(
            out_dir.join("combined_tensor.ptx"),
            append_tensor_ptx_kernels(&host_base),
        )
        .expect("write combined_tensor.ptx");
    }
}
