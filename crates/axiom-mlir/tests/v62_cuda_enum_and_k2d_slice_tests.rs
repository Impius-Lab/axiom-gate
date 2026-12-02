#![forbid(unsafe_code)]

use axiom_codec::isomorphism::debruijn::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_ffi::{SandboxConfig, WitHost};
use axiom_mlir::targets::cuda_ptx::compile_cuda_ptx;
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};
use wasmi::Val;

fn compile_surface_to_ptx(src: &str) -> String {
    let surf = parse_surface(src).expect("surface module must parse");
    let wire = surface_to_wire(&surf).expect("surface_to_wire must succeed");
    compile_cuda_ptx(&wire).expect("compile_cuda_ptx must succeed")
}

fn extract_entry_body<'a>(ptx: &'a str, marker: &str) -> &'a str {
    let start = ptx
        .find(marker)
        .unwrap_or_else(|| panic!("Missing entry marker '{marker}' in PTX"));
    let open = ptx[start..]
        .find('{')
        .map(|i| start + i)
        .expect("Missing opening brace for PTX entry");
    let bytes = ptx.as_bytes();
    let mut depth = 0usize;
    let mut end = open;
    for (idx, &b) in bytes[open..].iter().enumerate() {
        if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0 {
                end = open + idx;
                break;
            }
        }
    }
    &ptx[open..=end]
}

#[test]
fn test_v62_cuda_enum_match_branchless_selp_and_flat_switch() {
    let src = r#"mod gpu_enum_shader

type Rgb3 = { r: f32, g: f32, b: f32 }
type Biome = Snow | Rock { slope: f32 } | Meadow { moist: f32 }
type RayHit = Miss | Hit { dist: f32, tag: u64 }

fn biome_color(b: Biome) -> Rgb3 with [pure] {
  match b {
    case Snow => Rgb3 { r: 0.95, g: 0.97, b: 1.0 }
    case Rock { slope: s } => Rgb3 { r: 0.40 + s, g: 0.38 + s, b: 0.36 + s }
    case Meadow { moist: m } => Rgb3 { r: 0.15, g: 0.55 + m, b: 0.18 }
  }
}

fn shade_ray(h: RayHit, lut: &[f32]) -> f32 with [pure] {
  match h {
    case Miss => 0.0
    case Hit { dist: d, tag: t } => {
      let s: f32 = slice_get_f32(lut, t)
      d * s + 1.0
    }
  }
}

fn test_pixel(px: u32, py: u32, w: u32, h: u32, lut: &[f32], hdr_out: &mut [f32], gain: f32) -> u32 with [div, mem] {
  let fx: f32 = u32_to_f32(px)
  let b: Biome = if px < 10 then Snow else if px < 20 then Rock { slope: 0.1 } else Meadow { moist: 0.2 }
  let c: Rgb3 = biome_color(b)
  let rh: RayHit = if py < 10 then Miss else Hit { dist: fx, tag: 0 }
  let s: f32 = shade_ray(rh, lut)
  let idx: u64 = ((py * w + px) * 4)
  let _w0: f32 = slice_set_f32(hdr_out, idx, c.r * gain + s)
  let _w1: f32 = slice_set_f32(hdr_out, idx + 1, c.g * gain)
  let _w2: f32 = slice_set_f32(hdr_out, idx + 2, c.b * gain)
  let _w3: f32 = slice_set_f32(hdr_out, idx + 3, 1.0)
  pack_bgra8_f32(c.r, c.g, c.b, 1.0)
}

fn clear_hdr(px: u32, py: u32, w: u32, h: u32, hdr_out: &mut [f32], v: f32) -> unit with [mem] {
  let idx: u64 = ((py * w + px) * 4)
  let _w0: f32 = slice_set_f32(hdr_out, idx, v)
  let _w1: f32 = slice_set_f32(hdr_out, idx + 1, v)
  let _w2: f32 = slice_set_f32(hdr_out, idx + 2, v)
  let _w3: f32 = slice_set_f32(hdr_out, idx + 3, 1.0)
  ()
}
"#;

    let ptx = compile_surface_to_ptx(src);

    // 1. Verify typed multi-slice `kernel2d__test_pixel` signature & params
    assert!(
        ptx.contains("// @axiom.entry_sig kernel2d__test_pixel params=[u32,u32,slice_ro_f32,slice_mut_f32,f32,u64] ret=unit"),
        "Missing typed slice entry_sig for kernel2d__test_pixel:\n{ptx}"
    );
    let k2d_pixel = extract_entry_body(&ptx, ".visible .entry kernel2d__test_pixel(");
    assert!(
        !k2d_pixel.contains("call "),
        "kernel2d__test_pixel must inline all helpers with 0 .func calls:\n{k2d_pixel}"
    );
    assert!(
        k2d_pixel.contains("@axiom.enum_match_selp Biome"),
        "Pure biome_color match must lower via branchless SIMT selp:\n{k2d_pixel}"
    );
    assert!(
        k2d_pixel.contains("selp.f32"),
        "Branchless enum match must emit selp.f32 instructions"
    );
    assert!(
        k2d_pixel.contains("@axiom.enum_match_switch RayHit"),
        "Memory-loading RayHit match must lower via flat single-join tag switch:\n{k2d_pixel}"
    );
    assert!(
        k2d_pixel.contains("ld.global.ca.f32"),
        "Read-only &[f32] slice in kernel2d must emit L1+L2 cached ld.global.ca.f32"
    );
    assert!(
        k2d_pixel.contains("st.global.f32"),
        "Mutable &mut [f32] slice in kernel2d must emit st.global.f32"
    );
    assert!(
        k2d_pixel.contains("st.global.u32"),
        "u32 returning kernel2d must emit st.global.u32 to ptr_out"
    );

    // 2. Verify unit-returning &mut slice compute kernel omits ptr_out
    assert!(
        ptx.contains("// @axiom.entry_sig kernel2d__clear_hdr params=[u32,u32,slice_mut_f32,f32] ret=unit"),
        "Missing unit-returning entry_sig for kernel2d__clear_hdr:\n{ptx}"
    );
    let clear_hdr_start = ptx
        .find(".visible .entry kernel2d__clear_hdr(")
        .expect("kernel2d__clear_hdr must be emitted");
    let clear_hdr_open = clear_hdr_start + ptx[clear_hdr_start..].find('{').unwrap();
    let clear_hdr_sig = &ptx[clear_hdr_start..clear_hdr_open];
    assert!(
        !clear_hdr_sig.contains("ptr_out"),
        "unit-returning kernel2d must NOT declare ptr_out:\n{clear_hdr_sig}"
    );
    let k2d_clear = extract_entry_body(&ptx, ".visible .entry kernel2d__clear_hdr(");
    assert!(k2d_clear.contains("st.global.f32"));
}

#[test]
fn test_v62_r2_wasm_min_max_nan_minnum_maxnum_parity_and_ptx_sat_cast_selp() {
    let float_src = r#"mod wasm_minnum_maxnum_test

fn clamp_nan_f64(x: f64) -> f64 with [pure] {
  min_f64(max_f64(x, 0.0), 1.0)
}

fn clamp_nan_f32(x: f32) -> f32 with [pure] {
  min_f32(max_f32(x, 0.0), 1.0)
}
"#;
    let surf = parse_surface(float_src).expect("parse_surface must succeed");
    let wire = surface_to_wire(&surf).expect("surface_to_wire must succeed");
    let artifact = AxiomBackendCompiler::new()
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation must succeed");
    let wat = artifact.target_text.expect("WAT text IR must be emitted");
    assert!(wat.contains("$__axiom_min_f64"));
    assert!(wat.contains("$__axiom_max_f64"));
    assert!(wat.contains("$__axiom_min_f32"));
    assert!(wat.contains("$__axiom_max_f32"));

    // Execute compiled Wasm directly via wasmi with NaN inputs to prove IEEE 754-2008 minNum/maxNum parity
    let host = WitHost::new(SandboxConfig::default());
    let mut inst = host
        .instantiate(&artifact.target_bytes)
        .expect("wasmi instantiation must succeed");
    let (out64, _) = inst
        .invoke("clamp_nan_f64", &[Val::F64(f64::NAN.into())], None)
        .expect("clamp_nan_f64(NaN) must not trap");
    match out64.first() {
        Some(Val::F64(v)) => assert_eq!(v.to_float(), 0.0_f64),
        other => panic!("Expected F64(0.0), got {other:?}"),
    }
    let (out32, _) = inst
        .invoke("clamp_nan_f32", &[Val::F32(f32::NAN.into())], None)
        .expect("clamp_nan_f32(NaN) must not trap");
    match out32.first() {
        Some(Val::F32(v)) => assert_eq!(v.to_float(), 0.0_f32),
        other => panic!("Expected F32(0.0), got {other:?}"),
    }

    // Integer-only module must NOT emit unused $__axiom_min/max helpers (preserves bit-exact selfhost digests)
    let int_src = r#"mod int_only_no_float_helpers
fn add_u64(a: u64, b: u64) -> u64 with [pure] { a + b }
"#;
    let int_wire = surface_to_wire(&parse_surface(int_src).unwrap()).unwrap();
    let int_art = AxiomBackendCompiler::new()
        .compile_module(&int_wire, TargetTriple::Wasm32Wasi)
        .unwrap();
    let int_wat = int_art.target_text.unwrap();
    assert!(!int_wat.contains("$__axiom_min_f32") && !int_wat.contains("$__axiom_min_f64"));

    // CUDA PTX branchless enum match with f32_to_u32_sat / f32_to_u64_sat must lower via selp
    let ptx_src = r#"mod enum_sat_cast_selp
type Mode = Zero | Scaled { v: f32 }
fn quantize(m: Mode) -> u32 with [pure] {
  match m {
    case Zero => 0
    case Scaled { v: x } => f32_to_u32_sat(x)
  }
}
"#;
    let ptx = compile_surface_to_ptx(ptx_src);
    assert!(
        ptx.contains("@axiom.enum_match_selp Mode"),
        "Enum match using f32_to_u32_sat must lower via branchless selp:\n{ptx}"
    );
}
