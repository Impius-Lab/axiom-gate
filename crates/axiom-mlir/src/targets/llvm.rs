#![forbid(unsafe_code)]

use crate::ast::block::MlirBlock;
use crate::ast::module::MlirModule;
use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;
use crate::error::MlirError;
use crate::passes::wire_to_axiom::{
    is_builtin_intrinsic, is_multi_slice_intrinsic, is_wasm_mem_intrinsic, is_word_mem_intrinsic,
};
use crate::TargetTriple;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SsaValidationReport {
    pub functions_checked: usize,
    pub basic_blocks_checked: usize,
    pub instructions_checked: usize,
}

/// Target triple configuration for LLVM IR emission.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LlvmTarget {
    X86_64Linux,
    X86_64Windows,
    Aarch64Linux,
    Aarch64Darwin,
}

impl LlvmTarget {
    pub fn from_target_triple(triple: TargetTriple) -> Self {
        match triple {
            TargetTriple::X86_64Native => Self::X86_64Linux,
            TargetTriple::Aarch64Native => Self::Aarch64Linux,
            _ => Self::X86_64Linux,
        }
    }

    pub fn triple_str(&self) -> &'static str {
        match self {
            Self::X86_64Linux => "x86_64-unknown-linux-gnu",
            Self::X86_64Windows => "x86_64-pc-windows-msvc",
            Self::Aarch64Linux => "aarch64-unknown-linux-gnu",
            Self::Aarch64Darwin => "aarch64-apple-darwin",
        }
    }

    pub fn datalayout_str(&self) -> &'static str {
        match self {
            Self::X86_64Linux => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
            }
            Self::X86_64Windows => {
                "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
            }
            Self::Aarch64Linux => "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128",
            Self::Aarch64Darwin => "e-m:o-i64:64-i128:128-n32:64-S128",
        }
    }
}

struct LlvmFuncCtx {
    val_types: HashMap<MlirValue, MlirType>,
    ret_llvm_ty: &'static str,
    next_label_id: usize,
    next_tmp_id: usize,
    current_block: String,
    last_yield_val: Option<String>,
    last_yield_vals: Vec<(String, &'static str)>,
    last_cond_val: Option<String>,
}

impl LlvmFuncCtx {
    fn alloc_tmp(&mut self) -> String {
        let id = self.next_tmp_id;
        self.next_tmp_id += 1;
        format!("%_t{id}")
    }

    fn llvm_ty_of(&self, val: &MlirValue) -> &'static str {
        self.val_types
            .get(val)
            .map(mlir_type_to_llvm)
            .unwrap_or("i64")
    }
}

/// Emits valid LLVM IR (.ll) from an `MlirModule` and verifies SSA dominance.
pub fn emit_llvm(
    module: &MlirModule,
    target: TargetTriple,
) -> Result<(Vec<u8>, Option<String>), MlirError> {
    let llvm_target = LlvmTarget::from_target_triple(target);
    let mut ir = String::new();

    writeln!(ir, "; ModuleID = '{}'", module.name).unwrap();
    writeln!(ir, "source_filename = \"{}.axiom\"", module.name).unwrap();
    writeln!(ir, "target datalayout = \"{}\"", llvm_target.datalayout_str()).unwrap();
    writeln!(ir, "target triple = \"{}\"", llvm_target.triple_str()).unwrap();
    writeln!(ir).unwrap();

    let mut funcs = Vec::new();
    let mut defined_funcs = HashSet::new();
    let mut called_funcs: BTreeMap<String, (Vec<&'static str>, &'static str)> = BTreeMap::new();

    for block in &module.body.blocks {
        let mut top_types = HashMap::new();
        collect_value_types_llvm(block, &mut top_types);
        collect_called_funcs_llvm(block, &top_types, &mut called_funcs);
        for op in &block.ops {
            if (op.dialect == "func" && op.op_name == "func")
                || (op.dialect == "axiom" && op.op_name == "lambda")
            {
                let is_extern = op.regions.is_empty()
                    || matches!(op.get_attr("extern_import"), Some(MlirAttr::Bool(true)));
                if is_extern {
                    if let Some(MlirAttr::String(s)) = op.get_attr("sym_name") {
                        if is_word_mem_intrinsic(s) || is_builtin_intrinsic(s) {
                            continue;
                        }
                        let sig = match op.get_attr("function_type") {
                            Some(MlirAttr::Type(MlirType::Function { inputs, outputs })) => {
                                let params: Vec<&'static str> = inputs
                                    .iter()
                                    .filter(|t| **t != MlirType::Unit)
                                    .map(mlir_type_to_llvm)
                                    .collect();
                                let ret = outputs
                                    .first()
                                    .map(mlir_type_to_llvm)
                                    .unwrap_or("void");
                                (params, ret)
                            }
                            _ => (Vec::new(), "i64"),
                        };
                        called_funcs.insert(s.clone(), sig);
                    }
                    continue;
                }
                if let Some(MlirAttr::String(s)) = op.get_attr("sym_name") {
                    defined_funcs.insert(s.clone());
                }
                if let Some(region) = op.regions.first() {
                    let mut fn_types = HashMap::new();
                    for b in &region.blocks {
                        collect_value_types_llvm(b, &mut fn_types);
                    }
                    for b in &region.blocks {
                        collect_called_funcs_llvm(b, &fn_types, &mut called_funcs);
                    }
                }
                funcs.push(op);
            }
        }
    }

    if module_uses_word_mem_llvm(module) {
        writeln!(
            ir,
            "@__axiom_linear_mem = internal global [65536 x i64] zeroinitializer, align 8"
        )
        .unwrap();
        writeln!(ir).unwrap();
    }
    if module_uses_multi_slices_llvm(module) {
        writeln!(
            ir,
            "@__axiom_slice_mem = internal global [262144 x i64] zeroinitializer, align 8"
        )
        .unwrap();
        writeln!(ir).unwrap();
    }

    for (callee, (param_tys, ret_ty)) in &called_funcs {
        if !defined_funcs.contains(callee) {
            writeln!(
                ir,
                "declare fastcc {} @{}({})",
                ret_ty,
                callee,
                param_tys.join(", ")
            )
            .unwrap();
        }
    }
    if !called_funcs.is_empty() {
        writeln!(ir).unwrap();
    }

    emit_llvm_builtin_decls_and_helpers(&mut ir, module);

    if funcs.is_empty() {
        writeln!(ir, "define fastcc i64 @main() {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  ret i64 0").unwrap();
        writeln!(ir, "}}\n").unwrap();
    } else {
        for func_op in funcs {
            emit_llvm_func(&mut ir, func_op)?;
        }
    }

    // Validate SSA dominance & single assignment
    validate_ssa(&ir)?;

    Ok((ir.as_bytes().to_vec(), Some(ir)))
}

fn collect_used_llvm_builtins(region: &MlirRegion, used: &mut BTreeSet<&'static str>) {
    for block in &region.blocks {
        for op in &block.ops {
            if (op.dialect == "func" || op.dialect == "axiom") && op.op_name == "call" {
                if let Some(MlirAttr::Symbol(s)) = op.get_attr("callee") {
                    match s.as_str() {
                        "abs_f64" => {
                            used.insert("decl_fabs_f64");
                        }
                        "min_f64" => {
                            used.insert("decl_minnum_f64");
                        }
                        "max_f64" => {
                            used.insert("decl_maxnum_f64");
                        }
                        "floor_f64" => {
                            used.insert("decl_floor_f64");
                        }
                        "sqrt_f64" | "rsqrt_f64" => {
                            used.insert("decl_sqrt_f64");
                        }
                        "fma_f64" => {
                            used.insert("decl_fma_f64");
                        }
                        "sin_f64" => {
                            used.insert("decl_fabs_f64");
                            used.insert("decl_floor_f64");
                            used.insert("fn_trig_poly_f64");
                            used.insert("fn_sin_f64");
                        }
                        "cos_f64" => {
                            used.insert("decl_fabs_f64");
                            used.insert("decl_floor_f64");
                            used.insert("fn_trig_poly_f64");
                            used.insert("fn_cos_f64");
                        }
                        "exp_f64" => {
                            used.insert("decl_floor_f64");
                            used.insert("fn_exp_f64");
                        }
                        "abs_f32" => {
                            used.insert("decl_fabs_f32");
                        }
                        "min_f32" => {
                            used.insert("decl_minnum_f32");
                        }
                        "max_f32" => {
                            used.insert("decl_maxnum_f32");
                        }
                        "floor_f32" => {
                            used.insert("decl_floor_f32");
                        }
                        "sqrt_f32" | "rsqrt_f32" => {
                            used.insert("decl_sqrt_f32");
                        }
                        "fma_f32" => {
                            used.insert("decl_fma_f32");
                        }
                        "sin_f32" => {
                            used.insert("decl_fabs_f64");
                            used.insert("decl_floor_f64");
                            used.insert("fn_trig_poly_f64");
                            used.insert("fn_sin_f64");
                        }
                        "cos_f32" => {
                            used.insert("decl_fabs_f64");
                            used.insert("decl_floor_f64");
                            used.insert("fn_trig_poly_f64");
                            used.insert("fn_cos_f64");
                        }
                        "exp_f32" => {
                            used.insert("decl_floor_f64");
                            used.insert("fn_exp_f64");
                        }
                        "f32_to_u32_sat" => {
                            used.insert("decl_fptoui_sat_i32_f32");
                        }
                        "f32_to_u64_sat" => {
                            used.insert("decl_fptoui_sat_i64_f32");
                        }
                        "pack_bgra8_f32" => {
                            used.insert("decl_rint_f32");
                            used.insert("decl_fptoui_sat_i32_f32");
                            used.insert("fn_pack_bgra8_f32");
                        }
                        _ => {}
                    }
                }
            }
            for nested in &op.regions {
                collect_used_llvm_builtins(nested, used);
            }
        }
    }
}

fn emit_llvm_builtin_decls_and_helpers(ir: &mut String, module: &MlirModule) {
    let mut used = BTreeSet::new();
    collect_used_llvm_builtins(&module.body, &mut used);
    if used.is_empty() {
        return;
    }

    let decls: &[(&str, &str)] = &[
        ("decl_fabs_f64", "declare double @llvm.fabs.f64(double)"),
        ("decl_minnum_f64", "declare double @llvm.minnum.f64(double, double)"),
        ("decl_maxnum_f64", "declare double @llvm.maxnum.f64(double, double)"),
        ("decl_floor_f64", "declare double @llvm.floor.f64(double)"),
        ("decl_sqrt_f64", "declare double @llvm.sqrt.f64(double)"),
        ("decl_fma_f64", "declare double @llvm.fma.f64(double, double, double)"),
        ("decl_fabs_f32", "declare float @llvm.fabs.f32(float)"),
        ("decl_minnum_f32", "declare float @llvm.minnum.f32(float, float)"),
        ("decl_maxnum_f32", "declare float @llvm.maxnum.f32(float, float)"),
        ("decl_floor_f32", "declare float @llvm.floor.f32(float)"),
        ("decl_sqrt_f32", "declare float @llvm.sqrt.f32(float)"),
        ("decl_fma_f32", "declare float @llvm.fma.f32(float, float, float)"),
        ("decl_rint_f32", "declare float @llvm.rint.f32(float)"),
        ("decl_fptoui_sat_i32_f32", "declare i32 @llvm.fptoui.sat.i32.f32(float)"),
        ("decl_fptoui_sat_i64_f32", "declare i64 @llvm.fptoui.sat.i64.f32(float)"),
    ];
    let mut emitted_decl = false;
    for (key, decl_line) in decls {
        if used.contains(key) {
            writeln!(ir, "{decl_line}").unwrap();
            emitted_decl = true;
        }
    }
    if emitted_decl {
        writeln!(ir).unwrap();
    }

    if used.contains("fn_trig_poly_f64") {
        writeln!(ir, "define internal fastcc double @__axiom_sin_poly_f64(double %r) {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  %r2 = fmul double %r, %r").unwrap();
        let s_bits: [u64; 8] = [
            0xBFC5555555555555,
            0x3F81111111111111,
            0xBF2A01A01A01A01A,
            0x3EC71DE3A556C734,
            0xBE5AE64567F544E4,
            0x3DE6124613A86D09,
            0xBD6AE7F3E733B81F,
            0x3CE952C77030AD4A,
        ];
        for (idx, &b) in s_bits.iter().enumerate() {
            writeln!(ir, "  %s{} = bitcast i64 {} to double", idx + 1, b as i64).unwrap();
        }
        writeln!(ir, "  %m7 = fmul double %r2, %s8").unwrap();
        writeln!(ir, "  %p7 = fadd double %s7, %m7").unwrap();
        for idx in (1..=6).rev() {
            writeln!(ir, "  %m{idx} = fmul double %r2, %p{}", idx + 1).unwrap();
            writeln!(ir, "  %p{idx} = fadd double %s{idx}, %m{idx}").unwrap();
        }
        writeln!(ir, "  %r2p = fmul double %r2, %p1").unwrap();
        writeln!(ir, "  %rr2p = fmul double %r, %r2p").unwrap();
        writeln!(ir, "  %out = fadd double %r, %rr2p").unwrap();
        writeln!(ir, "  ret double %out").unwrap();
        writeln!(ir, "}}\n").unwrap();

        writeln!(ir, "define internal fastcc double @__axiom_cos_poly_f64(double %r) {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  %r2 = fmul double %r, %r").unwrap();
        writeln!(ir, "  %r4 = fmul double %r2, %r2").unwrap();
        let c_bits: [u64; 8] = [
            0x3FA5555555555555,
            0xBF56C16C16C16C17,
            0x3EFA01A01A01A01A,
            0xBE927E4FB7789F5C,
            0x3E21EED8EFF8D898,
            0xBDA93974A8C07C9D,
            0x3D2AE7F3E733B81F,
            0xBCA6827863B97D97,
        ];
        for (idx, &b) in c_bits.iter().enumerate() {
            writeln!(ir, "  %c{} = bitcast i64 {} to double", idx + 2, b as i64).unwrap();
        }
        writeln!(ir, "  %m8 = fmul double %r2, %c9").unwrap();
        writeln!(ir, "  %p8 = fadd double %c8, %m8").unwrap();
        for idx in (2..=7).rev() {
            writeln!(ir, "  %m{idx} = fmul double %r2, %p{}", idx + 1).unwrap();
            writeln!(ir, "  %p{idx} = fadd double %c{idx}, %m{idx}").unwrap();
        }
        writeln!(ir, "  %hr2 = fmul double 0.5, %r2").unwrap();
        writeln!(ir, "  %head = fsub double 1.0, %hr2").unwrap();
        writeln!(ir, "  %tail = fmul double %r4, %p2").unwrap();
        writeln!(ir, "  %out = fadd double %head, %tail").unwrap();
        writeln!(ir, "  ret double %out").unwrap();
        writeln!(ir, "}}\n").unwrap();
    }

    for &(key, fn_name, nan_ret, is_cos) in &[
        ("fn_sin_f64", "__axiom_sin_f64", "0.0", false),
        ("fn_cos_f64", "__axiom_cos_f64", "1.0", true),
    ] {
        if used.contains(key) {
            writeln!(ir, "define internal fastcc double @{fn_name}(double %x) {{").unwrap();
            writeln!(ir, "entry:").unwrap();
            writeln!(ir, "  %ax = call double @llvm.fabs.f64(double %x)").unwrap();
            writeln!(ir, "  %ok = fcmp ole double %ax, 1.0e15").unwrap();
            writeln!(ir, "  %xs = select i1 %ok, double %x, double 0.0").unwrap();
            writeln!(ir, "  %ip = bitcast i64 {} to double", 0x3FE45F306DC9C883_u64 as i64).unwrap();
            writeln!(ir, "  %p1 = bitcast i64 {} to double", 0x3FF921FB54000000_u64 as i64).unwrap();
            writeln!(ir, "  %p2 = bitcast i64 {} to double", 0x3E110B4610000000_u64 as i64).unwrap();
            writeln!(ir, "  %p3 = bitcast i64 {} to double", 0x3C5A62633145C06E_u64 as i64).unwrap();
            writeln!(ir, "  %t0 = fmul double %xs, %ip").unwrap();
            writeln!(ir, "  %t1 = fadd double %t0, 0.5").unwrap();
            writeln!(ir, "  %kf = call double @llvm.floor.f64(double %t1)").unwrap();
            writeln!(ir, "  %ki = fptosi double %kf to i64").unwrap();
            writeln!(ir, "  %q = and i64 %ki, 3").unwrap();
            writeln!(ir, "  %m1 = fmul double %kf, %p1").unwrap();
            writeln!(ir, "  %d1 = fsub double %xs, %m1").unwrap();
            writeln!(ir, "  %m2 = fmul double %kf, %p2").unwrap();
            writeln!(ir, "  %d2 = fsub double %d1, %m2").unwrap();
            writeln!(ir, "  %m3 = fmul double %kf, %p3").unwrap();
            writeln!(ir, "  %r = fsub double %d2, %m3").unwrap();
            writeln!(ir, "  %sp = call fastcc double @__axiom_sin_poly_f64(double %r)").unwrap();
            writeln!(ir, "  %cp = call fastcc double @__axiom_cos_poly_f64(double %r)").unwrap();
            writeln!(ir, "  %nsp = fsub double -0.0, %sp").unwrap();
            writeln!(ir, "  %ncp = fsub double -0.0, %cp").unwrap();
            writeln!(ir, "  %q0 = icmp eq i64 %q, 0").unwrap();
            writeln!(ir, "  %q1 = icmp eq i64 %q, 1").unwrap();
            writeln!(ir, "  %q2 = icmp eq i64 %q, 2").unwrap();
            if !is_cos {
                writeln!(ir, "  %s23 = select i1 %q2, double %nsp, double %ncp").unwrap();
                writeln!(ir, "  %s123 = select i1 %q1, double %cp, double %s23").unwrap();
                writeln!(ir, "  %raw = select i1 %q0, double %sp, double %s123").unwrap();
            } else {
                writeln!(ir, "  %s23 = select i1 %q2, double %ncp, double %sp").unwrap();
                writeln!(ir, "  %s123 = select i1 %q1, double %nsp, double %s23").unwrap();
                writeln!(ir, "  %raw = select i1 %q0, double %cp, double %s123").unwrap();
            }
            writeln!(ir, "  %out = select i1 %ok, double %raw, double {nan_ret}").unwrap();
            writeln!(ir, "  ret double %out").unwrap();
            writeln!(ir, "}}\n").unwrap();
        }
    }

    if used.contains("fn_exp_f64") {
        writeln!(ir, "define internal fastcc double @__axiom_exp_f64(double %x) {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  %isnan = fcmp uno double %x, %x").unwrap();
        writeln!(ir, "  %under = fcmp olt double %x, -708.0").unwrap();
        writeln!(ir, "  %over = fcmp ogt double %x, 709.0").unwrap();
        writeln!(ir, "  %x1 = select i1 %over, double 709.0, double %x").unwrap();
        writeln!(ir, "  %x2 = select i1 %under, double -708.0, double %x1").unwrap();
        writeln!(ir, "  %xc = select i1 %isnan, double 0.0, double %x2").unwrap();
        writeln!(ir, "  %il = bitcast i64 {} to double", 0x3FF71547652B82FE_u64 as i64).unwrap();
        writeln!(ir, "  %lh = bitcast i64 {} to double", 0x3FE62E42FEFA0000_u64 as i64).unwrap();
        writeln!(ir, "  %ll = bitcast i64 {} to double", 0x3D7CF79ABC9E3B3A_u64 as i64).unwrap();
        writeln!(ir, "  %t0 = fmul double %xc, %il").unwrap();
        writeln!(ir, "  %t1 = fadd double %t0, 0.5").unwrap();
        writeln!(ir, "  %kf = call double @llvm.floor.f64(double %t1)").unwrap();
        writeln!(ir, "  %k = fptosi double %kf to i64").unwrap();
        writeln!(ir, "  %mh = fmul double %kf, %lh").unwrap();
        writeln!(ir, "  %dh = fsub double %xc, %mh").unwrap();
        writeln!(ir, "  %ml = fmul double %kf, %ll").unwrap();
        writeln!(ir, "  %r = fsub double %dh, %ml").unwrap();
        writeln!(ir, "  %r2 = fmul double %r, %r").unwrap();
        let e_bits: [u64; 12] = [
            0x3FE0000000000000,
            0x3FC5555555555555,
            0x3FA5555555555555,
            0x3F81111111111111,
            0x3F56C16C16C16C17,
            0x3F2A01A01A01A01A,
            0x3EFA01A01A01A01A,
            0x3EC71DE3A556C734,
            0x3E927E4FB7789F5C,
            0x3E5AE64567F544E4,
            0x3E21EED8EFF8D898,
            0x3DE6124613A86D09,
        ];
        for (idx, &b) in e_bits.iter().enumerate() {
            writeln!(ir, "  %e{} = bitcast i64 {} to double", idx + 2, b as i64).unwrap();
        }
        writeln!(ir, "  %m12 = fmul double %r, %e13").unwrap();
        writeln!(ir, "  %p12 = fadd double %e12, %m12").unwrap();
        for idx in (2..=11).rev() {
            writeln!(ir, "  %m{idx} = fmul double %r, %p{}", idx + 1).unwrap();
            writeln!(ir, "  %p{idx} = fadd double %e{idx}, %m{idx}").unwrap();
        }
        writeln!(ir, "  %one_r = fadd double 1.0, %r").unwrap();
        writeln!(ir, "  %r2p = fmul double %r2, %p2").unwrap();
        writeln!(ir, "  %poly = fadd double %one_r, %r2p").unwrap();
        writeln!(ir, "  %kb = add i64 %k, 1023").unwrap();
        writeln!(ir, "  %ks = shl i64 %kb, 52").unwrap();
        writeln!(ir, "  %sc = bitcast i64 %ks to double").unwrap();
        writeln!(ir, "  %prod = fmul double %poly, %sc").unwrap();
        writeln!(ir, "  %u1 = select i1 %under, double 0.0, double %prod").unwrap();
        writeln!(ir, "  %out = select i1 %isnan, double 1.0, double %u1").unwrap();
        writeln!(ir, "  ret double %out").unwrap();
        writeln!(ir, "}}\n").unwrap();
    }

    if used.contains("fn_pack_bgra8_f32") {
        writeln!(ir, "define internal fastcc i32 @__axiom_chan_u8(float %c) {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  %gt0 = fcmp ogt float %c, 0.0").unwrap();
        writeln!(ir, "  %lt1 = fcmp olt float %c, 1.0").unwrap();
        writeln!(ir, "  %hi = select i1 %lt1, float %c, float 1.0").unwrap();
        writeln!(ir, "  %cl = select i1 %gt0, float %hi, float 0.0").unwrap();
        writeln!(ir, "  %sc = fmul float %cl, 255.0").unwrap();
        writeln!(ir, "  %rn = call float @llvm.rint.f32(float %sc)").unwrap();
        writeln!(ir, "  %u = call i32 @llvm.fptoui.sat.i32.f32(float %rn)").unwrap();
        writeln!(ir, "  ret i32 %u").unwrap();
        writeln!(ir, "}}\n").unwrap();

        writeln!(ir, "define internal fastcc i32 @__axiom_pack_bgra8_f32(float %r, float %g, float %b, float %a) {{").unwrap();
        writeln!(ir, "entry:").unwrap();
        writeln!(ir, "  %ru = call fastcc i32 @__axiom_chan_u8(float %r)").unwrap();
        writeln!(ir, "  %gu = call fastcc i32 @__axiom_chan_u8(float %g)").unwrap();
        writeln!(ir, "  %bu = call fastcc i32 @__axiom_chan_u8(float %b)").unwrap();
        writeln!(ir, "  %au = call fastcc i32 @__axiom_chan_u8(float %a)").unwrap();
        writeln!(ir, "  %as = shl i32 %au, 24").unwrap();
        writeln!(ir, "  %rs = shl i32 %ru, 16").unwrap();
        writeln!(ir, "  %gs = shl i32 %gu, 8").unwrap();
        writeln!(ir, "  %ar = or i32 %as, %rs").unwrap();
        writeln!(ir, "  %gb = or i32 %gs, %bu").unwrap();
        writeln!(ir, "  %out = or i32 %ar, %gb").unwrap();
        writeln!(ir, "  ret i32 %out").unwrap();
        writeln!(ir, "}}\n").unwrap();
    }
}

fn mlir_type_to_llvm(ty: &MlirType) -> &'static str {
    match ty {
        MlirType::Unit => "void",
        MlirType::Bool => "i1",
        MlirType::I(1..=8) | MlirType::SI(1..=8) | MlirType::UI(1..=8) => "i8",
        MlirType::I(9..=16) | MlirType::SI(9..=16) | MlirType::UI(9..=16) => "i16",
        MlirType::I(17..=32) | MlirType::SI(17..=32) | MlirType::UI(17..=32) => "i32",
        MlirType::I(33..=64) | MlirType::SI(33..=64) | MlirType::UI(33..=64) | MlirType::Index => {
            "i64"
        }
        MlirType::F32 => "float",
        MlirType::F64 => "double",
        MlirType::AxiomTok | MlirType::AxiomPtr(_) | MlirType::AxiomBorrow(_) => "i8*",
        MlirType::AxiomRegion => "i8*",
        MlirType::MemRef { elem_ty, .. } => match **elem_ty {
            MlirType::Bool => "i1*",
            MlirType::I(1..=8) | MlirType::SI(1..=8) | MlirType::UI(1..=8) => "i8*",
            MlirType::I(9..=16) | MlirType::SI(9..=16) | MlirType::UI(9..=16) => "i16*",
            MlirType::I(17..=32) | MlirType::SI(17..=32) | MlirType::UI(17..=32) => "i32*",
            MlirType::F32 => "float*",
            MlirType::F64 => "double*",
            MlirType::AxiomTok | MlirType::AxiomPtr(_) | MlirType::AxiomBorrow(_) => "i8**",
            _ => "i64*",
        },
        _ => "i64",
    }
}

fn llvm_zero_lit(llvm_ty: &str) -> &'static str {
    match llvm_ty {
        "float" | "double" => "0.0",
        t if t.ends_with('*') => "null",
        _ => "0",
    }
}

fn collect_value_types_llvm(block: &MlirBlock, types: &mut HashMap<MlirValue, MlirType>) {
    for (arg_val, arg_ty) in &block.args {
        types.insert(arg_val.clone(), arg_ty.clone());
    }
    for op in &block.ops {
        for (res_val, res_ty) in &op.results {
            types.insert(res_val.clone(), res_ty.clone());
        }
        for region in &op.regions {
            for b in &region.blocks {
                collect_value_types_llvm(b, types);
            }
        }
    }
}

fn emit_llvm_func(ir: &mut String, func_op: &MlirOp) -> Result<(), MlirError> {
    let func_name = func_op
        .get_attr("sym_name")
        .and_then(|a| match a {
            MlirAttr::String(s) => Some(s.as_str()),
            _ => None,
        })
        .unwrap_or("anon");

    let ret_type = match func_op.get_attr("function_type") {
        Some(MlirAttr::Type(MlirType::Function { outputs, .. })) => {
            if outputs.is_empty() {
                "void"
            } else {
                mlir_type_to_llvm(&outputs[0])
            }
        }
        _ => "i64",
    };

    write!(ir, "define fastcc {ret_type} @{func_name}(").unwrap();

    let func_region = func_op.regions.first();
    let entry_block = func_region.and_then(|r| r.entry_block());

    let mut val_types = HashMap::new();
    if let Some(region) = func_region {
        for b in &region.blocks {
            collect_value_types_llvm(b, &mut val_types);
        }
    }

    if let Some(block) = entry_block {
        let mut first = true;
        for (arg_val, arg_ty) in &block.args {
            if *arg_ty == MlirType::Unit {
                continue;
            }
            if !first {
                write!(ir, ", ").unwrap();
            }
            first = false;
            let llvm_ty = mlir_type_to_llvm(arg_ty);
            let arg_name = match arg_val {
                MlirValue::Named(n) => n.clone(),
                MlirValue::Ssa(id) => format!("arg{id}"),
            };
            write!(ir, "{llvm_ty} %{arg_name}").unwrap();
        }
    }

    writeln!(ir, ") {{").unwrap();

    if let Some(region) = func_region {
        let mut ctx = LlvmFuncCtx {
            val_types,
            ret_llvm_ty: ret_type,
            next_label_id: 0,
            next_tmp_id: 0,
            current_block: String::new(),
            last_yield_val: None,
            last_yield_vals: Vec::new(),
            last_cond_val: None,
        };

        for (block_idx, block) in region.blocks.iter().enumerate() {
            let label = if !block.label.is_empty() {
                block.label.clone()
            } else if block_idx == 0 {
                "entry".to_string()
            } else {
                format!("bb{block_idx}")
            };
            writeln!(ir, "{label}:").unwrap();
            ctx.current_block = label;

            let mut has_terminator = false;
            for (op_idx, op) in block.ops.iter().enumerate() {
                if has_terminator {
                    break;
                }
                let term = emit_llvm_op(ir, op, op_idx, &mut ctx)?;
                if term {
                    has_terminator = true;
                }
            }

            if !has_terminator {
                if ret_type == "void" {
                    writeln!(ir, "  ret void").unwrap();
                } else {
                    writeln!(ir, "  ret {} {}", ret_type, llvm_zero_lit(ret_type)).unwrap();
                }
            }
        }
    } else {
        writeln!(ir, "entry:").unwrap();
        if ret_type == "void" {
            writeln!(ir, "  ret void").unwrap();
        } else {
            writeln!(ir, "  ret {} {}", ret_type, llvm_zero_lit(ret_type)).unwrap();
        }
    }

    writeln!(ir, "}}\n").unwrap();
    Ok(())
}

fn extract_byte_offset(op: &MlirOp) -> i64 {
    if let Some(MlirAttr::Int(off, _)) = op.get_attr("byte_offset") {
        *off
    } else {
        0
    }
}

fn region_uses_word_mem_llvm(region: &MlirRegion) -> bool {
    for block in &region.blocks {
        for op in &block.ops {
            if (op.dialect == "func" || op.dialect == "axiom") && op.op_name == "call" {
                if let Some(MlirAttr::Symbol(s)) = op.get_attr("callee") {
                    if is_wasm_mem_intrinsic(s) {
                        return true;
                    }
                }
            }
            if op.regions.iter().any(region_uses_word_mem_llvm) {
                return true;
            }
        }
    }
    false
}

fn module_uses_word_mem_llvm(module: &MlirModule) -> bool {
    region_uses_word_mem_llvm(&module.body)
}

fn region_uses_multi_slices_llvm(region: &MlirRegion) -> bool {
    for block in &region.blocks {
        for op in &block.ops {
            if (op.dialect == "func" || op.dialect == "axiom") && op.op_name == "call" {
                if let Some(MlirAttr::Symbol(s)) = op.get_attr("callee") {
                    if is_multi_slice_intrinsic(s) {
                        return true;
                    }
                }
            }
            if op.regions.iter().any(region_uses_multi_slices_llvm) {
                return true;
            }
        }
    }
    false
}

fn module_uses_multi_slices_llvm(module: &MlirModule) -> bool {
    module
        .attributes
        .iter()
        .any(|(k, v)| k == "uses_multi_slices" && matches!(v, MlirAttr::Bool(true)))
        || region_uses_multi_slices_llvm(&module.body)
}

fn cast_llvm_operand_to_i64(
    ir: &mut String,
    opnd: Option<&MlirValue>,
    ctx: &mut LlvmFuncCtx,
) -> String {
    let Some(val) = opnd else {
        return "0".to_string();
    };
    let ty = ctx.llvm_ty_of(val);
    if ty == "i64" {
        format!("{val}")
    } else if matches!(ty, "i1" | "i8" | "i16" | "i32") {
        let tmp = ctx.alloc_tmp();
        writeln!(ir, "  {tmp} = zext {ty} {val} to i64").unwrap();
        tmp
    } else if ty.ends_with('*') {
        let tmp = ctx.alloc_tmp();
        writeln!(ir, "  {tmp} = ptrtoint {ty} {val} to i64").unwrap();
        tmp
    } else {
        "0".to_string()
    }
}

fn emit_llvm_op(
    ir: &mut String,
    op: &MlirOp,
    idx: usize,
    ctx: &mut LlvmFuncCtx,
) -> Result<bool, MlirError> {
    let res_pair = op.results.first();
    let res_val = res_pair
        .map(|(v, _)| v.clone())
        .unwrap_or(MlirValue::Ssa(idx as u32));
    let res_llvm_ty = res_pair
        .map(|(_, ty)| mlir_type_to_llvm(ty))
        .unwrap_or("i64");

    match (op.dialect.as_str(), op.op_name.as_str()) {
        ("arith", "constant") => {
            if res_llvm_ty == "void" {
                return Ok(false);
            }
            if let Some(attr) = op.get_attr("value") {
                match attr {
                    MlirAttr::Int(v, ty) => {
                        let ty_str = mlir_type_to_llvm(ty);
                        writeln!(ir, "  {res_val} = add {ty_str} 0, {v}").unwrap();
                    }
                    MlirAttr::Float(f) => {
                        let f_str = if f.contains('.')
                            || f.contains('e')
                            || f.contains('E')
                            || f.contains("nan")
                            || f.contains("inf")
                        {
                            f.clone()
                        } else {
                            format!("{f}.0")
                        };
                        let f_ty = if res_llvm_ty == "float" {
                            "float"
                        } else {
                            "double"
                        };
                        writeln!(ir, "  {res_val} = fadd {f_ty} 0.0, {f_str}").unwrap();
                    }
                    MlirAttr::Bool(b) => {
                        writeln!(
                            ir,
                            "  {} = icmp eq i1 {}, 1",
                            res_val,
                            if *b { 1 } else { 0 }
                        )
                        .unwrap();
                    }
                    _ => {
                        if res_llvm_ty.ends_with('*') {
                            writeln!(
                                ir,
                                "  {res_val} = getelementptr i8, i8* null, i64 0"
                            )
                            .unwrap();
                        } else {
                            writeln!(ir, "  {res_val} = add i64 0, 0").unwrap();
                        }
                    }
                }
            }
            Ok(false)
        }
        ("arith", "addi")
        | ("arith", "subi")
        | ("arith", "muli")
        | ("arith", "divsi")
        | ("arith", "divui")
        | ("arith", "remsi")
        | ("arith", "remui")
        | ("arith", "andi")
        | ("arith", "ori")
        | ("arith", "xori")
        | ("arith", "shli")
        | ("arith", "shrsi")
        | ("arith", "shrui") => {
            let l = &op.operands[0];
            let r = &op.operands[1];
            let llvm_op = match op.op_name.as_str() {
                "addi" => "add",
                "subi" => "sub",
                "muli" => "mul",
                "divsi" => "sdiv",
                "divui" => "udiv",
                "remsi" => "srem",
                "remui" => "urem",
                "andi" => "and",
                "ori" => "or",
                "xori" => "xor",
                "shli" => "shl",
                "shrsi" => "ashr",
                _ => "lshr",
            };
            let int_ty = if res_llvm_ty.ends_with('*') || res_llvm_ty == "void" {
                "i64"
            } else {
                res_llvm_ty
            };
            writeln!(ir, "  {res_val} = {llvm_op} {int_ty} {l}, {r}").unwrap();
            Ok(false)
        }
        ("arith", "negf") => {
            let f_ty = if res_llvm_ty == "float" {
                "float"
            } else {
                "double"
            };
            if let Some(arg) = op.operands.first() {
                writeln!(ir, "  {res_val} = fsub {f_ty} -0.0, {arg}").unwrap();
            } else {
                writeln!(ir, "  {res_val} = fadd {f_ty} 0.0, 0.0").unwrap();
            }
            Ok(false)
        }
        ("arith", "addf") | ("arith", "subf") | ("arith", "mulf") | ("arith", "divf") => {
            let l = &op.operands[0];
            let r = &op.operands[1];
            let f_op = match op.op_name.as_str() {
                "addf" => "fadd",
                "subf" => "fsub",
                "mulf" => "fmul",
                _ => "fdiv",
            };
            let f_ty = if res_llvm_ty == "float" {
                "float"
            } else {
                "double"
            };
            writeln!(ir, "  {res_val} = {f_op} {f_ty} {l}, {r}").unwrap();
            Ok(false)
        }
        ("arith", "cmpf") => {
            let l = &op.operands[0];
            let r = &op.operands[1];
            let f_ty = ctx.llvm_ty_of(l);
            let f_ty = if f_ty == "float" { "float" } else { "double" };
            let pred = op
                .get_attr("predicate")
                .and_then(|a| match a {
                    MlirAttr::String(s) => Some(s.as_str()),
                    _ => None,
                })
                .unwrap_or("oeq");
            writeln!(ir, "  {res_val} = fcmp {pred} {f_ty} {l}, {r}").unwrap();
            Ok(false)
        }
        ("arith", "cmpi") => {
            let l = &op.operands[0];
            let r = &op.operands[1];
            let op_ty = ctx.llvm_ty_of(l);
            let pred = op
                .get_attr("predicate")
                .and_then(|a| match a {
                    MlirAttr::String(s) => Some(s.as_str()),
                    _ => None,
                })
                .unwrap_or("eq");
            writeln!(ir, "  {res_val} = icmp {pred} {op_ty} {l}, {r}").unwrap();
            Ok(false)
        }
        ("arith", "identity") => {
            if let Some(arg) = op.operands.first() {
                if res_llvm_ty.ends_with('*') {
                    writeln!(
                        ir,
                        "  {res_val} = getelementptr i8, {res_llvm_ty} {arg}, i64 0"
                    )
                    .unwrap();
                } else if res_llvm_ty == "float" || res_llvm_ty == "double" {
                    writeln!(ir, "  {res_val} = fadd {res_llvm_ty} 0.0, {arg}").unwrap();
                } else if res_llvm_ty != "void" {
                    writeln!(ir, "  {res_val} = add {res_llvm_ty} 0, {arg}").unwrap();
                }
            }
            Ok(false)
        }
        ("func", "call") | ("axiom", "call") => {
            let callee = op
                .get_attr("callee")
                .and_then(|a| match a {
                    MlirAttr::Symbol(s) => Some(s.as_str()),
                    _ => None,
                })
                .unwrap_or("unknown");
            if callee == "mem_load_u64" {
                let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
                let masked = ctx.alloc_tmp();
                let ptr = ctx.alloc_tmp();
                writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
                writeln!(
                    ir,
                    "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
                )
                .unwrap();
                if res_pair.is_some() && res_llvm_ty == "i64" {
                    writeln!(ir, "  {res_val} = load i64, i64* {ptr}, align 8").unwrap();
                } else if res_pair.is_some()
                    && matches!(res_llvm_ty, "i1" | "i8" | "i16" | "i32")
                {
                    let loaded = ctx.alloc_tmp();
                    writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
                    writeln!(ir, "  {res_val} = trunc i64 {loaded} to {res_llvm_ty}").unwrap();
                } else {
                    let loaded = ctx.alloc_tmp();
                    writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
                }
                return Ok(false);
            }
            if callee == "mem_store_u64" {
                let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
                let val_i64 = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
                let masked = ctx.alloc_tmp();
                let ptr = ctx.alloc_tmp();
                writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
                writeln!(
                    ir,
                    "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
                )
                .unwrap();
                writeln!(ir, "  store i64 {val_i64}, i64* {ptr}, align 8").unwrap();
                if res_pair.is_some() && res_llvm_ty == "i64" {
                    writeln!(ir, "  {res_val} = add i64 0, {val_i64}").unwrap();
                } else if res_pair.is_some()
                    && matches!(res_llvm_ty, "i1" | "i8" | "i16" | "i32")
                {
                    writeln!(ir, "  {res_val} = trunc i64 {val_i64} to {res_llvm_ty}").unwrap();
                }
                return Ok(false);
            }
            if try_emit_llvm_builtin_call(ir, callee, op, res_pair, &res_val, res_llvm_ty, ctx) {
                return Ok(false);
            }
            let arg_strs: Vec<String> = op
                .operands
                .iter()
                .map(|arg| format!("{} {arg}", ctx.llvm_ty_of(arg)))
                .collect();
            if res_pair.is_some() && res_llvm_ty != "void" {
                writeln!(
                    ir,
                    "  {} = call fastcc {} @{}({})",
                    res_val,
                    res_llvm_ty,
                    callee,
                    arg_strs.join(", ")
                )
                .unwrap();
            } else {
                writeln!(ir, "  call fastcc void @{}({})", callee, arg_strs.join(", ")).unwrap();
            }
            Ok(false)
        }
        ("func", "return") | ("axiom", "ret") => {
            if ctx.ret_llvm_ty == "void" {
                writeln!(ir, "  ret void").unwrap();
            } else if let Some(val) = op.operands.first() {
                writeln!(ir, "  ret {} {val}", ctx.ret_llvm_ty).unwrap();
            } else {
                writeln!(
                    ir,
                    "  ret {} {}",
                    ctx.ret_llvm_ty,
                    llvm_zero_lit(ctx.ret_llvm_ty)
                )
                .unwrap();
            }
            Ok(true)
        }
        ("scf", "if") | ("axiom", "gamma") => {
            let cond = &op.operands[0];
            let id = ctx.next_label_id;
            ctx.next_label_id += 1;

            let then_lbl = format!("then_{id}");
            let else_lbl = format!("else_{id}");
            let merge_lbl = format!("merge_{id}");

            writeln!(ir, "  br i1 {cond}, label %{then_lbl}, label %{else_lbl}").unwrap();

            // Then branch
            writeln!(ir, "{then_lbl}:").unwrap();
            ctx.current_block = then_lbl;
            ctx.last_yield_val = None;
            let mut then_term = false;
            if let Some(then_r) = op.regions.first() {
                for b in &then_r.blocks {
                    for (i, inner_op) in b.ops.iter().enumerate() {
                        if then_term {
                            break;
                        }
                        if emit_llvm_op(ir, inner_op, i, ctx)? {
                            then_term = true;
                        }
                    }
                }
            }
            let then_end_bb = ctx.current_block.clone();
            let then_yield = ctx
                .last_yield_val
                .take()
                .unwrap_or_else(|| llvm_zero_lit(res_llvm_ty).to_string());
            if !then_term {
                writeln!(ir, "  br label %{merge_lbl}").unwrap();
            }

            // Else branch
            writeln!(ir, "{else_lbl}:").unwrap();
            ctx.current_block = else_lbl;
            ctx.last_yield_val = None;
            let mut else_term = false;
            if let Some(else_r) = op.regions.get(1) {
                for b in &else_r.blocks {
                    for (i, inner_op) in b.ops.iter().enumerate() {
                        if else_term {
                            break;
                        }
                        if emit_llvm_op(ir, inner_op, i, ctx)? {
                            else_term = true;
                        }
                    }
                }
            }
            let else_end_bb = ctx.current_block.clone();
            let else_yield = ctx
                .last_yield_val
                .take()
                .unwrap_or_else(|| llvm_zero_lit(res_llvm_ty).to_string());
            if !else_term {
                writeln!(ir, "  br label %{merge_lbl}").unwrap();
            }

            // Merge block + SSA phi node
            writeln!(ir, "{merge_lbl}:").unwrap();
            ctx.current_block = merge_lbl;
            if res_pair.is_some() && res_llvm_ty != "void" && (!then_term || !else_term) {
                if !then_term && !else_term {
                    writeln!(
                        ir,
                        "  {res_val} = phi {res_llvm_ty} [ {then_yield}, %{then_end_bb} ], [ {else_yield}, %{else_end_bb} ]"
                    )
                    .unwrap();
                } else if !then_term {
                    writeln!(
                        ir,
                        "  {res_val} = phi {res_llvm_ty} [ {then_yield}, %{then_end_bb} ]"
                    )
                    .unwrap();
                } else {
                    writeln!(
                        ir,
                        "  {res_val} = phi {res_llvm_ty} [ {else_yield}, %{else_end_bb} ]"
                    )
                    .unwrap();
                }
            }
            Ok(false)
        }
        ("scf", "while") | ("axiom", "theta") => {
            let id = ctx.next_label_id;
            ctx.next_label_id += 1;

            let cond_lbl = format!("theta_cond_{id}");
            let step_lbl = format!("theta_step_{id}");
            let exit_lbl = format!("theta_exit_{id}");

            let mut slots: Vec<Option<(String, &'static str)>> =
                Vec::with_capacity(op.results.len());
            for (j, (_, res_ty)) in op.results.iter().enumerate() {
                let ty_j = mlir_type_to_llvm(res_ty);
                if ty_j == "void" {
                    slots.push(None);
                } else {
                    let slot = ctx.alloc_tmp();
                    writeln!(ir, "  {slot} = alloca {ty_j}, align 8").unwrap();
                    let init_str = if let Some(init_op) = op.operands.get(j) {
                        cast_llvm_val_str(
                            ir,
                            &format!("{init_op}"),
                            ctx.llvm_ty_of(init_op),
                            ty_j,
                            false,
                            ctx,
                        )
                    } else {
                        llvm_zero_lit(ty_j).to_string()
                    };
                    writeln!(ir, "  store {ty_j} {init_str}, {ty_j}* {slot}, align 8").unwrap();
                    slots.push(Some((slot, ty_j)));
                }
            }

            writeln!(ir, "  br label %{cond_lbl}").unwrap();

            // Condition region
            writeln!(ir, "{cond_lbl}:").unwrap();
            ctx.current_block = cond_lbl.clone();
            if let Some(cond_r) = op.regions.first() {
                if let Some(entry_b) = cond_r.entry_block() {
                    for (j, (carg_v, carg_ty)) in entry_b.args.iter().enumerate() {
                        let cty = mlir_type_to_llvm(carg_ty);
                        if cty != "void" {
                            if let Some(Some((slot, _))) = slots.get(j) {
                                writeln!(ir, "  {carg_v} = load {cty}, {cty}* {slot}, align 8")
                                    .unwrap();
                            } else {
                                writeln!(
                                    ir,
                                    "  {carg_v} = add i64 0, 0"
                                )
                                .unwrap();
                            }
                        }
                    }
                }
            }
            let saved_cond = ctx.last_cond_val.take();
            let mut cond_term = false;
            if let Some(cond_r) = op.regions.first() {
                for b in &cond_r.blocks {
                    for (i, inner_op) in b.ops.iter().enumerate() {
                        if cond_term {
                            break;
                        }
                        if emit_llvm_op(ir, inner_op, i, ctx)? {
                            cond_term = true;
                        }
                    }
                }
            }
            let cval = ctx
                .last_cond_val
                .take()
                .unwrap_or_else(|| "0".to_string());
            ctx.last_cond_val = saved_cond;
            if !cond_term {
                writeln!(ir, "  br i1 {cval}, label %{step_lbl}, label %{exit_lbl}").unwrap();
            }

            // Step region
            writeln!(ir, "{step_lbl}:").unwrap();
            ctx.current_block = step_lbl;
            if let Some(step_r) = op.regions.get(1) {
                if let Some(entry_b) = step_r.entry_block() {
                    for (j, (sarg_v, sarg_ty)) in entry_b.args.iter().enumerate() {
                        let sty = mlir_type_to_llvm(sarg_ty);
                        if sty != "void" {
                            if let Some(Some((slot, _))) = slots.get(j) {
                                writeln!(ir, "  {sarg_v} = load {sty}, {sty}* {slot}, align 8")
                                    .unwrap();
                            } else {
                                writeln!(ir, "  {sarg_v} = add i64 0, 0").unwrap();
                            }
                        }
                    }
                }
            }
            let saved_yv = ctx.last_yield_val.take();
            let saved_yvs = std::mem::take(&mut ctx.last_yield_vals);
            let mut step_term = false;
            if let Some(step_r) = op.regions.get(1) {
                for b in &step_r.blocks {
                    for (i, inner_op) in b.ops.iter().enumerate() {
                        if step_term {
                            break;
                        }
                        if emit_llvm_op(ir, inner_op, i, ctx)? {
                            step_term = true;
                        }
                    }
                }
            }
            let step_yields = std::mem::take(&mut ctx.last_yield_vals);
            ctx.last_yield_val = saved_yv;
            ctx.last_yield_vals = saved_yvs;
            if !step_term {
                for (j, slot_opt) in slots.iter().enumerate() {
                    if let Some((slot, ty_j)) = slot_opt {
                        if let Some((yv_str, yv_ty)) = step_yields.get(j) {
                            let casted =
                                cast_llvm_val_str(ir, yv_str, yv_ty, ty_j, false, ctx);
                            writeln!(ir, "  store {ty_j} {casted}, {ty_j}* {slot}, align 8")
                                .unwrap();
                        }
                    }
                }
                writeln!(ir, "  br label %{cond_lbl}").unwrap();
            }

            // Exit block: load final carrier values
            writeln!(ir, "{exit_lbl}:").unwrap();
            ctx.current_block = exit_lbl;
            for (j, (res_v, res_ty)) in op.results.iter().enumerate() {
                let rty = mlir_type_to_llvm(res_ty);
                if rty != "void" {
                    if let Some(Some((slot, _))) = slots.get(j) {
                        writeln!(ir, "  {res_v} = load {rty}, {rty}* {slot}, align 8").unwrap();
                    }
                }
            }
            Ok(false)
        }
        ("scf", "condition") | ("axiom", "condition") => {
            if let Some(cond_op) = op.operands.first() {
                let cond_str = cast_llvm_val_str(
                    ir,
                    &format!("{cond_op}"),
                    ctx.llvm_ty_of(cond_op),
                    "i1",
                    false,
                    ctx,
                );
                ctx.last_cond_val = Some(cond_str);
            } else {
                ctx.last_cond_val = Some("0".to_string());
            }
            Ok(false)
        }
        ("scf", "yield") | ("axiom", "yield") => {
            if let Some(val) = op.operands.first() {
                ctx.last_yield_val = Some(format!("{val}"));
            }
            ctx.last_yield_vals = op
                .operands
                .iter()
                .map(|v| (format!("{v}"), ctx.llvm_ty_of(v)))
                .collect();
            Ok(false)
        }
        ("axiom", "drop_reuse") | ("axiom", "reuse") => {
            if let Some(ptr) = op.operands.first() {
                writeln!(ir, "  {res_val} = getelementptr i8, i8* {ptr}, i64 0").unwrap();
            }
            Ok(false)
        }
        ("axiom", "load_field") => {
            if let Some(ptr) = op.operands.first() {
                let byte_offset = extract_byte_offset(op);
                let gep_tmp = ctx.alloc_tmp();
                let cast_tmp = ctx.alloc_tmp();
                writeln!(
                    ir,
                    "  {gep_tmp} = getelementptr inbounds i8, i8* {ptr}, i64 {byte_offset}"
                )
                .unwrap();
                writeln!(ir, "  {cast_tmp} = bitcast i8* {gep_tmp} to {res_llvm_ty}*").unwrap();
                writeln!(
                    ir,
                    "  {res_val} = load {res_llvm_ty}, {res_llvm_ty}* {cast_tmp}, align 8"
                )
                .unwrap();
            }
            Ok(false)
        }
        ("memref", "alloca") | ("memref", "alloc") => {
            if let Some((_, MlirType::MemRef { shape, elem_ty, .. })) = res_pair {
                let elem_llvm = mlir_type_to_llvm(elem_ty);
                let total_elems: i64 = shape
                    .iter()
                    .map(|&d| if d > 0 { d } else { 1 })
                    .fold(1i64, |acc, d| acc.saturating_mul(d));
                if total_elems > 1 {
                    writeln!(
                        ir,
                        "  {res_val} = alloca {elem_llvm}, i64 {total_elems}, align 8"
                    )
                    .unwrap();
                } else {
                    writeln!(ir, "  {res_val} = alloca {elem_llvm}, align 8").unwrap();
                }
            } else {
                writeln!(ir, "  {res_val} = alloca i64, align 8").unwrap();
            }
            Ok(false)
        }
        ("memref", "store") => {
            if op.operands.len() >= 2 {
                let val = &op.operands[0];
                let ptr = &op.operands[1];
                let val_ty = ctx.llvm_ty_of(val);
                let ptr_ty = ctx.llvm_ty_of(ptr);
                let byte_offset = extract_byte_offset(op);
                if ptr_ty == "i8*" {
                    let gep_tmp = ctx.alloc_tmp();
                    let cast_tmp = ctx.alloc_tmp();
                    writeln!(
                        ir,
                        "  {gep_tmp} = getelementptr inbounds i8, i8* {ptr}, i64 {byte_offset}"
                    )
                    .unwrap();
                    writeln!(ir, "  {cast_tmp} = bitcast i8* {gep_tmp} to {val_ty}*").unwrap();
                    writeln!(
                        ir,
                        "  store {val_ty} {val}, {val_ty}* {cast_tmp}, align 8"
                    )
                    .unwrap();
                } else {
                    writeln!(ir, "  store {val_ty} {val}, {val_ty}* {ptr}, align 8").unwrap();
                }
            }
            Ok(false)
        }
        ("memref", "load") | ("axiom", "load_mut") => {
            if let Some(ptr) = op.operands.first() {
                let ptr_ty = ctx.llvm_ty_of(ptr);
                let byte_offset = extract_byte_offset(op);
                if ptr_ty == "i8*" {
                    let gep_tmp = ctx.alloc_tmp();
                    let cast_tmp = ctx.alloc_tmp();
                    writeln!(
                        ir,
                        "  {gep_tmp} = getelementptr inbounds i8, i8* {ptr}, i64 {byte_offset}"
                    )
                    .unwrap();
                    writeln!(ir, "  {cast_tmp} = bitcast i8* {gep_tmp} to {res_llvm_ty}*").unwrap();
                    writeln!(
                        ir,
                        "  {res_val} = load {res_llvm_ty}, {res_llvm_ty}* {cast_tmp}, align 8"
                    )
                    .unwrap();
                } else {
                    writeln!(
                        ir,
                        "  {res_val} = load {res_llvm_ty}, {res_llvm_ty}* {ptr}, align 8"
                    )
                    .unwrap();
                }
            }
            Ok(false)
        }
        ("axiom", "dup") | ("axiom", "drop") | ("axiom", "region_teardown") => Ok(false),
        _ => {
            if res_pair.is_some() && res_llvm_ty != "void" {
                if res_llvm_ty.ends_with('*') {
                    writeln!(
                        ir,
                        "  {res_val} = getelementptr i8, {res_llvm_ty} null, i64 0"
                    )
                    .unwrap();
                } else if res_llvm_ty == "float" || res_llvm_ty == "double" {
                    writeln!(ir, "  {res_val} = fadd {res_llvm_ty} 0.0, 0.0").unwrap();
                } else {
                    writeln!(ir, "  {res_val} = add {res_llvm_ty} 0, 0").unwrap();
                }
            }
            Ok(false)
        }
    }
}

fn extract_rhs_ssa_uses(rhs: &str) -> Vec<String> {
    let trimmed = rhs.trim();
    let mut uses = Vec::new();

    if trimmed.starts_with("phi ") {
        // phi <ty> [ <val0>, %<bb0> ], [ <val1>, %<bb1> ]
        let mut rest = trimmed;
        while let Some(open_idx) = rest.find('[') {
            let after_open = &rest[open_idx + 1..];
            if let Some(close_idx) = after_open.find(']') {
                let pair_str = &after_open[..close_idx];
                if let Some((val_part, _bb_part)) = pair_str.split_once(',') {
                    let v = val_part.trim();
                    if v.starts_with('%') {
                        uses.push(v.to_string());
                    }
                }
                rest = &after_open[close_idx + 1..];
            } else {
                break;
            }
        }
        return uses;
    }

    // Tokenize, skipping any `%label` immediately preceded by the `label` keyword.
    let mut prev_was_label = false;
    for raw_tok in trimmed.split(|c: char| c.is_whitespace() || c == ',' || c == '(' || c == ')') {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            continue;
        }
        if tok == "label" {
            prev_was_label = true;
            continue;
        }
        if tok.starts_with('%') && !prev_was_label {
            uses.push(tok.to_string());
        }
        prev_was_label = false;
    }
    uses
}

/// Pure Safe-Rust SSA Dominance and Structural Validator for LLVM IR.
pub fn validate_ssa(llvm_ir: &str) -> Result<SsaValidationReport, MlirError> {
    let mut funcs_checked = 0;
    let mut blocks_checked = 0;
    let mut insts_checked = 0;

    let mut defined_values = HashSet::new();
    let mut seen_labels = HashSet::new();
    let mut in_function = false;
    let mut has_terminator = false;

    for line in llvm_ir.lines() {
        let trimmed = line.trim();

        if trimmed.is_empty() || trimmed.starts_with(';') {
            continue;
        }

        if trimmed.starts_with("define ") {
            in_function = true;
            funcs_checked += 1;
            defined_values.clear();
            seen_labels.clear();
            has_terminator = false;

            if let Some(start) = trimmed.find('(') {
                if let Some(end) = trimmed.rfind(')') {
                    let args_str = &trimmed[start + 1..end];
                    for arg in args_str.split(',') {
                        let arg_trim = arg.trim();
                        if let Some(val_idx) = arg_trim.find('%') {
                            let val_name = arg_trim[val_idx..].trim();
                            defined_values.insert(val_name.to_string());
                        }
                    }
                }
            }
            continue;
        }

        if trimmed == "}" {
            if in_function && !has_terminator {
                return Err(MlirError::Llvm(
                    "Function missing terminator before closing brace".into(),
                ));
            }
            in_function = false;
            continue;
        }

        if in_function {
            if let Some(label_name) = trimmed.strip_suffix(':') {
                if !seen_labels.insert(label_name.trim().to_string()) {
                    return Err(MlirError::Llvm(format!(
                        "Duplicate basic block label '{}' in function",
                        label_name.trim()
                    )));
                }
                blocks_checked += 1;
                has_terminator = false;
                continue;
            }

            insts_checked += 1;

            let (lhs_opt, rhs_str) = if let Some(eq_idx) = trimmed.find('=') {
                (Some(trimmed[..eq_idx].trim()), trimmed[eq_idx + 1..].trim())
            } else {
                (None, trimmed)
            };

            // Dominance / use-before-def check on RHS SSA values BEFORE defining LHS
            for used_ssa in extract_rhs_ssa_uses(rhs_str) {
                if !defined_values.contains(&used_ssa) {
                    return Err(MlirError::Llvm(format!(
                        "SSA dominance violation: use of undefined value {used_ssa} in '{trimmed}'"
                    )));
                }
            }

            // Single assignment invariant check
            if let Some(lhs) = lhs_opt {
                if lhs.starts_with('%') {
                    if defined_values.contains(lhs) {
                        return Err(MlirError::Llvm(format!(
                            "SSA violation: multiple assignment to value {lhs}"
                        )));
                    }
                    defined_values.insert(lhs.to_string());
                }
            }

            // Terminator check
            if trimmed.starts_with("ret ")
                || trimmed == "ret void"
                || trimmed.starts_with("br ")
                || trimmed.starts_with("switch ")
                || trimmed.starts_with("unreachable")
            {
                has_terminator = true;
            }
        }
    }

    Ok(SsaValidationReport {
        functions_checked: funcs_checked,
        basic_blocks_checked: blocks_checked,
        instructions_checked: insts_checked,
    })
}

fn llvm_int_bits(ty: &str) -> Option<u32> {
    match ty {
        "i1" => Some(1),
        "i8" => Some(8),
        "i16" => Some(16),
        "i32" => Some(32),
        "i64" => Some(64),
        _ => None,
    }
}

fn cast_llvm_val_str(
    ir: &mut String,
    val_str: &str,
    from_ty: &str,
    to_ty: &str,
    signed_int: bool,
    ctx: &mut LlvmFuncCtx,
) -> String {
    if from_ty == to_ty {
        return val_str.to_string();
    }
    if let (Some(fb), Some(tb)) = (llvm_int_bits(from_ty), llvm_int_bits(to_ty)) {
        let tmp = ctx.alloc_tmp();
        if fb < tb {
            let op = if signed_int && fb > 1 { "sext" } else { "zext" };
            writeln!(ir, "  {tmp} = {op} {from_ty} {val_str} to {to_ty}").unwrap();
        } else {
            writeln!(ir, "  {tmp} = trunc {from_ty} {val_str} to {to_ty}").unwrap();
        }
        return tmp;
    }
    match (from_ty, to_ty) {
        ("float", "double") => {
            let tmp = ctx.alloc_tmp();
            writeln!(ir, "  {tmp} = fpext float {val_str} to double").unwrap();
            tmp
        }
        ("double", "float") => {
            let tmp = ctx.alloc_tmp();
            writeln!(ir, "  {tmp} = fptrunc double {val_str} to float").unwrap();
            tmp
        }
        _ => llvm_zero_lit(to_ty).to_string(),
    }
}

fn llvm_arg_as(
    ir: &mut String,
    op: &MlirOp,
    idx: usize,
    to_ty: &'static str,
    signed_int: bool,
    ctx: &mut LlvmFuncCtx,
) -> String {
    let Some(val) = op.operands.get(idx) else {
        return llvm_zero_lit(to_ty).to_string();
    };
    let from_ty = ctx.llvm_ty_of(val);
    cast_llvm_val_str(ir, &format!("{val}"), from_ty, to_ty, signed_int, ctx)
}

fn bind_llvm_builtin_res(
    ir: &mut String,
    raw_val: &str,
    nat_ty: &'static str,
    res_pair: Option<&(MlirValue, MlirType)>,
    res_val: &MlirValue,
    res_llvm_ty: &'static str,
    ctx: &mut LlvmFuncCtx,
) {
    if res_pair.is_none() || res_llvm_ty == "void" {
        return;
    }
    if nat_ty == res_llvm_ty {
        if matches!(nat_ty, "float" | "double") {
            writeln!(ir, "  {res_val} = fadd {nat_ty} 0.0, {raw_val}").unwrap();
        } else {
            writeln!(ir, "  {res_val} = add {nat_ty} 0, {raw_val}").unwrap();
        }
    } else {
        let casted = cast_llvm_val_str(ir, raw_val, nat_ty, res_llvm_ty, false, ctx);
        if matches!(res_llvm_ty, "float" | "double") {
            writeln!(ir, "  {res_val} = fadd {res_llvm_ty} 0.0, {casted}").unwrap();
        } else {
            writeln!(ir, "  {res_val} = add {res_llvm_ty} 0, {casted}").unwrap();
        }
    }
}

#[inline(never)]
fn try_emit_llvm_builtin_call(
    ir: &mut String,
    callee: &str,
    op: &MlirOp,
    res_pair: Option<&(MlirValue, MlirType)>,
    res_val: &MlirValue,
    res_llvm_ty: &'static str,
    ctx: &mut LlvmFuncCtx,
) -> bool {
    match callee {
        "abs_f64" | "floor_f64" => {
            let x = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let intr = if callee == "abs_f64" {
                "llvm.fabs.f64"
            } else {
                "llvm.floor.f64"
            };
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call double @{intr}(double {x})").unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "min_f64" | "max_f64" => {
            let a = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let b = llvm_arg_as(ir, op, 1, "double", false, ctx);
            let intr = if callee == "min_f64" {
                "llvm.minnum.f64"
            } else {
                "llvm.maxnum.f64"
            };
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call double @{intr}(double {a}, double {b})").unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "sqrt_f64" => {
            let x = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let gt = ctx.alloc_tmp();
            let sx = ctx.alloc_tmp();
            let sq = ctx.alloc_tmp();
            let sel = ctx.alloc_tmp();
            writeln!(ir, "  {gt} = fcmp ogt double {x}, 0.0").unwrap();
            writeln!(ir, "  {sx} = select i1 {gt}, double {x}, double 0.0").unwrap();
            writeln!(ir, "  {sq} = call double @llvm.sqrt.f64(double {sx})").unwrap();
            writeln!(ir, "  {sel} = select i1 {gt}, double {sq}, double 0.0").unwrap();
            bind_llvm_builtin_res(ir, &sel, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "rsqrt_f64" => {
            let x = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let eps = ctx.alloc_tmp();
            let gt = ctx.alloc_tmp();
            let sf = ctx.alloc_tmp();
            let sq = ctx.alloc_tmp();
            let dv = ctx.alloc_tmp();
            writeln!(
                ir,
                "  {eps} = bitcast i64 {} to double",
                0x01A56E1FC2F8F359_u64 as i64
            )
            .unwrap();
            writeln!(ir, "  {gt} = fcmp ogt double {x}, {eps}").unwrap();
            writeln!(ir, "  {sf} = select i1 {gt}, double {x}, double {eps}").unwrap();
            writeln!(ir, "  {sq} = call double @llvm.sqrt.f64(double {sf})").unwrap();
            writeln!(ir, "  {dv} = fdiv double 1.0, {sq}").unwrap();
            bind_llvm_builtin_res(ir, &dv, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "fma_f64" => {
            let a = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let b = llvm_arg_as(ir, op, 1, "double", false, ctx);
            let c = llvm_arg_as(ir, op, 2, "double", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call double @llvm.fma.f64(double {a}, double {b}, double {c})")
                .unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "sin_f64" | "cos_f64" | "exp_f64" => {
            let x = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call fastcc double @__axiom_{callee}(double {x})").unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "abs_f32" | "floor_f32" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let intr = if callee == "abs_f32" {
                "llvm.fabs.f32"
            } else {
                "llvm.floor.f32"
            };
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call float @{intr}(float {x})").unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "min_f32" | "max_f32" => {
            let a = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let b = llvm_arg_as(ir, op, 1, "float", false, ctx);
            let intr = if callee == "min_f32" {
                "llvm.minnum.f32"
            } else {
                "llvm.maxnum.f32"
            };
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call float @{intr}(float {a}, float {b})").unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "sqrt_f32" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let gt = ctx.alloc_tmp();
            let sx = ctx.alloc_tmp();
            let sq = ctx.alloc_tmp();
            let sel = ctx.alloc_tmp();
            writeln!(ir, "  {gt} = fcmp ogt float {x}, 0.0").unwrap();
            writeln!(ir, "  {sx} = select i1 {gt}, float {x}, float 0.0").unwrap();
            writeln!(ir, "  {sq} = call float @llvm.sqrt.f32(float {sx})").unwrap();
            writeln!(ir, "  {sel} = select i1 {gt}, float {sq}, float 0.0").unwrap();
            bind_llvm_builtin_res(ir, &sel, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "rsqrt_f32" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let eps = ctx.alloc_tmp();
            let gt = ctx.alloc_tmp();
            let sf = ctx.alloc_tmp();
            let sq = ctx.alloc_tmp();
            let dv = ctx.alloc_tmp();
            writeln!(
                ir,
                "  {eps} = bitcast i32 {} to float",
                0x03C9F2CA_u32 as i32
            )
            .unwrap();
            writeln!(ir, "  {gt} = fcmp ogt float {x}, {eps}").unwrap();
            writeln!(ir, "  {sf} = select i1 {gt}, float {x}, float {eps}").unwrap();
            writeln!(ir, "  {sq} = call float @llvm.sqrt.f32(float {sf})").unwrap();
            writeln!(ir, "  {dv} = fdiv float 1.0, {sq}").unwrap();
            bind_llvm_builtin_res(ir, &dv, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "fma_f32" => {
            let a = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let b = llvm_arg_as(ir, op, 1, "float", false, ctx);
            let c = llvm_arg_as(ir, op, 2, "float", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call float @llvm.fma.f32(float {a}, float {b}, float {c})")
                .unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "sin_f32" | "cos_f32" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let xd = ctx.alloc_tmp();
            let yd = ctx.alloc_tmp();
            let yf = ctx.alloc_tmp();
            let fn_d = if callee == "sin_f32" {
                "__axiom_sin_f64"
            } else {
                "__axiom_cos_f64"
            };
            writeln!(ir, "  {xd} = fpext float {x} to double").unwrap();
            writeln!(ir, "  {yd} = call fastcc double @{fn_d}(double {xd})").unwrap();
            writeln!(ir, "  {yf} = fptrunc double {yd} to float").unwrap();
            bind_llvm_builtin_res(ir, &yf, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "exp_f32" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let isnan = ctx.alloc_tmp();
            let lt = ctx.alloc_tmp();
            let gt = ctx.alloc_tmp();
            let c1 = ctx.alloc_tmp();
            let c2 = ctx.alloc_tmp();
            let xc = ctx.alloc_tmp();
            let xd = ctx.alloc_tmp();
            let yd = ctx.alloc_tmp();
            let yf = ctx.alloc_tmp();
            writeln!(ir, "  {isnan} = fcmp uno float {x}, {x}").unwrap();
            writeln!(ir, "  {lt} = fcmp olt float {x}, -87.0").unwrap();
            writeln!(ir, "  {gt} = fcmp ogt float {x}, 88.0").unwrap();
            writeln!(ir, "  {c1} = select i1 {gt}, float 88.0, float {x}").unwrap();
            writeln!(ir, "  {c2} = select i1 {lt}, float -87.0, float {c1}").unwrap();
            writeln!(ir, "  {xc} = select i1 {isnan}, float 0.0, float {c2}").unwrap();
            writeln!(ir, "  {xd} = fpext float {xc} to double").unwrap();
            writeln!(ir, "  {yd} = call fastcc double @__axiom_exp_f64(double {xd})").unwrap();
            writeln!(ir, "  {yf} = fptrunc double {yd} to float").unwrap();
            bind_llvm_builtin_res(ir, &yf, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "f64_to_f32" => {
            let x = llvm_arg_as(ir, op, 0, "double", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = fptrunc double {x} to float").unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "f32_to_f64" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = fpext float {x} to double").unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "i64_to_f64" => {
            let x = llvm_arg_as(ir, op, 0, "i64", true, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = sitofp i64 {x} to double").unwrap();
            bind_llvm_builtin_res(ir, &t, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "u32_to_f32" => {
            let x = llvm_arg_as(ir, op, 0, "i32", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = uitofp i32 {x} to float").unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "u64_to_f32" => {
            let x = llvm_arg_as(ir, op, 0, "i64", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = uitofp i64 {x} to float").unwrap();
            bind_llvm_builtin_res(ir, &t, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "f32_to_u32_sat" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call i32 @llvm.fptoui.sat.i32.f32(float {x})").unwrap();
            bind_llvm_builtin_res(ir, &t, "i32", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "f32_to_u64_sat" => {
            let x = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(ir, "  {t} = call i64 @llvm.fptoui.sat.i64.f32(float {x})").unwrap();
            bind_llvm_builtin_res(ir, &t, "i64", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "pack_bgra8_f32" => {
            let r = llvm_arg_as(ir, op, 0, "float", false, ctx);
            let g = llvm_arg_as(ir, op, 1, "float", false, ctx);
            let b = llvm_arg_as(ir, op, 2, "float", false, ctx);
            let a = llvm_arg_as(ir, op, 3, "float", false, ctx);
            let t = ctx.alloc_tmp();
            writeln!(
                ir,
                "  {t} = call fastcc i32 @__axiom_pack_bgra8_f32(float {r}, float {g}, float {b}, float {a})"
            )
            .unwrap();
            bind_llvm_builtin_res(ir, &t, "i32", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_load_f64" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let loaded = ctx.alloc_tmp();
            let bc = ctx.alloc_tmp();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {bc} = bitcast i64 {loaded} to double").unwrap();
            bind_llvm_builtin_res(ir, &bc, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_store_f64" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let val_f64 = llvm_arg_as(ir, op, 1, "double", false, ctx);
            let bits = ctx.alloc_tmp();
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            writeln!(ir, "  {bits} = bitcast double {val_f64} to i64").unwrap();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  store i64 {bits}, i64* {ptr}, align 8").unwrap();
            bind_llvm_builtin_res(ir, &val_f64, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_load_f32" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let loaded = ctx.alloc_tmp();
            let lo = ctx.alloc_tmp();
            let bc = ctx.alloc_tmp();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {lo} = trunc i64 {loaded} to i32").unwrap();
            writeln!(ir, "  {bc} = bitcast i32 {lo} to float").unwrap();
            bind_llvm_builtin_res(ir, &bc, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_store_f32" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let val_f32 = llvm_arg_as(ir, op, 1, "float", false, ctx);
            let bits32 = ctx.alloc_tmp();
            let bits64 = ctx.alloc_tmp();
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            writeln!(ir, "  {bits32} = bitcast float {val_f32} to i32").unwrap();
            writeln!(ir, "  {bits64} = zext i32 {bits32} to i64").unwrap();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  store i64 {bits64}, i64* {ptr}, align 8").unwrap();
            bind_llvm_builtin_res(ir, &val_f32, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "slice_load_f32" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let len_i64 = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
            let inb = ctx.alloc_tmp();
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let loaded = ctx.alloc_tmp();
            let lo = ctx.alloc_tmp();
            let bc = ctx.alloc_tmp();
            let sel = ctx.alloc_tmp();
            writeln!(ir, "  {inb} = icmp ult i64 {idx_i64}, {len_i64}").unwrap();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {lo} = trunc i64 {loaded} to i32").unwrap();
            writeln!(ir, "  {bc} = bitcast i32 {lo} to float").unwrap();
            writeln!(ir, "  {sel} = select i1 {inb}, float {bc}, float 0.0").unwrap();
            bind_llvm_builtin_res(ir, &sel, "float", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "slice_load_f64" => {
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let len_i64 = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
            let inb = ctx.alloc_tmp();
            let masked = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let loaded = ctx.alloc_tmp();
            let bc = ctx.alloc_tmp();
            let sel = ctx.alloc_tmp();
            writeln!(ir, "  {inb} = icmp ult i64 {idx_i64}, {len_i64}").unwrap();
            writeln!(ir, "  {masked} = and i64 {idx_i64}, 65535").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {masked}"
            )
            .unwrap();
            writeln!(ir, "  {loaded} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {bc} = bitcast i64 {loaded} to double").unwrap();
            writeln!(ir, "  {sel} = select i1 {inb}, double {bc}, double 0.0").unwrap();
            bind_llvm_builtin_res(ir, &sel, "double", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_load_u8" | "wasm_mem_load_u8" => {
            let addr_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let byte_addr = ctx.alloc_tmp();
            let word_idx = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let word = ctx.alloc_tmp();
            let rem = ctx.alloc_tmp();
            let sh = ctx.alloc_tmp();
            let sr = ctx.alloc_tmp();
            let bval = ctx.alloc_tmp();
            writeln!(ir, "  {byte_addr} = and i64 {addr_i64}, 524287").unwrap();
            writeln!(ir, "  {word_idx} = lshr i64 {byte_addr}, 3").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {word_idx}"
            )
            .unwrap();
            writeln!(ir, "  {word} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {rem} = and i64 {byte_addr}, 7").unwrap();
            writeln!(ir, "  {sh} = shl i64 {rem}, 3").unwrap();
            writeln!(ir, "  {sr} = lshr i64 {word}, {sh}").unwrap();
            writeln!(ir, "  {bval} = and i64 {sr}, 255").unwrap();
            bind_llvm_builtin_res(ir, &bval, "i64", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "mem_store_u8" | "wasm_mem_store_u8" => {
            let addr_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let raw_b = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
            let byte_addr = ctx.alloc_tmp();
            let bval = ctx.alloc_tmp();
            let word_idx = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let old = ctx.alloc_tmp();
            let rem = ctx.alloc_tmp();
            let sh = ctx.alloc_tmp();
            let m0 = ctx.alloc_tmp();
            let m1 = ctx.alloc_tmp();
            let clr = ctx.alloc_tmp();
            let sb = ctx.alloc_tmp();
            let nw = ctx.alloc_tmp();
            writeln!(ir, "  {byte_addr} = and i64 {addr_i64}, 524287").unwrap();
            writeln!(ir, "  {bval} = and i64 {raw_b}, 255").unwrap();
            writeln!(ir, "  {word_idx} = lshr i64 {byte_addr}, 3").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [65536 x i64], [65536 x i64]* @__axiom_linear_mem, i64 0, i64 {word_idx}"
            )
            .unwrap();
            writeln!(ir, "  {old} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {rem} = and i64 {byte_addr}, 7").unwrap();
            writeln!(ir, "  {sh} = shl i64 {rem}, 3").unwrap();
            writeln!(ir, "  {m0} = shl i64 255, {sh}").unwrap();
            writeln!(ir, "  {m1} = xor i64 {m0}, -1").unwrap();
            writeln!(ir, "  {clr} = and i64 {old}, {m1}").unwrap();
            writeln!(ir, "  {sb} = shl i64 {bval}, {sh}").unwrap();
            writeln!(ir, "  {nw} = or i64 {clr}, {sb}").unwrap();
            writeln!(ir, "  store i64 {nw}, i64* {ptr}, align 8").unwrap();
            bind_llvm_builtin_res(ir, &bval, "i64", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "slice_len" => {
            let h_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let len = ctx.alloc_tmp();
            writeln!(ir, "  {len} = and i64 {h_i64}, 4294967295").unwrap();
            bind_llvm_builtin_res(ir, &len, "i64", res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        "slice_get_u64" | "slice_get_i64" | "slice_get_u8" | "slice_get_f64" | "slice_get_f32" => {
            let h_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
            let len = ctx.alloc_tmp();
            let base = ctx.alloc_tmp();
            let inb = ctx.alloc_tmp();
            let raw_off = ctx.alloc_tmp();
            let masked_off = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let word = ctx.alloc_tmp();
            let safe_word = ctx.alloc_tmp();
            writeln!(ir, "  {len} = and i64 {h_i64}, 4294967295").unwrap();
            writeln!(ir, "  {base} = lshr i64 {h_i64}, 32").unwrap();
            writeln!(ir, "  {inb} = icmp ult i64 {idx_i64}, {len}").unwrap();
            writeln!(ir, "  {raw_off} = add i64 {base}, {idx_i64}").unwrap();
            writeln!(ir, "  {masked_off} = and i64 {raw_off}, 262143").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [262144 x i64], [262144 x i64]* @__axiom_slice_mem, i64 0, i64 {masked_off}"
            )
            .unwrap();
            writeln!(ir, "  {word} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(ir, "  {safe_word} = select i1 {inb}, i64 {word}, i64 0").unwrap();
            match callee {
                "slice_get_u64" | "slice_get_i64" => {
                    bind_llvm_builtin_res(
                        ir,
                        &safe_word,
                        "i64",
                        res_pair,
                        res_val,
                        res_llvm_ty,
                        ctx,
                    );
                }
                "slice_get_u8" => {
                    let bval = ctx.alloc_tmp();
                    writeln!(ir, "  {bval} = and i64 {safe_word}, 255").unwrap();
                    bind_llvm_builtin_res(ir, &bval, "i64", res_pair, res_val, res_llvm_ty, ctx);
                }
                "slice_get_f64" => {
                    let bc = ctx.alloc_tmp();
                    writeln!(ir, "  {bc} = bitcast i64 {safe_word} to double").unwrap();
                    bind_llvm_builtin_res(ir, &bc, "double", res_pair, res_val, res_llvm_ty, ctx);
                }
                _ => {
                    let lo = ctx.alloc_tmp();
                    let bc = ctx.alloc_tmp();
                    writeln!(ir, "  {lo} = trunc i64 {safe_word} to i32").unwrap();
                    writeln!(ir, "  {bc} = bitcast i32 {lo} to float").unwrap();
                    bind_llvm_builtin_res(ir, &bc, "float", res_pair, res_val, res_llvm_ty, ctx);
                }
            }
            true
        }
        "slice_set_u64" | "slice_set_i64" | "slice_set_u8" | "slice_set_f64" | "slice_set_f32" => {
            let h_i64 = cast_llvm_operand_to_i64(ir, op.operands.first(), ctx);
            let idx_i64 = cast_llvm_operand_to_i64(ir, op.operands.get(1), ctx);
            let (bits_i64, ret_str, ret_nat_ty) = match callee {
                "slice_set_u64" | "slice_set_i64" => {
                    let v = cast_llvm_operand_to_i64(ir, op.operands.get(2), ctx);
                    (v.clone(), v, "i64")
                }
                "slice_set_u8" => {
                    let raw = cast_llvm_operand_to_i64(ir, op.operands.get(2), ctx);
                    let b = ctx.alloc_tmp();
                    writeln!(ir, "  {b} = and i64 {raw}, 255").unwrap();
                    (b.clone(), b, "i64")
                }
                "slice_set_f64" => {
                    let v = llvm_arg_as(ir, op, 2, "double", false, ctx);
                    let bits = ctx.alloc_tmp();
                    writeln!(ir, "  {bits} = bitcast double {v} to i64").unwrap();
                    (bits, v, "double")
                }
                _ => {
                    let v = llvm_arg_as(ir, op, 2, "float", false, ctx);
                    let b32 = ctx.alloc_tmp();
                    let b64 = ctx.alloc_tmp();
                    writeln!(ir, "  {b32} = bitcast float {v} to i32").unwrap();
                    writeln!(ir, "  {b64} = zext i32 {b32} to i64").unwrap();
                    (b64, v, "float")
                }
            };
            let len = ctx.alloc_tmp();
            let base = ctx.alloc_tmp();
            let inb = ctx.alloc_tmp();
            let raw_off = ctx.alloc_tmp();
            let masked_off = ctx.alloc_tmp();
            let ptr = ctx.alloc_tmp();
            let old_word = ctx.alloc_tmp();
            let new_word = ctx.alloc_tmp();
            writeln!(ir, "  {len} = and i64 {h_i64}, 4294967295").unwrap();
            writeln!(ir, "  {base} = lshr i64 {h_i64}, 32").unwrap();
            writeln!(ir, "  {inb} = icmp ult i64 {idx_i64}, {len}").unwrap();
            writeln!(ir, "  {raw_off} = add i64 {base}, {idx_i64}").unwrap();
            writeln!(ir, "  {masked_off} = and i64 {raw_off}, 262143").unwrap();
            writeln!(
                ir,
                "  {ptr} = getelementptr inbounds [262144 x i64], [262144 x i64]* @__axiom_slice_mem, i64 0, i64 {masked_off}"
            )
            .unwrap();
            writeln!(ir, "  {old_word} = load i64, i64* {ptr}, align 8").unwrap();
            writeln!(
                ir,
                "  {new_word} = select i1 {inb}, i64 {bits_i64}, i64 {old_word}"
            )
            .unwrap();
            writeln!(ir, "  store i64 {new_word}, i64* {ptr}, align 8").unwrap();
            bind_llvm_builtin_res(ir, &ret_str, ret_nat_ty, res_pair, res_val, res_llvm_ty, ctx);
            true
        }
        _ => false,
    }
}

fn collect_called_funcs_llvm(
    block: &MlirBlock,
    val_types: &HashMap<MlirValue, MlirType>,
    called: &mut BTreeMap<String, (Vec<&'static str>, &'static str)>,
) {
    for op in &block.ops {
        for r in &op.regions {
            for b in &r.blocks {
                collect_called_funcs_llvm(b, val_types, called);
            }
        }
        if (op.dialect == "func" || op.dialect == "axiom") && op.op_name == "call" {
            if let Some(MlirAttr::Symbol(s)) = op.get_attr("callee") {
                if is_word_mem_intrinsic(s) || is_builtin_intrinsic(s) {
                    continue;
                }
                called.entry(s.clone()).or_insert_with(|| {
                    let params = op
                        .operands
                        .iter()
                        .map(|v| val_types.get(v).map(mlir_type_to_llvm).unwrap_or("i64"))
                        .collect();
                    let ret = op
                        .results
                        .first()
                        .map(|(_, ty)| mlir_type_to_llvm(ty))
                        .unwrap_or("void");
                    (params, ret)
                });
            }
        }
    }
}
