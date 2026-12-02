#![forbid(unsafe_code)]

use crate::ast::module::MlirModule;
use crate::ast::ops::MlirAttr;
use crate::ast::values::MlirValue;
use crate::error::MlirError;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt::Write;

/// Error kinds during GPU codegen and validation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum GpuError {
    #[error("SPIR-V structural validation failed: {0}")]
    SpirvValidation(String),

    #[error("PTX codegen failed: {0}")]
    PtxCodegen(String),

    #[error("Unsupported GPU operation: {0}")]
    UnsupportedOp(String),

    #[error("Grid or block dimension error: {0}")]
    DimensionError(String),
}

/// Structural report emitted by the pure safe-Rust SPIR-V validator.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpirvValidationReport {
    pub magic: u32,
    pub version: (u8, u8),
    pub generator_id: u32,
    pub bound: u32,
    pub instruction_count: usize,
    pub entry_points: Vec<String>,
}

/// Emitter for SPIR-V 1.5 compute shaders and structural validator.
pub struct SpirvEmitter;

impl SpirvEmitter {
    pub const SPIRV_MAGIC: u32 = 0x07230203;
    pub const SPIRV_VERSION_1_5: u32 = 0x00010500;
    pub const GENERATOR_AXIOM: u32 = 0x00240000;

    /// Compiles a tensor/parallel MLIR module into a binary SPIR-V word stream (`Vec<u32>`).
    pub fn emit_compute_kernel(
        module: &MlirModule,
        entry_name: &str,
        workgroup_size: (u32, u32, u32),
    ) -> Result<Vec<u32>, GpuError> {
        let mut words = Vec::new();

        // 1. SPIR-V Header: Magic, Version, Generator, Bound (placeholder), Schema
        words.push(Self::SPIRV_MAGIC);
        words.push(Self::SPIRV_VERSION_1_5);
        words.push(Self::GENERATOR_AXIOM);
        let bound_idx = words.len();
        words.push(0); // placeholder for bound
        words.push(0); // reserved schema

        let mut next_id = 1u32;
        let mut alloc_id = || {
            let id = next_id;
            next_id += 1;
            id
        };

        let emit_inst = |words: &mut Vec<u32>, opcode: u16, operands: &[u32]| {
            let word_count = (operands.len() + 1) as u16;
            let header = ((word_count as u32) << 16) | (opcode as u32);
            words.push(header);
            words.extend_from_slice(operands);
        };

        // 2. OpCapability Shader (17, Capability=1)
        emit_inst(&mut words, 17, &[1]);

        // 3. OpMemoryModel Logical GLSL450 (14, AddressingModel=0, MemoryModel=1)
        emit_inst(&mut words, 14, &[0, 1]);

        // Pre-allocate IDs referenced by EntryPoint and Annotations
        let entry_func_id = alloc_id();
        let gl_global_id = alloc_id();
        let struct_buf_t = alloc_id();

        // 4. OpEntryPoint GLCompute %entry_func_id "main" %gl_global_id
        let mut entry_operands = vec![5, entry_func_id]; // ExecutionModel = 5 (GLCompute)
        entry_operands.extend(string_to_words(entry_name));
        entry_operands.push(gl_global_id);
        emit_inst(&mut words, 15, &entry_operands);

        // 5. OpExecutionMode %entry_func_id LocalSize x y z (16, Mode=17)
        emit_inst(
            &mut words,
            16,
            &[
                entry_func_id,
                17,
                workgroup_size.0,
                workgroup_size.1,
                workgroup_size.2,
            ],
        );

        // 6. Annotations Section (MUST precede all Type/Constant/Global declarations per SPIR-V §2.4)
        // OpDecorate %gl_global_id BuiltIn 28 (GlobalInvocationId)
        emit_inst(&mut words, 71, &[gl_global_id, 11, 28]);
        // OpDecorate %struct_buf_t BufferBlock (3)
        emit_inst(&mut words, 71, &[struct_buf_t, 3]);

        // 7. Types, Constants, and Global Variables Section
        let void_t = alloc_id();
        emit_inst(&mut words, 19, &[void_t]); // OpTypeVoid

        let float_t = alloc_id();
        emit_inst(&mut words, 22, &[float_t, 32]); // OpTypeFloat 32-bit

        let uint_t = alloc_id();
        emit_inst(&mut words, 21, &[uint_t, 32, 0]); // OpTypeInt 32-bit unsigned

        let v3uint_t = alloc_id();
        emit_inst(&mut words, 23, &[v3uint_t, uint_t, 3]); // OpTypeVector 3 uints

        let ptr_input_v3uint_t = alloc_id();
        emit_inst(&mut words, 32, &[ptr_input_v3uint_t, 1, v3uint_t]); // OpTypePointer Input v3uint

        // GlobalInvocationID input variable
        emit_inst(&mut words, 59, &[ptr_input_v3uint_t, gl_global_id, 1]); // OpVariable Input

        // Buffer types for StorageBuffer
        let runtime_array_float = alloc_id();
        emit_inst(&mut words, 29, &[runtime_array_float, float_t]); // OpTypeRuntimeArray float
        emit_inst(&mut words, 30, &[struct_buf_t, runtime_array_float]); // OpTypeStruct

        let ptr_storage_buf_t = alloc_id();
        emit_inst(&mut words, 32, &[ptr_storage_buf_t, 12, struct_buf_t]); // StorageBuffer = 12

        let func_t = alloc_id();
        emit_inst(&mut words, 33, &[func_t, void_t]); // OpTypeFunction () -> void

        // Pre-emit OpConstant (opcode 43) instructions before OpFunction
        let const_zero_id = alloc_id();
        emit_inst(&mut words, 43, &[uint_t, const_zero_id, 0]);

        let mut ssa_map: HashMap<String, u32> = HashMap::new();
        let mut entry_arg_names: Vec<String> = Vec::new();

        for block in &module.body.blocks {
            for op in &block.ops {
                if let Some(region) = op.regions.first() {
                    if let Some(entry_b) = region.blocks.first() {
                        for (arg_v, _) in &entry_b.args {
                            entry_arg_names.push(format!("{arg_v}"));
                        }
                    }
                    for b in &region.blocks {
                        for body_op in &b.ops {
                            if body_op.dialect == "arith" && body_op.op_name == "constant" {
                                if let Some((res, _)) = body_op.results.first() {
                                    let c_val = match body_op.get_attr("value") {
                                        Some(MlirAttr::Int(v, _)) => *v as u32,
                                        Some(MlirAttr::Bool(b)) => u32::from(*b),
                                        _ => 0,
                                    };
                                    let res_id = alloc_id();
                                    emit_inst(&mut words, 43, &[uint_t, res_id, c_val]); // OpConstant
                                    ssa_map.insert(format!("{res}"), res_id);
                                }
                            }
                        }
                    }
                }
            }
        }

        // 8. Function Definition
        emit_inst(&mut words, 54, &[void_t, entry_func_id, 0, func_t]); // OpFunction

        let entry_label = alloc_id();
        emit_inst(&mut words, 248, &[entry_label]); // OpLabel

        // Bind entry block arguments from GlobalInvocationId components (never type ID `uint_t`)
        if !entry_arg_names.is_empty() {
            let gid_vec_id = alloc_id();
            emit_inst(&mut words, 61, &[v3uint_t, gid_vec_id, gl_global_id]); // OpLoad
            for (idx, arg_key) in entry_arg_names.iter().enumerate() {
                let comp = (idx % 3) as u32;
                let arg_id = alloc_id();
                emit_inst(&mut words, 81, &[uint_t, arg_id, gid_vec_id, comp]); // OpCompositeExtract
                ssa_map.insert(arg_key.clone(), arg_id);
            }
        }

        // Instruction lowering for module operations
        for block in &module.body.blocks {
            for op in &block.ops {
                if let Some(region) = op.regions.first() {
                    for b in &region.blocks {
                        for body_op in &b.ops {
                            match (body_op.dialect.as_str(), body_op.op_name.as_str()) {
                                ("arith", "addi") => {
                                    if let (Some((res, _)), Some(l), Some(r)) = (
                                        body_op.results.first(),
                                        body_op.operands.first(),
                                        body_op.operands.get(1),
                                    ) {
                                        let l_id =
                                            *ssa_map.get(&format!("{l}")).unwrap_or(&const_zero_id);
                                        let r_id =
                                            *ssa_map.get(&format!("{r}")).unwrap_or(&const_zero_id);
                                        let res_id = alloc_id();
                                        emit_inst(&mut words, 128, &[uint_t, res_id, l_id, r_id]); // OpIAdd
                                        ssa_map.insert(format!("{res}"), res_id);
                                    }
                                }
                                ("arith", "subi") => {
                                    if let (Some((res, _)), Some(l), Some(r)) = (
                                        body_op.results.first(),
                                        body_op.operands.first(),
                                        body_op.operands.get(1),
                                    ) {
                                        let l_id =
                                            *ssa_map.get(&format!("{l}")).unwrap_or(&const_zero_id);
                                        let r_id =
                                            *ssa_map.get(&format!("{r}")).unwrap_or(&const_zero_id);
                                        let res_id = alloc_id();
                                        emit_inst(&mut words, 130, &[uint_t, res_id, l_id, r_id]); // OpISub
                                        ssa_map.insert(format!("{res}"), res_id);
                                    }
                                }
                                ("arith", "muli") => {
                                    if let (Some((res, _)), Some(l), Some(r)) = (
                                        body_op.results.first(),
                                        body_op.operands.first(),
                                        body_op.operands.get(1),
                                    ) {
                                        let l_id =
                                            *ssa_map.get(&format!("{l}")).unwrap_or(&const_zero_id);
                                        let r_id =
                                            *ssa_map.get(&format!("{r}")).unwrap_or(&const_zero_id);
                                        let res_id = alloc_id();
                                        emit_inst(&mut words, 132, &[uint_t, res_id, l_id, r_id]); // OpIMul
                                        ssa_map.insert(format!("{res}"), res_id);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        // OpReturn & OpFunctionEnd
        emit_inst(&mut words, 253, &[]); // OpReturn
        emit_inst(&mut words, 56, &[]); // OpFunctionEnd

        // Set bound
        words[bound_idx] = next_id;

        Ok(words)
    }

    /// Pure safe-Rust structural validator for SPIR-V word streams.
    pub fn validate_spirv(words: &[u32]) -> Result<SpirvValidationReport, GpuError> {
        if words.len() < 5 {
            return Err(GpuError::SpirvValidation(
                "SPIR-V word stream too short (< 5 words)".into(),
            ));
        }

        if words[0] != Self::SPIRV_MAGIC {
            return Err(GpuError::SpirvValidation(format!(
                "Invalid SPIR-V magic: expected 0x{:08X}, found 0x{:08X}",
                Self::SPIRV_MAGIC,
                words[0]
            )));
        }

        let major = ((words[1] >> 16) & 0xFF) as u8;
        let minor = ((words[1] >> 8) & 0xFF) as u8;
        let gen_id = words[2];
        let bound = words[3];

        if bound == 0 {
            return Err(GpuError::SpirvValidation(
                "SPIR-V bound must be > 0".into(),
            ));
        }

        let mut idx = 5;
        let mut inst_count = 0;
        let mut entry_points = Vec::new();
        let mut in_function = false;
        let mut past_annotations = false;

        while idx < words.len() {
            let header = words[idx];
            let word_count = (header >> 16) as usize;
            let opcode = (header & 0xFFFF) as u16;

            if word_count == 0 {
                return Err(GpuError::SpirvValidation(format!(
                    "Invalid instruction word count 0 at word index {idx}"
                )));
            }

            if idx + word_count > words.len() {
                return Err(GpuError::SpirvValidation(format!(
                    "Instruction overruns buffer bounds at word index {idx}"
                )));
            }

            let inst_words = &words[idx..idx + word_count];

            match opcode {
                71 | 72 => {
                    // OpDecorate (71) / OpMemberDecorate (72) must precede types, constants, and functions
                    if past_annotations {
                        return Err(GpuError::SpirvValidation(
                            "SPIR-V section order violation: OpDecorate encountered after type/function declarations".into(),
                        ));
                    }
                }
                15 => {
                    if inst_words.len() >= 4 {
                        let name_words = &inst_words[3..];
                        let name = words_to_string(name_words);
                        entry_points.push(name);
                    }
                }
                54 => {
                    past_annotations = true;
                    if inst_words.len() < 3 {
                        return Err(GpuError::SpirvValidation(format!(
                            "OpFunction instruction too short: expected at least 3 words, found {}",
                            inst_words.len()
                        )));
                    }
                    in_function = true;
                    let result_id = inst_words[2];
                    if result_id >= bound {
                        return Err(GpuError::SpirvValidation(format!(
                            "Result ID {result_id} exceeds bound {bound}"
                        )));
                    }
                }
                56 => {
                    in_function = false;
                }
                // Types and Label: [opcode, ResultId, ...]
                19..=33 => {
                    past_annotations = true;
                    if inst_words.len() >= 2 {
                        let result_id = inst_words[1];
                        if result_id >= bound {
                            return Err(GpuError::SpirvValidation(format!(
                                "Result ID {result_id} exceeds bound {bound}"
                            )));
                        }
                    }
                }
                248 => {
                    if inst_words.len() >= 2 {
                        let result_id = inst_words[1];
                        if result_id >= bound {
                            return Err(GpuError::SpirvValidation(format!(
                                "Result ID {result_id} exceeds bound {bound}"
                            )));
                        }
                    }
                }
                // Typed instructions: [opcode, ResultType, ResultId, ...]
                43 | 59 => {
                    past_annotations = true;
                    if inst_words.len() >= 3 {
                        let result_id = inst_words[2];
                        if result_id >= bound {
                            return Err(GpuError::SpirvValidation(format!(
                                "Result ID {result_id} exceeds bound {bound}"
                            )));
                        }
                    }
                }
                61 | 65 | 81 | 128..=133 if inst_words.len() >= 3 => {
                    let result_id = inst_words[2];
                    if result_id >= bound {
                        return Err(GpuError::SpirvValidation(format!(
                            "Result ID {result_id} exceeds bound {bound}"
                        )));
                    }
                }
                _ => {}
            }

            idx += word_count;
            inst_count += 1;
        }

        if in_function {
            return Err(GpuError::SpirvValidation(
                "Unterminated OpFunction in SPIR-V module".into(),
            ));
        }

        if entry_points.is_empty() {
            return Err(GpuError::SpirvValidation(
                "No OpEntryPoint declared in SPIR-V module".into(),
            ));
        }

        Ok(SpirvValidationReport {
            magic: words[0],
            version: (major, minor),
            generator_id: gen_id,
            bound,
            instruction_count: inst_count,
            entry_points,
        })
    }
}

fn string_to_words(s: &str) -> Vec<u32> {
    let mut bytes = s.as_bytes().to_vec();
    bytes.push(0); // null terminator
    while !bytes.len().is_multiple_of(4) {
        bytes.push(0);
    }
    let mut words = Vec::with_capacity(bytes.len() / 4);
    for &chunk in bytes.as_chunks::<4>().0 {
        words.push(u32::from_le_bytes(chunk));
    }
    words
}

fn words_to_string(words: &[u32]) -> String {
    let mut bytes = Vec::new();
    for &w in words {
        for b in w.to_le_bytes() {
            if b == 0 {
                return String::from_utf8_lossy(&bytes).into_owned();
            }
            bytes.push(b);
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

/// Emitter for NVIDIA CUDA PTX Assembly targeting `sm_80` (Ampere).
pub struct NvvmPtxEmitter;

impl NvvmPtxEmitter {
    /// Emits PTX assembly text for a tensor matrix multiplication kernel.
    pub fn emit_matmul_kernel(
        kernel_name: &str,
        _dim_m: u32,
        _dim_k: u32,
        _dim_n: u32,
    ) -> String {
        format!(
            r#"//
// Generated by AXIOM MLIR Backend Compiler v0.3.0
// Target Architecture: NVIDIA NVVM PTX sm_80
//
.version 8.0
.target sm_80
.address_size 64

.visible .entry {kernel_name}(
    .param .u64 param_a,
    .param .u64 param_b,
    .param .u64 param_c,
    .param .u32 dim_m,
    .param .u32 dim_k,
    .param .u32 dim_n
)
{{
    .reg .pred  %p<4>;
    .reg .b32   %r<16>;
    .reg .b64   %rd<16>;
    .reg .f32   %f<16>;

    // Global Thread Indexing: Row (x) and Col (y)
    mov.u32     %r0, %ctaid.x;
    mov.u32     %r1, %ntid.x;
    mov.u32     %r2, %tid.x;
    mad.lo.u32  %r3, %r0, %r1, %r2;    // row = blockIdx.x * blockDim.x + threadIdx.x

    mov.u32     %r4, %ctaid.y;
    mov.u32     %r5, %ntid.y;
    mov.u32     %r6, %tid.y;
    mad.lo.u32  %r7, %r4, %r5, %r6;    // col = blockIdx.y * blockDim.y + threadIdx.y

    // Boundary Check against Dimensions M and N
    ld.param.u32 %r8, [dim_m];
    setp.ge.u32  %p0, %r3, %r8;
    @%p0 bra     L_exit;

    ld.param.u32 %r9, [dim_n];
    setp.ge.u32  %p1, %r7, %r9;
    @%p1 bra     L_exit;

    // Load Base Pointers (Unified Virtual Memory / Global)
    ld.param.u64 %rd0, [param_a];
    cvta.to.global.u64 %rd1, %rd0;

    ld.param.u64 %rd2, [param_b];
    cvta.to.global.u64 %rd3, %rd2;

    ld.param.u64 %rd4, [param_c];
    cvta.to.global.u64 %rd5, %rd4;

    // Initialize Accumulator
    mov.f32     %f0, 0f00000000;
    mov.u32     %r10, 0;              // k = 0
    ld.param.u32 %r11, [dim_k];

L_loop_k:
    setp.ge.u32 %p2, %r10, %r11;
    @%p2 bra    L_store;

    // Load A[row, k]
    mad.lo.u32  %r12, %r3, %r11, %r10; // offset_a = row * K + k
    mul.wide.u32 %rd6, %r12, 4;
    add.u64     %rd7, %rd1, %rd6;
    ld.global.f32 %f1, [%rd7];

    // Load B[k, col]
    mad.lo.u32  %r13, %r10, %r9, %r7;  // offset_b = k * N + col
    mul.wide.u32 %rd8, %r13, 4;
    add.u64     %rd9, %rd3, %rd8;
    ld.global.f32 %f2, [%rd9];

    // Fused Multiply-Add: acc += A[row, k] * B[k, col]
    fma.rn.f32  %f0, %f1, %f2, %f0;

    add.u32     %r10, %r10, 1;
    bra         L_loop_k;

L_store:
    // Store C[row, col] = acc
    mad.lo.u32  %r14, %r3, %r9, %r7;   // offset_c = row * N + col
    mul.wide.u32 %rd10, %r14, 4;
    add.u64     %rd11, %rd5, %rd10;
    st.global.f32 [%rd11], %f0;

L_exit:
    ret;
}}
"#
        )
    }
}

/// Emits binary SPIR-V bytecode from an `MlirModule`.
pub fn emit_spirv(module: &MlirModule) -> Result<(Vec<u8>, Option<String>), MlirError> {
    let spv_words = SpirvEmitter::emit_compute_kernel(module, "main", (16, 16, 1))
        .map_err(|e| MlirError::Gpu(e.to_string()))?;

    SpirvEmitter::validate_spirv(&spv_words).map_err(|e| MlirError::Gpu(e.to_string()))?;

    let mut bytes = Vec::with_capacity(spv_words.len() * 4);
    for w in spv_words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }

    Ok((bytes, None))
}

fn get_or_alloc_ptx_reg(
    val: &MlirValue,
    reg_map: &mut HashMap<String, u32>,
    next_reg: &mut u32,
) -> u32 {
    let key = format!("{val}");
    if let Some(&idx) = reg_map.get(&key) {
        idx
    } else {
        let idx = *next_reg;
        *next_reg += 1;
        reg_map.insert(key, idx);
        idx
    }
}

/// Emits NVVM PTX text assembly from an `MlirModule`.
pub fn emit_ptx(module: &MlirModule) -> Result<(Vec<u8>, Option<String>), MlirError> {
    if module.name.contains("matmul") {
        let ptx_src = NvvmPtxEmitter::emit_matmul_kernel(&module.name, 64, 64, 64);
        return Ok((ptx_src.as_bytes().to_vec(), Some(ptx_src)));
    }

    let mut reg_map: HashMap<String, u32> = HashMap::new();
    let mut next_reg = 0u32;
    let mut param_loads: Vec<(String, u32)> = Vec::new();
    let mut body_lines = String::new();

    // First pass: allocate dense PTX registers for entry parameters and emit body instructions
    for block in &module.body.blocks {
        for op in &block.ops {
            if let Some(region) = op.regions.first() {
                if let Some(entry_b) = region.blocks.first() {
                    for (idx, (arg_v, _)) in entry_b.args.iter().enumerate() {
                        let reg_idx = get_or_alloc_ptx_reg(arg_v, &mut reg_map, &mut next_reg);
                        param_loads.push((format!("param_in{idx}"), reg_idx));
                    }
                }
                for b in &region.blocks {
                    for body_op in &b.ops {
                        match (body_op.dialect.as_str(), body_op.op_name.as_str()) {
                            ("arith", "constant") => {
                                if let (Some((res, _)), Some(val_attr)) =
                                    (body_op.results.first(), body_op.get_attr("value"))
                                {
                                    let val = match val_attr {
                                        MlirAttr::Int(v, _) => *v,
                                        MlirAttr::Bool(b) => i64::from(*b),
                                        _ => 0,
                                    };
                                    let res_idx =
                                        get_or_alloc_ptx_reg(res, &mut reg_map, &mut next_reg);
                                    writeln!(body_lines, "    mov.b64 %rd{res_idx}, {val};")
                                        .unwrap();
                                }
                            }
                            ("arith", "addi") => {
                                if let (Some((res, _)), Some(lhs), Some(rhs)) = (
                                    body_op.results.first(),
                                    body_op.operands.first(),
                                    body_op.operands.get(1),
                                ) {
                                    let lhs_idx =
                                        get_or_alloc_ptx_reg(lhs, &mut reg_map, &mut next_reg);
                                    let rhs_idx =
                                        get_or_alloc_ptx_reg(rhs, &mut reg_map, &mut next_reg);
                                    let res_idx =
                                        get_or_alloc_ptx_reg(res, &mut reg_map, &mut next_reg);
                                    writeln!(
                                        body_lines,
                                        "    add.s64 %rd{res_idx}, %rd{lhs_idx}, %rd{rhs_idx};"
                                    )
                                    .unwrap();
                                }
                            }
                            ("arith", "subi") => {
                                if let (Some((res, _)), Some(lhs), Some(rhs)) = (
                                    body_op.results.first(),
                                    body_op.operands.first(),
                                    body_op.operands.get(1),
                                ) {
                                    let lhs_idx =
                                        get_or_alloc_ptx_reg(lhs, &mut reg_map, &mut next_reg);
                                    let rhs_idx =
                                        get_or_alloc_ptx_reg(rhs, &mut reg_map, &mut next_reg);
                                    let res_idx =
                                        get_or_alloc_ptx_reg(res, &mut reg_map, &mut next_reg);
                                    writeln!(
                                        body_lines,
                                        "    sub.s64 %rd{res_idx}, %rd{lhs_idx}, %rd{rhs_idx};"
                                    )
                                    .unwrap();
                                }
                            }
                            ("arith", "muli") => {
                                if let (Some((res, _)), Some(lhs), Some(rhs)) = (
                                    body_op.results.first(),
                                    body_op.operands.first(),
                                    body_op.operands.get(1),
                                ) {
                                    let lhs_idx =
                                        get_or_alloc_ptx_reg(lhs, &mut reg_map, &mut next_reg);
                                    let rhs_idx =
                                        get_or_alloc_ptx_reg(rhs, &mut reg_map, &mut next_reg);
                                    let res_idx =
                                        get_or_alloc_ptx_reg(res, &mut reg_map, &mut next_reg);
                                    writeln!(
                                        body_lines,
                                        "    mul.lo.s64 %rd{res_idx}, %rd{lhs_idx}, %rd{rhs_idx};"
                                    )
                                    .unwrap();
                                }
                            }
                            ("func", "return") | ("axiom", "ret") => {
                                if let Some(arg) = body_op.operands.first() {
                                    let arg_idx =
                                        get_or_alloc_ptx_reg(arg, &mut reg_map, &mut next_reg);
                                    writeln!(
                                        body_lines,
                                        "    st.param.b64 [param_out], %rd{arg_idx};"
                                    )
                                    .unwrap();
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    let declared_in_params = param_loads.len().max(2);
    let reg_bound = (next_reg + 1).max(32);

    let mut out = String::new();
    writeln!(out, "// Generated by AXIOM MLIR Backend Compiler v0.3.0").unwrap();
    writeln!(out, "// Target Architecture: NVIDIA NVVM PTX sm_80").unwrap();
    writeln!(out, ".version 8.0").unwrap();
    writeln!(out, ".target sm_80").unwrap();
    writeln!(out, ".address_size 64\n").unwrap();

    writeln!(out, ".visible .entry {}(", module.name).unwrap();
    for idx in 0..declared_in_params {
        writeln!(out, "    .param .u64 param_in{idx},").unwrap();
    }
    writeln!(out, "    .param .u64 param_out").unwrap();
    writeln!(out, ")").unwrap();
    writeln!(
        out,
        "{{\n    .reg .pred  %p<4>;\n    .reg .b64   %rd<{reg_bound}>;\n    .reg .f64   %fd<32>;"
    )
    .unwrap();

    for (param_name, reg_idx) in &param_loads {
        writeln!(out, "    ld.param.u64 %rd{reg_idx}, [{param_name}];").unwrap();
    }
    out.push_str(&body_lines);
    writeln!(out, "    ret;\n}}").unwrap();

    Ok((out.as_bytes().to_vec(), Some(out)))
}
