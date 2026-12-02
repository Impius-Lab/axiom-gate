#![forbid(unsafe_code)]

//! AXIOM Universal Multi-Target MLIR Backend Compiler (`crates/axiom-mlir`).
//!
//! Provides:
//! - Pure Safe-Rust MLIR AST and canonical textual printer.
//! - Progressive lowering from post-Perceus `WireModule` to `axiom` dialect.
//! - One-Shot Bufferization lowering MVS `let_mut` and FBIP `reuse` into in-place `memref.store` mutations (0 heap allocations).
//! - Deterministic `.mlirbc` binary bytecode serialization with BLAKE3 tamper verification.
//! - Multi-target code generation across 6 target triples:
//!   - `Wasm32Wasi`: WebAssembly Text (`.wat`) and binary (`.wasm`) with live `wasmi 2.0` execution.
//!   - `X86_64Native` & `Aarch64Native`: Validated SSA LLVM IR (`.ll`) across 4 target datalayouts.
//!   - `SpirV`: Binary SPIR-V 1.5 compute shaders (`0x07230203`) with internal structural validator.
//!   - `NvvmPtx`: NVIDIA CUDA PTX assembly (`sm_80`) with unified virtual memory.
//!   - `CirctRtl`: CIRCT RTL (`hw`, `comb`, `seq`) with $II = 1$ and synthesizable SystemVerilog.

pub mod ast;
pub mod bytecode;
pub mod dialects;
pub mod error;
pub mod passes;
pub mod targets;

pub use error::MlirError;
pub use passes::wire_to_axiom::{module_uses_multi_slices, module_uses_v70_collections};
pub use targets::cuda_ptx::{compile_cuda_ptx, compile_linked_cuda_ptx};
pub use targets::cuda_tensor_ptx::{
    append_tensor_ptx_kernels, compile_cuda_tensor_ptx_library, TENSOR_PTX_ENTRY_NAMES,
};
pub use targets::native_rust::{
    compile_linked_native_cdylib, emit_c_header, emit_c_header_for_modules,
    emit_c_header_with_mem, emit_linked_rust_source, emit_python_ctypes_wrapper,
    emit_python_ctypes_wrapper_for_modules, emit_python_ctypes_wrapper_with_mem, emit_rust_source,
    module_uses_linear_mem, native_bin_extension, native_cdylib_extension,
};
pub use targets::native_v70_runtime::V70_NATIVE_EXPORTS;
use axiom_codec::wire::ast::WireModule;
use serde::{Deserialize, Serialize};

/// 9-variant target triple for the universal MLIR, native & CUDA SIMT backend compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TargetTriple {
    X86_64Native,
    Aarch64Native,
    Wasm32Wasi,
    SpirV,
    NvvmPtx,
    CirctRtl,
    NativeCdylib,
    NativeBin,
    CudaSm86Ptx,
}

/// Compilation artifact produced by the backend compiler.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledArtifact {
    pub target: TargetTriple,
    pub source_digest: [u8; 32],
    pub mlir_text: String,
    pub mlir_bytecode: Vec<u8>,
    pub target_bytes: Vec<u8>,
    pub target_text: Option<String>,
}

/// Central backend compiler trait.
pub trait BackendCompiler {
    fn compile_module(
        &self,
        module: &WireModule,
        target: TargetTriple,
    ) -> Result<CompiledArtifact, MlirError>;
}

/// Default implementation of the AXIOM Universal Multi-Target Backend Compiler.
pub struct AxiomBackendCompiler;

impl Default for AxiomBackendCompiler {
    fn default() -> Self {
        Self
    }
}

impl AxiomBackendCompiler {
    pub fn new() -> Self {
        Self
    }
}

impl BackendCompiler for AxiomBackendCompiler {
    fn compile_module(
        &self,
        module: &WireModule,
        target: TargetTriple,
    ) -> Result<CompiledArtifact, MlirError> {
        let mut extern_stubs: Vec<(usize, axiom_codec::wire::ast::WireDecl)> = Vec::new();
        let mut filtered_decls = Vec::with_capacity(module.decls.len());
        for (idx, decl) in module.decls.iter().enumerate() {
            if let axiom_codec::wire::ast::WireDecl::Func(f) = decl {
                if passes::wire_to_axiom::is_extern_import_body(&f.body) {
                    extern_stubs.push((idx, decl.clone()));
                    continue;
                }
            }
            filtered_decls.push(decl.clone());
        }

        let mut working_module = WireModule {
            hash: module.hash,
            decls: filtered_decls,
        };
        // Ensure Perceus memory passes are applied to defined local functions
        axiom_perceus::pipeline::run_memory_passes(&mut working_module)
            .map_err(|e| MlirError::Memory(e.to_string()))?;

        // Restore external signature declarations in their exact declaration slots
        for (idx, stub_decl) in extern_stubs {
            let insert_pos = idx.min(working_module.decls.len());
            working_module.decls.insert(insert_pos, stub_decl);
        }

        // 1. Lower WireModule to axiom MLIR
        let mut mlir_mod = passes::wire_to_axiom::lower_wire_module(&working_module)?;

        // 2. Perform One-Shot Bufferization (MVS mut and FBIP reuse to in-place memref.store)
        let _buf_report = passes::bufferize::bufferize_module(&mut mlir_mod)?;

        // 3. Lower axiom dialect to standard dialects (func, arith, scf, memref)
        passes::axiom_to_std::lower_to_standard(&mut mlir_mod)?;

        // 4. Emit textual MLIR and .mlirbc bytecode
        let mlir_text = ast::printer::MlirPrinter::print_module(&mlir_mod);
        let mlir_bytecode = bytecode::writer::encode_bytecode(&mlir_mod)?;

        // 5. Emit Target Artifact
        let (target_bytes, target_text) = match target {
            TargetTriple::Wasm32Wasi => targets::wasm::emit_wasm(&mlir_mod)?,
            TargetTriple::X86_64Native => targets::llvm::emit_llvm(&mlir_mod, target)?,
            TargetTriple::Aarch64Native => targets::llvm::emit_llvm(&mlir_mod, target)?,
            TargetTriple::SpirV => targets::gpu::emit_spirv(&mlir_mod)?,
            TargetTriple::NvvmPtx => targets::gpu::emit_ptx(&mlir_mod)?,
            TargetTriple::CirctRtl => targets::circt::emit_circt(&mlir_mod)?,
            TargetTriple::NativeCdylib => targets::native_rust::emit_native_cdylib(&working_module)?,
            TargetTriple::NativeBin => targets::native_rust::emit_native_bin(&working_module)?,
            TargetTriple::CudaSm86Ptx => {
                let ptx = targets::cuda_ptx::compile_cuda_ptx(&working_module)?;
                (ptx.as_bytes().to_vec(), Some(ptx))
            }
        };

        Ok(CompiledArtifact {
            target,
            source_digest: module.hash,
            mlir_text,
            mlir_bytecode,
            target_bytes,
            target_text,
        })
    }
}
