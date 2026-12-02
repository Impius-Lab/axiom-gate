#![forbid(unsafe_code)]

pub mod circt;
pub mod cuda_ptx;
pub mod cuda_tensor_ptx;
pub mod gpu;
pub mod llvm;
pub mod native_rust;
pub(crate) mod native_v70_runtime;
pub mod wasm;
pub(crate) mod wasm_v70_runtime;

pub use circt::{emit_circt, CirctRtlBridge};
pub use cuda_ptx::{compile_cuda_ptx, compile_linked_cuda_ptx};
pub use cuda_tensor_ptx::{
    append_tensor_ptx_kernels, compile_cuda_tensor_ptx_library, TENSOR_PTX_ENTRY_NAMES,
};
pub use gpu::{emit_ptx, emit_spirv, GpuError, NvvmPtxEmitter, SpirvEmitter, SpirvValidationReport};
pub use llvm::{emit_llvm, validate_ssa, LlvmTarget, SsaValidationReport};
pub use native_rust::{
    emit_c_header, emit_native_bin, emit_native_cdylib, emit_python_ctypes_wrapper,
    emit_rust_source, native_bin_extension, native_cdylib_extension,
};
pub use wasm::{emit_wasm, WasmCompiler, WasmModuleArtifact};
