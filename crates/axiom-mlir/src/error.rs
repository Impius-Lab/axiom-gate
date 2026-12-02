#![forbid(unsafe_code)]

//! Error types for the AXIOM MLIR backend.

use thiserror::Error;

#[derive(Debug, Error)]
pub enum MlirError {
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),

    #[error("Serialization error: {0}")]
    Serialization(#[from] serde_json::Error),

    #[error("Bytecode error: {0}")]
    Bytecode(String),

    #[error("Lowering error: {0}")]
    Lowering(String),

    #[error("Bufferization error: {0}")]
    Bufferization(String),

    #[error("Wasm lowering error: {0}")]
    Wasm(String),

    #[error("LLVM lowering or validation error: {0}")]
    Llvm(String),

    #[error("GPU lowering or validation error: {0}")]
    Gpu(String),

    #[error("CIRCT / RTL lowering error: {0}")]
    Circt(String),

    #[error("Execution error: {0}")]
    Execution(String),

    #[error("Perceus memory error: {0}")]
    Memory(String),
}
