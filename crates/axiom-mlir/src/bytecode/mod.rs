#![forbid(unsafe_code)]

pub mod reader;
pub mod varint;
pub mod writer;

pub use reader::decode_bytecode;
pub use varint::{BytecodeError, VarintCodec};
pub use writer::{
    encode_bytecode, AXIOM_PRODUCER, MLIRBC_MAGIC, MLIRBC_VERSION, SECTION_ATTR_TYPE,
    SECTION_AXIOM_BLAKE3, SECTION_DIALECT, SECTION_IR, SECTION_STRING,
};

/// High-performance, deterministic `.mlirbc` encoder and decoder facade.
pub struct MlirBytecodeCodec;

impl MlirBytecodeCodec {
    pub fn encode(module: &crate::ast::module::MlirModule) -> Result<Vec<u8>, crate::error::MlirError> {
        writer::encode_bytecode(module)
    }

    pub fn decode(bytes: &[u8]) -> Result<crate::ast::module::MlirModule, BytecodeError> {
        reader::decode_bytecode(bytes)
    }
}
