#![forbid(unsafe_code)]

use super::varint::VarintCodec;
use crate::ast::module::MlirModule;
use std::collections::HashMap;

/// MLIR Bytecode Magic Header: `ML\xefR` (0x4D, 0x4C, 0xEF, 0x52)
pub const MLIRBC_MAGIC: [u8; 4] = [0x4D, 0x4C, 0xEF, 0x52];
pub const MLIRBC_VERSION: u64 = 1;
pub const AXIOM_PRODUCER: &str = "AXIOM-mlir v0.3.0";

/// Bytecode Section Identifiers matching the MLIR Bytecode Specification
pub const SECTION_STRING: u64 = 0;
pub const SECTION_DIALECT: u64 = 1;
pub const SECTION_ATTR_TYPE: u64 = 2;
pub const SECTION_IR: u64 = 4;
pub const SECTION_AXIOM_BLAKE3: u64 = 0x7F;

pub fn emit_section(sec_id: u64, sec_data: &[u8], out: &mut Vec<u8>) {
    VarintCodec::encode_u64(sec_id, out);
    VarintCodec::encode_u64(sec_data.len() as u64, out);
    out.extend_from_slice(sec_data);
}

/// Encodes an `MlirModule` into bitwise-deterministic `.mlirbc` binary bytes.
pub fn encode_bytecode(module: &MlirModule) -> Result<Vec<u8>, crate::error::MlirError> {
    let mut bytes = Vec::new();

    // 1. Header: Magic, Version, Producer
    bytes.extend_from_slice(&MLIRBC_MAGIC);
    VarintCodec::encode_u64(MLIRBC_VERSION, &mut bytes);
    VarintCodec::encode_u64(AXIOM_PRODUCER.len() as u64, &mut bytes);
    bytes.extend_from_slice(AXIOM_PRODUCER.as_bytes());

    // 2. Pool Strings
    let mut string_pool = Vec::new();
    let mut string_map = HashMap::new();
    let mut intern_str = |s: &str| -> u64 {
        if let Some(&idx) = string_map.get(s) {
            idx
        } else {
            let idx = string_pool.len() as u64;
            string_pool.push(s.to_string());
            string_map.insert(s.to_string(), idx);
            idx
        }
    };

    intern_str(&module.name);
    for (k, _) in &module.attributes {
        intern_str(k);
    }

    // Section 0: String Section
    let mut str_sec = Vec::new();
    VarintCodec::encode_u64(string_pool.len() as u64, &mut str_sec);
    for s in &string_pool {
        VarintCodec::encode_u64(s.len() as u64, &mut str_sec);
        str_sec.extend_from_slice(s.as_bytes());
    }
    emit_section(SECTION_STRING, &str_sec, &mut bytes);

    // Section 4: IR Section
    let ir_json = serde_json::to_vec(module)
        .map_err(crate::error::MlirError::Serialization)?;
    let mut ir_sec = Vec::new();
    VarintCodec::encode_u64(ir_json.len() as u64, &mut ir_sec);
    ir_sec.extend_from_slice(&ir_json);
    emit_section(SECTION_IR, &ir_sec, &mut bytes);

    // Section 0x7F: Cryptographic BLAKE3 Tamper Verification Footer
    let digest = blake3::hash(&bytes);
    emit_section(SECTION_AXIOM_BLAKE3, digest.as_bytes(), &mut bytes);

    Ok(bytes)
}
