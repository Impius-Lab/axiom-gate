#![forbid(unsafe_code)]

use super::varint::{BytecodeError, VarintCodec};
use super::writer::{MLIRBC_MAGIC, MLIRBC_VERSION, SECTION_AXIOM_BLAKE3, SECTION_IR};
use crate::ast::module::MlirModule;

/// Decodes `.mlirbc` binary bytes back into `MlirModule` with cryptographic BLAKE3 tamper verification.
pub fn decode_bytecode(mut bytes: &[u8]) -> Result<MlirModule, BytecodeError> {
    let original_bytes = bytes;
    if bytes.len() < 4 {
        return Err(BytecodeError::TruncatedStream);
    }

    let magic: [u8; 4] = bytes[0..4]
        .try_into()
        .map_err(|_| BytecodeError::TruncatedStream)?;
    if magic != MLIRBC_MAGIC {
        return Err(BytecodeError::InvalidMagic(MLIRBC_MAGIC, magic));
    }
    bytes = &bytes[4..];

    let version = VarintCodec::decode_u64(&mut bytes)?;
    if version != MLIRBC_VERSION {
        return Err(BytecodeError::UnsupportedVersion(version));
    }

    let prod_len_u64 = VarintCodec::decode_u64(&mut bytes)?;
    let prod_len = usize::try_from(prod_len_u64).map_err(|_| BytecodeError::TruncatedStream)?;
    if bytes.len() < prod_len {
        return Err(BytecodeError::TruncatedStream);
    }
    let _producer = std::str::from_utf8(&bytes[..prod_len])
        .map_err(|e| BytecodeError::DecodeError(e.to_string()))?;
    bytes = &bytes[prod_len..];

    let mut ir_section_slice: Option<&[u8]> = None;
    let mut blake3_verified = false;

    // Stage 1: Zero-allocation section framing & trailing 34-byte BLAKE3 MAC authentication.
    // `serde_json` is NEVER invoked until cryptographic integrity over `&original_bytes[..len-34]` succeeds.
    while !bytes.is_empty() {
        let section_start = original_bytes.len() - bytes.len();
        let sec_id = VarintCodec::decode_u64(&mut bytes)?;
        let sec_len_u64 = VarintCodec::decode_u64(&mut bytes)?;
        let sec_len = usize::try_from(sec_len_u64).map_err(|_| BytecodeError::TruncatedStream)?;

        if bytes.len() < sec_len {
            return Err(BytecodeError::TruncatedStream);
        }
        let sec_data = &bytes[..sec_len];
        bytes = &bytes[sec_len..];

        match sec_id {
            SECTION_IR => {
                if ir_section_slice.is_some() {
                    return Err(BytecodeError::DecodeError(
                        "Duplicate SECTION_IR in bytecode stream".into(),
                    ));
                }
                ir_section_slice = Some(sec_data);
            }
            SECTION_AXIOM_BLAKE3 => {
                if !bytes.is_empty() {
                    return Err(BytecodeError::DecodeError(
                        "Trailing unauthenticated bytes after BLAKE3 integrity footer".into(),
                    ));
                }
                if sec_data.len() != 32 {
                    return Err(BytecodeError::DecodeError(
                        "Invalid cryptographic BLAKE3 footer length".into(),
                    ));
                }
                if original_bytes.len() < 34
                    || section_start != original_bytes.len() - 34
                    || original_bytes[section_start..section_start + 2]
                        != [SECTION_AXIOM_BLAKE3 as u8, 0x20]
                {
                    return Err(BytecodeError::DecodeError(
                        "Non-canonical cryptographic BLAKE3 footer framing".into(),
                    ));
                }
                let stream_before_footer = &original_bytes[..original_bytes.len() - 34];
                let calculated = blake3::hash(stream_before_footer);
                if calculated.as_bytes() != sec_data {
                    let expected = sec_data.iter().map(|b| format!("{b:02x}")).collect::<String>();
                    let calculated_str = calculated.to_hex().to_string();
                    return Err(BytecodeError::ChecksumMismatch {
                        expected,
                        calculated: calculated_str,
                    });
                }
                blake3_verified = true;
            }
            _ => {}
        }
    }

    if !blake3_verified {
        return Err(BytecodeError::DecodeError(
            "Missing cryptographic BLAKE3 integrity footer".into(),
        ));
    }

    // Stage 2: Authenticated IR deserialization
    let sec_data =
        ir_section_slice.ok_or_else(|| BytecodeError::DecodeError("Missing IR section".into()))?;
    let mut cursor = sec_data;
    let payload_len_u64 = VarintCodec::decode_u64(&mut cursor)?;
    let payload_len =
        usize::try_from(payload_len_u64).map_err(|_| BytecodeError::TruncatedStream)?;
    if cursor.len() < payload_len {
        return Err(BytecodeError::TruncatedStream);
    }
    if cursor.len() != payload_len {
        return Err(BytecodeError::DecodeError(
            "Trailing unparsed bytes inside SECTION_IR".into(),
        ));
    }
    serde_json::from_slice(&cursor[..payload_len])
        .map_err(|e| BytecodeError::DecodeError(e.to_string()))
}
