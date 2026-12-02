#![forbid(unsafe_code)]

use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum BytecodeError {
    #[error("Invalid MLIR bytecode magic header: expected {0:?}, found {1:?}")]
    InvalidMagic([u8; 4], [u8; 4]),

    #[error("Unsupported bytecode version: {0}")]
    UnsupportedVersion(u64),

    #[error("Truncated bytecode stream: expected more bytes")]
    TruncatedStream,

    #[error("Corrupt varint encoding")]
    CorruptVarint,

    #[error("BLAKE3 checksum mismatch: expected {expected}, calculated {calculated}")]
    ChecksumMismatch {
        expected: String,
        calculated: String,
    },

    #[error("Deserialization error: {0}")]
    DecodeError(String),
}

/// Pure Safe-Rust LEB128 Encoding and Decoding Primitives
pub struct VarintCodec;

impl VarintCodec {
    pub fn encode_u64(mut val: u64, buf: &mut Vec<u8>) {
        while val >= 0x80 {
            buf.push(((val & 0x7F) as u8) | 0x80);
            val >>= 7;
        }
        buf.push((val & 0x7F) as u8);
    }

    pub fn decode_u64(cursor: &mut &[u8]) -> Result<u64, BytecodeError> {
        let mut result = 0u64;
        let mut shift = 0;
        loop {
            if cursor.is_empty() {
                return Err(BytecodeError::TruncatedStream);
            }
            let byte = cursor[0];
            *cursor = &cursor[1..];
            if shift >= 64 || (shift == 63 && byte > 0x01) {
                return Err(BytecodeError::CorruptVarint);
            }
            result |= ((byte & 0x7F) as u64) << shift;
            if (byte & 0x80) == 0 {
                return Ok(result);
            }
            shift += 7;
        }
    }

    pub fn encode_i64(val: i64, buf: &mut Vec<u8>) {
        let encoded = ((val << 1) ^ (val >> 63)) as u64;
        Self::encode_u64(encoded, buf);
    }

    pub fn decode_i64(cursor: &mut &[u8]) -> Result<i64, BytecodeError> {
        let n = Self::decode_u64(cursor)?;
        Ok(((n >> 1) as i64) ^ -((n & 1) as i64))
    }
}
