#![forbid(unsafe_code)]

pub mod codec;

pub use codec::{
    decode_binwire, decode_expr, encode_binwire, encode_binwire_v04, encode_binwire_v05,
    encode_expr, wire_module_uses_v04, wire_module_uses_v05, BINWIRE_MAGIC,
    BINWIRE_VERSION_MAJOR, BINWIRE_VERSION_MINOR, BINWIRE_VERSION_MINOR_V04,
    BINWIRE_VERSION_MINOR_V05, HEADER_SIZE, OP_EFFECT,
};
