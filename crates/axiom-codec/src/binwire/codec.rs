#![forbid(unsafe_code)]

use crate::diagnostic::{DiagnosticGraph, SourceSpan};
use crate::parser::DEFAULT_MAX_RECURSION_DEPTH;
use crate::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};

pub const BINWIRE_MAGIC: [u8; 4] = [0x41, 0x58, 0x49, 0x4F]; // "AXIO"
pub const BINWIRE_VERSION_MAJOR: u8 = 0x00;
pub const BINWIRE_VERSION_MINOR: u8 = 0x02;
pub const BINWIRE_VERSION_MINOR_V04: u8 = 0x04;
pub const BINWIRE_VERSION_MINOR_V05: u8 = 0x05;
pub const HEADER_SIZE: usize = 40;

// Opcode constants
pub const OP_MODULE: u8 = 0x01;
pub const OP_FUNC: u8 = 0x02;
pub const OP_TYPE: u8 = 0x03;
pub const OP_EFFECT: u8 = 0x04;
pub const OP_MUTUAL: u8 = 0x05;
pub const OP_VAR: u8 = 0x10;
pub const OP_CONST_U64: u8 = 0x11;
pub const OP_CONST_I64: u8 = 0x12;
pub const OP_CONST_F64: u8 = 0x13;
pub const OP_CONST_BOOL: u8 = 0x14;
pub const OP_CONST_UNIT: u8 = 0x15;
pub const OP_LET: u8 = 0x20;
pub const OP_GAMMA: u8 = 0x21;
pub const OP_LET_MUT: u8 = 0x22;
pub const OP_ASSIGN_MUT: u8 = 0x23;
pub const OP_CALL: u8 = 0x30;
pub const OP_REUSE: u8 = 0x40;
pub const OP_DUP: u8 = 0x41;
pub const OP_DROP: u8 = 0x42;
pub const OP_DROP_REUSE: u8 = 0x43;
pub const OP_REG_SCOPE: u8 = 0x44;
pub const OP_REG_ALLOC: u8 = 0x45;
pub const OP_ADD: u8 = 0x60;
pub const OP_SUB: u8 = 0x61;
pub const OP_MUL: u8 = 0x62;
pub const OP_LE: u8 = 0x63;
pub const OP_EQ: u8 = 0x64;
pub const OP_BLOCK: u8 = 0x70;
pub const OP_RET: u8 = 0x71;
pub const OP_FIELD: u8 = 0x72;
pub const OP_FREE_VAR: u8 = 0x73;
pub const OP_STRING: u8 = 0x74;
pub const OP_DIALECT: u8 = 0x75;
pub const OP_DIALECT_ATTRS: u8 = 0x76;

fn wire_expr_uses_v04(e: &WireExpr) -> bool {
    match e {
        WireExpr::Call(name, args) => {
            !crate::wire::ast::split_generic_header(name).1.is_empty()
                || args.iter().any(wire_expr_uses_v04)
        }
        WireExpr::DialectOp { attrs, args, .. } => {
            attrs
                .iter()
                .any(|(k, _)| k == crate::isomorphism::debruijn::TYPE_ARG_ATTR_KEY)
                || args.iter().any(wire_expr_uses_v04)
        }
        WireExpr::Let(a, b)
        | WireExpr::LetMut(a, b)
        | WireExpr::AssignMut(_, a, b)
        | WireExpr::Add(a, b)
        | WireExpr::Sub(a, b)
        | WireExpr::Mul(a, b)
        | WireExpr::Le(a, b)
        | WireExpr::Eq(a, b)
        | WireExpr::Binary(_, a, b) => wire_expr_uses_v04(a) || wire_expr_uses_v04(b),
        WireExpr::Gamma(c, t, e) => {
            wire_expr_uses_v04(c) || wire_expr_uses_v04(t) || wire_expr_uses_v04(e)
        }
        WireExpr::Unary(_, x)
        | WireExpr::Ret(x)
        | WireExpr::FieldAccess(x, _)
        | WireExpr::RegionScope(_, x) => wire_expr_uses_v04(x),
        WireExpr::Block(es) | WireExpr::Reuse(_, _, es) | WireExpr::RegionAlloc(_, _, es) => {
            es.iter().any(wire_expr_uses_v04)
        }
        _ => false,
    }
}

/// Returns `true` when `module` contains parametric generic declarations, generic type signatures,
/// or explicit call/constructor type arguments requiring `BinWire v0.4` (`0x04`).
pub fn wire_module_uses_v04(module: &WireModule) -> bool {
    module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => {
            !crate::wire::ast::split_generic_header(&f.name).1.is_empty()
                || f.params.iter().any(|p| p.contains('<'))
                || f.ret_type.contains('<')
                || f.requires.iter().any(wire_expr_uses_v04)
                || f.ensures.iter().any(wire_expr_uses_v04)
                || wire_expr_uses_v04(&f.body)
        }
        WireDecl::TypeDef { name, fields } => {
            !crate::wire::ast::split_generic_header(name).1.is_empty()
                || fields.iter().any(|(_, t)| t.contains('<'))
        }
        WireDecl::EffectDef { .. } => false,
    })
}

fn wire_expr_uses_v05(e: &WireExpr) -> bool {
    match e {
        WireExpr::Call(name, args) => {
            if crate::v70::is_v70_intrinsic(name) {
                return true;
            }
            let (_, type_args) = crate::wire::ast::split_generic_header(name);
            type_args.iter().any(|ta| crate::v70::type_uses_v70_features(ta))
                || args.iter().any(wire_expr_uses_v05)
        }
        WireExpr::DialectOp { attrs, args, .. } => {
            attrs.iter().any(|(k, v)| {
                k == crate::isomorphism::debruijn::TYPE_ARG_ATTR_KEY
                    && crate::v70::type_uses_v70_features(v)
            }) || args.iter().any(wire_expr_uses_v05)
        }
        WireExpr::RegionAlloc(_, ctor, args) | WireExpr::Reuse(_, ctor, args) => {
            crate::v70::type_uses_v70_features(ctor) || args.iter().any(wire_expr_uses_v05)
        }
        WireExpr::Let(a, b)
        | WireExpr::LetMut(a, b)
        | WireExpr::AssignMut(_, a, b)
        | WireExpr::Add(a, b)
        | WireExpr::Sub(a, b)
        | WireExpr::Mul(a, b)
        | WireExpr::Le(a, b)
        | WireExpr::Eq(a, b)
        | WireExpr::Binary(_, a, b) => wire_expr_uses_v05(a) || wire_expr_uses_v05(b),
        WireExpr::Gamma(c, t, e) => {
            wire_expr_uses_v05(c) || wire_expr_uses_v05(t) || wire_expr_uses_v05(e)
        }
        WireExpr::Unary(_, x)
        | WireExpr::Ret(x)
        | WireExpr::FieldAccess(x, _)
        | WireExpr::RegionScope(_, x) => wire_expr_uses_v05(x),
        WireExpr::Block(es) => es.iter().any(wire_expr_uses_v05),
        _ => false,
    }
}

/// Returns `true` when `module` uses `v7.0` owned collections (`Vec<T>`, `Str`),
/// capability token types (`Cap<"...">`), or any of the 27 `Vec`/`Str`/WASI 0.2 I/O intrinsics,
/// requiring `BinWire v0.5` (`0x05`).
pub fn wire_module_uses_v05(module: &WireModule) -> bool {
    module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => {
            f.params.iter().any(|p| crate::v70::type_uses_v70_features(p))
                || crate::v70::type_uses_v70_features(&f.ret_type)
                || f.requires.iter().any(wire_expr_uses_v05)
                || f.ensures.iter().any(wire_expr_uses_v05)
                || wire_expr_uses_v05(&f.body)
        }
        WireDecl::TypeDef { fields, .. } => fields
            .iter()
            .any(|(_, t)| crate::v70::type_uses_v70_features(t)),
        WireDecl::EffectDef { .. } => false,
    })
}

/// Serializes a WireModule to 40-byte header AXIO BinWire binary format:
/// emits `v0.5` (`0x05`) when `Vec`/`Str`/`Cap`/WASI 0.2 I/O features are present,
/// `v0.4` (`0x04`) when generic parameters/arguments/types are present, and `v0.2` (`0x02`)
/// for purely monomorphic concrete modules so frozen Stage-1/2/3 Wasm self-host emitters stay byte-exact.
pub fn encode_binwire(module: &WireModule) -> Result<Vec<u8>, DiagnosticGraph> {
    let minor = if wire_module_uses_v05(module) {
        BINWIRE_VERSION_MINOR_V05
    } else if wire_module_uses_v04(module) {
        BINWIRE_VERSION_MINOR_V04
    } else {
        BINWIRE_VERSION_MINOR
    };
    encode_binwire_with_minor(module, minor)
}

/// Explicitly serializes any `WireModule` using the `BinWire v0.4` (`0x04`) layout.
pub fn encode_binwire_v04(module: &WireModule) -> Result<Vec<u8>, DiagnosticGraph> {
    encode_binwire_with_minor(module, BINWIRE_VERSION_MINOR_V04)
}

/// Explicitly serializes any `WireModule` using the `BinWire v0.5` (`0x05`) layout.
pub fn encode_binwire_v05(module: &WireModule) -> Result<Vec<u8>, DiagnosticGraph> {
    encode_binwire_with_minor(module, BINWIRE_VERSION_MINOR_V05)
}

fn encode_binwire_with_minor(
    module: &WireModule,
    minor_version: u8,
) -> Result<Vec<u8>, DiagnosticGraph> {
    let mut payload = Vec::new();
    encode_module(module, &mut payload, minor_version);

    let payload_digest = *blake3::hash(&payload).as_bytes();

    let mut buf = Vec::with_capacity(HEADER_SIZE + payload.len());
    // 0..3: Magic
    buf.extend_from_slice(&BINWIRE_MAGIC);
    // 4..5: Version
    buf.push(BINWIRE_VERSION_MAJOR);
    buf.push(minor_version);
    // 6..7: Flags (0)
    buf.extend_from_slice(&0u16.to_le_bytes());
    // 8..39: Payload BLAKE3 Digest
    buf.extend_from_slice(&payload_digest);
    // 40..: Payload
    buf.extend_from_slice(&payload);

    Ok(buf)
}

/// Deserializes a 40-byte header AXIO BinWire binary byte stream
pub fn decode_binwire(bytes: &[u8]) -> Result<WireModule, DiagnosticGraph> {
    let default_span = SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    };

    if bytes.len() < HEADER_SIZE {
        return Err(DiagnosticGraph::error(
            "E0204_TRUNCATED_STREAM",
            format!("BinWire stream too short: {} bytes < 40 bytes header", bytes.len()),
            default_span,
            Some("Ensure input contains a valid 40-byte AXIO header.".into()),
        ));
    }

    // 1. Verify Magic
    if bytes[0..4] != BINWIRE_MAGIC {
        return Err(DiagnosticGraph::error(
            "E0200_INVALID_MAGIC",
            format!("Invalid BinWire magic bytes: {:?}", &bytes[0..4]),
            default_span,
            Some("Binary stream must begin with 'AXIO' (0x41 0x58 0x49 0x4F).".into()),
        ));
    }

    // 2. Verify Version
    if bytes[4] != BINWIRE_VERSION_MAJOR {
        return Err(DiagnosticGraph::error(
            "E0201_UNSUPPORTED_VERSION",
            format!("Unsupported BinWire major version: {}", bytes[4]),
            default_span,
            Some("Supported major version is 0.".into()),
        ));
    }
    let minor_version = bytes[5];
    if minor_version > BINWIRE_VERSION_MINOR_V05 {
        return Err(DiagnosticGraph::error(
            "E0201_UNSUPPORTED_VERSION",
            format!("Unsupported BinWire minor version: {minor_version}"),
            default_span,
            Some(format!(
                "Supported minor versions are up to {BINWIRE_VERSION_MINOR_V05}."
            )),
        ));
    }

    // 3. Verify Payload Checksum
    let expected_digest = &bytes[8..40];
    let payload = &bytes[40..];
    let computed_digest = blake3::hash(payload);

    if expected_digest != computed_digest.as_bytes() {
        return Err(DiagnosticGraph::error(
            "E0202_CHECKSUM_MISMATCH",
            "BLAKE3 payload digest does not match BinWire header checksum",
            default_span,
            Some("Binary stream has been corrupted or truncated.".into()),
        ));
    }

    // 4. Decode payload & reject trailing unconsumed bytes (SWM-053)
    let mut cursor = 0;
    let module = decode_module(payload, &mut cursor, minor_version)?;
    if cursor != payload.len() {
        return Err(DiagnosticGraph::error(
            "E0203_TRAILING_BYTES",
            format!(
                "Trailing unconsumed bytes at end of BinWire payload: consumed {cursor} of {} bytes",
                payload.len()
            ),
            default_span,
            Some("Remove trailing garbage bytes from BinWire payload.".into()),
        ));
    }
    Ok(module)
}

enum EncodedDecl<'a> {
    Single(&'a WireDecl),
    Mutual(Vec<&'a WireDecl>),
}

fn encode_single_decl(d: &WireDecl, buf: &mut Vec<u8>, minor_version: u8) {
    match d {
        WireDecl::Func(f) => {
            buf.push(OP_FUNC);
            if minor_version >= 0x04 {
                let (base_name, type_params) = crate::wire::ast::split_generic_header(&f.name);
                encode_string(base_name, buf);
                buf.extend_from_slice(&(type_params.len() as u32).to_le_bytes());
                for tp in &type_params {
                    encode_string(tp, buf);
                }
            } else {
                encode_string(&f.name, buf);
            }
            buf.extend_from_slice(&(f.params.len() as u32).to_le_bytes());
            for p in &f.params {
                encode_string(p, buf);
            }
            for i in 0..f.params.len() {
                let is_borrow = f.param_borrows.get(i).copied().unwrap_or(false);
                buf.push(if is_borrow { 1 } else { 0 });
            }
            encode_string(&f.ret_type, buf);
            buf.extend_from_slice(&(f.effects.len() as u32).to_le_bytes());
            for eff in &f.effects {
                encode_string(eff, buf);
            }
            buf.extend_from_slice(&(f.requires.len() as u32).to_le_bytes());
            for req in &f.requires {
                encode_expr_versioned(req, buf, minor_version);
            }
            buf.extend_from_slice(&(f.ensures.len() as u32).to_le_bytes());
            for ens in &f.ensures {
                encode_expr_versioned(ens, buf, minor_version);
            }
            encode_expr_versioned(&f.body, buf, minor_version);
        }
        WireDecl::TypeDef { name, fields } => {
            buf.push(OP_TYPE);
            if minor_version >= 0x04 {
                let (base_name, type_params) = crate::wire::ast::split_generic_header(name);
                encode_string(base_name, buf);
                buf.extend_from_slice(&(type_params.len() as u32).to_le_bytes());
                for tp in &type_params {
                    encode_string(tp, buf);
                }
            } else {
                encode_string(name, buf);
            }
            buf.extend_from_slice(&(fields.len() as u32).to_le_bytes());
            for (fname, fty) in fields {
                encode_string(fname, buf);
                encode_string(fty, buf);
            }
        }
        WireDecl::EffectDef { name, ops } => {
            buf.push(OP_EFFECT);
            encode_string(name, buf);
            buf.extend_from_slice(&(ops.len() as u32).to_le_bytes());
            for (op_name, op_sig) in ops {
                encode_string(op_name, buf);
                encode_string(op_sig, buf);
            }
        }
    }
}

fn encode_module(m: &WireModule, buf: &mut Vec<u8>, minor_version: u8) {
    let mut records: Vec<EncodedDecl<'_>> = Vec::with_capacity(m.decls.len());
    let mut consumed = vec![false; m.decls.len()];

    for i in 0..m.decls.len() {
        if consumed[i] {
            continue;
        }
        if let WireDecl::EffectDef { name, ops } = &m.decls[i] {
            if name.starts_with(crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX) {
                let mut tentative = consumed.clone();
                tentative[i] = true;
                let mut members = Vec::with_capacity(ops.len());
                let mut all_found = true;
                for (expected_kind, expected_name) in ops {
                    if let Some(found_idx) = ((i + 1)..m.decls.len()).chain(0..i).find(|&k| {
                        !tentative[k]
                            && crate::isomorphism::debruijn::wire_decl_kind(&m.decls[k])
                                == expected_kind.as_str()
                            && m.decls[k].name() == expected_name.as_str()
                    }) {
                        tentative[found_idx] = true;
                        members.push(&m.decls[found_idx]);
                    } else {
                        all_found = false;
                        break;
                    }
                }
                if all_found {
                    consumed = tentative;
                    records.push(EncodedDecl::Mutual(members));
                    continue;
                }
            }
        }
        consumed[i] = true;
        records.push(EncodedDecl::Single(&m.decls[i]));
    }

    buf.push(OP_MODULE);
    buf.extend_from_slice(&(records.len() as u32).to_le_bytes());
    for rec in records {
        match rec {
            EncodedDecl::Single(d) => encode_single_decl(d, buf, minor_version),
            EncodedDecl::Mutual(members) => {
                buf.push(OP_MUTUAL);
                buf.extend_from_slice(&(members.len() as u32).to_le_bytes());
                for d in members {
                    encode_single_decl(d, buf, minor_version);
                }
            }
        }
    }
}

#[inline]
fn safe_capacity(requested: usize, payload: &[u8], cursor: usize) -> usize {
    let remaining = payload.len().saturating_sub(cursor);
    requested.min(remaining)
}

fn decode_decl_into(
    payload: &[u8],
    cursor: &mut usize,
    minor_version: u8,
    decls: &mut Vec<WireDecl>,
    mutual_group_idx: &mut usize,
    depth: usize,
) -> Result<(), DiagnosticGraph> {
    let span = SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    };
    if depth > DEFAULT_MAX_RECURSION_DEPTH {
        return Err(DiagnosticGraph::error(
            "E0103_RECURSION_LIMIT_EXCEEDED",
            format!(
                "Maximum BinWire declaration recursion depth ({DEFAULT_MAX_RECURSION_DEPTH}) exceeded"
            ),
            span,
            Some("Simplify nested mutual blocks.".into()),
        ));
    }

    let op = read_u8(payload, cursor)?;
    match op {
        OP_FUNC => {
            let base_name = decode_string(payload, cursor)?;
            let name = if minor_version >= 0x04 {
                let tp_count = read_u32_le(payload, cursor)? as usize;
                let mut tparams = Vec::with_capacity(safe_capacity(tp_count, payload, *cursor));
                for _ in 0..tp_count {
                    tparams.push(decode_string(payload, cursor)?);
                }
                crate::wire::ast::format_generic_header(&base_name, &tparams)
            } else {
                base_name
            };
            let param_count = read_u32_le(payload, cursor)? as usize;
            let mut params = Vec::with_capacity(safe_capacity(param_count, payload, *cursor));
            for _ in 0..param_count {
                params.push(decode_string(payload, cursor)?);
            }

            let param_borrows = if minor_version >= 0x02 {
                let mut borrows = Vec::with_capacity(safe_capacity(param_count, payload, *cursor));
                for _ in 0..param_count {
                    borrows.push(read_u8(payload, cursor)? != 0);
                }
                borrows
            } else {
                vec![false; param_count]
            };

            let ret_type = decode_string(payload, cursor)?;
            let eff_count = read_u32_le(payload, cursor)? as usize;
            let mut effects = Vec::with_capacity(safe_capacity(eff_count, payload, *cursor));
            for _ in 0..eff_count {
                effects.push(decode_string(payload, cursor)?);
            }

            let (requires, ensures) = if minor_version >= 0x02 {
                let req_count = read_u32_le(payload, cursor)? as usize;
                let mut reqs = Vec::with_capacity(safe_capacity(req_count, payload, *cursor));
                for _ in 0..req_count {
                    reqs.push(decode_expr_with_depth(payload, cursor, minor_version, 0)?);
                }
                let ens_count = read_u32_le(payload, cursor)? as usize;
                let mut enss = Vec::with_capacity(safe_capacity(ens_count, payload, *cursor));
                for _ in 0..ens_count {
                    enss.push(decode_expr_with_depth(payload, cursor, minor_version, 0)?);
                }
                (reqs, enss)
            } else {
                (Vec::new(), Vec::new())
            };

            let body = decode_expr_with_depth(payload, cursor, minor_version, 0)?;
            decls.push(WireDecl::Func(WireFunc {
                name,
                params,
                param_borrows,
                ret_type,
                effects,
                requires,
                ensures,
                body,
            }));
        }
        OP_TYPE => {
            let base_name = decode_string(payload, cursor)?;
            let name = if minor_version >= 0x04 {
                let tp_count = read_u32_le(payload, cursor)? as usize;
                let mut tparams = Vec::with_capacity(safe_capacity(tp_count, payload, *cursor));
                for _ in 0..tp_count {
                    tparams.push(decode_string(payload, cursor)?);
                }
                crate::wire::ast::format_generic_header(&base_name, &tparams)
            } else {
                base_name
            };
            let f_count = read_u32_le(payload, cursor)? as usize;
            let mut fields = Vec::with_capacity(safe_capacity(f_count, payload, *cursor));
            for _ in 0..f_count {
                let fname = decode_string(payload, cursor)?;
                let fty = decode_string(payload, cursor)?;
                fields.push((fname, fty));
            }
            decls.push(WireDecl::TypeDef { name, fields });
        }
        OP_EFFECT => {
            let name = decode_string(payload, cursor)?;
            let op_count = read_u32_le(payload, cursor)? as usize;
            let mut ops = Vec::with_capacity(safe_capacity(op_count, payload, *cursor));
            for _ in 0..op_count {
                let op_name = decode_string(payload, cursor)?;
                let op_sig = decode_string(payload, cursor)?;
                ops.push((op_name, op_sig));
            }
            decls.push(WireDecl::EffectDef { name, ops });
        }
        OP_MUTUAL => {
            let m_count = read_u32_le(payload, cursor)? as usize;
            let mut raw_members = Vec::with_capacity(safe_capacity(m_count, payload, *cursor));
            for _ in 0..m_count {
                decode_decl_into(
                    payload,
                    cursor,
                    minor_version,
                    &mut raw_members,
                    mutual_group_idx,
                    depth + 1,
                )?;
            }
            let members: Vec<WireDecl> = raw_members
                .into_iter()
                .filter(|sd| {
                    !matches!(
                        sd,
                        WireDecl::EffectDef { name, .. }
                            if name.starts_with(crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX)
                    )
                })
                .collect();
            let ops: Vec<(String, String)> = members
                .iter()
                .map(|wd| {
                    (
                        crate::isomorphism::debruijn::wire_decl_kind(wd).to_string(),
                        wd.name().to_string(),
                    )
                })
                .collect();
            let group_id = *mutual_group_idx;
            *mutual_group_idx += 1;
            decls.push(WireDecl::EffectDef {
                name: format!(
                    "{}{group_id}",
                    crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX
                ),
                ops,
            });
            decls.extend(members);
        }
        other => {
            return Err(DiagnosticGraph::error(
                "E0203_MALFORMED_OPCODE",
                format!("Unexpected declaration opcode 0x{other:02x}"),
                span,
                None,
            ));
        }
    }
    Ok(())
}

fn decode_module(
    payload: &[u8],
    cursor: &mut usize,
    minor_version: u8,
) -> Result<WireModule, DiagnosticGraph> {
    let span = SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    };
    if read_u8(payload, cursor)? != OP_MODULE {
        return Err(DiagnosticGraph::error(
            "E0203_MALFORMED_OPCODE",
            "Expected OP_MODULE at root of BinWire payload",
            span,
            None,
        ));
    }

    let decl_count = read_u32_le(payload, cursor)? as usize;
    let mut decls = Vec::with_capacity(safe_capacity(decl_count, payload, *cursor));
    let mut mutual_group_idx = 0usize;

    for _ in 0..decl_count {
        decode_decl_into(
            payload,
            cursor,
            minor_version,
            &mut decls,
            &mut mutual_group_idx,
            0,
        )?;
    }

    let json_bytes = serde_json::to_vec(&decls).unwrap_or_default();
    let hash = *blake3::hash(&json_bytes).as_bytes();

    Ok(WireModule { hash, decls })
}

pub fn encode_expr(e: &WireExpr, buf: &mut Vec<u8>) {
    encode_expr_versioned(e, buf, BINWIRE_VERSION_MINOR)
}

fn encode_expr_versioned(e: &WireExpr, buf: &mut Vec<u8>, minor_version: u8) {
    match e {
        WireExpr::Var(idx) => {
            buf.push(OP_VAR);
            buf.extend_from_slice(&idx.to_le_bytes());
        }
        WireExpr::FreeVar(name) => {
            buf.push(OP_FREE_VAR);
            encode_string(name, buf);
        }
        WireExpr::ConstU64(n) => {
            buf.push(OP_CONST_U64);
            buf.extend_from_slice(&n.to_le_bytes());
        }
        WireExpr::ConstI64(n) => {
            buf.push(OP_CONST_I64);
            buf.extend_from_slice(&n.to_le_bytes());
        }
        WireExpr::ConstF64(b) => {
            buf.push(OP_CONST_F64);
            buf.extend_from_slice(&b.to_le_bytes());
        }
        WireExpr::ConstBool(b) => {
            buf.push(OP_CONST_BOOL);
            buf.push(if *b { 1 } else { 0 });
        }
        WireExpr::ConstUnit => {
            buf.push(OP_CONST_UNIT);
        }
        WireExpr::StringLit(s) => {
            buf.push(OP_STRING);
            encode_string(s, buf);
        }
        WireExpr::Let(val, body) => {
            buf.push(OP_LET);
            encode_expr_versioned(val, buf, minor_version);
            encode_expr_versioned(body, buf, minor_version);
        }
        WireExpr::Gamma(cond, then_b, else_b) => {
            buf.push(OP_GAMMA);
            encode_expr_versioned(cond, buf, minor_version);
            encode_expr_versioned(then_b, buf, minor_version);
            encode_expr_versioned(else_b, buf, minor_version);
        }
        WireExpr::Call(name, args) => {
            buf.push(OP_CALL);
            if minor_version >= 0x04 {
                let (base_name, type_args) = crate::wire::ast::split_generic_header(name);
                encode_string(base_name, buf);
                buf.extend_from_slice(&(type_args.len() as u32).to_le_bytes());
                for ta in &type_args {
                    encode_string(ta, buf);
                }
            } else {
                encode_string(name, buf);
            }
            buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for a in args {
                encode_expr_versioned(a, buf, minor_version);
            }
        }
        WireExpr::Add(l, r) => {
            buf.push(OP_ADD);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Sub(l, r) => {
            buf.push(OP_SUB);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Mul(l, r) => {
            buf.push(OP_MUL);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Le(l, r) => {
            buf.push(OP_LE);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Eq(l, r) => {
            buf.push(OP_EQ);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Block(exprs) => {
            buf.push(OP_BLOCK);
            buf.extend_from_slice(&(exprs.len() as u32).to_le_bytes());
            for ex in exprs {
                encode_expr_versioned(ex, buf, minor_version);
            }
        }
        WireExpr::Ret(ex) => {
            buf.push(OP_RET);
            encode_expr_versioned(ex, buf, minor_version);
        }
        WireExpr::FieldAccess(target, f) => {
            buf.push(OP_FIELD);
            encode_expr_versioned(target, buf, minor_version);
            encode_string(f, buf);
        }
        WireExpr::DropReuse(idx) => {
            buf.push(OP_DROP_REUSE);
            buf.extend_from_slice(&idx.to_le_bytes());
        }
        WireExpr::Reuse(idx, ctor, args) => {
            buf.push(OP_REUSE);
            buf.extend_from_slice(&idx.to_le_bytes());
            encode_string(ctor, buf);
            buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for a in args {
                encode_expr_versioned(a, buf, minor_version);
            }
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if attrs.is_empty() {
                buf.push(OP_DIALECT);
                encode_string(dialect, buf);
                encode_string(op, buf);
                buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
                for a in args {
                    encode_expr_versioned(a, buf, minor_version);
                }
            } else {
                buf.push(OP_DIALECT_ATTRS);
                encode_string(dialect, buf);
                encode_string(op, buf);
                buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
                for a in args {
                    encode_expr_versioned(a, buf, minor_version);
                }
                buf.extend_from_slice(&(attrs.len() as u32).to_le_bytes());
                for (k, v) in attrs {
                    encode_string(k, buf);
                    encode_string(v, buf);
                }
            }
        }
        WireExpr::Binary(op, l, r) => {
            buf.push(0x6E);
            encode_string(op, buf);
            encode_expr_versioned(l, buf, minor_version);
            encode_expr_versioned(r, buf, minor_version);
        }
        WireExpr::Unary(op, e) => {
            buf.push(0x6F);
            encode_string(op, buf);
            encode_expr_versioned(e, buf, minor_version);
        }
        WireExpr::Dup(idx) => {
            buf.push(OP_DUP);
            buf.extend_from_slice(&idx.to_le_bytes());
        }
        WireExpr::Drop(idx) => {
            buf.push(OP_DROP);
            buf.extend_from_slice(&idx.to_le_bytes());
        }
        WireExpr::RegionScope(region, body) => {
            buf.push(OP_REG_SCOPE);
            encode_string(region, buf);
            encode_expr_versioned(body, buf, minor_version);
        }
        WireExpr::RegionAlloc(region, ctor, args) => {
            buf.push(OP_REG_ALLOC);
            encode_string(region, buf);
            encode_string(ctor, buf);
            buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for a in args {
                encode_expr_versioned(a, buf, minor_version);
            }
        }
        WireExpr::LetMut(val, body) => {
            buf.push(OP_LET_MUT);
            encode_expr_versioned(val, buf, minor_version);
            encode_expr_versioned(body, buf, minor_version);
        }
        WireExpr::AssignMut(idx, val, body) => {
            buf.push(OP_ASSIGN_MUT);
            buf.extend_from_slice(&idx.to_le_bytes());
            encode_expr_versioned(val, buf, minor_version);
            encode_expr_versioned(body, buf, minor_version);
        }
    }
}

pub fn decode_expr(payload: &[u8], cursor: &mut usize) -> Result<WireExpr, DiagnosticGraph> {
    decode_expr_with_depth(payload, cursor, BINWIRE_VERSION_MINOR, 0)
}

fn decode_expr_with_depth(
    payload: &[u8],
    cursor: &mut usize,
    minor_version: u8,
    depth: usize,
) -> Result<WireExpr, DiagnosticGraph> {
    let span = SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    };
    if depth > DEFAULT_MAX_RECURSION_DEPTH {
        return Err(DiagnosticGraph::error(
            "E0103_RECURSION_LIMIT_EXCEEDED",
            format!(
                "Maximum BinWire expression recursion depth ({DEFAULT_MAX_RECURSION_DEPTH}) exceeded"
            ),
            span,
            Some("Simplify deeply nested expressions in BinWire payload.".into()),
        ));
    }

    let op = read_u8(payload, cursor)?;
    match op {
        OP_VAR => {
            let idx = read_u32_le(payload, cursor)?;
            Ok(WireExpr::Var(idx))
        }
        OP_FREE_VAR => {
            let name = decode_string(payload, cursor)?;
            Ok(WireExpr::FreeVar(name))
        }
        OP_CONST_U64 => {
            let n = read_u64_le(payload, cursor)?;
            Ok(WireExpr::ConstU64(n))
        }
        OP_CONST_I64 => {
            let n = read_u64_le(payload, cursor)? as i64;
            Ok(WireExpr::ConstI64(n))
        }
        OP_CONST_F64 => {
            let b = read_u64_le(payload, cursor)?;
            Ok(WireExpr::ConstF64(b))
        }
        OP_CONST_BOOL => {
            let b = read_u8(payload, cursor)? != 0;
            Ok(WireExpr::ConstBool(b))
        }
        OP_CONST_UNIT => Ok(WireExpr::ConstUnit),
        OP_STRING => {
            let s = decode_string(payload, cursor)?;
            Ok(WireExpr::StringLit(s))
        }
        OP_LET => {
            let val = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let body = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Let(Box::new(val), Box::new(body)))
        }
        OP_GAMMA => {
            let cond = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let then_b = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let else_b = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Gamma(
                Box::new(cond),
                Box::new(then_b),
                Box::new(else_b),
            ))
        }
        OP_CALL => {
            let base_name = decode_string(payload, cursor)?;
            let name = if minor_version >= 0x04 {
                let ta_count = read_u32_le(payload, cursor)? as usize;
                let mut targs = Vec::with_capacity(safe_capacity(ta_count, payload, *cursor));
                for _ in 0..ta_count {
                    targs.push(decode_string(payload, cursor)?);
                }
                crate::wire::ast::format_generic_header(&base_name, &targs)
            } else {
                base_name
            };
            let count = read_u32_le(payload, cursor)? as usize;
            let mut args = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                args.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            Ok(WireExpr::Call(name, args))
        }
        OP_ADD => {
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Add(Box::new(l), Box::new(r)))
        }
        OP_SUB => {
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Sub(Box::new(l), Box::new(r)))
        }
        OP_MUL => {
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Mul(Box::new(l), Box::new(r)))
        }
        OP_LE => {
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Le(Box::new(l), Box::new(r)))
        }
        OP_EQ => {
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Eq(Box::new(l), Box::new(r)))
        }
        OP_BLOCK => {
            let count = read_u32_le(payload, cursor)? as usize;
            let mut exprs = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                exprs.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            Ok(WireExpr::Block(exprs))
        }
        OP_RET => {
            let ex = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Ret(Box::new(ex)))
        }
        OP_FIELD => {
            let target = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let f = decode_string(payload, cursor)?;
            Ok(WireExpr::FieldAccess(Box::new(target), f))
        }
        OP_DROP_REUSE => {
            let idx = read_u32_le(payload, cursor)?;
            Ok(WireExpr::DropReuse(idx))
        }
        OP_REUSE => {
            let idx = read_u32_le(payload, cursor)?;
            let ctor = decode_string(payload, cursor)?;
            let count = read_u32_le(payload, cursor)? as usize;
            let mut args = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                args.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            Ok(WireExpr::Reuse(idx, ctor, args))
        }
        OP_DIALECT => {
            let dialect = decode_string(payload, cursor)?;
            let op = decode_string(payload, cursor)?;
            let count = read_u32_le(payload, cursor)? as usize;
            let mut args = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                args.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            Ok(WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs: vec![],
            })
        }
        OP_DIALECT_ATTRS => {
            let dialect = decode_string(payload, cursor)?;
            let op = decode_string(payload, cursor)?;
            let count = read_u32_le(payload, cursor)? as usize;
            let mut args = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                args.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            let attr_count = read_u32_le(payload, cursor)? as usize;
            let mut attrs = Vec::with_capacity(safe_capacity(attr_count, payload, *cursor));
            for _ in 0..attr_count {
                let k = decode_string(payload, cursor)?;
                let v = decode_string(payload, cursor)?;
                attrs.push((k, v));
            }
            Ok(WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            })
        }
        0x6E => {
            let op = decode_string(payload, cursor)?;
            let l = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let r = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Binary(op, Box::new(l), Box::new(r)))
        }
        0x6F => {
            let op = decode_string(payload, cursor)?;
            let e = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::Unary(op, Box::new(e)))
        }
        OP_DUP => {
            let idx = read_u32_le(payload, cursor)?;
            Ok(WireExpr::Dup(idx))
        }
        OP_DROP => {
            let idx = read_u32_le(payload, cursor)?;
            Ok(WireExpr::Drop(idx))
        }
        OP_REG_SCOPE => {
            let region = decode_string(payload, cursor)?;
            let body = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::RegionScope(region, Box::new(body)))
        }
        OP_REG_ALLOC => {
            let region = decode_string(payload, cursor)?;
            let ctor = decode_string(payload, cursor)?;
            let count = read_u32_le(payload, cursor)? as usize;
            let mut args = Vec::with_capacity(safe_capacity(count, payload, *cursor));
            for _ in 0..count {
                args.push(decode_expr_with_depth(
                    payload,
                    cursor,
                    minor_version,
                    depth + 1,
                )?);
            }
            Ok(WireExpr::RegionAlloc(region, ctor, args))
        }
        OP_LET_MUT => {
            let val = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let body = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::LetMut(Box::new(val), Box::new(body)))
        }
        OP_ASSIGN_MUT => {
            let idx = read_u32_le(payload, cursor)?;
            let val = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            let body = decode_expr_with_depth(payload, cursor, minor_version, depth + 1)?;
            Ok(WireExpr::AssignMut(idx, Box::new(val), Box::new(body)))
        }
        other => Err(DiagnosticGraph::error(
            "E0203_MALFORMED_OPCODE",
            format!("Unknown opcode 0x{other:02x}"),
            span,
            None,
        )),
    }
}

fn encode_string(s: &str, buf: &mut Vec<u8>) {
    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

fn decode_string(payload: &[u8], cursor: &mut usize) -> Result<String, DiagnosticGraph> {
    let len = read_u32_le(payload, cursor)? as usize;
    let end = cursor
        .checked_add(len)
        .filter(|&end| end <= payload.len())
        .ok_or_else(|| {
            DiagnosticGraph::error(
                "E0204_TRUNCATED_STREAM",
                "Unexpected end of string in BinWire",
                SourceSpan {
                    start_line: 1,
                    start_col: 1,
                    end_line: 1,
                    end_col: 1,
                },
                None,
            )
        })?;
    let s = std::str::from_utf8(&payload[*cursor..end]).map_err(|e| {
        DiagnosticGraph::error(
            "E0203_MALFORMED_OPCODE",
            format!("Invalid UTF-8 in BinWire string: {e}"),
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            None,
        )
    })?;
    *cursor = end;
    Ok(s.to_string())
}

fn read_u8(payload: &[u8], cursor: &mut usize) -> Result<u8, DiagnosticGraph> {
    if *cursor >= payload.len() {
        return Err(DiagnosticGraph::error(
            "E0204_TRUNCATED_STREAM",
            "Unexpected end of BinWire opcode stream",
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            None,
        ));
    }
    let val = payload[*cursor];
    *cursor += 1;
    Ok(val)
}

fn read_u32_le(payload: &[u8], cursor: &mut usize) -> Result<u32, DiagnosticGraph> {
    let end = cursor
        .checked_add(4)
        .filter(|&end| end <= payload.len())
        .ok_or_else(|| {
            DiagnosticGraph::error(
                "E0204_TRUNCATED_STREAM",
                "Unexpected end of BinWire u32",
                SourceSpan {
                    start_line: 1,
                    start_col: 1,
                    end_line: 1,
                    end_col: 1,
                },
                None,
            )
        })?;
    let mut bytes = [0u8; 4];
    bytes.copy_from_slice(&payload[*cursor..end]);
    *cursor = end;
    Ok(u32::from_le_bytes(bytes))
}

fn read_u64_le(payload: &[u8], cursor: &mut usize) -> Result<u64, DiagnosticGraph> {
    let end = cursor
        .checked_add(8)
        .filter(|&end| end <= payload.len())
        .ok_or_else(|| {
            DiagnosticGraph::error(
                "E0204_TRUNCATED_STREAM",
                "Unexpected end of BinWire u64",
                SourceSpan {
                    start_line: 1,
                    start_col: 1,
                    end_line: 1,
                    end_col: 1,
                },
                None,
            )
        })?;
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&payload[*cursor..end]);
    *cursor = end;
    Ok(u64::from_le_bytes(bytes))
}
