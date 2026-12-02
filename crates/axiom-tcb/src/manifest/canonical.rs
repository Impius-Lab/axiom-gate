#![forbid(unsafe_code)]

use crate::TcbError;

/// Serializes a JSON value into RFC-8785 Canonical JSON bytes
pub fn canonicalize_json(val: &serde_json::Value) -> Result<Vec<u8>, TcbError> {
    let mut buf = Vec::with_capacity(512);
    write_canonical(val, &mut buf)?;
    Ok(buf)
}

fn write_canonical(val: &serde_json::Value, buf: &mut Vec<u8>) -> Result<(), TcbError> {
    match val {
        serde_json::Value::Null => buf.extend_from_slice(b"null"),
        serde_json::Value::Bool(b) => buf.extend_from_slice(if *b { b"true" } else { b"false" }),
        serde_json::Value::Number(n) => write_canonical_number(n, buf)?,
        serde_json::Value::String(s) => write_canonical_string(s, buf),
        serde_json::Value::Array(arr) => {
            buf.push(b'[');
            for (i, elem) in arr.iter().enumerate() {
                if i > 0 {
                    buf.push(b',');
                }
                write_canonical(elem, buf)?;
            }
            buf.push(b']');
        }
        serde_json::Value::Object(map) => {
            buf.push(b'{');
            let mut entries: Vec<(&String, &serde_json::Value)> = map.iter().collect();
            // RFC-8785: sort keys by UTF-16 code units
            entries.sort_by(|(k1, _), (k2, _)| k1.encode_utf16().cmp(k2.encode_utf16()));
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    buf.push(b',');
                }
                write_canonical_string(k, buf);
                buf.push(b':');
                write_canonical(v, buf)?;
            }
            buf.push(b'}');
        }
    }
    Ok(())
}

fn write_canonical_number(n: &serde_json::Number, buf: &mut Vec<u8>) -> Result<(), TcbError> {
    if let Some(i) = n.as_i64() {
        buf.extend_from_slice(i.to_string().as_bytes());
        return Ok(());
    }
    if let Some(u) = n.as_u64() {
        buf.extend_from_slice(u.to_string().as_bytes());
        return Ok(());
    }
    let f = n
        .as_f64()
        .ok_or_else(|| TcbError::ManifestParseError("Non-finite JSON number".into()))?;
    if !f.is_finite() {
        return Err(TcbError::ManifestParseError(
            "Non-finite JSON number".into(),
        ));
    }
    if f == 0.0 {
        buf.push(b'0');
    } else if f.fract() == 0.0 && (-9007199254740991.0..=9007199254740991.0).contains(&f) {
        buf.extend_from_slice((f as i64).to_string().as_bytes());
    } else {
        buf.extend_from_slice(f.to_string().as_bytes());
    }
    Ok(())
}

fn write_canonical_string(s: &str, buf: &mut Vec<u8>) {
    buf.push(b'"');
    for b in s.bytes() {
        match b {
            b'"' => buf.extend_from_slice(b"\\\""),
            b'\\' => buf.extend_from_slice(b"\\\\"),
            0x08 => buf.extend_from_slice(b"\\b"),
            0x0C => buf.extend_from_slice(b"\\f"),
            b'\n' => buf.extend_from_slice(b"\\n"),
            b'\r' => buf.extend_from_slice(b"\\r"),
            b'\t' => buf.extend_from_slice(b"\\t"),
            c if c < 0x20 => {
                let hex = format!("\\u{c:04x}");
                buf.extend_from_slice(hex.as_bytes());
            }
            c => buf.push(c),
        }
    }
    buf.push(b'"');
}
