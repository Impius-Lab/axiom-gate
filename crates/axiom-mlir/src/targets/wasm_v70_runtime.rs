#![forbid(unsafe_code)]

//! AXIOM `v7.0` WebAssembly (`Wasm32-WASI`) Safe Linear-Memory Runtime (`Vec<T>`, `Str`, WASI 0.2).
//!
//! Emits pure-WAT helper functions and `"axiom_wasi"` host import bindings matching
//! `crates/axiom-ffi/src/sandbox.rs` when `uses_v70_collections` is enabled.
//! Legacy concrete/self-host modules (`uses_v70_collections == false`) never invoke
//! this module and remain 100% bit-identical.
//!
//! Linear Memory Layout (`uses_v70_collections == true`, `(memory (export "memory") 10 8192)`):
//! - `0 .. 1024`:           Null guard
//! - `1024 .. 4096`:        `O(1)` Region mark stack (`192` frames x 16B: `{sp, hp, hdr_next, slice_wp}`)
//! - `4096 .. 65536`:       Static `StringLit` UTF-8 `(data ...)` segments (`cap = 0, rc = 2`)
//! - `65536 .. 229376`:     `$__sp` stack allocas (`160 KiB`)
//! - `229376 .. 393216`:    `$__hp` ctor / `Option` / `Result` cells (`160 KiB`, spills to arena if full)
//! - `393216 .. 524288`:    `VecHeader` / `StrHeader` table (`8,192` 16B slots `{ptr, len, cap, rc}`)
//! - `524288 .. 536870912`: `$__slice_wp` unified 8-byte-word bump arena (up to `512 MiB` ceiling)

use std::collections::BTreeSet;
use std::fmt::Write;

/// Base byte offset in Wasm linear memory for static `StringLit` UTF-8 `(data ...)` segments.
pub(crate) const WASM_V70_RODATA_BASE: u32 = 4096;
/// Exclusive upper byte bound for static `StringLit` rodata (before `$__sp` at `65536`).
pub(crate) const WASM_V70_RODATA_LIMIT: u32 = 65536;
/// Base byte offset in Wasm linear memory for the `VecHeader` / `StrHeader` 16B slot table.
pub(crate) const WASM_V70_HDR_TABLE_BASE: u32 = 393216;
/// Maximum number of pre-allocated static `StrHeader` slots reserved at module init
/// (leaving at least half of the 8,192-slot header table for dynamic allocations).
pub(crate) const WASM_V70_MAX_STATIC_HDR_SLOTS: u32 = 4096;

/// Emits `"axiom_wasi"` Wasm host `(import ...)` declarations in deterministic order.
/// Must be emitted BEFORE any `(memory ...)`, `(global ...)`, or `(func ...)` definitions.
pub(crate) fn emit_wat_wasi_imports(wat: &mut String, used_wasi: &BTreeSet<&'static str>) {
    for &name in used_wasi {
        match name {
            "clock_now_ms" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"clock_now_ms\" (func $__imp_wasi_clock_now_ms (result i64)))"
                )
                .unwrap();
            }
            "io_print" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"io_print\" (func $__imp_wasi_io_print (param i32 i32) (result i64)))"
                )
                .unwrap();
            }
            "io_read_line" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"io_read_line\" (func $__imp_wasi_io_read_line (param i32 i32) (result i64)))"
                )
                .unwrap();
            }
            "fs_read_str" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"fs_read_str\" (func $__imp_wasi_fs_read_str (param i32 i32 i32 i32) (result i64)))"
                )
                .unwrap();
            }
            "fs_write_str" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"fs_write_str\" (func $__imp_wasi_fs_write_str (param i32 i32 i32 i32) (result i64)))"
                )
                .unwrap();
            }
            "http_get" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"http_get\" (func $__imp_wasi_http_get (param i32 i32 i32 i32) (result i64)))"
                )
                .unwrap();
            }
            "http_post" => {
                writeln!(
                    wat,
                    "  (import \"axiom_wasi\" \"http_post\" (func $__imp_wasi_http_post (param i32 i32 i32 i32 i32 i32) (result i64)))"
                )
                .unwrap();
            }
            _ => {}
        }
    }
}

/// Formats arbitrary UTF-8 bytes as a WAT escaped string literal for `(data ...)`.
pub(crate) fn format_wat_data_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2 + 2);
    out.push('"');
    for &b in bytes {
        if (0x20..=0x7E).contains(&b) && b != b'"' && b != b'\\' {
            out.push(b as char);
        } else {
            write!(out, "\\{:02x}", b).unwrap();
        }
    }
    out.push('"');
    out
}

/// Emits the complete `v7.0` Wasm32 linear-memory runtime (`Vec<T>`, `Str`, RFC-3629 UTF-8,
/// `O(1)` region teardown, host staging exports, and conditional `"axiom_wasi"` wrappers).
pub(crate) fn emit_wat_v70_runtime(wat: &mut String, used_wasi: &BTreeSet<&'static str>) {
    wat.push_str(WASM_V70_CORE_RUNTIME_WAT);
    emit_wat_v70_wasi_wrappers(wat, used_wasi);
}

fn emit_wat_v70_wasi_wrappers(wat: &mut String, used_wasi: &BTreeSet<&'static str>) {
    if used_wasi.contains("clock_now_ms") {
        wat.push_str(
            r#"
  (func $__v70_wasi_clock_now_ms (param $cap i64) (result i64)
    (local $res i64)
    (local.set $res (call $__imp_wasi_clock_now_ms))
    (if (result i64) (i64.lt_s (local.get $res) (i64.const 0))
      (then (i64.const 0))
      (else (local.get $res))
    )
  )
"#,
        );
    }

    if used_wasi.contains("io_print") {
        wat.push_str(
            r#"
  (func $__v70_wasi_io_print (param $cap i64) (param $msg i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32) (local $res i64)
    (local.set $addr (call $__v70_hdr_addr (local.get $msg)))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (local.set $res (call $__imp_wasi_io_print (local.get $ptr) (local.get $len)))
    (if (result i64) (i64.lt_s (local.get $res) (i64.const 0))
      (then (i64.const 0))
      (else (local.get $res))
    )
  )
"#,
        );
    }

    if used_wasi.contains("io_read_line") {
        wat.push_str(
            r#"
  (func $__v70_wasi_io_read_line (param $cap i64) (result i32)
    (local $out_ptr i32) (local $out_cap i32) (local $res i64) (local $sh i64)
    (local.set $out_cap (i32.const 65536))
    (local.set $out_ptr (call $__v70_alloc_words (i32.const 8192)))
    (local.set $res (call $__imp_wasi_io_read_line (local.get $out_ptr) (local.get $out_cap)))
    (if (i64.eq (local.get $res) (i64.const -100))
      (then
        (local.set $out_cap (i32.const 1048576))
        (local.set $out_ptr (call $__v70_alloc_words (i32.const 131072)))
        (local.set $res (call $__imp_wasi_io_read_line (local.get $out_ptr) (local.get $out_cap)))
      )
    )
    (if (result i32) (i64.lt_s (local.get $res) (i64.const 0))
      (then (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.sub (i64.const 0) (local.get $res))))
      (else
        (local.set $sh (call $__v70_alloc_hdr (local.get $out_ptr) (i32.wrap_i64 (local.get $res)) (local.get $out_cap) (i32.const 1)))
        (call $__v70_make_result (i32.const 0) (local.get $sh) (i64.const 0))
      )
    )
  )
"#,
        );
    }

    if used_wasi.contains("fs_read_str") {
        wat.push_str(
            r#"
  (func $__v70_wasi_fs_read_str (param $cap i64) (param $path i64) (result i32)
    (local $p_addr i32) (local $p_ptr i32) (local $p_len i32)
    (local $out_ptr i32) (local $out_cap i32) (local $res i64) (local $sh i64)
    (local.set $p_addr (call $__v70_hdr_addr (local.get $path)))
    (local.set $p_ptr (i32.load offset=0 (local.get $p_addr)))
    (local.set $p_len (i32.load offset=4 (local.get $p_addr)))
    (local.set $out_cap (i32.const 65536))
    (local.set $out_ptr (call $__v70_alloc_words (i32.const 8192)))
    (local.set $res (call $__imp_wasi_fs_read_str (local.get $p_ptr) (local.get $p_len) (local.get $out_ptr) (local.get $out_cap)))
    (if (i64.eq (local.get $res) (i64.const -100))
      (then
        (local.set $out_cap (i32.const 1048576))
        (local.set $out_ptr (call $__v70_alloc_words (i32.const 131072)))
        (local.set $res (call $__imp_wasi_fs_read_str (local.get $p_ptr) (local.get $p_len) (local.get $out_ptr) (local.get $out_cap)))
      )
    )
    (if (result i32) (i64.lt_s (local.get $res) (i64.const 0))
      (then (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.sub (i64.const 0) (local.get $res))))
      (else
        (local.set $sh (call $__v70_alloc_hdr (local.get $out_ptr) (i32.wrap_i64 (local.get $res)) (local.get $out_cap) (i32.const 1)))
        (call $__v70_make_result (i32.const 0) (local.get $sh) (i64.const 0))
      )
    )
  )
"#,
        );
    }

    if used_wasi.contains("fs_write_str") {
        wat.push_str(
            r#"
  (func $__v70_wasi_fs_write_str (param $cap i64) (param $path i64) (param $data i64) (result i32)
    (local $p_addr i32) (local $d_addr i32) (local $res i64)
    (local.set $p_addr (call $__v70_hdr_addr (local.get $path)))
    (local.set $d_addr (call $__v70_hdr_addr (local.get $data)))
    (local.set $res (call $__imp_wasi_fs_write_str
      (i32.load offset=0 (local.get $p_addr))
      (i32.load offset=4 (local.get $p_addr))
      (i32.load offset=0 (local.get $d_addr))
      (i32.load offset=4 (local.get $d_addr))
    ))
    (if (result i32) (i64.lt_s (local.get $res) (i64.const 0))
      (then (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.sub (i64.const 0) (local.get $res))))
      (else (call $__v70_make_result (i32.const 0) (local.get $res) (i64.const 0)))
    )
  )
"#,
        );
    }

    if used_wasi.contains("http_get") {
        wat.push_str(
            r#"
  (func $__v70_wasi_http_get (param $cap i64) (param $url i64) (result i32)
    (local $u_addr i32) (local $u_ptr i32) (local $u_len i32)
    (local $out_ptr i32) (local $out_cap i32) (local $res i64) (local $sh i64)
    (local.set $u_addr (call $__v70_hdr_addr (local.get $url)))
    (local.set $u_ptr (i32.load offset=0 (local.get $u_addr)))
    (local.set $u_len (i32.load offset=4 (local.get $u_addr)))
    (local.set $out_cap (i32.const 65536))
    (local.set $out_ptr (call $__v70_alloc_words (i32.const 8192)))
    (local.set $res (call $__imp_wasi_http_get (local.get $u_ptr) (local.get $u_len) (local.get $out_ptr) (local.get $out_cap)))
    (if (i64.eq (local.get $res) (i64.const -100))
      (then
        (local.set $out_cap (i32.const 1048576))
        (local.set $out_ptr (call $__v70_alloc_words (i32.const 131072)))
        (local.set $res (call $__imp_wasi_http_get (local.get $u_ptr) (local.get $u_len) (local.get $out_ptr) (local.get $out_cap)))
      )
    )
    (if (result i32) (i64.lt_s (local.get $res) (i64.const 0))
      (then (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.sub (i64.const 0) (local.get $res))))
      (else
        (local.set $sh (call $__v70_alloc_hdr (local.get $out_ptr) (i32.wrap_i64 (local.get $res)) (local.get $out_cap) (i32.const 1)))
        (call $__v70_make_result (i32.const 0) (local.get $sh) (i64.const 0))
      )
    )
  )
"#,
        );
    }

    if used_wasi.contains("http_post") {
        wat.push_str(
            r#"
  (func $__v70_wasi_http_post (param $cap i64) (param $url i64) (param $body i64) (result i32)
    (local $u_addr i32) (local $b_addr i32)
    (local $u_ptr i32) (local $u_len i32) (local $b_ptr i32) (local $b_len i32)
    (local $out_ptr i32) (local $out_cap i32) (local $res i64) (local $sh i64)
    (local.set $u_addr (call $__v70_hdr_addr (local.get $url)))
    (local.set $b_addr (call $__v70_hdr_addr (local.get $body)))
    (local.set $u_ptr (i32.load offset=0 (local.get $u_addr)))
    (local.set $u_len (i32.load offset=4 (local.get $u_addr)))
    (local.set $b_ptr (i32.load offset=0 (local.get $b_addr)))
    (local.set $b_len (i32.load offset=4 (local.get $b_addr)))
    (local.set $out_cap (i32.const 131072))
    (local.set $out_ptr (call $__v70_alloc_words (i32.const 16384)))
    (local.set $res (call $__imp_wasi_http_post
      (local.get $u_ptr)
      (local.get $u_len)
      (local.get $b_ptr)
      (local.get $b_len)
      (local.get $out_ptr)
      (local.get $out_cap)
    ))
    (if (i64.eq (local.get $res) (i64.const -100))
      (then
        (local.set $out_cap (i32.const 1048576))
        (local.set $out_ptr (call $__v70_alloc_words (i32.const 131072)))
        (local.set $res (call $__imp_wasi_http_post
          (local.get $u_ptr)
          (local.get $u_len)
          (local.get $b_ptr)
          (local.get $b_len)
          (local.get $out_ptr)
          (local.get $out_cap)
        ))
      )
    )
    (if (result i32) (i64.lt_s (local.get $res) (i64.const 0))
      (then (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.sub (i64.const 0) (local.get $res))))
      (else
        (local.set $sh (call $__v70_alloc_hdr (local.get $out_ptr) (i32.wrap_i64 (local.get $res)) (local.get $out_cap) (i32.const 1)))
        (call $__v70_make_result (i32.const 0) (local.get $sh) (i64.const 0))
      )
    )
  )
"#,
        );
    }
}

const WASM_V70_CORE_RUNTIME_WAT: &str = r#"
  (func $axiom_v70_reset (export "axiom_v70_reset")
    (global.set $__sp (i32.const 65536))
    (global.set $__hp (i32.const 229376))
    (global.set $__v70_hdr_next (global.get $__v70_hdr_base))
    (global.set $__v70_reg_sp (i32.const 1024))
    (global.set $__slice_wp (i32.const 65536))
  )

  (func $__v70_alloc_words (param $n_words i32) (result i32)
    (local $w_off i32) (local $new_wp i32) (local $needed_pages i32) (local $cur_pages i32)
    (if (i32.eqz (local.get $n_words))
      (then (return (i32.const 524288)))
    )
    (if (i32.gt_u (local.get $n_words) (i32.const 67043328))
      (then (unreachable))
    )
    (local.set $w_off (global.get $__slice_wp))
    (local.set $new_wp (i32.add (local.get $w_off) (local.get $n_words)))
    (if (i32.gt_u (local.get $new_wp) (i32.const 67108864))
      (then (unreachable))
    )
    (local.set $needed_pages (i32.shr_u (i32.add (i32.shl (local.get $new_wp) (i32.const 3)) (i32.const 65535)) (i32.const 16)))
    (local.set $cur_pages (memory.size))
    (if (i32.gt_u (local.get $needed_pages) (local.get $cur_pages))
      (then
        (if (i32.lt_s (memory.grow (i32.sub (local.get $needed_pages) (local.get $cur_pages))) (i32.const 0))
          (then (unreachable))
        )
      )
    )
    (global.set $__slice_wp (local.get $new_wp))
    (i32.shl (local.get $w_off) (i32.const 3))
  )

  (func $__v70_alloc_hdr (param $ptr i32) (param $len i32) (param $cap i32) (param $rc i32) (result i64)
    (local $h i32) (local $addr i32)
    (local.set $h (global.get $__v70_hdr_next))
    (if (i32.ge_u (local.get $h) (i32.const 8192))
      (then (unreachable))
    )
    (global.set $__v70_hdr_next (i32.add (local.get $h) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 393216) (i32.shl (local.get $h) (i32.const 4))))
    (i32.store offset=0 (local.get $addr) (local.get $ptr))
    (i32.store offset=4 (local.get $addr) (local.get $len))
    (i32.store offset=8 (local.get $addr) (local.get $cap))
    (i32.store offset=12 (local.get $addr) (local.get $rc))
    (i64.extend_i32_u (local.get $h))
  )

  (func $__v70_hdr_addr (param $h i64) (result i32)
    (if (i32.or (i64.eqz (local.get $h)) (i64.ge_u (local.get $h) (i64.extend_i32_u (global.get $__v70_hdr_next))))
      (then (unreachable))
    )
    (i32.add (i32.const 393216) (i32.shl (i32.wrap_i64 (local.get $h)) (i32.const 4)))
  )

  (func $__v70_rc_dup (param $h i64)
    (local $addr i32) (local $rc i32)
    (if (i32.and (i64.ge_u (local.get $h) (i64.extend_i32_u (global.get $__v70_hdr_base))) (i64.lt_u (local.get $h) (i64.extend_i32_u (global.get $__v70_hdr_next))))
      (then
        (local.set $addr (i32.add (i32.const 393216) (i32.shl (i32.wrap_i64 (local.get $h)) (i32.const 4))))
        (local.set $rc (i32.load offset=12 (local.get $addr)))
        (if (i32.gt_u (local.get $rc) (i32.const 0))
          (then (i32.store offset=12 (local.get $addr) (i32.add (local.get $rc) (i32.const 1))))
        )
      )
    )
  )

  (func $__v70_rc_drop (param $h i64)
    (local $addr i32) (local $rc i32)
    (if (i32.and (i64.ge_u (local.get $h) (i64.extend_i32_u (global.get $__v70_hdr_base))) (i64.lt_u (local.get $h) (i64.extend_i32_u (global.get $__v70_hdr_next))))
      (then
        (local.set $addr (i32.add (i32.const 393216) (i32.shl (i32.wrap_i64 (local.get $h)) (i32.const 4))))
        (local.set $rc (i32.load offset=12 (local.get $addr)))
        (if (i32.gt_u (local.get $rc) (i32.const 0))
          (then (i32.store offset=12 (local.get $addr) (i32.sub (local.get $rc) (i32.const 1))))
        )
      )
    )
  )

  (func $__v70_alloc_cell32 (result i32)
    (local $p i32)
    (local.set $p (global.get $__hp))
    (if (i32.le_u (i32.add (local.get $p) (i32.const 32)) (i32.const 393216))
      (then
        (global.set $__hp (i32.add (local.get $p) (i32.const 32)))
        (return (local.get $p))
      )
    )
    (call $__v70_alloc_words (i32.const 4))
  )

  (func $__v70_make_option (param $is_some i32) (param $val i64) (result i32)
    (local $p i32)
    (local.set $p (call $__v70_alloc_cell32))
    (i32.store offset=0 (local.get $p) (i32.const 1))
    (i64.store offset=8 (local.get $p) (i64.extend_i32_u (i32.ne (local.get $is_some) (i32.const 0))))
    (i64.store offset=16 (local.get $p) (i64.const 0))
    (i64.store offset=24 (local.get $p) (local.get $val))
    (local.get $p)
  )

  (func $__v70_make_result (param $is_err i32) (param $ok_val i64) (param $err_val i64) (result i32)
    (local $p i32)
    (local.set $p (call $__v70_alloc_cell32))
    (i32.store offset=0 (local.get $p) (i32.const 1))
    (i64.store offset=8 (local.get $p) (i64.extend_i32_u (i32.ne (local.get $is_err) (i32.const 0))))
    (i64.store offset=16 (local.get $p) (local.get $ok_val))
    (i64.store offset=24 (local.get $p) (local.get $err_val))
    (local.get $p)
  )

  (func $__v70_str_from_rodata (param $ptr i32) (param $len i32) (result i64)
    (call $__v70_alloc_hdr (local.get $ptr) (local.get $len) (i32.const 0) (i32.const 2))
  )

  (func $__v70_region_push (result i32)
    (local $mark i32)
    (local.set $mark (global.get $__v70_reg_sp))
    (if (i32.gt_u (i32.add (local.get $mark) (i32.const 16)) (i32.const 4096))
      (then (unreachable))
    )
    (i32.store offset=0 (local.get $mark) (global.get $__sp))
    (i32.store offset=4 (local.get $mark) (global.get $__hp))
    (i32.store offset=8 (local.get $mark) (global.get $__v70_hdr_next))
    (i32.store offset=12 (local.get $mark) (global.get $__slice_wp))
    (global.set $__v70_reg_sp (i32.add (local.get $mark) (i32.const 16)))
    (local.get $mark)
  )

  (func $__v70_region_pop
    (local $mark i32)
    (if (i32.ge_u (global.get $__v70_reg_sp) (i32.const 1040))
      (then
        (local.set $mark (i32.sub (global.get $__v70_reg_sp) (i32.const 16)))
        (global.set $__v70_reg_sp (local.get $mark))
        (global.set $__sp (i32.load offset=0 (local.get $mark)))
        (global.set $__hp (i32.load offset=4 (local.get $mark)))
        (global.set $__v70_hdr_next (i32.load offset=8 (local.get $mark)))
        (global.set $__slice_wp (i32.load offset=12 (local.get $mark)))
      )
    )
  )

  ;; --- 10 Vec<T> Operations + Host Staging Exports ---

  (func $axiom_vec_alloc (export "axiom_vec_alloc") (param $cap i64) (result i64)
    (local $cap32 i32) (local $ptr i32)
    (if (i64.gt_u (local.get $cap) (i64.const 16777216))
      (then (unreachable))
    )
    (local.set $cap32 (i32.wrap_i64 (local.get $cap)))
    (local.set $ptr (call $__v70_alloc_words (local.get $cap32)))
    (call $__v70_alloc_hdr (local.get $ptr) (i32.const 0) (local.get $cap32) (i32.const 1))
  )

  (func $axiom_vec_len (export "axiom_vec_len") (param $h i64) (result i64)
    (i64.extend_i32_u (i32.load offset=4 (call $__v70_hdr_addr (local.get $h))))
  )

  (func $axiom_vec_cap (export "axiom_vec_cap") (param $h i64) (result i64)
    (i64.extend_i32_u (i32.load offset=8 (call $__v70_hdr_addr (local.get $h))))
  )

  (func $axiom_vec_push_u64 (export "axiom_vec_push_u64") (param $h i64) (param $val i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32) (local $cap i32)
    (local $new_cap i32) (local $new_ptr i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (local.set $cap (i32.load offset=8 (local.get $addr)))
    (if (i32.ge_u (local.get $len) (local.get $cap))
      (then
        (if (i32.eqz (local.get $cap))
          (then (local.set $new_cap (i32.const 4)))
          (else
            (if (i32.gt_u (local.get $cap) (i32.const 8388608))
              (then (unreachable))
            )
            (local.set $new_cap (i32.shl (local.get $cap) (i32.const 1)))
          )
        )
        (local.set $new_ptr (call $__v70_alloc_words (local.get $new_cap)))
        (if (i32.gt_u (local.get $len) (i32.const 0))
          (then
            (memory.copy (local.get $new_ptr) (local.get $ptr) (i32.shl (local.get $len) (i32.const 3)))
          )
        )
        (i32.store offset=0 (local.get $addr) (local.get $new_ptr))
        (i32.store offset=8 (local.get $addr) (local.get $new_cap))
        (local.set $ptr (local.get $new_ptr))
      )
    )
    (i64.store offset=0 align=8 (i32.add (local.get $ptr) (i32.shl (local.get $len) (i32.const 3))) (local.get $val))
    (local.set $len (i32.add (local.get $len) (i32.const 1)))
    (i32.store offset=4 (local.get $addr) (local.get $len))
    (i64.extend_i32_u (local.get $len))
  )

  (func $__v70_vec_pop (param $h i64) (result i32)
    (local $addr i32) (local $ptr i32) (local $len i32) (local $val i64)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i32.eqz (local.get $len))
      (then (return (call $__v70_make_option (i32.const 0) (i64.const 0))))
    )
    (local.set $len (i32.sub (local.get $len) (i32.const 1)))
    (i32.store offset=4 (local.get $addr) (local.get $len))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $val (i64.load offset=0 align=8 (i32.add (local.get $ptr) (i32.shl (local.get $len) (i32.const 3)))))
    (call $__v70_make_option (i32.const 1) (local.get $val))
  )

  (func $axiom_vec_get_u64 (export "axiom_vec_get_u64") (param $h i64) (param $idx i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i64.ge_u (local.get $idx) (i64.extend_i32_u (local.get $len)))
      (then (unreachable))
    )
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (i64.load offset=0 align=8 (i32.add (local.get $ptr) (i32.shl (i32.wrap_i64 (local.get $idx)) (i32.const 3))))
  )

  (func $axiom_vec_set_u64 (export "axiom_vec_set_u64") (param $h i64) (param $idx i64) (param $val i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i64.ge_u (local.get $idx) (i64.extend_i32_u (local.get $len)))
      (then (unreachable))
    )
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (i64.store offset=0 align=8 (i32.add (local.get $ptr) (i32.shl (i32.wrap_i64 (local.get $idx)) (i32.const 3))) (local.get $val))
    (i64.extend_i32_u (local.get $len))
  )

  (func $__v70_vec_clear (param $h i64) (result i64)
    (local $addr i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (i32.store offset=4 (local.get $addr) (i32.const 0))
    (i64.const 0)
  )

  (func $__v70_vec_reserve (param $h i64) (param $extra i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32) (local $cap i32)
    (local $needed i32) (local $new_cap i32) (local $new_ptr i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (local.set $cap (i32.load offset=8 (local.get $addr)))
    (if (i64.gt_u (local.get $extra) (i64.const 16777216))
      (then (unreachable))
    )
    (local.set $needed (i32.add (local.get $len) (i32.wrap_i64 (local.get $extra))))
    (if (i32.gt_u (local.get $needed) (i32.const 16777216))
      (then (unreachable))
    )
    (if (i32.gt_u (local.get $needed) (local.get $cap))
      (then
        (local.set $new_cap (if (result i32) (i32.lt_u (local.get $cap) (i32.const 4)) (then (i32.const 4)) (else (local.get $cap))))
        (block $res_done
          (loop $res_lp
            (br_if $res_done (i32.ge_u (local.get $new_cap) (local.get $needed)))
            (if (i32.gt_u (local.get $new_cap) (i32.const 8388608))
              (then
                (local.set $new_cap (i32.const 16777216))
                (br $res_done)
              )
            )
            (local.set $new_cap (i32.shl (local.get $new_cap) (i32.const 1)))
            (br $res_lp)
          )
        )
        (local.set $new_ptr (call $__v70_alloc_words (local.get $new_cap)))
        (local.set $ptr (i32.load offset=0 (local.get $addr)))
        (if (i32.gt_u (local.get $len) (i32.const 0))
          (then
            (memory.copy (local.get $new_ptr) (local.get $ptr) (i32.shl (local.get $len) (i32.const 3)))
          )
        )
        (i32.store offset=0 (local.get $addr) (local.get $new_ptr))
        (i32.store offset=8 (local.get $addr) (local.get $new_cap))
        (local.set $cap (local.get $new_cap))
      )
    )
    (i64.extend_i32_u (local.get $cap))
  )

  (func $axiom_vec_as_slice (export "axiom_vec_as_slice") (param $h i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (i64.or
      (i64.shl (i64.extend_i32_u (i32.shr_u (local.get $ptr) (i32.const 3))) (i64.const 32))
      (i64.extend_i32_u (local.get $len))
    )
  )

  ;; --- 10 Str Operations (RFC-3629 UTF-8) + Host Staging Exports ---

  (func $axiom_str_alloc (export "axiom_str_alloc") (param $len i64) (result i64)
    (local $len32 i32) (local $n_words i32) (local $ptr i32)
    (if (i64.gt_u (local.get $len) (i64.const 16777216))
      (then (unreachable))
    )
    (local.set $len32 (i32.wrap_i64 (local.get $len)))
    (local.set $n_words (i32.shr_u (i32.add (local.get $len32) (i32.const 7)) (i32.const 3)))
    (local.set $ptr (call $__v70_alloc_words (local.get $n_words)))
    (call $__v70_alloc_hdr (local.get $ptr) (local.get $len32) (i32.shl (local.get $n_words) (i32.const 3)) (i32.const 1))
  )

  (func $axiom_str_ptr (export "axiom_str_ptr") (param $h i64) (result i32)
    (i32.load offset=0 (call $__v70_hdr_addr (local.get $h)))
  )

  (func $axiom_str_write_byte (export "axiom_str_write_byte") (param $h i64) (param $idx i64) (param $b i32)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i64.lt_u (local.get $idx) (i64.extend_i32_u (local.get $len)))
      (then
        (local.set $ptr (i32.load offset=0 (local.get $addr)))
        (i32.store8 (i32.add (local.get $ptr) (i32.wrap_i64 (local.get $idx))) (local.get $b))
      )
    )
  )

  (func $__v70_validate_utf8 (param $ptr i32) (param $len i32) (result i32)
    (local $i i32) (local $b0 i32) (local $b1 i32) (local $b2 i32) (local $b3 i32)
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
        (local.set $b0 (i32.load8_u (i32.add (local.get $ptr) (local.get $i))))
        (if (i32.lt_u (local.get $b0) (i32.const 128))
          (then
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
        (if (i32.and (i32.ge_u (local.get $b0) (i32.const 194)) (i32.le_u (local.get $b0) (i32.const 223)))
          (then
            (if (i32.gt_u (i32.add (local.get $i) (i32.const 2)) (local.get $len))
              (then (return (local.get $i)))
            )
            (local.set $b1 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 1)))))
            (if (i32.ne (i32.and (local.get $b1) (i32.const 192)) (i32.const 128))
              (then (return (local.get $i)))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 2)))
            (br $lp)
          )
        )
        (if (i32.and (i32.ge_u (local.get $b0) (i32.const 224)) (i32.le_u (local.get $b0) (i32.const 239)))
          (then
            (if (i32.gt_u (i32.add (local.get $i) (i32.const 3)) (local.get $len))
              (then (return (local.get $i)))
            )
            (local.set $b1 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 1)))))
            (local.set $b2 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 2)))))
            (if (i32.or
                  (i32.ne (i32.and (local.get $b1) (i32.const 192)) (i32.const 128))
                  (i32.ne (i32.and (local.get $b2) (i32.const 192)) (i32.const 128)))
              (then (return (local.get $i)))
            )
            (if (i32.and (i32.eq (local.get $b0) (i32.const 224)) (i32.lt_u (local.get $b1) (i32.const 160)))
              (then (return (local.get $i)))
            )
            (if (i32.and (i32.eq (local.get $b0) (i32.const 237)) (i32.ge_u (local.get $b1) (i32.const 160)))
              (then (return (local.get $i)))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 3)))
            (br $lp)
          )
        )
        (if (i32.and (i32.ge_u (local.get $b0) (i32.const 240)) (i32.le_u (local.get $b0) (i32.const 244)))
          (then
            (if (i32.gt_u (i32.add (local.get $i) (i32.const 4)) (local.get $len))
              (then (return (local.get $i)))
            )
            (local.set $b1 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 1)))))
            (local.set $b2 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 2)))))
            (local.set $b3 (i32.load8_u (i32.add (local.get $ptr) (i32.add (local.get $i) (i32.const 3)))))
            (if (i32.or
                  (i32.or
                    (i32.ne (i32.and (local.get $b1) (i32.const 192)) (i32.const 128))
                    (i32.ne (i32.and (local.get $b2) (i32.const 192)) (i32.const 128)))
                  (i32.ne (i32.and (local.get $b3) (i32.const 192)) (i32.const 128)))
              (then (return (local.get $i)))
            )
            (if (i32.and (i32.eq (local.get $b0) (i32.const 240)) (i32.lt_u (local.get $b1) (i32.const 144)))
              (then (return (local.get $i)))
            )
            (if (i32.and (i32.eq (local.get $b0) (i32.const 244)) (i32.ge_u (local.get $b1) (i32.const 144)))
              (then (return (local.get $i)))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 4)))
            (br $lp)
          )
        )
        (return (local.get $i))
      )
    )
    (i32.const -1)
  )

  (func $__v70_str_from_utf8 (param $arg i64) (result i32)
    (local $hi i64) (local $src_ptr i32) (local $len i32) (local $h_addr i32)
    (local $n_words i32) (local $dst i32) (local $i i32) (local $bad i32) (local $sh i64)
    (local.set $hi (i64.shr_u (local.get $arg) (i64.const 32)))
    (if (i64.ne (local.get $hi) (i64.const 0))
      (then
        (local.set $src_ptr (i32.shl (i32.wrap_i64 (local.get $hi)) (i32.const 3)))
        (local.set $len (i32.wrap_i64 (local.get $arg)))
      )
      (else
        (if (i64.eqz (local.get $arg))
          (then
            (local.set $src_ptr (i32.const 524288))
            (local.set $len (i32.const 0))
          )
          (else
            (local.set $h_addr (call $__v70_hdr_addr (local.get $arg)))
            (local.set $src_ptr (i32.load offset=0 (local.get $h_addr)))
            (local.set $len (i32.load offset=4 (local.get $h_addr)))
          )
        )
      )
    )
    (if (i32.gt_u (local.get $len) (i32.const 16777216))
      (then (unreachable))
    )
    (local.set $n_words (i32.shr_u (i32.add (local.get $len) (i32.const 7)) (i32.const 3)))
    (local.set $dst (call $__v70_alloc_words (local.get $n_words)))
    (local.set $i (i32.const 0))
    (block $cp_done
      (loop $cp_lp
        (br_if $cp_done (i32.ge_u (local.get $i) (local.get $len)))
        (i32.store8
          (i32.add (local.get $dst) (local.get $i))
          (i32.load8_u (i32.add (local.get $src_ptr) (i32.shl (local.get $i) (i32.const 3))))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $cp_lp)
      )
    )
    (local.set $bad (call $__v70_validate_utf8 (local.get $dst) (local.get $len)))
    (if (i32.ge_s (local.get $bad) (i32.const 0))
      (then (return (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.extend_i32_u (local.get $bad)))))
    )
    (local.set $sh (call $__v70_alloc_hdr (local.get $dst) (local.get $len) (i32.shl (local.get $n_words) (i32.const 3)) (i32.const 1)))
    (call $__v70_make_result (i32.const 0) (local.get $sh) (i64.const 0))
  )

  (func $axiom_str_len (export "axiom_str_len") (param $h i64) (result i64)
    (i64.extend_i32_u (i32.load offset=4 (call $__v70_hdr_addr (local.get $h))))
  )

  (func $axiom_str_byte_at (export "axiom_str_byte_at") (param $h i64) (param $idx i64) (result i32)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $h)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i64.ge_u (local.get $idx) (i64.extend_i32_u (local.get $len)))
      (then (unreachable))
    )
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (i32.load8_u (i32.add (local.get $ptr) (i32.wrap_i64 (local.get $idx))))
  )

  (func $__v70_str_eq (param $a i64) (param $b i64) (result i32)
    (local $aa i32) (local $ba i32) (local $pa i32) (local $pb i32)
    (local $la i32) (local $lb i32) (local $i i32)
    (local.set $aa (call $__v70_hdr_addr (local.get $a)))
    (local.set $ba (call $__v70_hdr_addr (local.get $b)))
    (if (i64.eq (local.get $a) (local.get $b))
      (then (return (i32.const 1)))
    )
    (local.set $la (i32.load offset=4 (local.get $aa)))
    (local.set $lb (i32.load offset=4 (local.get $ba)))
    (if (i32.ne (local.get $la) (local.get $lb))
      (then (return (i32.const 0)))
    )
    (local.set $pa (i32.load offset=0 (local.get $aa)))
    (local.set $pb (i32.load offset=0 (local.get $ba)))
    (local.set $i (i32.const 0))
    (block $eq_done
      (loop $eq_lp
        (br_if $eq_done (i32.ge_u (local.get $i) (local.get $la)))
        (if (i32.ne
              (i32.load8_u (i32.add (local.get $pa) (local.get $i)))
              (i32.load8_u (i32.add (local.get $pb) (local.get $i))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $eq_lp)
      )
    )
    (i32.const 1)
  )

  (func $__v70_str_concat (param $a i64) (param $b i64) (result i64)
    (local $aa i32) (local $ba i32) (local $pa i32) (local $pb i32)
    (local $la i32) (local $lb i32) (local $ca i32) (local $rca i32)
    (local $new_len i32) (local $target_cap i32) (local $n_words i32) (local $dst i32)
    (local.set $aa (call $__v70_hdr_addr (local.get $a)))
    (local.set $ba (call $__v70_hdr_addr (local.get $b)))
    (local.set $pa (i32.load offset=0 (local.get $aa)))
    (local.set $la (i32.load offset=4 (local.get $aa)))
    (local.set $ca (i32.load offset=8 (local.get $aa)))
    (local.set $rca (i32.load offset=12 (local.get $aa)))
    (local.set $pb (i32.load offset=0 (local.get $ba)))
    (local.set $lb (i32.load offset=4 (local.get $ba)))
    (local.set $new_len (i32.add (local.get $la) (local.get $lb)))
    (if (i32.gt_u (local.get $new_len) (i32.const 16777216))
      (then (unreachable))
    )
    ;; FBIP in-place append when uniquely owned (rc == 1) and capacity suffices
    (if (i32.and
          (i32.and (i32.eq (local.get $rca) (i32.const 1)) (i32.le_u (local.get $new_len) (local.get $ca)))
          (i64.ne (local.get $a) (local.get $b)))
      (then
        (if (i32.gt_u (local.get $lb) (i32.const 0))
          (then (memory.copy (i32.add (local.get $pa) (local.get $la)) (local.get $pb) (local.get $lb)))
        )
        (i32.store offset=4 (local.get $aa) (local.get $new_len))
        (return (local.get $a))
      )
    )
    ;; COW allocation with amortized geometric growth headroom
    (local.set $target_cap (local.get $new_len))
    (if (i32.and (i32.gt_u (local.get $ca) (i32.const 0)) (i32.le_u (local.get $ca) (i32.const 8388608)))
      (then
        (if (i32.gt_u (i32.shl (local.get $ca) (i32.const 1)) (local.get $target_cap))
          (then (local.set $target_cap (i32.shl (local.get $ca) (i32.const 1))))
        )
      )
    )
    (local.set $n_words (i32.shr_u (i32.add (local.get $target_cap) (i32.const 7)) (i32.const 3)))
    (local.set $dst (call $__v70_alloc_words (local.get $n_words)))
    (if (i32.gt_u (local.get $la) (i32.const 0))
      (then (memory.copy (local.get $dst) (local.get $pa) (local.get $la)))
    )
    (if (i32.gt_u (local.get $lb) (i32.const 0))
      (then (memory.copy (i32.add (local.get $dst) (local.get $la)) (local.get $pb) (local.get $lb)))
    )
    (call $__v70_alloc_hdr (local.get $dst) (local.get $new_len) (i32.shl (local.get $n_words) (i32.const 3)) (i32.const 1))
  )

  (func $__v70_str_slice (param $s i64) (param $lo i64) (param $hi i64) (result i64)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local $lo32 i32) (local $hi32 i32) (local $sub_len i32) (local $n_words i32) (local $dst i32)
    (local.set $addr (call $__v70_hdr_addr (local.get $s)))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i32.or (i64.gt_u (local.get $lo) (local.get $hi)) (i64.gt_u (local.get $hi) (i64.extend_i32_u (local.get $len))))
      (then (unreachable))
    )
    (local.set $lo32 (i32.wrap_i64 (local.get $lo)))
    (local.set $hi32 (i32.wrap_i64 (local.get $hi)))
    (if (i32.lt_u (local.get $lo32) (local.get $len))
      (then
        (if (i32.eq (i32.and (i32.load8_u (i32.add (local.get $ptr) (local.get $lo32))) (i32.const 192)) (i32.const 128))
          (then (unreachable))
        )
      )
    )
    (if (i32.lt_u (local.get $hi32) (local.get $len))
      (then
        (if (i32.eq (i32.and (i32.load8_u (i32.add (local.get $ptr) (local.get $hi32))) (i32.const 192)) (i32.const 128))
          (then (unreachable))
        )
      )
    )
    (local.set $sub_len (i32.sub (local.get $hi32) (local.get $lo32)))
    (local.set $n_words (i32.shr_u (i32.add (local.get $sub_len) (i32.const 7)) (i32.const 3)))
    (local.set $dst (call $__v70_alloc_words (local.get $n_words)))
    (if (i32.gt_u (local.get $sub_len) (i32.const 0))
      (then (memory.copy (local.get $dst) (i32.add (local.get $ptr) (local.get $lo32)) (local.get $sub_len)))
    )
    (call $__v70_alloc_hdr (local.get $dst) (local.get $sub_len) (i32.shl (local.get $n_words) (i32.const 3)) (i32.const 1))
  )

  (func $__v70_str_find (param $hay i64) (param $ndl i64) (result i32)
    (local $ha i32) (local $na i32) (local $hp i32) (local $np i32)
    (local $hl i32) (local $nl i32) (local $limit i32) (local $i i32) (local $j i32) (local $ok i32)
    (local.set $ha (call $__v70_hdr_addr (local.get $hay)))
    (local.set $na (call $__v70_hdr_addr (local.get $ndl)))
    (local.set $hp (i32.load offset=0 (local.get $ha)))
    (local.set $hl (i32.load offset=4 (local.get $ha)))
    (local.set $np (i32.load offset=0 (local.get $na)))
    (local.set $nl (i32.load offset=4 (local.get $na)))
    (if (i32.eqz (local.get $nl))
      (then (return (call $__v70_make_option (i32.const 1) (i64.const 0))))
    )
    (if (i32.gt_u (local.get $nl) (local.get $hl))
      (then (return (call $__v70_make_option (i32.const 0) (i64.const 0))))
    )
    (local.set $limit (i32.sub (local.get $hl) (local.get $nl)))
    (local.set $i (i32.const 0))
    (block $find_done
      (loop $find_outer
        (br_if $find_done (i32.gt_u (local.get $i) (local.get $limit)))
        (local.set $j (i32.const 0))
        (local.set $ok (i32.const 1))
        (block $inner_done
          (loop $find_inner
            (br_if $inner_done (i32.ge_u (local.get $j) (local.get $nl)))
            (if (i32.ne
                  (i32.load8_u (i32.add (local.get $hp) (i32.add (local.get $i) (local.get $j))))
                  (i32.load8_u (i32.add (local.get $np) (local.get $j))))
              (then
                (local.set $ok (i32.const 0))
                (br $inner_done)
              )
            )
            (local.set $j (i32.add (local.get $j) (i32.const 1)))
            (br $find_inner)
          )
        )
        (if (local.get $ok)
          (then (return (call $__v70_make_option (i32.const 1) (i64.extend_i32_u (local.get $i)))))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $find_outer)
      )
    )
    (call $__v70_make_option (i32.const 0) (i64.const 0))
  )

  (func $__v70_str_starts_with (param $s i64) (param $p i64) (result i32)
    (local $sa i32) (local $pa i32) (local $sp i32) (local $pp i32)
    (local $sl i32) (local $pl i32) (local $i i32)
    (local.set $sa (call $__v70_hdr_addr (local.get $s)))
    (local.set $pa (call $__v70_hdr_addr (local.get $p)))
    (local.set $sp (i32.load offset=0 (local.get $sa)))
    (local.set $sl (i32.load offset=4 (local.get $sa)))
    (local.set $pp (i32.load offset=0 (local.get $pa)))
    (local.set $pl (i32.load offset=4 (local.get $pa)))
    (if (i32.gt_u (local.get $pl) (local.get $sl))
      (then (return (i32.const 0)))
    )
    (local.set $i (i32.const 0))
    (block $sw_done
      (loop $sw_lp
        (br_if $sw_done (i32.ge_u (local.get $i) (local.get $pl)))
        (if (i32.ne
              (i32.load8_u (i32.add (local.get $sp) (local.get $i)))
              (i32.load8_u (i32.add (local.get $pp) (local.get $i))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $sw_lp)
      )
    )
    (i32.const 1)
  )

  (func $__v70_str_parse_u64 (param $s i64) (result i32)
    (local $addr i32) (local $ptr i32) (local $len i32)
    (local $i i32) (local $b i32) (local $d i64) (local $acc i64)
    (local.set $addr (call $__v70_hdr_addr (local.get $s)))
    (local.set $ptr (i32.load offset=0 (local.get $addr)))
    (local.set $len (i32.load offset=4 (local.get $addr)))
    (if (i32.eqz (local.get $len))
      (then (return (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.const 1))))
    )
    (local.set $acc (i64.const 0))
    (local.set $i (i32.const 0))
    (block $p_done
      (loop $p_lp
        (br_if $p_done (i32.ge_u (local.get $i) (local.get $len)))
        (local.set $b (i32.load8_u (i32.add (local.get $ptr) (local.get $i))))
        (if (i32.or (i32.lt_u (local.get $b) (i32.const 48)) (i32.gt_u (local.get $b) (i32.const 57)))
          (then (return (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.const 2))))
        )
        (local.set $d (i64.extend_i32_u (i32.sub (local.get $b) (i32.const 48))))
        (if (i32.or
              (i64.gt_u (local.get $acc) (i64.const 1844674407370955161))
              (i32.and (i64.eq (local.get $acc) (i64.const 1844674407370955161)) (i64.gt_u (local.get $d) (i64.const 5))))
          (then (return (call $__v70_make_result (i32.const 1) (i64.const 0) (i64.const 3))))
        )
        (local.set $acc (i64.add (i64.mul (local.get $acc) (i64.const 10)) (local.get $d)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $p_lp)
      )
    )
    (call $__v70_make_result (i32.const 0) (local.get $acc) (i64.const 0))
  )

  (func $__v70_str_from_u64 (param $n i64) (result i64)
    (local $dst i32) (local $pos i32) (local $len i32) (local $cur i64) (local $rem i64)
    (local.set $dst (call $__v70_alloc_words (i32.const 3)))
    (if (i64.eqz (local.get $n))
      (then
        (i32.store8 (local.get $dst) (i32.const 48))
        (return (call $__v70_alloc_hdr (local.get $dst) (i32.const 1) (i32.const 24) (i32.const 1)))
      )
    )
    (local.set $cur (local.get $n))
    (local.set $pos (i32.const 24))
    (block $fmt_done
      (loop $fmt_lp
        (br_if $fmt_done (i64.eqz (local.get $cur)))
        (local.set $pos (i32.sub (local.get $pos) (i32.const 1)))
        (local.set $rem (i64.rem_u (local.get $cur) (i64.const 10)))
        (i32.store8 (i32.add (local.get $dst) (local.get $pos)) (i32.add (i32.const 48) (i32.wrap_i64 (local.get $rem))))
        (local.set $cur (i64.div_u (local.get $cur) (i64.const 10)))
        (br $fmt_lp)
      )
    )
    (local.set $len (i32.sub (i32.const 24) (local.get $pos)))
    (memory.copy (local.get $dst) (i32.add (local.get $dst) (local.get $pos)) (local.get $len))
    (call $__v70_alloc_hdr (local.get $dst) (local.get $len) (i32.const 24) (i32.const 1))
  )
"#;
