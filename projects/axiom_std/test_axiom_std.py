#!/usr/bin/env python3
"""End-to-End Verification & Wasm/Native Parity Suite for projects/axiom_std (52 Verified Items)."""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

import pytest
import wasmtime

PROJECT_DIR = Path(__file__).resolve().parent
REPO_ROOT = PROJECT_DIR.parent.parent
PYTHON_SDK_DIR = REPO_ROOT / "python"
SRC_PATH = PROJECT_DIR / "src" / "lib.axiom"
WIT_PATH = PROJECT_DIR / "axiom_std.wit"
WASM_PATH = PROJECT_DIR / "bin" / "axiom_std.wasm"
PCC_PATH = PROJECT_DIR / "bin" / "axiom_std.pcc.json"
DLL_EXT = "dll" if os.name == "nt" else ("dylib" if sys.platform == "darwin" else "so")
DLL_NAME = f"axiom_std.{DLL_EXT}" if os.name == "nt" else f"libaxiom_std.{DLL_EXT}"
DLL_PATH = PROJECT_DIR / "bin" / DLL_NAME
DLL_PCC_PATH = PROJECT_DIR / "bin" / f"{DLL_NAME}.pcc.json"
HEADER_PATH = PROJECT_DIR / "bin" / "axiom_std.h"

if str(PYTHON_SDK_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_SDK_DIR))

from axiom_sdk.client import VerifiedNativeModule  # noqa: E402


def _tool_env() -> dict[str, str]:
    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    local_bin = str(Path.home() / ".local" / "bin")
    venv_bin = str(REPO_ROOT / "experiments" / ".venv" / "bin")
    venv_scripts = str(REPO_ROOT / "experiments" / ".venv" / "Scripts")
    env["PATH"] = os.pathsep.join([cargo_bin, local_bin, venv_bin, venv_scripts, env.get("PATH", "")])
    env["AXIOM_WORKSPACE_ROOT"] = str(REPO_ROOT)
    return env


def _axiom_exe() -> Path:
    bin_name = "axiom.exe" if os.name == "nt" else "axiom"
    rel = REPO_ROOT / "target" / "release" / bin_name
    deb = REPO_ROOT / "target" / "debug" / bin_name
    candidates = [p for p in (rel, deb) if p.is_file()]
    assert candidates, f"Missing compiled axiom CLI binary under {REPO_ROOT / 'target'}"
    return max(candidates, key=lambda p: p.stat().st_mtime)


def _axiom_run(
    target: Path,
    func: str,
    args: list[str],
    backend: str = "wasm",
) -> dict:
    cmd = [
        str(_axiom_exe()),
        "run",
        str(target),
        "--fn",
        func,
        "--backend",
        backend,
        "--json",
    ]
    for a in args:
        cmd.extend(["--arg", a])
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=_tool_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, (
        f"axiom run ({backend}) {func}{args} failed (rc={proc.returncode}):\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    )
    data = json.loads(proc.stdout)
    assert data["status"] == "SUCCESS"
    assert data["verified"] is True
    assert data["tier3_pcc_verified"] is True
    return data


def test_axiom_std_manifest_cnf_and_item_counts() -> None:
    assert SRC_PATH.is_file(), f"Missing {SRC_PATH}"
    assert WIT_PATH.is_file(), f"Missing {WIT_PATH}"
    assert WASM_PATH.is_file(), f"Missing {WASM_PATH}"
    assert PCC_PATH.is_file(), f"Missing {PCC_PATH}"
    assert DLL_PATH.is_file(), f"Missing {DLL_PATH}"
    assert DLL_PCC_PATH.is_file(), f"Missing {DLL_PCC_PATH}"
    assert HEADER_PATH.is_file(), f"Missing {HEADER_PATH}"

    src_text = SRC_PATH.read_text(encoding="utf-8")
    type_lines = [ln for ln in src_text.splitlines() if ln.startswith("type ")]
    fn_lines = [ln for ln in src_text.splitlines() if ln.startswith("fn ")]
    total_decls = len(type_lines) + len(fn_lines)
    assert len(type_lines) >= 6, f"Expected >= 6 core type declarations, got {len(type_lines)}"
    assert len(fn_lines) >= 46, f"Expected >= 46 verified functions, got {len(fn_lines)}"
    assert total_decls >= 52, f"Expected >= 52 total declarations (>= 42 SLA), got {total_decls}"

    for required_type in (
        "OptionU64",
        "OptionI64",
        "OptionF64",
        "ResultU64",
        "Ordering",
        "SpanU64",
        "Q32Interval",
    ):
        assert f"type {required_type} =" in src_text

    # Verify CNF idempotency and standalone TCB PCC bundle verification
    cnf_proc = subprocess.run(
        [str(_axiom_exe()), "cnf", "--check", str(SRC_PATH)],
        cwd=str(REPO_ROOT),
        env=_tool_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cnf_proc.returncode == 0, f"lib.axiom is not in CNF: {cnf_proc.stderr}"

    for pcc_file in (PCC_PATH, DLL_PCC_PATH):
        cert_proc = subprocess.run(
            [str(_axiom_exe()), "verify-cert", str(pcc_file)],
            cwd=str(REPO_ROOT),
            env=_tool_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        assert cert_proc.returncode == 0, f"TCB verify-cert rejected {pcc_file}: {cert_proc.stderr}"
        assert '"ACCEPTED"' in cert_proc.stdout


def test_axiom_std_legacy_16_kernels_wasm_and_native() -> None:
    engine = wasmtime.Engine()
    store = wasmtime.Store(engine)
    module = wasmtime.Module.from_file(engine, str(WASM_PATH))
    instance = wasmtime.Instance(store, module, [])
    exports = instance.exports(store)

    # 1. RingBuffer / Circular Queue (4)
    assert exports.get("ring_next_idx")(store, 7, 7) == 0
    assert exports.get("ring_next_idx")(store, 4, 7) == 5
    assert exports.get("ring_count")(store, 19, 12) == 7
    assert exports.get("ring_free_slots")(store, 7, 16) == 9
    assert exports.get("ring_is_full")(store, 16, 16) == 1
    assert exports.get("ring_is_full")(store, 15, 16) == 0

    # 2. Arena & Alignment Math (4)
    assert exports.get("align_up_pow2")(store, 13, 7) == 16
    assert exports.get("align_up_pow2")(store, 16, 7) == 16
    assert exports.get("arena_can_alloc")(store, 48, 16, 64) == 1
    assert exports.get("arena_can_alloc")(store, 56, 16, 64) == 0
    assert exports.get("arena_bump_offset")(store, 48, 16, 64) == 64
    assert exports.get("slab_slot_index")(store, 109, 100, 7) == 1

    # 3. Bitset & Capability Masks (4)
    assert exports.get("bitset_set")(store, 0b0101, 0b1010) == 0b1111
    assert exports.get("bitset_intersect")(store, 0b1101, 0b0111) == 0b0101
    assert exports.get("bitset_toggle")(store, 0b1100, 0b0110) == 0b1010
    assert exports.get("mask_is_subset")(store, 0b0101, 0b1111) == 1
    assert exports.get("mask_is_subset")(store, 0b1001, 0b0111) == 0

    # 4. 1D/2D Interval & Collision Primitives (4)
    assert exports.get("clamp_u64")(store, 4, 10, 20) == 10
    assert exports.get("clamp_u64")(store, 14, 10, 20) == 14
    assert exports.get("point_in_interval")(store, 15, 10, 20) == 1
    assert exports.get("point_in_interval")(store, 25, 10, 20) == 0
    assert exports.get("interval_overlaps")(store, 10, 20, 15, 30) == 1
    assert exports.get("interval_overlaps")(store, 10, 14, 15, 30) == 0
    assert exports.get("interval_span")(store, 12, 30) == 18

    with VerifiedNativeModule.load(DLL_PATH, DLL_PCC_PATH, axiom_bin=_axiom_exe()) as nmod:
        assert nmod.ring_next_idx(7, 7) == 0
        assert nmod.align_up_pow2(13, 7) == 16
        assert nmod.bitset_intersect(0b1101, 0b0111) == 0b0101
        assert nmod.interval_overlaps(10, 20, 15, 30) == 1


def test_axiom_std_math_bitwise_hash_and_adts_wasm_and_native() -> None:
    with VerifiedNativeModule.load(DLL_PATH, DLL_PCC_PATH, axiom_bin=_axiom_exe()) as nmod:
        # Math & Bitwise
        assert nmod.gcd_u64(48, 18) == 6
        assert nmod.gcd_u64(0, 37) == 37
        assert nmod.gcd_u64(0, 0) == 0
        assert nmod.isqrt_u64(0) == 0
        assert nmod.isqrt_u64(1) == 1
        assert nmod.isqrt_u64(144) == 12
        assert nmod.isqrt_u64(150) == 12
        assert nmod.isqrt_u64((1 << 64) - 1) == 4294967295
        assert nmod.pow_mod_u64(2, 10, 1000) == 24
        assert nmod.pow_mod_u64(7, 13, 1000000007) == pow(7, 13, 1000000007)
        assert nmod.abs_diff_u64(10, 25) == 15
        assert nmod.abs_diff_u64(25, 10) == 15
        assert nmod.clamp_i64(-50, -10, 20) == -10
        assert nmod.clamp_i64(7, -10, 20) == 7
        assert nmod.clamp_i64(99, -10, 20) == 20
        assert nmod.min_u64(42, 19) == 19
        assert nmod.max_u64(42, 19) == 42
        assert math.isclose(nmod.lerp_f64(10.0, 30.0, 0.25), 15.0, rel_tol=0.0, abs_tol=1e-12)
        assert math.isclose(nmod.smoothstep_f64(0.0, 10.0, 5.0), 0.5, rel_tol=0.0, abs_tol=1e-12)
        assert nmod.smoothstep_f64(0.0, 10.0, -5.0) == 0.0
        assert nmod.smoothstep_f64(0.0, 10.0, 15.0) == 1.0

        x_rot = 0x0123456789ABCDEF
        expected_rotl = ((x_rot << 13) | (x_rot >> 51)) & ((1 << 64) - 1)
        expected_rotr = ((x_rot >> 13) | (x_rot << 51)) & ((1 << 64) - 1)
        assert (nmod.rotl64(x_rot, 13) & ((1 << 64) - 1)) == expected_rotl
        assert (nmod.rotr64(x_rot, 13) & ((1 << 64) - 1)) == expected_rotr
        assert (nmod.rotr64(nmod.rotl64(x_rot, 29), 29) & ((1 << 64) - 1)) == x_rot

        for sv in (0, -1, 1, -2, 2, -123456789, 123456789, -(1 << 63), (1 << 63) - 1):
            enc = nmod.zigzag_encode_i64(sv) & ((1 << 64) - 1)
            dec = nmod.zigzag_decode_u64(enc)
            assert dec == sv

        # Hashing & PRNG
        msg = list(b"axiom-v5.0")
        fnv = 14695981039346656037
        for b in msg:
            fnv = ((fnv ^ b) * 1099511628211) & ((1 << 64) - 1)
        assert (nmod.fnv1a_hash_u8(msg) & ((1 << 64) - 1)) == fnv
        assert (nmod.splitmix64_next(0) & ((1 << 64) - 1)) == 16294208416658607535
        assert (nmod.sipmix_u64(0, 0) & ((1 << 64) - 1)) == 0
        assert (nmod.sipmix_u64(11, 29) & ((1 << 64) - 1)) != 0

        crc_state = 0xFFFFFFFF
        for byte_v in b"123456789":
            crc_state = nmod.crc32_step_u32(crc_state, byte_v) & 0xFFFFFFFF
        assert (crc_state ^ 0xFFFFFFFF) == (zlib.crc32(b"123456789") & 0xFFFFFFFF)

        # ADT functions on Native
        div_ok = nmod.checked_div_result_u64(84, 2).to_dict()
        assert div_ok == {"tag": 0, "variant": "OkU64", "val": 42}
        div_err = nmod.checked_div_result_u64(84, 0).to_dict()
        assert div_err == {"tag": 1, "variant": "ErrU64", "code": 1}

        assert nmod.cmp_u64(3, 9).to_dict() == {"tag": 0, "variant": "Less"}
        assert nmod.cmp_u64(9, 9).to_dict() == {"tag": 1, "variant": "Equal"}
        assert nmod.cmp_u64(12, 9).to_dict() == {"tag": 2, "variant": "Greater"}

    # Verify Wasm <-> Native 1:1 parity via `axiom run`
    for backend in ("wasm", "native"):
        assert _axiom_run(PROJECT_DIR, "gcd_u64", ["48", "18"], backend)["result"] == 6
        assert _axiom_run(PROJECT_DIR, "isqrt_u64", ["144"], backend)["result"] == 12
        assert _axiom_run(PROJECT_DIR, "pow_mod_u64", ["2", "10", "1000"], backend)["result"] == 24
        assert _axiom_run(PROJECT_DIR, "zigzag_decode_u64", ["3"], backend)["result"] == -2
        assert (
            _axiom_run(
                PROJECT_DIR,
                "option_unwrap_or_u64",
                ['{"Some": {"val": 77}}', "9"],
                backend,
            )["result"]
            == 77
        )
        assert (
            _axiom_run(PROJECT_DIR, "option_unwrap_or_u64", ["None", "9"], backend)["result"] == 9
        )
        assert _axiom_run(PROJECT_DIR, "checked_div_result_u64", ["84", "0"], backend)[
            "result"
        ] == {"tag": 1, "variant": "ErrU64", "code": 1}
        assert _axiom_run(PROJECT_DIR, "cmp_u64", ["5", "9"], backend)["result"] == {
            "tag": 0,
            "variant": "Less",
        }
        assert _axiom_run(PROJECT_DIR, "fnv1a_hash_u8", [json.dumps(msg)], backend)["result"] == fnv


def test_axiom_std_multi_slice_algorithms_wasm_and_native() -> None:
    with VerifiedNativeModule.load(DLL_PATH, DLL_PCC_PATH, axiom_bin=_axiom_exe()) as nmod:
        assert nmod.slice_sum_u64([10, 20, 35, 50]) == 115
        assert nmod.slice_min_u64([]).to_dict() == {"tag": 0, "variant": "None"}
        assert nmod.slice_min_u64([42, 7, 19, 88]).to_dict() == {
            "tag": 1,
            "variant": "Some",
            "val": 7,
        }
        assert nmod.slice_max_i64([]).to_dict() == {"tag": 0, "variant": "NoneI64"}
        assert nmod.slice_max_i64([-50, -3, -19]).to_dict() == {
            "tag": 1,
            "variant": "SomeI64",
            "val": -3,
        }
        assert nmod.slice_count_eq_u64([5, 1, 5, 9, 5], 5) == 3
        assert bool(nmod.slice_is_sorted_u64([2, 5, 5, 19])) is True
        assert bool(nmod.slice_is_sorted_u64([2, 9, 5, 19])) is False
        assert nmod.slice_binary_search_u64([10, 20, 35, 50], 35).to_dict() == {
            "tag": 1,
            "variant": "Some",
            "val": 2,
        }
        assert nmod.slice_binary_search_u64([10, 20, 35, 50], 25).to_dict() == {
            "tag": 0,
            "variant": "None",
        }
        assert math.isclose(
            nmod.slice_dot_f64([1.5, -2.0, 4.0], [2.0, 3.5, 0.5]),
            -2.0,
            rel_tol=0.0,
            abs_tol=1e-12,
        )

        axpy_out = [0.0, 0.0, 0.0]
        assert nmod.slice_axpy_f64([1.0, 2.0, 3.0], [10.0, 20.0, 30.0], 2.5, axpy_out) == 3
        assert axpy_out == pytest.approx([12.5, 25.0, 37.5])

        pref_out = [0, 0, 0, 0]
        assert nmod.slice_prefix_sum_u64([3, 1, 4, 2], pref_out) == 10
        assert pref_out == [3, 4, 8, 10]

        rev_buf = [11, 22, 33, 44, 55]
        assert nmod.slice_reverse_inplace_u64(rev_buf) == 5
        assert rev_buf == [55, 44, 33, 22, 11]

    # Wasm <-> Native slice parity via `axiom run` (including mutated `&mut [T]` snapshots!)
    for backend in ("wasm", "native"):
        bs_hit = _axiom_run(
            PROJECT_DIR,
            "slice_binary_search_u64",
            ["[10, 20, 35, 50]", "35"],
            backend,
        )
        assert bs_hit["result"] == {"tag": 1, "variant": "Some", "val": 2}

        pref_run = _axiom_run(
            PROJECT_DIR,
            "slice_prefix_sum_u64",
            ["[3, 1, 4, 2]", "[0, 0, 0, 0]"],
            backend,
        )
        assert pref_run["result"] == 10
        assert pref_run["mutated_slices"]["out"] == [3, 4, 8, 10]

        rev_run = _axiom_run(
            PROJECT_DIR,
            "slice_reverse_inplace_u64",
            ["[11, 22, 33, 44, 55]"],
            backend,
        )
        assert rev_run["result"] == 5
        assert rev_run["mutated_slices"]["buf"] == [55, 44, 33, 22, 11]


def test_external_module_use_axiom_std_wasm_and_native() -> None:
    with tempfile.TemporaryDirectory(prefix="axiom_v50_use_std_") as tmp:
        consumer = Path(tmp) / "consumer.axiom"
        consumer.write_text(
            """mod consumer
use axiom_std

fn locate_scaled_gcd(xs: &[u64], target: u64, span: SpanU64, opt_f: OptionF64) -> u64 with [div]
  ens ret >= 0 {
  let _keep_f: u64 = match opt_f {
    case NoneF64 => 0,
    case SomeF64 { val: _v } => 1,
  };
  let found: OptionU64 = slice_binary_search_u64(xs, target);
  let idx: u64 = option_unwrap_or_u64(found, 0);
  idx + gcd_u64(span.start, span.len) + _keep_f
}
""",
            encoding="utf-8",
        )
        w_res = _axiom_run(
            consumer,
            "locate_scaled_gcd",
            [
                "[10, 20, 35, 50]",
                "35",
                '{"start": 48, "len": 18}',
                '{"SomeF64": {"val": 2.5}}',
            ],
            "wasm",
        )
        n_res = _axiom_run(
            consumer,
            "locate_scaled_gcd",
            [
                "[10, 20, 35, 50]",
                "35",
                '{"start": 48, "len": 18}',
                '{"SomeF64": {"val": 2.5}}',
            ],
            "native",
        )
        # idx=2 + gcd(48,18)=6 + _keep_f=1 == 9
        assert w_res["result"] == 9
        assert n_res["result"] == 9
        assert "axiom_std" in w_res["imported_modules"]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
