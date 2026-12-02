#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwPort, HwReg, HwType, PipelineStage, PortDirection, Signal, SpatialCircuit,
    StageOp,
};
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::bytecode::reader::decode_bytecode;
use axiom_mlir::bytecode::varint::{BytecodeError, VarintCodec};
use axiom_mlir::bytecode::writer::{emit_section, encode_bytecode, SECTION_IR};
use axiom_mlir::targets::circt::CirctRtlBridge;
use axiom_mlir::targets::gpu::SpirvEmitter;
use axiom_mlir::targets::llvm::validate_ssa;
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};
use wasmi::Val;

#[test]
fn test_swm_013_varint_10th_byte_overflow_and_trailing_section_rejected() {
    // 1. 10th byte > 0x01 in LEB128 u64 must return CorruptVarint
    let mut bad_varint = vec![0x80u8; 9];
    bad_varint.push(0x02);
    let mut cursor = &bad_varint[..];
    assert_eq!(
        VarintCodec::decode_u64(&mut cursor),
        Err(BytecodeError::CorruptVarint)
    );

    // Boundary: u64::MAX (9 bytes of 0xFF + 10th byte 0x01) must still decode cleanly
    let mut max_buf = Vec::new();
    VarintCodec::encode_u64(u64::MAX, &mut max_buf);
    let mut max_cursor = &max_buf[..];
    assert_eq!(VarintCodec::decode_u64(&mut max_cursor), Ok(u64::MAX));

    // 2. Trailing unauthenticated SECTION_IR appended AFTER valid BLAKE3 footer must be rejected
    let benign = MlirModule::new("benign_mod");
    let mut tampered = encode_bytecode(&benign).expect("encode succeeds");
    let evil_json = br#"{"name":"evil_injected","attributes":[],"body":{"blocks":[]}}"#;
    let mut evil_ir_sec = Vec::new();
    VarintCodec::encode_u64(evil_json.len() as u64, &mut evil_ir_sec);
    evil_ir_sec.extend_from_slice(evil_json);
    emit_section(SECTION_IR, &evil_ir_sec, &mut tampered);

    assert!(
        decode_bytecode(&tampered).is_err(),
        "Trailing unauthenticated SECTION_IR after BLAKE3 footer must be rejected"
    );
}

#[test]
fn test_swm_014_unsigned_u64_wasm_and_llvm_boundaries_and_scalar_ptr_names() {
    let src = r#"
mod u64_remediation

fn aabb_min(a: u64, b: u64) -> u64 with [pure] {
  if a <= b then {
    a
  } else {
    b
  }
}

fn mod_add(a: u64, b: u64, m: u64) -> u64 with [pure] {
  if a >= m - b then {
    a - (m - b)
  } else {
    a + b
  }
}

fn u64_div_rem(node_count: u64, ptr_divisor: u64) -> u64 with [pure] {
  (node_count / ptr_divisor) + (node_count % ptr_divisor)
}
"#;
    let parsed = parse_surface(src).expect("parse succeeds");
    let mut wire_mod = surface_to_wire(&parsed).expect("wire lowering succeeds");
    wire_mod.decls.push(WireDecl::Func(WireFunc::new(
        "u64_div_shr",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Add(
            Box::new(WireExpr::Binary(
                "/".into(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::ConstU64(2)),
            )),
            Box::new(WireExpr::Binary(
                ">>".into(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    )));

    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm compile succeeds");
    let wat = wasm_art.target_text.as_ref().unwrap();
    assert!(wat.contains("(i64.le_u)"), "u64 <= must emit i64.le_u");
    assert!(wat.contains("(i64.ge_u)"), "u64 >= must emit i64.ge_u");
    assert!(wat.contains("(i64.div_u)"), "u64 / must emit i64.div_u");
    assert!(wat.contains("(i64.shr_u)"), "u64 >> must emit i64.shr_u");

    let exec = WasmCompiler::new();
    // aabb_min(u64::MAX, 5) == 5
    let (res_min, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "aabb_min",
            &[Val::I64(u64::MAX as i64), Val::I64(5)],
            Some(50_000),
        )
        .expect("aabb_min executes");
    assert_eq!(res_min[0].i64(), Some(5));

    // WIT kebab-case alias export works identically
    let (res_min_wit, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "aabb-min",
            &[Val::I64(u64::MAX as i64), Val::I64(5)],
            Some(50_000),
        )
        .expect("WIT aabb-min executes");
    assert_eq!(res_min_wit[0].i64(), Some(5));

    // mod_add((1<<63)+5, (1<<63)+5, (1<<63)+10) == (1<<63)
    let high_a = (1u64 << 63) + 5;
    let high_b = (1u64 << 63) + 5;
    let high_m = (1u64 << 63) + 10;
    let (res_mod, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "mod_add",
            &[
                Val::I64(high_a as i64),
                Val::I64(high_b as i64),
                Val::I64(high_m as i64),
            ],
            Some(50_000),
        )
        .expect("mod_add executes");
    assert_eq!(res_mod[0].i64().map(|v| v as u64), Some(1u64 << 63));

    // u64 division & logical right shift on high-bit value 1 << 63
    let (res_div, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "u64_div_shr",
            &[Val::I64((1u64 << 63) as i64), Val::I64(1)],
            Some(50_000),
        )
        .expect("u64_div_shr executes");
    assert_eq!(res_div[0].i64().map(|v| v as u64), Some(1u64 << 63));

    // LLVM IR emission must emit phi nodes and pass strict RHS SSA dominance validation
    let llvm_art = compiler
        .compile_module(&wire_mod, TargetTriple::X86_64Native)
        .expect("LLVM compile succeeds");
    let ll = llvm_art.target_text.as_ref().unwrap();
    assert!(ll.contains("= phi i64"), "LLVM Gamma must emit phi node:\n{ll}");
    assert!(ll.contains("icmp ule i64"));
    assert!(ll.contains("icmp uge i64"));
    assert!(ll.contains("udiv i64"));
    assert!(ll.contains("lshr i64"));
}

#[test]
fn test_swm_042_and_swm_043_let_mut_distinct_slots_and_llvm_dominance() {
    // Two distinct LetMut variables in the same function must NOT alias to address 1024!
    // let mut x = 10; let mut y = 20; x = x + 5; y = y + 30; x * 100 + y => 15 * 100 + 50 = 1550
    let body = WireExpr::LetMut(
        Box::new(WireExpr::ConstU64(10)),
        Box::new(WireExpr::LetMut(
            Box::new(WireExpr::ConstU64(20)),
            Box::new(WireExpr::AssignMut(
                1,
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(1)),
                    Box::new(WireExpr::ConstU64(5)),
                )),
                Box::new(WireExpr::AssignMut(
                    0,
                    Box::new(WireExpr::Add(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(30)),
                    )),
                    Box::new(WireExpr::Add(
                        Box::new(WireExpr::Mul(
                            Box::new(WireExpr::Var(1)),
                            Box::new(WireExpr::ConstU64(100)),
                        )),
                        Box::new(WireExpr::Var(0)),
                    )),
                )),
            )),
        )),
    );
    let func = WireFunc::new(
        "two_mut_slots",
        vec![],
        "u64",
        vec!["pure".into()],
        body,
    );
    let module = WireModule {
        hash: [9u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("LetMut Wasm compile succeeds");
    let exec = WasmCompiler::new();
    let (vals, _) = exec
        .execute_live(&wasm_art.target_bytes, "two_mut_slots", &[], Some(50_000))
        .expect("two_mut_slots executes cleanly without i32/i64 type trap or slot aliasing");
    assert_eq!(vals[0].i64(), Some(1550));

    let llvm_art = compiler
        .compile_module(&module, TargetTriple::X86_64Native)
        .expect("LetMut LLVM compile succeeds");
    let ll = llvm_art.target_text.unwrap();
    assert!(ll.contains("alloca i64"), "LLVM LetMut must emit stack alloca:\n{ll}");

    // Verify validate_ssa catches undefined RHS SSA references
    let bad_ll = r#"
define fastcc i64 @bad_undef() {
entry:
  ret i64 %missing_phi
}
"#;
    assert!(
        validate_ssa(bad_ll).is_err(),
        "validate_ssa must reject undefined RHS SSA value %missing_phi"
    );

    // Explicit WireExpr::Ret body must emit strictly a single `ret` terminator per basic block
    let explicit_ret_mod = WireModule {
        hash: [10u8; 32],
        decls: vec![WireDecl::Func(WireFunc::new(
            "explicit_ret_fn",
            vec!["u64".into()],
            "u64",
            vec!["pure".into()],
            WireExpr::Ret(Box::new(WireExpr::Var(0))),
        ))],
    };
    let explicit_ret_ll = compiler
        .compile_module(&explicit_ret_mod, TargetTriple::X86_64Native)
        .expect("explicit_ret_fn compiles")
        .target_text
        .unwrap();
    let ret_count = explicit_ret_ll
        .lines()
        .filter(|l| l.trim().starts_with("ret "))
        .count();
    assert_eq!(
        ret_count, 1,
        "Explicit WireExpr::Ret body must emit exactly 1 ret terminator:\n{explicit_ret_ll}"
    );
}

#[test]
fn test_swm_044_spirv_decorate_order_ptx_high_ssa_and_circt_compreg_writeport() {
    // 1. SPIR-V validator rejects OpDecorate placed after OpTypeVoid
    let bad_spv = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10,
        0,
        (2 << 16) | 17,
        1,
        (3 << 16) | 14,
        0,
        1,
        (5 << 16) | 15,
        5,
        1,
        u32::from_le_bytes(*b"main"),
        0,
        (2 << 16) | 19,
        2, // OpTypeVoid
        (3 << 16) | 71,
        2,
        3, // OpDecorate AFTER OpTypeVoid -> invalid!
    ];
    assert!(
        SpirvEmitter::validate_spirv(&bad_spv).is_err(),
        "SPIR-V validator must reject OpDecorate after OpTypeVoid"
    );

    // 2. PTX with LetMut (%9001 bufferize constants) stays strictly within declared %rd<N> bound
    let mut_fn = WireFunc::new(
        "ptx_mut_kernel",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::LetMut(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0)))),
            Box::new(WireExpr::Var(0)),
        ),
    );
    let mod_ptx = WireModule {
        hash: [11u8; 32],
        decls: vec![WireDecl::Func(mut_fn)],
    };
    let compiler = AxiomBackendCompiler::new();
    let ptx_art = compiler
        .compile_module(&mod_ptx, TargetTriple::NvvmPtx)
        .expect("PTX compile succeeds");
    let ptx_text = ptx_art.target_text.unwrap();
    assert!(!ptx_text.contains("%rd900"), "PTX must map bufferize SSA IDs densely:\n{ptx_text}");
    assert!(ptx_text.contains("ld.param.u64 %rd0, [param_in0];"));
    assert!(ptx_text.contains("ld.param.u64 %rd1, [param_in1];"));

    // 3. CIRCT single `%` in seq.compreg and WritePort continuous assignment in SV + MLIR
    let circuit = SpatialCircuit {
        name: "swm_044_pipe".into(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "din".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
            HwPort { name: "dout".into(), direction: PortDirection::Out, ty: HwType::Bits(32) },
        ],
        registers: vec![HwReg {
            name: "r0".into(),
            ty: HwType::Bits(32),
            reset_val: 0,
            clk_port: "clk".into(),
            rst_port: "rst".into(),
            next_d: Signal::AluOut("alu0".into()),
        }],
        alus: vec![HwAlu {
            name: "alu0".into(),
            op: AluOp::Add,
            inputs: vec![Signal::Port("din".into()), Signal::Const(1, HwType::Bits(32))],
            out_ty: HwType::Bits(32),
        }],
        stages: vec![PipelineStage {
            stage_idx: 0,
            name: "S0".into(),
            operations: vec![
                StageOp::ComputeAlu("alu0".into()),
                StageOp::WriteReg { reg_name: "r0".into(), src: Signal::AluOut("alu0".into()) },
                StageOp::WritePort { port_name: "dout".into(), src: Signal::RegOut("r0".into()) },
            ],
        }],
    };
    let circt_mlir = CirctRtlBridge::emit_circt_mlir(&circuit).expect("CIRCT MLIR succeeds");
    assert!(!circt_mlir.contains("%%"), "seq.compreg must never emit double %%:\n{circt_mlir}");
    assert!(circt_mlir.contains("%dout = hw.wire %r0_out : i32"));
    let sv = CirctRtlBridge::emit_systemverilog(&circuit).expect("SV succeeds");
    assert!(sv.contains("assign dout = r0_q;"), "SystemVerilog must wire WritePort:\n{sv}");
}

#[test]
fn test_projects_geom_and_crypto_math_regenerate_and_execute_live() {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();

    let compiler = AxiomBackendCompiler::new();
    let exec = WasmCompiler::new();

    // 1. Regenerate and verify projects/axiom_geom_math/bin/{geom_math.wasm, geom_math.ll}
    let geom_src_path = repo_root.join("projects/axiom_geom_math/src/lib.axiom");
    let geom_src = std::fs::read_to_string(&geom_src_path).expect("read geom_math lib.axiom");
    let geom_parsed = parse_surface(&geom_src).expect("parse geom_math");
    let geom_wire = surface_to_wire(&geom_parsed).expect("lower geom_math to wire");

    let geom_wasm = compiler
        .compile_module(&geom_wire, TargetTriple::Wasm32Wasi)
        .expect("compile geom_math.wasm");
    let geom_ll = compiler
        .compile_module(&geom_wire, TargetTriple::X86_64Native)
        .expect("compile geom_math.ll");

    std::fs::write(
        repo_root.join("projects/axiom_geom_math/bin/geom_math.wasm"),
        &geom_wasm.target_bytes,
    )
    .expect("write geom_math.wasm");
    std::fs::write(
        repo_root.join("projects/axiom_geom_math/bin/geom_math.ll"),
        &geom_ll.target_bytes,
    )
    .expect("write geom_math.ll");

    let (res_min, _) = exec
        .execute_live(
            &geom_wasm.target_bytes,
            "aabb_min",
            &[Val::I64(u64::MAX as i64), Val::I64(5)],
            Some(50_000),
        )
        .expect("live aabb_min(u64::MAX, 5)");
    assert_eq!(res_min[0].i64(), Some(5));

    // 2. Regenerate and verify projects/axiom_crypto_math/bin/{crypto_math.wasm, crypto_math.ll}
    let crypto_src_path = repo_root.join("projects/axiom_crypto_math/src/lib.axiom");
    let crypto_src = std::fs::read_to_string(&crypto_src_path).expect("read crypto_math lib.axiom");
    let crypto_parsed = parse_surface(&crypto_src).expect("parse crypto_math");
    let crypto_wire = surface_to_wire(&crypto_parsed).expect("lower crypto_math to wire");

    let crypto_wasm = compiler
        .compile_module(&crypto_wire, TargetTriple::Wasm32Wasi)
        .expect("compile crypto_math.wasm");
    let crypto_ll = compiler
        .compile_module(&crypto_wire, TargetTriple::X86_64Native)
        .expect("compile crypto_math.ll");

    std::fs::write(
        repo_root.join("projects/axiom_crypto_math/bin/crypto_math.wasm"),
        &crypto_wasm.target_bytes,
    )
    .expect("write crypto_math.wasm");
    std::fs::write(
        repo_root.join("projects/axiom_crypto_math/bin/crypto_math.ll"),
        &crypto_ll.target_bytes,
    )
    .expect("write crypto_math.ll");

    let high_a = (1u64 << 63) + 5;
    let high_b = (1u64 << 63) + 5;
    let high_m = (1u64 << 63) + 10;
    let (res_mod, _) = exec
        .execute_live(
            &crypto_wasm.target_bytes,
            "mod_add",
            &[
                Val::I64(high_a as i64),
                Val::I64(high_b as i64),
                Val::I64(high_m as i64),
            ],
            Some(50_000),
        )
        .expect("live mod_add((1<<63)+5, (1<<63)+5, (1<<63)+10)");
    assert_eq!(res_mod[0].i64().map(|v| v as u64), Some(1u64 << 63));
}
