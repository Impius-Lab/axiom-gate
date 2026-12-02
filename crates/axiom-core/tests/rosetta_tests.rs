use axiom_core::rosetta::*;

#[test]
fn test_rosetta_stone_builders() {
    let m1 = build_rosetta_01_tensor_matmul();
    assert_eq!(m1.name, "tensor_matmul");
    assert_eq!(m1.declarations.len(), 1);

    let m2 = build_rosetta_02_agent_task_scheduler();
    assert_eq!(m2.name, "agent_task_scheduler");
    assert_eq!(m2.declarations.len(), 2);

    let m3 = build_rosetta_03_perceus_tree_fusion();
    assert_eq!(m3.name, "perceus_tree_fusion");
    assert_eq!(m3.declarations.len(), 2);

    let m4 = build_rosetta_04_merkle_dag_consensus();
    assert_eq!(m4.name, "merkle_dag_consensus");
    assert_eq!(m4.declarations.len(), 1);

    let m5 = build_rosetta_05_verified_crypto_keccak();
    assert_eq!(m5.name, "verified_crypto_keccak");
    assert_eq!(m5.declarations.len(), 1);
}
