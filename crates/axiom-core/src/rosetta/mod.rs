#![forbid(unsafe_code)]

pub mod modules;

pub use modules::{
    build_rosetta_01_tensor_matmul, build_rosetta_02_agent_task_scheduler,
    build_rosetta_03_perceus_tree_fusion, build_rosetta_04_merkle_dag_consensus,
    build_rosetta_05_verified_crypto_keccak,
};
