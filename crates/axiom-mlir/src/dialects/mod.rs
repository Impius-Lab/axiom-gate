#![forbid(unsafe_code)]

pub mod arith;
pub mod axiom;
pub mod circt;
pub mod func;
pub mod gpu;
pub mod memref;
pub mod scf;

pub use arith::ArithDialect;
pub use axiom::AxiomDialect;
pub use circt::CirctDialect;
pub use func::FuncDialect;
pub use gpu::GpuDialect;
pub use memref::MemRefDialect;
pub use scf::ScfDialect;
