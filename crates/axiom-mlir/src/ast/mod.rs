#![forbid(unsafe_code)]

pub mod block;
pub mod module;
pub mod ops;
pub mod printer;
pub mod region;
pub mod types;
pub mod values;

pub use block::MlirBlock;
pub use module::MlirModule;
pub use ops::{MlirAttr, MlirOp};
pub use printer::MlirPrinter;
pub use region::MlirRegion;
pub use types::MlirType;
pub use values::MlirValue;
