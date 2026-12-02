#![forbid(unsafe_code)]

//! Dynamic memory boundary sanitizers and shape validators (`crates/axiom-ffi/src/sanitizer.rs`).
//!
//! Enforces:
//! - Strict natural byte alignment on ingress/egress pointers.
//! - Non-overflowing 32-bit pointer arithmetic (`checked_add`, `checked_mul`).
//! - Containment within guest WebAssembly linear memory (`data_size`).
//! - Maximum buffer cap (default 16 MiB) preventing denial-of-service allocations.
//! - Strict UTF-8 validation on string buffers.
//! - Multi-dimensional matrix and tensor dimension consistency.

use serde::{Deserialize, Serialize};
use wasmi::{AsContext, AsContextMut, Memory};

use crate::error::FfiError;

/// Default maximum buffer size transferable across the FFI boundary (16 MiB).
pub const DEFAULT_MAX_BUFFER_BYTES: usize = 16 * 1024 * 1024;

/// Classification of memory boundary, alignment, and shape sanitization errors.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
pub enum SanitizerError {
    #[error("Pointer overflow: ptr 0x{ptr:08X} + byte_len {byte_len} exceeds u32::MAX")]
    PointerOverflow {
        ptr: u32,
        byte_len: u32,
    },

    #[error("Out-of-bounds pointer: ptr 0x{ptr:08X} + byte_len {byte_len} > memory size {memory_size}")]
    PointerOutOfBounds {
        ptr: u32,
        byte_len: u32,
        memory_size: usize,
    },

    #[error("Misaligned pointer: ptr 0x{ptr:08X} must be aligned to {required_alignment} bytes")]
    MisalignedPointer {
        ptr: u32,
        required_alignment: usize,
    },

    #[error("Buffer capacity exceeded: requested {requested_bytes} bytes, max allowed is {max_allowed_bytes}")]
    BufferCapacityExceeded {
        requested_bytes: usize,
        max_allowed_bytes: usize,
    },

    #[error("Invalid UTF-8 at offset 0x{offset:08X} (valid up to {valid_up_to}): {error_message}")]
    InvalidUtf8 {
        offset: u32,
        valid_up_to: usize,
        error_message: String,
    },

    #[error("Shape dimension overflow: {dim1} * {dim2} overflows addressable size")]
    ShapeDimensionOverflow {
        dim1: u32,
        dim2: u32,
    },

    #[error("Shape mismatch in {context}: expected {expected_len} elements, found {actual_len}")]
    ShapeMismatch {
        expected_len: usize,
        actual_len: usize,
        context: String,
    },

    #[error("Argument count mismatch: expected {expected}, actual {actual}")]
    ArgumentCountMismatch {
        expected: usize,
        actual: usize,
    },

    #[error("Invalid discriminant {discriminant} in {context}")]
    InvalidDiscriminant {
        discriminant: u32,
        context: String,
    },
}

impl From<SanitizerError> for FfiError {
    fn from(err: SanitizerError) -> Self {
        FfiError::SanitizerViolation {
            message: err.to_string(),
        }
    }
}

/// Dynamic memory and slice boundary sanitizer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemorySanitizer {
    max_buffer_bytes: usize,
}

impl Default for MemorySanitizer {
    fn default() -> Self {
        Self::new()
    }
}

impl MemorySanitizer {
    /// Creates a sanitizer with default 16 MiB buffer limit.
    pub fn new() -> Self {
        Self {
            max_buffer_bytes: DEFAULT_MAX_BUFFER_BYTES,
        }
    }

    /// Creates a sanitizer with a custom buffer limit.
    pub fn with_max_buffer(max_bytes: usize) -> Self {
        Self {
            max_buffer_bytes: max_bytes,
        }
    }

    /// Maximum permitted buffer bytes.
    pub fn max_buffer_bytes(&self) -> usize {
        self.max_buffer_bytes
    }

    /// Pre-validates host slice element count and byte size using `checked_mul`,
    /// `<= max_buffer_bytes`, and 32-bit Wasm ABI bounds *prior* to invoking any
    /// untrusted guest allocator (`SWM-039`, `AGENTS.md` §6).
    pub fn validate_host_buffer_bytes(
        &self,
        element_count: usize,
        element_size: usize,
    ) -> Result<u32, SanitizerError> {
        let _elem_i32 = i32::try_from(element_count).map_err(|_| SanitizerError::PointerOverflow {
            ptr: 0,
            byte_len: u32::try_from(element_count).unwrap_or(u32::MAX),
        })?;

        let byte_len = element_count
            .checked_mul(element_size)
            .ok_or(SanitizerError::PointerOverflow {
                ptr: 0,
                byte_len: u32::try_from(element_count).unwrap_or(u32::MAX),
            })?;

        if byte_len > self.max_buffer_bytes {
            return Err(SanitizerError::BufferCapacityExceeded {
                requested_bytes: byte_len,
                max_allowed_bytes: self.max_buffer_bytes,
            });
        }

        let _byte_i32 = i32::try_from(byte_len).map_err(|_| SanitizerError::PointerOverflow {
            ptr: 0,
            byte_len: u32::try_from(byte_len).unwrap_or(u32::MAX),
        })?;

        u32::try_from(byte_len).map_err(|_| SanitizerError::PointerOverflow {
            ptr: 0,
            byte_len: u32::MAX,
        })
    }

    /// Verifies that a set of allocated guest memory slices `(ptr, byte_len)` are
    /// pairwise disjoint (non-overlapping and non-aliasing, `SWM-039`).
    pub fn validate_non_overlapping_slices(slices: &[(u32, usize)]) -> Result<(), FfiError> {
        for i in 0..slices.len() {
            let (ptr_i, len_i) = slices[i];
            if len_i == 0 {
                continue;
            }
            let start_i = ptr_i as u64;
            let end_i = start_i
                .checked_add(len_i as u64)
                .ok_or_else(|| FfiError::SanitizerViolation {
                    message: format!("Guest slice overflow: 0x{ptr_i:08X} + {len_i}"),
                })?;

            for &(ptr_j, len_j) in &slices[(i + 1)..] {
                if len_j == 0 {
                    continue;
                }
                let start_j = ptr_j as u64;
                let end_j = start_j
                    .checked_add(len_j as u64)
                    .ok_or_else(|| FfiError::SanitizerViolation {
                        message: format!("Guest slice overflow: 0x{ptr_j:08X} + {len_j}"),
                    })?;

                if start_i < end_j && start_j < end_i {
                    return Err(FfiError::SanitizerViolation {
                        message: format!(
                            "Aliased or overlapping guest memory slices: [0x{ptr_i:08X}..0x{end_i:08X}) overlaps [0x{ptr_j:08X}..0x{end_j:08X})"
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    /// Validates that `[ptr, ptr + (element_count * sizeof(T)))` is:
    /// 1. Naturally aligned for type `T`.
    /// 2. Non-overflowing in pointer arithmetic.
    /// 3. Within maximum buffer capacity.
    /// 4. Contained within allocated guest linear memory.
    pub fn validate_slice_range<T, C: AsContext>(
        &self,
        memory: &Memory,
        ctx: &C,
        ptr: u32,
        element_count: u32,
    ) -> Result<usize, SanitizerError> {
        let align = std::mem::align_of::<T>();
        let element_size = std::mem::size_of::<T>();

        // 1. Natural byte alignment check
        if !(ptr as usize).is_multiple_of(align) {
            return Err(SanitizerError::MisalignedPointer {
                ptr,
                required_alignment: align,
            });
        }

        // 2. Element count to byte length with overflow check
        let byte_len = element_count
            .checked_mul(element_size as u32)
            .ok_or(SanitizerError::PointerOverflow {
                ptr,
                byte_len: element_count,
            })?;

        // 3. Buffer capacity upper bound
        if (byte_len as usize) > self.max_buffer_bytes {
            return Err(SanitizerError::BufferCapacityExceeded {
                requested_bytes: byte_len as usize,
                max_allowed_bytes: self.max_buffer_bytes,
            });
        }

        // 4. Pointer + byte_len overflow check
        let end_offset = ptr
            .checked_add(byte_len)
            .ok_or(SanitizerError::PointerOverflow { ptr, byte_len })?;

        // 5. Memory boundary containment check
        let mem_size = memory.data_size(ctx);
        if (end_offset as usize) > mem_size {
            return Err(SanitizerError::PointerOutOfBounds {
                ptr,
                byte_len,
                memory_size: mem_size,
            });
        }

        Ok(byte_len as usize)
    }

    /// Reads a validated slice of IEEE-754 `f64` values from guest linear memory.
    pub fn read_f64_slice<C: AsContext>(
        &self,
        memory: &Memory,
        ctx: &C,
        ptr: u32,
        count: u32,
    ) -> Result<Vec<f64>, SanitizerError> {
        let byte_len = self.validate_slice_range::<f64, C>(memory, ctx, ptr, count)?;
        let mut raw_bytes = vec![0u8; byte_len];

        memory
            .read(ctx, ptr as usize, &mut raw_bytes)
            .map_err(|_| SanitizerError::PointerOutOfBounds {
                ptr,
                byte_len: byte_len as u32,
                memory_size: memory.data_size(ctx),
            })?;

        let values: Vec<f64> = raw_bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|&chunk| f64::from_le_bytes(chunk))
            .collect();

        Ok(values)
    }

    /// Writes an `f64` slice into guest linear memory at a validated offset.
    pub fn write_f64_slice<C: AsContextMut>(
        &self,
        memory: &Memory,
        mut ctx: C,
        ptr: u32,
        slice: &[f64],
    ) -> Result<(), SanitizerError> {
        let count_u32 = u32::try_from(slice.len()).map_err(|_| SanitizerError::PointerOverflow {
            ptr,
            byte_len: u32::MAX,
        })?;
        let byte_len = self.validate_slice_range::<f64, _>(memory, &ctx, ptr, count_u32)?;
        let mut raw_bytes = Vec::with_capacity(byte_len);
        for &val in slice {
            raw_bytes.extend_from_slice(&val.to_le_bytes());
        }

        memory
            .write(&mut ctx, ptr as usize, &raw_bytes)
            .map_err(|_| SanitizerError::PointerOutOfBounds {
                ptr,
                byte_len: byte_len as u32,
                memory_size: memory.data_size(&ctx),
            })?;

        Ok(())
    }

    /// Reads and validates a UTF-8 string from guest linear memory.
    pub fn read_string<C: AsContext>(
        &self,
        memory: &Memory,
        ctx: &C,
        ptr: u32,
        len: u32,
    ) -> Result<String, SanitizerError> {
        let byte_len = self.validate_slice_range::<u8, C>(memory, ctx, ptr, len)?;
        let mut raw_bytes = vec![0u8; byte_len];

        memory
            .read(ctx, ptr as usize, &mut raw_bytes)
            .map_err(|_| SanitizerError::PointerOutOfBounds {
                ptr,
                byte_len: byte_len as u32,
                memory_size: memory.data_size(ctx),
            })?;

        std::str::from_utf8(&raw_bytes)
            .map(|s| s.to_string())
            .map_err(|e| SanitizerError::InvalidUtf8 {
                offset: ptr.saturating_add(u32::try_from(e.valid_up_to()).unwrap_or(u32::MAX)),
                valid_up_to: e.valid_up_to(),
                error_message: e.to_string(),
            })
    }

    /// Writes a UTF-8 string into guest linear memory.
    pub fn write_string<C: AsContextMut>(
        &self,
        memory: &Memory,
        mut ctx: C,
        ptr: u32,
        s: &str,
    ) -> Result<(), SanitizerError> {
        let bytes = s.as_bytes();
        let len_u32 = u32::try_from(bytes.len()).map_err(|_| SanitizerError::PointerOverflow {
            ptr,
            byte_len: u32::MAX,
        })?;
        self.validate_slice_range::<u8, _>(memory, &ctx, ptr, len_u32)?;

        memory
            .write(&mut ctx, ptr as usize, bytes)
            .map_err(|_| SanitizerError::PointerOutOfBounds {
                ptr,
                byte_len: len_u32,
                memory_size: memory.data_size(&ctx),
            })?;

        Ok(())
    }

    /// Validates 2D matrix shape parameters preventing arithmetic overflows.
    pub fn validate_matrix_shape(
        rows: u32,
        cols: u32,
        actual_len: usize,
        name: &str,
    ) -> Result<(), SanitizerError> {
        let expected_len = rows
            .checked_mul(cols)
            .ok_or(SanitizerError::ShapeDimensionOverflow {
                dim1: rows,
                dim2: cols,
            })? as usize;

        if expected_len != actual_len {
            return Err(SanitizerError::ShapeMismatch {
                expected_len,
                actual_len,
                context: format!("Matrix '{name}' ({rows}x{cols})"),
            });
        }

        Ok(())
    }

    /// Validates DGEMM matrix multiplication dimension constraints:
    /// A: (m x k) if not trans_a else (k x m)
    /// B: (k x n) if not trans_b else (n x k)
    /// C: (m x n)
    #[allow(clippy::too_many_arguments)]
    pub fn validate_dgemm_shapes(
        trans_a: bool,
        trans_b: bool,
        m: u32,
        n: u32,
        k: u32,
        a_len: usize,
        b_len: usize,
        c_len: usize,
    ) -> Result<(), SanitizerError> {
        let (a_rows, a_cols) = if trans_a { (k, m) } else { (m, k) };
        let (b_rows, b_cols) = if trans_b { (n, k) } else { (k, n) };

        Self::validate_matrix_shape(a_rows, a_cols, a_len, "A")?;
        Self::validate_matrix_shape(b_rows, b_cols, b_len, "B")?;
        Self::validate_matrix_shape(m, n, c_len, "C")?;

        Ok(())
    }

    /// Validates vector pair length equivalence (e.g. for dot product).
    pub fn validate_vector_pair_lengths(
        a_len: usize,
        b_len: usize,
        context: &str,
    ) -> Result<(), SanitizerError> {
        if a_len != b_len {
            return Err(SanitizerError::ShapeMismatch {
                expected_len: a_len,
                actual_len: b_len,
                context: context.to_string(),
            });
        }
        Ok(())
    }
}

/// Ingress sanitizer alias.
pub type IngressSanitizer = MemorySanitizer;
/// Egress sanitizer alias.
pub type EgressSanitizer = MemorySanitizer;
/// Matrix shape sanitizer alias.
pub type MatrixSanitizer = MemorySanitizer;
