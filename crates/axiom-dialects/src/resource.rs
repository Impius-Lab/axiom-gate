#![forbid(unsafe_code)]

//! Milestone P3-W1A: Resource Governance Dialect (`resource`)
//! Implements FEAT-P3-11 (linear uncopyable GasToken, OutOfGas trap, and TimeoutGuard).

use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};

/// Traps emitted when a resource quota or watchdog duration is exceeded.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error, Serialize, Deserialize)]
pub enum ResourceTrap {
    #[error("Gas quota exhausted: requested {requested} units, but only {available} available")]
    OutOfGas { requested: u64, available: u64 },

    #[error("Execution timeout: limit {limit_ms}ms exceeded (elapsed {elapsed_ms}ms)")]
    Timeout { limit_ms: u64, elapsed_ms: u64 },

    #[error("Memory quota exceeded: requested {requested_bytes} bytes, limit {limit_bytes} bytes")]
    OutOfMemory {
        requested_bytes: u64,
        limit_bytes: u64,
    },
}

/// Linear uncopyable capability tracking computation gas quota.
/// Strictly omits `Clone` and `Copy` to enforce affine/linear move semantics.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GasToken {
    units: u64,
}

impl GasToken {
    /// Mints a fresh gas capability with specified quota.
    pub fn new(quota: u64) -> Self {
        Self { units: quota }
    }

    /// Returns currently available gas units without consuming the token.
    #[inline]
    pub fn remaining(&self) -> u64 {
        self.units
    }

    /// Consumes gas amount by taking ownership of the token.
    /// Returns decremented token on success, or OutOfGas trap on exhaustion.
    pub fn consume(self, amount: u64) -> Result<Self, ResourceTrap> {
        if self.units >= amount {
            Ok(Self {
                units: self.units - amount,
            })
        } else {
            Err(ResourceTrap::OutOfGas {
                requested: amount,
                available: self.units,
            })
        }
    }

    /// Splits gas token into a sub-task token and remainder token.
    /// Preserves strict conservation of gas units: child.units + remainder.units == original.units.
    pub fn split(self, sub_quota: u64) -> Result<(Self, Self), ResourceTrap> {
        if self.units >= sub_quota {
            let child = Self { units: sub_quota };
            let remainder = Self {
                units: self.units - sub_quota,
            };
            Ok((child, remainder))
        } else {
            Err(ResourceTrap::OutOfGas {
                requested: sub_quota,
                available: self.units,
            })
        }
    }

    /// Merges two gas tokens, collecting remaining child gas back into parent scope.
    pub fn merge(self, other: Self) -> Self {
        Self {
            units: self.units.saturating_add(other.units),
        }
    }

    /// Destroys the token and returns total burned gas units for telemetry.
    pub fn burn(self) -> u64 {
        self.units
    }

    /// Certifies the postcondition invariant: gas_out <= gas_in.
    pub fn certify_bound(gas_in: &GasToken, gas_out: &GasToken) -> bool {
        gas_out.remaining() <= gas_in.remaining()
    }
}

/// Virtual step-based timeout guard for deterministic simulation and verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualTimeoutGuard {
    max_steps: u64,
    current_steps: u64,
}

impl VirtualTimeoutGuard {
    pub fn new(max_steps: u64) -> Self {
        Self {
            max_steps,
            current_steps: 0,
        }
    }

    pub fn tick(&mut self) -> Result<(), ResourceTrap> {
        self.current_steps += 1;
        if self.current_steps > self.max_steps {
            Err(ResourceTrap::Timeout {
                limit_ms: self.max_steps,
                elapsed_ms: self.current_steps,
            })
        } else {
            Ok(())
        }
    }

    pub fn steps_remaining(&self) -> u64 {
        self.max_steps.saturating_sub(self.current_steps)
    }
}

/// Wall-clock timeout watchdog enforcing execution deadlines.
pub struct WallTimeoutGuard {
    start: Instant,
    limit: Duration,
}

impl WallTimeoutGuard {
    pub fn start(limit_ms: u64) -> Self {
        Self {
            start: Instant::now(),
            limit: Duration::from_millis(limit_ms),
        }
    }

    pub fn check(&self) -> Result<(), ResourceTrap> {
        let elapsed = self.start.elapsed();
        if elapsed > self.limit {
            Err(ResourceTrap::Timeout {
                limit_ms: self.limit.as_millis() as u64,
                elapsed_ms: elapsed.as_millis() as u64,
            })
        } else {
            Ok(())
        }
    }

    pub fn with_timeout<T, F>(limit_ms: u64, f: F) -> Result<T, ResourceTrap>
    where
        F: FnOnce(&WallTimeoutGuard) -> Result<T, ResourceTrap>,
    {
        let guard = Self::start(limit_ms);
        let result = f(&guard)?;
        guard.check()?;
        Ok(result)
    }
}
