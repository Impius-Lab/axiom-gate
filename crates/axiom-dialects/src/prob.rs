#![forbid(unsafe_code)]

//! Milestone P3-W1A: Probabilistic Dialect (`agent.prob`)
//! Implements FEAT-P3-12 (linear RngToken, Normal Box-Muller with clamping, Uniform, Bernoulli, log-PDF)
//! and FEAT-P3-13 (Metropolis-Hastings MCMC Bayesian posterior estimation certifying ret.gas <= gas_in).

use crate::resource::{GasToken, ResourceTrap};
use serde::{Deserialize, Serialize};

/// Error types emitted during probabilistic execution or MCMC sampling.
#[derive(Debug, Clone, PartialEq, thiserror::Error, Serialize, Deserialize)]
pub enum ProbError {
    #[error("Invalid distribution parameters: {0}")]
    InvalidParameters(String),

    #[error("Resource exhaustion during probabilistic execution: {0}")]
    ResourceExhausted(#[from] ResourceTrap),

    #[error("Empty observation dataset for Bayesian inference")]
    EmptyObservations,

    #[error("Zero samples requested for MCMC sampler")]
    ZeroSamplesRequested,
}

/// Linear uncopyable PRNG token wrapping XorShiro256** initialized via SplitMix64.
/// Strictly omits `Clone` and `Copy` to guarantee stochastic linearity.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RngToken {
    state: [u64; 4],
}

impl RngToken {
    /// Initializes linear PRNG token from a 64-bit seed using SplitMix64 state expansion.
    pub fn from_seed(seed: u64) -> Self {
        let mut sm_state = seed;
        let mut next_splitmix = || {
            sm_state = sm_state.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = sm_state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };

        let mut s = [
            next_splitmix(),
            next_splitmix(),
            next_splitmix(),
            next_splitmix(),
        ];
        // Ensure state is non-zero
        if s == [0, 0, 0, 0] {
            s[0] = 0x9e3779b97f4a7c15;
        }

        Self { state: s }
    }

    /// Draws next pseudo-random u64, advancing PRNG state linearly.
    pub fn next_u64(mut self) -> (u64, Self) {
        let mut s0 = self.state[0];
        let mut s1 = self.state[1];
        let mut s2 = self.state[2];
        let mut s3 = self.state[3];

        let result = (s1.wrapping_mul(5)).rotate_left(7).wrapping_mul(9);
        let t = s1 << 17;

        s2 ^= s0;
        s3 ^= s1;
        s1 ^= s2;
        s0 ^= s3;
        s2 ^= t;
        s3 = s3.rotate_left(45);

        self.state = [s0, s1, s2, s3];
        (result, self)
    }

    /// Draws uniform double-precision float in [0.0, 1.0).
    pub fn next_f64(self) -> (f64, Self) {
        let (val, next_token) = self.next_u64();
        let f = ((val >> 11) as f64) * (1.0 / ((1u64 << 53) as f64));
        (f, next_token)
    }

    /// Splits PRNG token into two independent linear tokens using state scrambling.
    pub fn split(self) -> (Self, Self) {
        let (seed_a, t1) = self.next_u64();
        let (seed_b, _) = t1.next_u64();
        (Self::from_seed(seed_a), Self::from_seed(seed_b))
    }
}

/// Parametric Normal (Gaussian) distribution.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct NormalDist {
    pub mu: f64,
    pub sigma: f64,
}

impl NormalDist {
    pub fn new(mu: f64, sigma: f64) -> Result<Self, ProbError> {
        if !(sigma > 0.0 && sigma.is_finite()) {
            return Err(ProbError::InvalidParameters(format!(
                "Normal distribution sigma must be finite and positive, got: {sigma}"
            )));
        }
        if !mu.is_finite() {
            return Err(ProbError::InvalidParameters(format!(
                "Normal distribution mu must be finite, got: {mu}"
            )));
        }
        Ok(Self { mu, sigma })
    }

    /// Samples from Normal distribution via Box-Muller transform with zero-clamping safeguard.
    pub fn sample(&self, rng: RngToken) -> (f64, RngToken) {
        let (u1_raw, rng1) = rng.next_f64();
        let (u2, rng2) = rng1.next_f64();

        // Edge case safeguard: clamp U1 >= f64::MIN_POSITIVE to prevent ln(0) -> -inf
        let u1 = u1_raw.max(f64::MIN_POSITIVE);

        let r = (-2.0 * u1.ln()).sqrt();
        let theta = 2.0 * std::f64::consts::PI * u2;
        let z0 = r * theta.cos();
        let sample = self.mu + self.sigma * z0;

        (sample, rng2)
    }

    /// Evaluates exact log-probability density ln p(x | mu, sigma).
    pub fn log_pdf(&self, x: f64) -> f64 {
        let diff = x - self.mu;
        let var = self.sigma * self.sigma;
        let half_ln_2pi = 0.5 * (2.0 * std::f64::consts::PI).ln();
        -half_ln_2pi - self.sigma.ln() - (diff * diff) / (2.0 * var)
    }
}

/// Parametric continuous Uniform distribution U(low, high).
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct UniformDist {
    pub low: f64,
    pub high: f64,
}

impl UniformDist {
    pub fn new(low: f64, high: f64) -> Result<Self, ProbError> {
        if low >= high || low.is_nan() || high.is_nan() {
            return Err(ProbError::InvalidParameters(format!(
                "Uniform distribution requires low < high, got low={low}, high={high}"
            )));
        }
        Ok(Self { low, high })
    }

    pub fn sample(&self, rng: RngToken) -> (f64, RngToken) {
        let (u, next_rng) = rng.next_f64();
        let sample = self.low + (self.high - self.low) * u;
        (sample, next_rng)
    }

    pub fn log_pdf(&self, x: f64) -> f64 {
        if x >= self.low && x <= self.high {
            -(self.high - self.low).ln()
        } else {
            f64::NEG_INFINITY
        }
    }
}

/// Parametric discrete Bernoulli distribution Bernoulli(p).
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct BernoulliDist {
    pub p: f64,
}

impl BernoulliDist {
    pub fn new(p: f64) -> Result<Self, ProbError> {
        if !(0.0..=1.0).contains(&p) || p.is_nan() {
            return Err(ProbError::InvalidParameters(format!(
                "Bernoulli parameter p must be in [0.0, 1.0], got: {p}"
            )));
        }
        Ok(Self { p })
    }

    pub fn sample(&self, rng: RngToken) -> (bool, RngToken) {
        let (u, next_rng) = rng.next_f64();
        (u < self.p, next_rng)
    }

    pub fn log_pmf(&self, x: bool) -> f64 {
        if x {
            if self.p == 0.0 {
                f64::NEG_INFINITY
            } else {
                self.p.ln()
            }
        } else if self.p == 1.0 {
            f64::NEG_INFINITY
        } else {
            (1.0 - self.p).ln()
        }
    }
}

/// Result summary of Metropolis-Hastings MCMC sampling.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct McmcResult {
    pub samples: Vec<f64>,
    pub accepted_proposals: usize,
    pub rejected_proposals: usize,
    pub acceptance_rate: f64,
    pub posterior_mean: f64,
    pub posterior_std: f64,
}

/// Metropolis-Hastings MCMC Sampler for Gaussian Mean Posterior Estimation.
pub struct MetropolisHastingsMcmc;

impl MetropolisHastingsMcmc {
    pub const GAS_PER_ITERATION: u64 = 100;

    /// Runs Metropolis-Hastings MCMC parameter estimation threaded with GasToken and RngToken.
    /// Certifies the invariant: ret_gas.remaining() <= gas_in.remaining().
    #[allow(clippy::too_many_arguments)]
    pub fn sample_normal_mean(
        observations: &[f64],
        prior_mu: f64,
        prior_sigma: f64,
        likelihood_sigma: f64,
        proposal_sigma: f64,
        num_samples: usize,
        mut gas: GasToken,
        mut rng: RngToken,
    ) -> Result<(McmcResult, GasToken, RngToken), ProbError> {
        if observations.is_empty() {
            return Err(ProbError::EmptyObservations);
        }
        if num_samples == 0 {
            return Err(ProbError::ZeroSamplesRequested);
        }

        let prior = NormalDist::new(prior_mu, prior_sigma)?;
        let _likelihood_dist_check = NormalDist::new(0.0, likelihood_sigma)?;
        let proposal_dist = NormalDist::new(0.0, proposal_sigma)?;

        let mut current_mu = prior_mu;
        let mut samples = Vec::with_capacity(num_samples);
        let mut accepted = 0usize;
        let mut rejected = 0usize;

        // Initial log-posterior calculation
        let calc_log_posterior = |mu_val: f64| -> f64 {
            let mut lp = prior.log_pdf(mu_val);
            let lik = NormalDist {
                mu: mu_val,
                sigma: likelihood_sigma,
            };
            for &y in observations {
                lp += lik.log_pdf(y);
            }
            lp
        };

        let mut current_log_post = calc_log_posterior(current_mu);

        for _ in 0..num_samples {
            // Consume deterministic gas quota
            gas = gas
                .consume(Self::GAS_PER_ITERATION)
                .map_err(ProbError::ResourceExhausted)?;

            // Propose perturbation
            let (perturbation, next_rng) = proposal_dist.sample(rng);
            rng = next_rng;
            let proposal_mu = current_mu + perturbation;

            let proposal_log_post = calc_log_posterior(proposal_mu);
            let log_alpha = proposal_log_post - current_log_post;

            let (u, next_rng2) = rng.next_f64();
            rng = next_rng2;

            if log_alpha >= 0.0 || (u > 0.0 && u.ln() < log_alpha) {
                current_mu = proposal_mu;
                current_log_post = proposal_log_post;
                accepted += 1;
            } else {
                rejected += 1;
            }

            samples.push(current_mu);
        }

        // Summary statistics
        let sum: f64 = samples.iter().sum();
        let mean = sum / (num_samples as f64);
        let var: f64 = samples.iter().map(|&x| (x - mean).powi(2)).sum::<f64>() / (num_samples as f64);
        let std = var.sqrt();
        let acceptance_rate = (accepted as f64) / (num_samples as f64);

        let result = McmcResult {
            samples,
            accepted_proposals: accepted,
            rejected_proposals: rejected,
            acceptance_rate,
            posterior_mean: mean,
            posterior_std: std,
        };

        Ok((result, gas, rng))
    }
}
