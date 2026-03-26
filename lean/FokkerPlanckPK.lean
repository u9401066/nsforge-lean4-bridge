/-
  Experiment 127: Fokker-Planck & Noise-Induced Bias in PK

  Building on Experiment 122 (basic SDE-PK / GBM), this module formalizes
  the *population-level* consequences of stochastic pharmacokinetics:

  1. **Fokker-Planck / Kolmogorov forward equation** concepts:
     - Gaussian steady-state density for Ornstein-Uhlenbeck (OU) processes
     - OU models mean-reverting drug homeostasis (e.g., feedback clearance)
     - Steady-state variance σ²_ss = D/(2θ) where D = diffusion, θ = reversion rate

  2. **Noise-induced bias** in lognormal PK:
     - Median vs mean concentration: median = mean · exp(−σ²t/2)
     - Jensen's gap: E[exp(X)] ≥ exp(E[X]) with equality iff Var(X) = 0
     - Geometric mean underestimates arithmetic mean by factor exp(−σ²t/2)
     - Population-level dosing bias when using geometric mean for TDM

  3. **Itô drift-diffusion decomposition** (advanced):
     - Two-noise decomposition: IIV (inter) + IOV (intra)
     - Combined variance additivity in log-space
     - Effective population CV from combined noise sources

  Pure math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

-- ============================================================
-- Section 1: Ornstein-Uhlenbeck (OU) Process for Mean-Reverting PK
-- ============================================================

/-- OU process mean at time t, starting from x₀ with reversion rate θ
    and long-run mean μ:  E[X(t)] = μ + (x₀ − μ)·exp(−θ·t). -/
noncomputable def ouMean (x0 μ_lr θ t : ℝ) : ℝ :=
  μ_lr + (x0 - μ_lr) * Real.exp (-θ * t)

/-- OU process variance at time t with diffusion coefficient D and
    reversion rate θ:  Var(X(t)) = (D/(2θ))·(1 − exp(−2θt)). -/
noncomputable def ouVariance (D θ t : ℝ) : ℝ :=
  (D / (2 * θ)) * (1 - Real.exp (-2 * θ * t))

/-- OU steady-state variance (t → ∞ limit): σ²_ss = D/(2θ). -/
noncomputable def ouSteadyStateVariance (D θ : ℝ) : ℝ :=
  D / (2 * θ)

/-- Gaussian density kernel (unnormalized) at point x with mean μ and
    variance v:  exp(−(x−μ)²/(2v)).
    This is the Fokker-Planck steady-state density shape for OU. -/
noncomputable def gaussianKernel (x μ v : ℝ) : ℝ :=
  Real.exp (-(x - μ) ^ 2 / (2 * v))

-- ============================================================
-- Section 2: Lognormal Noise-Induced Bias
-- ============================================================

/-- Arithmetic mean of lognormal: E[C] = exp(μ_log + σ²/2). -/
noncomputable def lognormalMean (μ_log σ : ℝ) : ℝ :=
  Real.exp (μ_log + σ ^ 2 / 2)

/-- Median of lognormal: Med[C] = exp(μ_log). -/
noncomputable def lognormalMedian (μ_log : ℝ) : ℝ :=
  Real.exp μ_log

/-- Noise-induced bias ratio: E[C]/Med[C] = exp(σ²/2).
    This quantifies how much the arithmetic mean exceeds the median
    due to right-skew of the lognormal distribution. -/
noncomputable def noiseBiasRatio (σ : ℝ) : ℝ :=
  Real.exp (σ ^ 2 / 2)

/-- Combined log-space variance from IIV (ω²) and IOV (γ²):
    total variance = ω² + γ². -/
noncomputable def combinedLogVariance (ω γ : ℝ) : ℝ :=
  ω ^ 2 + γ ^ 2

/-- Effective population CV from combined noise:
    CV_eff² = exp(ω² + γ²) − 1. -/
noncomputable def effectiveCVSquared (ω γ : ℝ) : ℝ :=
  Real.exp (ω ^ 2 + γ ^ 2) - 1

/-- Jensen's gap for lognormal: E[exp(X)] − exp(E[X]) when X ~ N(μ, σ²).
    Gap = exp(μ + σ²/2) − exp(μ) = exp(μ)·(exp(σ²/2) − 1). -/
noncomputable def jensenGap (μ_log σ : ℝ) : ℝ :=
  Real.exp (μ_log + σ ^ 2 / 2) - Real.exp μ_log

/-- Geometric mean to arithmetic mean ratio for lognormal:
    GM/AM = exp(−σ²/2). -/
noncomputable def gmAmRatio (σ : ℝ) : ℝ :=
  Real.exp (-(σ ^ 2 / 2))

-- ============================================================
-- Theorem 1: OU mean at t = 0 equals initial value
-- ============================================================

theorem ou_mean_at_zero (x0 μ_lr θ : ℝ) :
    ouMean x0 μ_lr θ 0 = x0 := by
  unfold ouMean
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: OU variance at t = 0 is zero
-- ============================================================

theorem ou_variance_at_zero (D θ : ℝ) :
    ouVariance D θ 0 = 0 := by
  unfold ouVariance
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 3: OU mean at steady state (starting from μ_lr)
--   If x₀ = μ_lr, then mean is always μ_lr
-- ============================================================

theorem ou_mean_at_equilibrium (μ_lr θ t : ℝ) :
    ouMean μ_lr μ_lr θ t = μ_lr := by
  unfold ouMean
  ring_nf

-- ============================================================
-- Theorem 4: Gaussian kernel is maximized at the mean
--   gaussianKernel μ μ v = 1 (i.e., exp(0) = 1)
-- ============================================================

theorem gaussian_kernel_at_mean (μ v : ℝ) :
    gaussianKernel μ μ v = 1 := by
  unfold gaussianKernel
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 5: Gaussian kernel is symmetric about the mean
--   p(μ + d) = p(μ − d)
-- ============================================================

theorem gaussian_kernel_symmetric (μ v d : ℝ) :
    gaussianKernel (μ + d) μ v = gaussianKernel (μ - d) μ v := by
  unfold gaussianKernel
  congr 1
  ring

-- ============================================================
-- Theorem 6: Noise-induced bias ratio equals 1 when σ = 0
--   (no noise ⟹ mean = median, no bias)
-- ============================================================

theorem noise_bias_ratio_zero_noise :
    noiseBiasRatio 0 = 1 := by
  unfold noiseBiasRatio
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 7: Lognormal mean = median × bias ratio
--   E[C] = Med[C] · exp(σ²/2)
-- ============================================================

theorem lognormal_mean_eq_median_times_bias (μ_log σ : ℝ) :
    lognormalMean μ_log σ = lognormalMedian μ_log * noiseBiasRatio σ := by
  unfold lognormalMean lognormalMedian noiseBiasRatio
  rw [← Real.exp_add]

-- ============================================================
-- Theorem 8: Jensen's gap is zero when σ = 0
-- ============================================================

theorem jensen_gap_zero_noise (μ_log : ℝ) :
    jensenGap μ_log 0 = 0 := by
  unfold jensenGap
  simp

-- ============================================================
-- Theorem 9: GM/AM ratio is 1 when σ = 0
-- ============================================================

theorem gm_am_ratio_no_noise :
    gmAmRatio 0 = 1 := by
  unfold gmAmRatio
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 10: GM/AM ratio × bias ratio = 1
--   (they are reciprocals)
-- ============================================================

theorem gm_am_times_bias (σ : ℝ) :
    gmAmRatio σ * noiseBiasRatio σ = 1 := by
  unfold gmAmRatio noiseBiasRatio
  rw [← Real.exp_add]
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 11: Combined log-variance with zero IOV reduces to IIV alone
-- ============================================================

theorem combined_variance_no_iov (ω : ℝ) :
    combinedLogVariance ω 0 = ω ^ 2 := by
  unfold combinedLogVariance
  ring

-- ============================================================
-- Theorem 12: Effective CV² = 0 when both noise sources are zero
-- ============================================================

theorem effective_cv_no_noise :
    effectiveCVSquared 0 0 = 0 := by
  unfold effectiveCVSquared
  simp [Real.exp_zero]
