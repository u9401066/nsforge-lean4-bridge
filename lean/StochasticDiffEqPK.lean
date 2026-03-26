/-
  Experiment 122: Stochastic Differential Equations in PK

  Geometric Brownian Motion (GBM) provides a natural framework for
  pharmacokinetic variability: drug concentrations are lognormally
  distributed, and Itô's formula connects the drift of log-concentration
  to the observable elimination rate minus an Itô correction term.

  Topics covered:
  - GBM solution for lognormal drug concentration: C(t) = C₀·exp((μ−σ²/2)t + σW(t))
  - Itô correction: drift of ln C = μ − σ²/2
  - Expected concentration under GBM: E[C(t)] = C₀·exp(μt)
  - Variance of concentration: Var(C) = C₀²·exp(2μt)·(exp(σ²t) − 1)
  - Coefficient of variation squared: CV² = exp(σ²t) − 1
  - Variance of log-concentration grows linearly: Var(ln C) = σ²t
  - Drift-diffusion decomposition of PK parameters
  - Half-life relationship: μ = −ln2/t₁/₂
  - Wiener process scaling properties in PK context

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- GBM solution for drug concentration at time t, given initial
    concentration C₀, drift μ, volatility σ, and Wiener increment w.
    C(t) = C₀ · exp((μ − σ²/2)·t + σ·w) -/
noncomputable def gbmConcentration (C0 μ σ t w : ℝ) : ℝ :=
  C0 * Real.exp ((μ - σ ^ 2 / 2) * t + σ * w)

/-- Itô-corrected drift of log-concentration: μ_log = μ − σ²/2. -/
noncomputable def itoDrift (μ σ : ℝ) : ℝ := μ - σ ^ 2 / 2

/-- Log-concentration under GBM: ln C(t) = ln C₀ + (μ − σ²/2)·t + σ·w. -/
noncomputable def logConcentration (lnC0 μ σ t w : ℝ) : ℝ :=
  lnC0 + itoDrift μ σ * t + σ * w

/-- Expected concentration under GBM: E[C(t)] = C₀ · exp(μ·t). -/
noncomputable def expectedConcentration (C0 μ t : ℝ) : ℝ :=
  C0 * Real.exp (μ * t)

/-- Variance of concentration under GBM:
    Var(C) = C₀² · exp(2μt) · (exp(σ²t) − 1). -/
noncomputable def varianceConcentration (C0 μ σ t : ℝ) : ℝ :=
  C0 ^ 2 * Real.exp (2 * μ * t) * (Real.exp (σ ^ 2 * t) - 1)

/-- CV² of lognormal concentration: CV² = exp(σ²t) − 1. -/
noncomputable def cvSquared (σ t : ℝ) : ℝ :=
  Real.exp (σ ^ 2 * t) - 1

/-- Variance of log-concentration: Var(ln C) = σ²·t. -/
noncomputable def varianceLogConc (σ t : ℝ) : ℝ := σ ^ 2 * t

/-- Mean of log-concentration: E[ln C] = ln C₀ + (μ − σ²/2)·t. -/
noncomputable def meanLogConc (lnC0 μ σ t : ℝ) : ℝ :=
  lnC0 + itoDrift μ σ * t

/-- Elimination rate constant as negative drift: ke = −μ (for μ < 0). -/
noncomputable def elimRateFromDrift (μ : ℝ) : ℝ := -μ

/-- Drift from half-life: μ = −ln2 / t₁/₂. -/
noncomputable def driftFromHalfLife (thalf : ℝ) : ℝ :=
  -(Real.log 2) / thalf

/-- Scaled Wiener process: W(ct) has same distribution as √c · W(t).
    We encode the scaling of the volatility term: σ·√(c·t) = (σ·√c)·√t. -/
noncomputable def scaledVolatility (σ c : ℝ) : ℝ := σ * Real.sqrt c

-- ============================================================
-- Theorem 1: GBM at t = 0, w = 0 returns initial concentration
-- ============================================================

theorem gbm_at_zero (C0 μ σ : ℝ) :
    gbmConcentration C0 μ σ 0 0 = C0 := by
  unfold gbmConcentration
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: Itô drift recovers original drift when σ = 0
--   (deterministic limit)
-- ============================================================

theorem ito_drift_deterministic (μ : ℝ) :
    itoDrift μ 0 = μ := by
  unfold itoDrift
  ring

-- ============================================================
-- Theorem 3: Log-concentration at t = 0, w = 0 equals ln C₀
-- ============================================================

theorem log_conc_at_zero (lnC0 μ σ : ℝ) :
    logConcentration lnC0 μ σ 0 0 = lnC0 := by
  unfold logConcentration itoDrift
  ring

-- ============================================================
-- Theorem 4: CV² = 0 at t = 0 (no variability initially)
-- ============================================================

theorem cv_squared_at_zero (σ : ℝ) :
    cvSquared σ 0 = 0 := by
  unfold cvSquared
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 5: Variance of log-concentration at t = 0 is zero
-- ============================================================

theorem var_log_conc_at_zero (σ : ℝ) :
    varianceLogConc σ 0 = 0 := by
  unfold varianceLogConc
  ring

-- ============================================================
-- Theorem 6: Variance of concentration at t = 0 is zero
-- ============================================================

theorem variance_conc_at_zero (C0 μ σ : ℝ) :
    varianceConcentration C0 μ σ 0 = 0 := by
  unfold varianceConcentration
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 7: Deterministic GBM (σ = 0) gives pure exponential decay
--   gbmConcentration C0 μ 0 t 0 = C0 · exp(μ·t)
-- ============================================================

theorem gbm_deterministic (C0 μ t : ℝ) :
    gbmConcentration C0 μ 0 t 0 = expectedConcentration C0 μ t := by
  unfold gbmConcentration expectedConcentration
  congr 1
  ring_nf

-- ============================================================
-- Theorem 8: Itô correction is symmetric in σ
--   itoDrift μ σ = itoDrift μ (−σ)
-- ============================================================

theorem ito_drift_sigma_symmetric (μ σ : ℝ) :
    itoDrift μ σ = itoDrift μ (-σ) := by
  unfold itoDrift
  ring

-- ============================================================
-- Theorem 9: Variance of log-concentration scales linearly
--   Var(ln C) at time (a·t) = a · Var(ln C) at time t
-- ============================================================

theorem var_log_conc_linear_scaling (σ a t : ℝ) :
    varianceLogConc σ (a * t) = a * varianceLogConc σ t := by
  unfold varianceLogConc
  ring

-- ============================================================
-- Theorem 10: Elimination rate double-negation
--   elimRateFromDrift (−ke) = ke
-- ============================================================

theorem elim_rate_double_neg (ke : ℝ) :
    elimRateFromDrift (-ke) = ke := by
  unfold elimRateFromDrift
  ring

-- ============================================================
-- Theorem 11: Mean log-concentration decomposes into initial +
--   drift contribution
-- ============================================================

theorem mean_log_conc_decomposition (lnC0 μ σ t : ℝ) :
    meanLogConc lnC0 μ σ t = lnC0 + (μ - σ ^ 2 / 2) * t := by
  unfold meanLogConc itoDrift
  ring

-- ============================================================
-- Theorem 12: Log-concentration decomposes into mean + noise
--   logConcentration lnC0 μ σ t w = meanLogConc lnC0 μ σ t + σ·w
-- ============================================================

theorem log_conc_mean_plus_noise (lnC0 μ σ t w : ℝ) :
    logConcentration lnC0 μ σ t w = meanLogConc lnC0 μ σ t + σ * w := by
  unfold logConcentration meanLogConc itoDrift
  ring
