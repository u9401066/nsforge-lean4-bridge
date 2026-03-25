/-
  Experiment 093: Bayesian Dose Individualization

  Formalizes the mathematical foundations of Bayesian individual dose optimization:
  - Prior × likelihood → posterior (MAP objective)
  - Individual PK parameter estimation via exponential parameterization
  - Bayesian update rules for PK parameters (CL, V)
  - Dose individualization from estimated individual parameters
  - Sequential Bayesian update with multiple observations

  Extends BayesianTDM (exp053) with dose-adjustment structure.
  Pure mathematical optimization — no clinical dosing protocols.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Individual PK parameter: θ_i = θ_pop × exp(η_i).
    Standard NONMEM exponential parameterization ensuring positivity. -/
noncomputable def indivParam (θ_pop η : ℝ) : ℝ := θ_pop * exp η

/-- Log-prior for individual deviation η under population distribution N(0, ω²). -/
noncomputable def logPriorEta (η ω : ℝ) : ℝ :=
  -η ^ 2 / (2 * ω ^ 2)

/-- Log-likelihood for observed concentration given predicted, with residual variance σ². -/
noncomputable def logLikObs (Cobs Cpred σ : ℝ) : ℝ :=
  -(Cobs - Cpred) ^ 2 / (2 * σ ^ 2)

/-- MAP objective for single-parameter estimation: log-posterior = log-prior + log-likelihood. -/
noncomputable def mapObjective (η ω Cobs Cpred σ : ℝ) : ℝ :=
  logPriorEta η ω + logLikObs Cobs Cpred σ

/-- Predicted concentration as a function of dose and individual clearance
    at steady state: Cpred = Dose / CL_i (simplified single-compartment). -/
noncomputable def predConc (dose CL_i : ℝ) : ℝ := dose / CL_i

/-- Individualized dose to achieve target concentration: Dose_i = Ctarget × CL_i. -/
noncomputable def indivDose (Ctarget CL_i : ℝ) : ℝ := Ctarget * CL_i

/-- Precision (inverse variance) from a Gaussian component. -/
noncomputable def precision (v : ℝ) : ℝ := 1 / v ^ 2

/-- Bayesian posterior precision = prior precision + data precision. -/
noncomputable def postPrecision (ω σ : ℝ) : ℝ :=
  precision ω + precision σ

/-- Bayesian posterior mean for η (precision-weighted). -/
noncomputable def postMeanEta (y_resid ω σ : ℝ) : ℝ :=
  (y_resid / σ ^ 2) / postPrecision ω σ

-- ============================================================
-- Theorem 1: Individual parameter is positive when population value is positive
-- ============================================================

theorem indivParam_pos (θ_pop η : ℝ) (hθ : θ_pop > 0) :
    indivParam θ_pop η > 0 := by
  unfold indivParam
  exact mul_pos hθ (exp_pos η)

-- ============================================================
-- Theorem 2: η = 0 recovers population typical value
-- ============================================================

theorem indivParam_at_zero (θ_pop : ℝ) :
    indivParam θ_pop 0 = θ_pop := by
  unfold indivParam
  simp [exp_zero]

-- ============================================================
-- Theorem 3: Log-prior is maximized at η = 0 (population mean)
-- ============================================================

theorem logPrior_max_at_zero (η ω : ℝ) (hω : ω > 0) :
    logPriorEta 0 ω ≥ logPriorEta η ω := by
  unfold logPriorEta
  simp
  have hω2 : 2 * ω ^ 2 > 0 := by positivity
  rw [neg_div, neg_le_iff_add_nonneg]
  linarith [div_nonneg (sq_nonneg η) (le_of_lt hω2)]

-- ============================================================
-- Theorem 4: MAP objective decomposes into prior penalty + data fit
-- ============================================================

theorem map_decomposition (η ω Cobs Cpred σ : ℝ) :
    mapObjective η ω Cobs Cpred σ =
    logPriorEta η ω + logLikObs Cobs Cpred σ := by
  unfold mapObjective
  ring

-- ============================================================
-- Theorem 5: Log-likelihood is maximized at Cpred = Cobs
-- ============================================================

theorem logLik_max_at_obs (Cobs Cpred σ : ℝ) (hσ : σ > 0) :
    logLikObs Cobs Cobs σ ≥ logLikObs Cobs Cpred σ := by
  unfold logLikObs
  simp [sub_self]
  have h2σ2 : 2 * σ ^ 2 > 0 := by positivity
  rw [neg_div, neg_le_iff_add_nonneg]
  linarith [div_nonneg (sq_nonneg (Cobs - Cpred)) (le_of_lt h2σ2)]

-- ============================================================
-- Theorem 6: Posterior precision exceeds prior precision (data is informative)
-- ============================================================

theorem post_precision_gt_prior (ω σ : ℝ) (hω : ω > 0) (hσ : σ > 0) :
    postPrecision ω σ > precision ω := by
  unfold postPrecision precision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  linarith [div_pos one_pos hσ2]

-- ============================================================
-- Theorem 7: Posterior precision exceeds data precision
-- ============================================================

theorem post_precision_gt_data (ω σ : ℝ) (hω : ω > 0) (hσ : σ > 0) :
    postPrecision ω σ > precision σ := by
  unfold postPrecision precision
  have hω2 : ω ^ 2 > 0 := pow_pos hω 2
  linarith [div_pos one_pos hω2]

-- ============================================================
-- Theorem 8: Individualized dose scales linearly with individual clearance
-- ============================================================

theorem indivDose_linear_CL (Ctarget CL₁ CL₂ : ℝ)
    (_ : CL₁ > 0) (_ : CL₂ > 0) (hCL : CL₂ > CL₁) :
    indivDose Ctarget CL₂ > indivDose Ctarget CL₁ ↔ Ctarget > 0 := by
  unfold indivDose
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have : Ctarget * CL₂ ≤ Ctarget * CL₁ :=
      mul_le_mul_of_nonpos_left (le_of_lt hCL) hle
    linarith
  · intro hCt
    exact mul_lt_mul_of_pos_left hCL hCt

-- ============================================================
-- Theorem 9: Predicted concentration decreases with higher clearance
-- ============================================================

theorem predConc_decreases_with_CL (dose CL₁ CL₂ : ℝ)
    (hd : dose > 0) (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > CL₁) :
    predConc dose CL₂ < predConc dose CL₁ := by
  unfold predConc
  exact div_lt_div_of_pos_left hd (by linarith) hCL₂

-- ============================================================
-- Theorem 10: Dose-concentration round-trip (dose → conc → dose recovers)
-- ============================================================

theorem dose_conc_roundtrip (Ctarget CL : ℝ) (hCL : CL > 0) :
    predConc (indivDose Ctarget CL) CL = Ctarget := by
  unfold predConc indivDose
  field_simp

-- ============================================================
-- Theorem 11: Adding a second observation increases posterior precision
-- ============================================================

theorem two_obs_more_precise (ω σ₁ σ₂ : ℝ)
    (hω : ω > 0) (hσ₁ : σ₁ > 0) (hσ₂ : σ₂ > 0) :
    precision ω + precision σ₁ + precision σ₂ > postPrecision ω σ₁ := by
  unfold postPrecision precision
  have hσ₂2 : σ₂ ^ 2 > 0 := pow_pos hσ₂ 2
  linarith [div_pos one_pos hσ₂2]

-- ============================================================
-- Theorem 12: Higher IIV (larger ω) → less prior influence on posterior
--   (posterior precision decreases toward pure data precision)
-- ============================================================

theorem larger_iiv_less_prior_influence (σ ω₁ ω₂ : ℝ)
    (hσ : σ > 0) (hω₁ : ω₁ > 0) (hω₂ : ω₂ > ω₁) :
    postPrecision ω₂ σ < postPrecision ω₁ σ := by
  unfold postPrecision precision
  have hω₁2 : ω₁ ^ 2 > 0 := pow_pos hω₁ 2
  have hω₂_pos : ω₂ > 0 := by linarith
  have hω₂2 : ω₂ ^ 2 > 0 := pow_pos hω₂_pos 2
  have hωsq : ω₂ ^ 2 > ω₁ ^ 2 := sq_lt_sq' (by linarith) hω₂
  have : 1 / ω₂ ^ 2 < 1 / ω₁ ^ 2 := div_lt_div_of_pos_left one_pos hω₁2 hωsq
  linarith
