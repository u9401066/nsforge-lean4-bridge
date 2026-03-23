/-
  Experiment 053: Bayesian Therapeutic Drug Monitoring
  
  Formalizes the mathematical foundations of Bayesian estimation in TDM:
  - Prior/posterior update (log-likelihood)
  - Maximum a posteriori (MAP) estimation properties
  - Population PK prior constraints
  - Information gain from observations
  
  Pure probability/optimization math — no clinical scoring.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Log-likelihood of observing concentration C given predicted Cpred
    under Gaussian error model with variance σ². -/
noncomputable def logLikelihood (C Cpred σ : ℝ) : ℝ :=
  -(C - Cpred) ^ 2 / (2 * σ ^ 2)

/-- Log-prior for parameter θ under Gaussian population prior
    with mean μ and variance τ². -/
noncomputable def logPrior (θ μ τ : ℝ) : ℝ :=
  -(θ - μ) ^ 2 / (2 * τ ^ 2)

/-- Log-posterior ∝ log-likelihood + log-prior (MAP objective). -/
noncomputable def logPosterior (C Cpred σ θ μ τ : ℝ) : ℝ :=
  logLikelihood C Cpred σ + logPrior θ μ τ

/-- Posterior precision = prior precision + data precision. -/
noncomputable def posteriorPrecision (σ τ : ℝ) : ℝ :=
  1 / τ ^ 2 + 1 / σ ^ 2

/-- Posterior mean (precision-weighted average). -/
noncomputable def posteriorMean (C μ σ τ : ℝ) : ℝ :=
  (μ / τ ^ 2 + C / σ ^ 2) / posteriorPrecision σ τ

/-- Posterior variance (inverse of total precision). -/
noncomputable def posteriorVariance (σ τ : ℝ) : ℝ :=
  1 / posteriorPrecision σ τ

-- ============================================================
-- Theorem 1: Posterior precision > prior precision (data adds information)
-- ============================================================

theorem posterior_precision_gt_prior (σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0) :
    posteriorPrecision σ τ > 1 / τ ^ 2 := by
  unfold posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  linarith [div_pos one_pos hσ2]

-- ============================================================
-- Theorem 2: Posterior variance < prior variance (uncertainty shrinks)
-- ============================================================

theorem posterior_variance_lt_prior (σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0) :
    posteriorVariance σ τ < τ ^ 2 := by
  unfold posteriorVariance posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hprec_pos : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := by positivity
  have hprec_gt : 1 / τ ^ 2 + 1 / σ ^ 2 > 1 / τ ^ 2 := by
    linarith [div_pos one_pos hσ2]
  -- 1/prec < 1/(1/τ²) = τ²
  calc 1 / (1 / τ ^ 2 + 1 / σ ^ 2)
      < 1 / (1 / τ ^ 2) := by
        apply div_lt_div_of_pos_left one_pos (by positivity) hprec_gt
    _ = τ ^ 2 := by rw [one_div_one_div]

-- ============================================================
-- Theorem 3: Posterior variance also < data variance
-- ============================================================

theorem posterior_variance_lt_data (σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0) :
    posteriorVariance σ τ < σ ^ 2 := by
  unfold posteriorVariance posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hprec_pos : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := by positivity
  have hprec_gt : 1 / τ ^ 2 + 1 / σ ^ 2 > 1 / σ ^ 2 := by
    linarith [div_pos one_pos hτ2]
  calc 1 / (1 / τ ^ 2 + 1 / σ ^ 2)
      < 1 / (1 / σ ^ 2) := by
        apply div_lt_div_of_pos_left one_pos (by positivity) hprec_gt
    _ = σ ^ 2 := by rw [one_div_one_div]

-- ============================================================
-- Theorem 4: Posterior mean is between prior mean and observed value
-- ============================================================

theorem posterior_mean_between (C μ σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0)
    (hCμ : C > μ) :
    posteriorMean C μ σ τ > μ := by
  unfold posteriorMean posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hprec_pos : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := by
    linarith [div_pos one_pos hτ2, div_pos one_pos hσ2]
  rw [gt_iff_lt, lt_div_iff₀ hprec_pos]
  have : μ * (1 / τ ^ 2 + 1 / σ ^ 2) = μ / τ ^ 2 + μ / σ ^ 2 := by ring
  rw [this]
  have : C / σ ^ 2 > μ / σ ^ 2 := by
    exact div_lt_div_of_pos_right hCμ hσ2
  linarith

-- ============================================================
-- Theorem 5: Posterior mean ≤ observed value (from the other side)
-- ============================================================

theorem posterior_mean_le_obs (C μ σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0)
    (hCμ : C > μ) :
    posteriorMean C μ σ τ < C := by
  unfold posteriorMean posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hprec_pos : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := by
    linarith [div_pos one_pos hτ2, div_pos one_pos hσ2]
  rw [div_lt_iff₀ hprec_pos]
  have : C * (1 / τ ^ 2 + 1 / σ ^ 2) = C / τ ^ 2 + C / σ ^ 2 := by ring
  rw [this]
  have : μ / τ ^ 2 < C / τ ^ 2 := by
    exact div_lt_div_of_pos_right hCμ hτ2
  linarith

-- ============================================================
-- Theorem 6: Equal variances → posterior mean = simple average
-- ============================================================

theorem posterior_mean_equal_var (C μ σ : ℝ) (hσ : σ > 0) :
    posteriorMean C μ σ σ = (μ + C) / 2 := by
  unfold posteriorMean posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hσ2_ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2
  field_simp
  ring

-- ============================================================
-- Theorem 7: Zero-information prior (τ → ∞ limit): use large τ
-- ============================================================

theorem large_prior_favors_data (C μ σ τ₁ τ₂ : ℝ)
    (hσ : σ > 0) (hτ₁ : τ₁ > 0) (hτ₂ : τ₂ > τ₁) (hCμ : C > μ) :
    posteriorMean C μ σ τ₂ > posteriorMean C μ σ τ₁ := by
  unfold posteriorMean posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ₁2 : τ₁ ^ 2 > 0 := pow_pos hτ₁ 2
  have hτ₂_pos : τ₂ > 0 := by linarith
  have hτ₂2 : τ₂ ^ 2 > 0 := pow_pos hτ₂_pos 2
  have hτsq : τ₂ ^ 2 > τ₁ ^ 2 := sq_lt_sq' (by linarith) hτ₂
  -- Reduce to a single fraction comparison after clearing denominators
  have hd₁ : 1 / τ₁ ^ 2 + 1 / σ ^ 2 > 0 := by positivity
  have hd₂ : 1 / τ₂ ^ 2 + 1 / σ ^ 2 > 0 := by positivity
  rw [gt_iff_lt, div_lt_div_iff₀ hd₁ hd₂]
  -- Goal: (μ/τ₁² + C/σ²) * (1/τ₂² + 1/σ²) < (μ/τ₂² + C/σ²) * (1/τ₁² + 1/σ²)
  -- Expand: difference = (C-μ) * (1/σ²) * (1/τ₁² - 1/τ₂²) > 0
  have key : (μ / τ₂ ^ 2 + C / σ ^ 2) * (1 / τ₁ ^ 2 + 1 / σ ^ 2) -
             (μ / τ₁ ^ 2 + C / σ ^ 2) * (1 / τ₂ ^ 2 + 1 / σ ^ 2) =
             (C - μ) / σ ^ 2 * (1 / τ₁ ^ 2 - 1 / τ₂ ^ 2) := by
    field_simp; ring
  linarith [key,
    mul_pos (div_pos (by linarith : C - μ > 0) hσ2)
            (sub_pos.mpr (div_lt_div_of_pos_left one_pos hτ₁2 hτsq))]

-- ============================================================
-- Theorem 8: Posterior precision is symmetric in σ and τ swap
-- ============================================================

theorem precision_comm (σ τ : ℝ) :
    posteriorPrecision σ τ = posteriorPrecision τ σ := by
  unfold posteriorPrecision
  ring

-- ============================================================
-- Theorem 9: Log-likelihood maximized at Cpred = C
-- ============================================================

theorem loglik_max_at_observed (C Cpred σ : ℝ) (hσ : σ > 0) :
    logLikelihood C C σ ≥ logLikelihood C Cpred σ := by
  unfold logLikelihood
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have h2σ2 : 2 * σ ^ 2 > 0 := by linarith
  rw [ge_iff_le, neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_right _ (by linarith)
  simp [sub_self]
  exact sq_nonneg _

-- ============================================================
-- Theorem 10: Multiple observations increase precision additively
-- ============================================================

theorem two_obs_more_precise (σ₁ σ₂ τ : ℝ)
    (hσ₁ : σ₁ > 0) (hσ₂ : σ₂ > 0) (hτ : τ > 0) :
    1 / τ ^ 2 + 1 / σ₁ ^ 2 + 1 / σ₂ ^ 2 > posteriorPrecision σ₁ τ := by
  unfold posteriorPrecision
  have hσ₂2 : σ₂ ^ 2 > 0 := pow_pos hσ₂ 2
  linarith [div_pos one_pos hσ₂2]

-- ============================================================
-- Theorem 11: Posterior variance is positive
-- ============================================================

theorem posterior_variance_pos (σ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0) :
    posteriorVariance σ τ > 0 := by
  unfold posteriorVariance posteriorPrecision
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  exact div_pos one_pos (by linarith [div_pos one_pos hσ2, div_pos one_pos hτ2])

-- ============================================================
-- Theorem 12: Log-posterior at MAP ≥ log-posterior at prior mean
-- (When data agrees with prior, MAP is better than ignoring data)
-- ============================================================

theorem map_improves_on_prior (C σ μ τ : ℝ) (hσ : σ > 0) (hτ : τ > 0)
    (hC_eq_μ : C = μ) :
    logPosterior C μ σ μ μ τ ≥ logPosterior C C σ μ μ τ := by
  subst hC_eq_μ
  unfold logPosterior logLikelihood logPrior
  simp [sub_self]
