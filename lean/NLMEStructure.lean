/-
  Experiment 084: NLME Structure — Fixed + Random Effects Decomposition

  Formalizes the mathematical structure of Nonlinear Mixed Effects (NLME) models
  used in population pharmacokinetics, focusing on:
  - Log-normal parameterization: θ_i = θ_pop × exp(η_i)
  - Mean correction: E[exp(η)] = exp(ω²/2) > 1 (median ≠ mean)
  - Residual error model properties (additive, proportional, combined)
  - Shrinkage properties and bounds
  - Multi-parameter random effects structure

  Builds on PopPK.lean (exp063) which established basic log-normal IIV definitions.
  This experiment goes deeper into NLME-specific structural properties.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Individual parameter with log-normal IIV: θᵢ = θ_pop × exp(η). -/
noncomputable def nlme_param (θ_pop η : ℝ) : ℝ :=
  θ_pop * exp η

/-- Mean correction factor for log-normal distribution: exp(ω²/2).
    E[θᵢ] = θ_pop × exp(ω²/2), so median (θ_pop) ≠ mean. -/
noncomputable def meanCorrectionFactor (omegaSq : ℝ) : ℝ :=
  exp (omegaSq / 2)

/-- Corrected population mean accounting for log-normal bias:
    E[θᵢ] = θ_pop × exp(ω²/2). -/
noncomputable def correctedMean (θ_pop omegaSq : ℝ) : ℝ :=
  θ_pop * meanCorrectionFactor omegaSq

/-- Proportional residual error: Y = F × (1 + ε).
    Var(Y|F) = F² × σ². -/
noncomputable def propResidual (f ε : ℝ) : ℝ :=
  f * (1 + ε)

/-- Additive residual error: Y = F + ε.
    Var(Y|F) = σ² (constant). -/
noncomputable def addResidual (f ε : ℝ) : ℝ :=
  f + ε

/-- Combined residual error: Y = F × (1 + ε_prop) + ε_add.
    Var(Y|F) = F² × σ_prop² + σ_add². -/
noncomputable def combResidual (f ε_prop ε_add : ℝ) : ℝ :=
  f * (1 + ε_prop) + ε_add

/-- Shrinkage: η-shrinkage = 1 - SD(EBE_η) / ω.
    Alternatively with variances: 1 - Var(EBE)/ω². -/
noncomputable def etaShrinkage (varEBE omegaSq : ℝ) : ℝ :=
  1 - varEBE / omegaSq

-- ============================================================
-- Theorem 1: Log-transform of individual parameter recovers η
-- Log(θᵢ/θ_pop) = η (fundamental property of log-normal parameterization)
-- ============================================================

theorem log_transform_recovers_eta (θ_pop η : ℝ) (hθ : θ_pop > 0) :
    Real.log (nlme_param θ_pop η / θ_pop) = η := by
  unfold nlme_param
  rw [mul_div_cancel_left₀ (exp η) (ne_of_gt hθ)]
  exact Real.log_exp η

-- ============================================================
-- Theorem 2: Mean correction factor > 1 when ω² > 0
-- This is why E[θᵢ] > θ_pop (mean > median for log-normal)
-- ============================================================

theorem mean_correction_gt_one (omegaSq : ℝ) (hω : omegaSq > 0) :
    meanCorrectionFactor omegaSq > 1 := by
  unfold meanCorrectionFactor
  rw [← exp_zero]
  exact exp_lt_exp.mpr (by linarith)

-- ============================================================
-- Theorem 3: Corrected mean > θ_pop when ω² > 0
-- E[θᵢ] = θ_pop × exp(ω²/2) > θ_pop
-- ============================================================

theorem corrected_mean_gt_pop (θ_pop omegaSq : ℝ) (hθ : θ_pop > 0) (hω : omegaSq > 0) :
    correctedMean θ_pop omegaSq > θ_pop := by
  unfold correctedMean
  have h1 : meanCorrectionFactor omegaSq > 1 := mean_correction_gt_one omegaSq hω
  linarith [mul_lt_mul_of_pos_left h1 hθ]

-- ============================================================
-- Theorem 4: Mean correction is monotone in ω²
-- Larger IIV → larger gap between mean and median
-- ============================================================

theorem mean_correction_monotone (ω₁ ω₂ : ℝ) (h : ω₁ < ω₂) :
    meanCorrectionFactor ω₁ < meanCorrectionFactor ω₂ := by
  unfold meanCorrectionFactor
  exact exp_lt_exp.mpr (by linarith)

-- ============================================================
-- Theorem 5: No IIV → no mean correction
-- When ω² = 0, E[θᵢ] = θ_pop
-- ============================================================

theorem no_iiv_no_correction (θ_pop : ℝ) :
    correctedMean θ_pop 0 = θ_pop := by
  unfold correctedMean meanCorrectionFactor
  simp [exp_zero]

-- ============================================================
-- Theorem 6: Proportional error — squared residual scales with f²
-- (Y - F)² = F² × ε², showing variance ∝ prediction²
-- ============================================================

theorem prop_error_scales_with_f_sq (f ε : ℝ) :
    (propResidual f ε - f) ^ 2 = f ^ 2 * ε ^ 2 := by
  unfold propResidual; ring

-- ============================================================
-- Theorem 7: Additive error — squared residual is constant in f
-- (Y - F)² = ε², showing variance independent of prediction
-- ============================================================

theorem add_error_constant (f ε : ℝ) :
    (addResidual f ε - f) ^ 2 = ε ^ 2 := by
  unfold addResidual; ring

-- ============================================================
-- Theorem 8: Combined error decomposes into prop + add components
-- Combined residual = proportional residual + additive residual - f
-- ============================================================

theorem combined_error_decomposition (f ε_prop ε_add : ℝ) :
    combResidual f ε_prop ε_add =
    propResidual f ε_prop + ε_add := by
  unfold combResidual propResidual; ring

-- ============================================================
-- Theorem 9: Shrinkage is bounded [0, 1] when 0 ≤ varEBE ≤ ω²
-- ============================================================

theorem shrinkage_bounded (varEBE omegaSq : ℝ)
    (hω : omegaSq > 0) (h_nonneg : 0 ≤ varEBE) (h_le : varEBE ≤ omegaSq) :
    0 ≤ etaShrinkage varEBE omegaSq ∧ etaShrinkage varEBE omegaSq ≤ 1 := by
  unfold etaShrinkage
  constructor
  · have h1 : varEBE / omegaSq ≤ 1 := by
      rw [div_le_one hω]
      exact h_le
    linarith
  · have h1 : 0 ≤ varEBE / omegaSq := div_nonneg h_nonneg (le_of_lt hω)
    linarith

-- ============================================================
-- Theorem 10: Shrinkage decreases as individual data increases
-- More individual data → varEBE closer to ω² → less shrinkage
-- ============================================================

theorem shrinkage_decreases_with_data (v₁ v₂ omegaSq : ℝ)
    (hω : omegaSq > 0) (hv : v₁ < v₂) :
    etaShrinkage v₂ omegaSq < etaShrinkage v₁ omegaSq := by
  unfold etaShrinkage
  have hω_pos : (0 : ℝ) < omegaSq := hω
  linarith [div_lt_div_of_pos_right hv hω_pos]

-- ============================================================
-- Theorem 11: Multi-parameter joint structure —
-- Product of independent log-normal params is log-normal
-- θ₁ᵢ × θ₂ᵢ = (θ₁_pop × θ₂_pop) × exp(η₁ + η₂)
-- ============================================================

theorem joint_lognormal_product (θ₁_pop θ₂_pop η₁ η₂ : ℝ) :
    nlme_param θ₁_pop η₁ * nlme_param θ₂_pop η₂ =
    nlme_param (θ₁_pop * θ₂_pop) (η₁ + η₂) := by
  unfold nlme_param; rw [exp_add]; ring

-- ============================================================
-- Theorem 12: Log-transform additivity for multi-parameter
-- log(θ₁ᵢ × θ₂ᵢ) = log(θ₁_pop) + log(θ₂_pop) + η₁ + η₂
-- (Enables linear estimation in log-domain)
-- ============================================================

theorem log_domain_additivity (θ₁_pop θ₂_pop η₁ η₂ : ℝ)
    (h₁ : θ₁_pop > 0) (h₂ : θ₂_pop > 0) :
    Real.log (nlme_param θ₁_pop η₁ * nlme_param θ₂_pop η₂) =
    Real.log θ₁_pop + Real.log θ₂_pop + η₁ + η₂ := by
  have hp₁ : nlme_param θ₁_pop η₁ > 0 := by
    unfold nlme_param; exact mul_pos h₁ (exp_pos η₁)
  have hp₂ : nlme_param θ₂_pop η₂ > 0 := by
    unfold nlme_param; exact mul_pos h₂ (exp_pos η₂)
  rw [Real.log_mul (ne_of_gt hp₁) (ne_of_gt hp₂)]
  unfold nlme_param
  rw [Real.log_mul (ne_of_gt h₁) (ne_of_gt (exp_pos η₁))]
  rw [Real.log_mul (ne_of_gt h₂) (ne_of_gt (exp_pos η₂))]
  rw [Real.log_exp, Real.log_exp]
  ring
