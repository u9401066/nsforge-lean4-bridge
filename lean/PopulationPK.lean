/-
  Experiment 054: Population Pharmacokinetics — Mixed Effects Foundations

  Formalizes the mathematical structure of nonlinear mixed effects models:
  - Fixed effects (population typical values)
  - Random effects (inter-individual variability, IIV)
  - Exponential parameterization (log-normal distribution)
  - Covariate model structure
  - Shrinkage and information content

  Pure statistical/mathematical foundations — no clinical scoring.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Individual parameter = typical value × exp(η), the standard NONMEM parameterization.
    This ensures positivity of PK parameters (CL, V, etc.). -/
noncomputable def individualParam (tv : ℝ) (η : ℝ) : ℝ := tv * exp η

/-- Inter-individual variability (CV%) from omega (variance of η).
    CV ≈ sqrt(ω²) for small ω. -/
noncomputable def approxCV (ω : ℝ) : ℝ := ω

/-- Covariate-adjusted typical value: TV_CL × (WT/70)^θ_allometric. -/
noncomputable def covariateTV (tvCL : ℝ) (wt ref θ : ℝ) : ℝ :=
  tvCL * Real.rpow (wt / ref) θ

/-- Residual error (proportional): DV = IPRED × (1 + ε_prop). -/
noncomputable def proportionalError (ipred εprop : ℝ) : ℝ :=
  ipred * (1 + εprop)

/-- Residual error (additive): DV = IPRED + ε_add. -/
noncomputable def additiveError (ipred εadd : ℝ) : ℝ :=
  ipred + εadd

/-- Shrinkage: η_shrinkage = 1 - SD(EBE_η) / ω.
    High shrinkage means individual estimates collapse to population. -/
noncomputable def shrinkage (sdEBE ω : ℝ) : ℝ := 1 - sdEBE / ω

-- ============================================================
-- Theorem 1: Individual parameter is always positive (if TV > 0)
-- ============================================================

theorem individual_param_pos (tv η : ℝ) (htv : tv > 0) :
    individualParam tv η > 0 := by
  unfold individualParam
  exact mul_pos htv (exp_pos η)

-- ============================================================
-- Theorem 2: η = 0 gives population typical value
-- ============================================================

theorem eta_zero_is_typical (tv : ℝ) :
    individualParam tv 0 = tv := by
  unfold individualParam
  simp [exp_zero]

-- ============================================================
-- Theorem 3: Positive η → individual > typical (fast metabolizer)
-- ============================================================

theorem pos_eta_above_typical (tv η : ℝ) (htv : tv > 0) (hη : η > 0) :
    individualParam tv η > tv := by
  unfold individualParam
  have hexp : exp η > 1 := by
    have : exp 0 = 1 := exp_zero
    rw [← this]
    exact exp_lt_exp.mpr hη
  calc tv = tv * 1 := (mul_one tv).symm
    _ < tv * exp η := mul_lt_mul_of_pos_left hexp htv

-- ============================================================
-- Theorem 4: Negative η → individual < typical (slow metabolizer)
-- ============================================================

theorem neg_eta_below_typical (tv η : ℝ) (htv : tv > 0) (hη : η < 0) :
    individualParam tv η < tv := by
  unfold individualParam
  have hexp : exp η < 1 := by
    rwa [exp_lt_one_iff]
  calc tv * exp η < tv * 1 := by
        apply mul_lt_mul_of_pos_left hexp htv
    _ = tv := mul_one tv

-- ============================================================
-- Theorem 5: Monotonicity — larger η → larger individual parameter
-- ============================================================

theorem eta_monotone (tv η₁ η₂ : ℝ) (htv : tv > 0) (hη : η₁ < η₂) :
    individualParam tv η₁ < individualParam tv η₂ := by
  unfold individualParam
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr hη) htv

-- ============================================================
-- Theorem 6: Reference weight gives unscaled TV
-- ============================================================

theorem ref_weight_unscaled (tvCL ref θ : ℝ) (href : ref > 0) :
        covariateTV tvCL ref ref θ = tvCL := by
  unfold covariateTV
  simp [div_self (ne_of_gt href), Real.one_rpow]

-- ============================================================
-- Theorem 7: Proportional error preserves sign
-- ============================================================

theorem prop_error_pos (ipred εprop : ℝ) (hipred : ipred > 0)
    (hε : εprop > -1) :
    proportionalError ipred εprop > 0 := by
  unfold proportionalError
  exact mul_pos hipred (by linarith)

-- ============================================================
-- Theorem 8: Zero residual error = perfect prediction
-- ============================================================

theorem zero_prop_error (ipred : ℝ) :
    proportionalError ipred 0 = ipred := by
  unfold proportionalError
  ring

-- ============================================================
-- Theorem 9: Zero additive error = perfect prediction
-- ============================================================

theorem zero_add_error (ipred : ℝ) :
    additiveError ipred 0 = ipred := by
  unfold additiveError
  ring

-- ============================================================
-- Theorem 10: Full shrinkage means no individual information
-- ============================================================

theorem full_shrinkage_at_zero_sd (ω : ℝ) (hω : ω > 0) :
    shrinkage 0 ω = 1 := by
  unfold shrinkage
  simp [ne_of_gt hω]

-- ============================================================
-- Theorem 11: No shrinkage when SD(EBE) = ω (rich data)
-- ============================================================

theorem no_shrinkage_at_full_info (ω : ℝ) (hω : ω > 0) :
    shrinkage ω ω = 0 := by
  unfold shrinkage
  rw [div_self (ne_of_gt hω)]
  ring

-- ============================================================
-- Theorem 12: Shrinkage bounded above by 1 (when sdEBE ≥ 0)
-- ============================================================

theorem shrinkage_le_one (sdEBE ω : ℝ) (hsd : sdEBE ≥ 0) (hω : ω > 0) :
    shrinkage sdEBE ω ≤ 1 := by
  unfold shrinkage
  linarith [div_nonneg hsd (le_of_lt hω)]
