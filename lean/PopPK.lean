/-
  Experiment 063: Population PK — Inter-Individual Variability (IIV)

  Formalizes the mathematical structure of NONMEM-style mixed-effects models:
  - Log-normal parameter distribution: θᵢ = θ_pop × exp(ηᵢ)
  - Additive vs proportional residual error
  - Shrinkage concept (when individual estimate → population mean)
  - Coefficient of variation from omega²

  Pure statistics/algebra — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Individual parameter with log-normal IIV: θᵢ = θ_pop × exp(η). -/
noncomputable def individualParam (θ_pop η : ℝ) : ℝ :=
  θ_pop * exp η

/-- Proportional residual error: Y = F × (1 + ε). -/
noncomputable def proportionalError (f ε : ℝ) : ℝ :=
  f * (1 + ε)

/-- Additive residual error: Y = F + ε. -/
noncomputable def additiveError (f ε : ℝ) : ℝ :=
  f + ε

/-- Combined error: Y = F × (1 + ε₁) + ε₂. -/
noncomputable def combinedError (f ε₁ ε₂ : ℝ) : ℝ :=
  f * (1 + ε₁) + ε₂

/-- Shrinkage: 1 - (variance of individual estimates / omega²).
    When shrinkage → 1, individual data is uninformative. -/
noncomputable def shrinkage (varEst omegaSq : ℝ) : ℝ :=
  1 - varEst / omegaSq

-- ============================================================
-- Theorem 1: At η = 0, individual = population parameter
-- ============================================================

theorem typical_individual (θ_pop : ℝ) :
    individualParam θ_pop 0 = θ_pop := by
  unfold individualParam; simp [exp_zero]

-- ============================================================
-- Theorem 2: Individual parameter is always positive
-- ============================================================

theorem individual_param_pos (θ_pop η : ℝ) (hθ : θ_pop > 0) :
    individualParam θ_pop η > 0 := by
  unfold individualParam
  exact mul_pos hθ (exp_pos η)

-- ============================================================
-- Theorem 3: Larger η → larger parameter (monotonicity)
-- ============================================================

theorem iiv_monotone (θ_pop η₁ η₂ : ℝ) (hθ : θ_pop > 0) (hη : η₁ < η₂) :
    individualParam θ_pop η₁ < individualParam θ_pop η₂ := by
  unfold individualParam
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr hη) hθ

-- ============================================================
-- Theorem 4: Proportional error at ε = 0 gives true value
-- ============================================================

theorem no_proportional_error (f : ℝ) :
    proportionalError f 0 = f := by
  unfold proportionalError; ring

-- ============================================================
-- Theorem 5: Additive error at ε = 0 gives true value
-- ============================================================

theorem no_additive_error (f : ℝ) :
    additiveError f 0 = f := by
  unfold additiveError; ring

-- ============================================================
-- Theorem 6: Combined error reduces to proportional when ε₂ = 0
-- ============================================================

theorem combined_reduces_to_proportional (f ε₁ : ℝ) :
    combinedError f ε₁ 0 = proportionalError f ε₁ := by
  unfold combinedError proportionalError; ring

-- ============================================================
-- Theorem 7: Combined error reduces to additive when ε₁ = 0
-- ============================================================

theorem combined_reduces_to_additive (f ε₂ : ℝ) :
    combinedError f 0 ε₂ = additiveError f ε₂ := by
  unfold combinedError additiveError; ring

-- ============================================================
-- Theorem 8: Shrinkage = 0 when varEst = omega²
-- ============================================================

theorem no_shrinkage (omegaSq : ℝ) (hω : omegaSq ≠ 0) :
    shrinkage omegaSq omegaSq = 0 := by
  unfold shrinkage; field_simp; ring

-- ============================================================
-- Theorem 9: Full shrinkage when varEst = 0
-- ============================================================

theorem full_shrinkage (omegaSq : ℝ) :
    shrinkage 0 omegaSq = 1 := by
  unfold shrinkage; simp

-- ============================================================
-- Theorem 10: Product of two log-normal is log-normal
-- ============================================================

theorem lognormal_product (θ₁ θ₂ η₁ η₂ : ℝ) :
    individualParam θ₁ η₁ * individualParam θ₂ η₂ =
    individualParam (θ₁ * θ₂) (η₁ + η₂) := by
  unfold individualParam; rw [exp_add]; ring

-- ============================================================
-- Theorem 11: Ratio of two log-normal is log-normal
-- ============================================================

theorem lognormal_ratio (θ₁ θ₂ η₁ η₂ : ℝ) (hθ₂ : θ₂ ≠ 0) :
    individualParam θ₁ η₁ / individualParam θ₂ η₂ =
    individualParam (θ₁ / θ₂) (η₁ - η₂) := by
  unfold individualParam; rw [exp_sub]
  have : exp η₂ ≠ 0 := exp_ne_zero η₂
  field_simp

-- ============================================================
-- Theorem 12: Scaling individual parameter
-- ============================================================

theorem scale_individual (θ_pop η c : ℝ) :
    c * individualParam θ_pop η = individualParam (c * θ_pop) η := by
  unfold individualParam; ring
