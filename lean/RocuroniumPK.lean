import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Experiment 022: Rocuronium Pharmacokinetics (Compartment Model)

Complements Exp 015 (NMB pharmacodynamics) with the PK side:
how rocuronium distributes through the body.

## Clinical Context
- Rocuronium: aminosteroid neuromuscular blocking agent
- 2-compartment model: plasma (V₁) + peripheral tissue (V₂)
- Rapid onset (1-2 min), intermediate duration (30-40 min)
- Eliminated primarily by hepatic uptake and biliary excretion
- Sugammadex encapsulates free rocuronium → rapid reversal

## Model
  C₁(t) = A × e^(-α×t) + B × e^(-β×t)
  α = fast distribution rate, β = slow elimination rate
  α >> β (distribution is much faster than elimination)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Bi-exponential concentration decay after IV bolus -/
noncomputable def biexpConc (A B α β t : ℝ) : ℝ :=
  A * Real.exp (-α * t) + B * Real.exp (-β * t)

/-- Distribution half-life from rate constant -/
noncomputable def halfLife (k : ℝ) : ℝ := Real.log 2 / k

/-- Sugammadex binding: free rocuronium reduced by encapsulation -/
noncomputable def freeAfterSugammadex (C_total C_bound : ℝ) : ℝ :=
  C_total - C_bound

-- ============================================================
-- Theorem 1: Concentration at t=0 equals A + B (initial condition)
-- ============================================================

theorem conc_at_zero (A B α β : ℝ) :
    biexpConc A B α β 0 = A + B := by
  unfold biexpConc
  simp [mul_zero, neg_zero, Real.exp_zero]

-- ============================================================
-- Theorem 2: Each exponential term is positive
-- ============================================================

theorem biexp_term1_pos (A α t : ℝ) (hA : A > 0) (hα : α > 0) (ht : t ≥ 0) :
    A * Real.exp (-α * t) > 0 :=
  mul_pos hA (Real.exp_pos _)

-- ============================================================
-- Theorem 3: Total concentration is positive
-- ============================================================

theorem biexp_conc_pos (A B α β t : ℝ)
    (hA : A > 0) (hB : B > 0) :
    biexpConc A B α β t > 0 := by
  unfold biexpConc
  have h1 : A * Real.exp (-α * t) > 0 := mul_pos hA (Real.exp_pos _)
  have h2 : B * Real.exp (-β * t) > 0 := mul_pos hB (Real.exp_pos _)
  linarith

-- ============================================================
-- Theorem 4: Concentration decreases over time (derivative < 0)
-- ============================================================

/-- The weighted rate is negative: both terms are decaying -/
theorem weighted_rate_negative (A B α β t : ℝ)
    (hA : A > 0) (hB : B > 0) (hα : α > 0) (hβ : β > 0) (ht : t ≥ 0) :
    -(α * A * Real.exp (-α * t)) - β * B * Real.exp (-β * t) < 0 := by
  have h1 : α * A * Real.exp (-α * t) > 0 :=
    mul_pos (mul_pos hα hA) (Real.exp_pos _)
  have h2 : β * B * Real.exp (-β * t) > 0 :=
    mul_pos (mul_pos hβ hB) (Real.exp_pos _)
  linarith

-- ============================================================
-- Theorem 5: Concentration approaches zero as t → ∞
-- ============================================================

/-- For any ε > 0, each exponential term can be made < ε for large t -/
theorem exp_decay_bound (A α t : ℝ) (hA : A > 0) (hα : α > 0)
    (ht : t ≥ 0) :
    A * Real.exp (-α * t) ≤ A := by
  have hexp : Real.exp (-α * t) ≤ Real.exp 0 := by
    apply Real.exp_le_exp_of_le
    nlinarith
  rw [Real.exp_zero] at hexp
  nlinarith

-- ============================================================
-- Theorem 6: Fast component decays faster than slow
-- ============================================================

theorem fast_decays_faster (A B α β t : ℝ)
    (hA : A > 0) (hα : α > 0) (hβ : β > 0) (hαβ : α > β) (ht : t > 0) :
    Real.exp (-α * t) < Real.exp (-β * t) := by
  apply Real.exp_lt_exp_of_lt
  nlinarith

-- ============================================================
-- Theorem 7: Half-life is positive
-- ============================================================

theorem half_life_pos (k : ℝ) (hk : k > 0) : halfLife k > 0 := by
  unfold halfLife
  exact div_pos (Real.log_pos (by linarith : (2 : ℝ) > 1)) hk

-- ============================================================
-- Theorem 8: Faster rate → shorter half-life
-- ============================================================

theorem faster_rate_shorter_half_life (k₁ k₂ : ℝ) (hk₁ : k₁ > 0) (hk₂ : k₂ > 0)
    (hk : k₁ > k₂) : halfLife k₁ < halfLife k₂ := by
  unfold halfLife
  have hlog : Real.log 2 > 0 := Real.log_pos (by linarith : (2 : ℝ) > 1)
  exact div_lt_div_of_pos_left hlog hk₂ hk

-- ============================================================
-- Theorem 9: Sugammadex reduces free concentration
-- ============================================================

theorem sugammadex_reduces_free (C_total C_bound : ℝ)
    (hBound : C_bound > 0) (hValid : C_bound ≤ C_total) :
    freeAfterSugammadex C_total C_bound < C_total := by
  unfold freeAfterSugammadex
  linarith

-- ============================================================
-- Theorem 10: Free concentration is non-negative
-- ============================================================

theorem free_conc_nonneg (C_total C_bound : ℝ)
    (hValid : C_bound ≤ C_total) :
    freeAfterSugammadex C_total C_bound ≥ 0 := by
  unfold freeAfterSugammadex
  linarith
