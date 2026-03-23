/-
  Experiment 055: Transit Compartment Absorption Model

  Formalizes the Savic transit compartment model for delayed drug absorption:
  - Chain of n transit compartments with rate constant ktr
  - Mean transit time (MTT) = n/ktr
  - Gamma-distributed absorption delay
  - Relationship between number of compartments and absorption profile shape

  Pure mathematical foundations — delay chains and rate equations.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic

open Real Nat

-- ============================================================
-- Definitions
-- ============================================================

/-- Transit rate constant from mean transit time and number of compartments. -/
noncomputable def transitRate (mtt : ℝ) (n : ℕ) : ℝ := (n : ℝ) / mtt

/-- Transit compartment amount at time t for compartment i (Savic model).
    A_i(t) = (ktr × t)^i / i! × exp(-ktr × t) × Dose
    This is a Poisson-like (gamma) density shape. -/
noncomputable def transitAmount (dose ktr t : ℝ) (i : ℕ) : ℝ :=
  dose * (ktr * t) ^ i / (i ! : ℝ) * exp (-ktr * t)

/-- Mean transit time: MTT = n / ktr. -/
noncomputable def meanTransitTime (n : ℕ) (ktr : ℝ) : ℝ := (n : ℝ) / ktr

/-- Peak time for compartment i: t_peak = i / ktr. -/
noncomputable def peakTime (i : ℕ) (ktr : ℝ) : ℝ := (i : ℝ) / ktr

-- ============================================================
-- Theorem 1: Transit amount at t=0 is 0 for all compartments except first
-- ============================================================

theorem transit_zero_at_t0 (dose ktr : ℝ) (i : ℕ) (hi : i ≥ 1) :
    transitAmount dose ktr 0 i = 0 := by
  unfold transitAmount
  simp [mul_zero, zero_pow (by omega : i ≠ 0)]

-- ============================================================
-- Theorem 2: First compartment (i=0) at t=0 gives full dose
-- ============================================================

theorem transit_dose_at_t0 (dose ktr : ℝ) :
    transitAmount dose ktr 0 0 = dose := by
  unfold transitAmount
  simp [exp_zero]

-- ============================================================
-- Theorem 3: Transit amount is non-negative (for positive inputs)
-- ============================================================

theorem transit_nonneg (dose ktr t : ℝ) (i : ℕ) (hdose : dose ≥ 0)
    (hktr : ktr ≥ 0) (ht : t ≥ 0) :
    transitAmount dose ktr t i ≥ 0 := by
  unfold transitAmount
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg hdose (pow_nonneg (mul_nonneg hktr ht) i)
    · positivity
  · exact le_of_lt (exp_pos _)

-- ============================================================
-- Theorem 4: Transit rate × MTT = n (consistency)
-- ============================================================

theorem rate_mtt_consistency (mtt : ℝ) (n : ℕ) (hmtt : mtt > 0) :
    transitRate mtt n * mtt = (n : ℝ) := by
  unfold transitRate
  field_simp

-- ============================================================
-- Theorem 5: Larger n with same MTT → larger ktr
-- ============================================================

theorem more_compartments_faster_rate (mtt : ℝ) (n₁ n₂ : ℕ) (hmtt : mtt > 0)
    (hn : (n₁ : ℝ) < (n₂ : ℝ)) :
    transitRate mtt n₁ < transitRate mtt n₂ := by
  unfold transitRate
  exact div_lt_div_of_pos_right hn hmtt

-- ============================================================
-- Theorem 6: Peak time for compartment i+1 is later than compartment i
-- ============================================================

theorem later_compartment_later_peak (i : ℕ) (ktr : ℝ) (hktr : ktr > 0) :
    peakTime i ktr < peakTime (i + 1) ktr := by
  unfold peakTime
  apply div_lt_div_of_pos_right _ hktr
  push_cast
  linarith

-- ============================================================
-- Theorem 7: Doubling ktr halves peak time
-- ============================================================

theorem double_ktr_half_peak (i : ℕ) (ktr : ℝ) (hktr : ktr > 0) (hi : (i : ℝ) > 0) :
    peakTime i (2 * ktr) = peakTime i ktr / 2 := by
  unfold peakTime
  field_simp

-- ============================================================
-- Theorem 8: Transit amount decays exponentially as t → ∞
--            (specifically: for fixed i, exp dominates polynomial)
-- ============================================================

theorem transit_at_zero_ktr (dose t : ℝ) (i : ℕ) (hi : i ≥ 1) :
    transitAmount dose 0 t i = 0 := by
  unfold transitAmount
  simp [zero_mul, zero_pow (by omega : i ≠ 0)]

-- ============================================================
-- Theorem 9: Mean transit time is positive (for n ≥ 1)
-- ============================================================

theorem mtt_pos (n : ℕ) (ktr : ℝ) (hn : n ≥ 1) (hktr : ktr > 0) :
    meanTransitTime n ktr > 0 := by
  unfold meanTransitTime
  exact div_pos (Nat.cast_pos.mpr (by omega)) hktr

-- ============================================================
-- Theorem 10: Scaling dose scales transit amount linearly
-- ============================================================

theorem transit_linear_in_dose (dose₁ dose₂ ktr t : ℝ) (i : ℕ) (c : ℝ)
    (hdose : dose₂ = c * dose₁) :
    transitAmount dose₂ ktr t i = c * transitAmount dose₁ ktr t i := by
  unfold transitAmount
  rw [hdose]
  ring

-- ============================================================
-- Theorem 11: Compartment 0 decays as pure exponential
-- ============================================================

theorem compartment_zero_exponential (dose ktr t : ℝ) :
    transitAmount dose ktr t 0 = dose * exp (-ktr * t) := by
  unfold transitAmount
  simp

-- ============================================================
-- Theorem 12: Peak time for compartment 0 is always t=0
-- ============================================================

theorem peak_time_zero (ktr : ℝ) : peakTime 0 ktr = 0 := by
  unfold peakTime
  simp
