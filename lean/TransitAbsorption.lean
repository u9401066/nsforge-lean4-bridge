/-
  TransitAbsorption.lean — Transit Compartment Absorption Model

  Formalizes the mathematical basis of delayed drug absorption via
  transit compartments (Savic et al. 2007).

  Clinical relevance:
  - Oral drug absorption modeling
  - Delayed onset prediction
  - Population PK absorption variability
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

noncomputable def transitRate (n : ℕ) (MTT : ℝ) : ℝ :=
  (↑n + 1) / MTT

noncomputable def transitAbsorption (Dose : ℝ) (ktr t : ℝ) (n : ℕ) : ℝ :=
  Dose * (ktr * t) ^ n / (↑(Nat.factorial n)) * exp (-ktr * t)

noncomputable def meanAbsorptionTime (n : ℕ) (ktr : ℝ) : ℝ :=
  (↑n + 1) / ktr

noncomputable def peakAbsorptionTime (n : ℕ) (ktr : ℝ) : ℝ :=
  ↑n / ktr

-- ============================================================
-- Theorem 1: Transit rate is positive
-- ============================================================

theorem transit_rate_pos (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    transitRate n MTT > 0 := by
  unfold transitRate
  exact div_pos (by positivity) hMTT

-- ============================================================
-- Theorem 2: More compartments → higher transit rate
-- ============================================================

theorem more_compartments_higher_ktr (n₁ n₂ : ℕ) (MTT : ℝ)
    (hMTT : MTT > 0) (hlt : n₁ < n₂) :
    transitRate n₁ MTT < transitRate n₂ MTT := by
  unfold transitRate
  apply div_lt_div_of_pos_right _ hMTT
  have : (↑n₁ : ℝ) < ↑n₂ := Nat.cast_lt.mpr hlt
  linarith

-- ============================================================
-- Theorem 3: Longer MTT → slower transit rate
-- ============================================================

theorem longer_mtt_slower_ktr (n : ℕ) (MTT₁ MTT₂ : ℝ)
    (hMTT₁ : MTT₁ > 0) (hMTT₂ : MTT₂ > 0) (hlt : MTT₁ < MTT₂) :
    transitRate n MTT₂ < transitRate n MTT₁ := by
  unfold transitRate
  have hnum : (↑n : ℝ) + 1 > 0 := by positivity
  exact div_lt_div_of_pos_left hnum hMTT₁ hlt

-- ============================================================
-- Theorem 4: Mean absorption time = MTT
-- ============================================================

theorem mean_absorption_is_mtt (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    meanAbsorptionTime n (transitRate n MTT) = MTT := by
  unfold meanAbsorptionTime transitRate
  field_simp

-- ============================================================
-- Theorem 5: At t=0, absorption = 0 for n ≥ 1
-- ============================================================

theorem no_absorption_at_zero (Dose ktr : ℝ) (n : ℕ) (hn : n ≥ 1) :
    transitAbsorption Dose ktr 0 n = 0 := by
  unfold transitAbsorption
  simp [mul_zero, zero_pow (by omega : n ≠ 0)]

-- ============================================================
-- Theorem 6: Absorption is non-negative
-- ============================================================

theorem absorption_nonneg (Dose ktr t : ℝ)
    (hD : Dose ≥ 0) (hktr : ktr ≥ 0) (ht : t ≥ 0) (n : ℕ) :
    transitAbsorption Dose ktr t n ≥ 0 := by
  unfold transitAbsorption
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg hD (pow_nonneg (mul_nonneg hktr ht) n)
    · exact_mod_cast Nat.zero_le _
  · exact le_of_lt (exp_pos _)

-- ============================================================
-- Theorem 7: Peak time is before mean time (for n ≥ 1)
-- ============================================================

theorem peak_before_mean (n : ℕ) (ktr : ℝ) (hn : n ≥ 1) (hktr : ktr > 0) :
    peakAbsorptionTime n ktr < meanAbsorptionTime n ktr := by
  unfold peakAbsorptionTime meanAbsorptionTime
  apply div_lt_div_of_pos_right _ hktr
  have : (0 : ℝ) ≤ ↑n := by exact_mod_cast Nat.zero_le n
  linarith

-- ============================================================
-- Theorem 8: n=0 gives simple first-order absorption
-- ============================================================

theorem zero_transit_is_first_order (Dose ktr t : ℝ) :
    transitAbsorption Dose ktr t 0 = Dose * exp (-ktr * t) := by
  unfold transitAbsorption
  simp [Nat.factorial]

-- ============================================================
-- Theorem 9: Transit rate × MTT = n + 1
-- ============================================================

theorem ktr_times_mtt (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    transitRate n MTT * MTT = ↑n + 1 := by
  unfold transitRate
  field_simp

-- ============================================================
-- Theorem 10: Absorption linear in dose
-- ============================================================

theorem absorption_linear_in_dose (D₁ D₂ ktr t : ℝ) (n : ℕ)
    (hD₁ : D₁ > 0) (hD₂ : D₂ > 0) :
    transitAbsorption D₁ ktr t n / D₁ =
    transitAbsorption D₂ ktr t n / D₂ := by
  unfold transitAbsorption
  field_simp
