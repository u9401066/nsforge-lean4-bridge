/-
  Drug Stability & Shelf Life
  ===========================
  Chemical degradation kinetics for drug formulations.
  Pure chemistry/math — no clinical judgment needed.
-/

import Mathlib

-- ============================================================
-- Definitions
-- ============================================================

noncomputable def firstOrderDeg (C₀ k_deg t : ℝ) : ℝ :=
  C₀ * Real.exp (-k_deg * t)

noncomputable def fractionRemaining (k_deg t : ℝ) : ℝ :=
  Real.exp (-k_deg * t)

noncomputable def shelfLife90 (k_deg : ℝ) : ℝ :=
  -Real.log (9/10) / k_deg

noncomputable def q10Factor (k_T k_T10 : ℝ) : ℝ :=
  k_T10 / k_T

noncomputable def arrheniusRate (A Ea R T : ℝ) : ℝ :=
  A * Real.exp (-Ea / (R * T))

-- ============================================================
-- Theorem 1: Concentration strictly decreases
-- ============================================================

theorem deg_monotone_decreasing (C₀ k_deg t₁ t₂ : ℝ)
    (hC₀ : C₀ > 0) (hk : k_deg > 0) (ht : t₁ < t₂) :
    firstOrderDeg C₀ k_deg t₂ < firstOrderDeg C₀ k_deg t₁ := by
  unfold firstOrderDeg
  apply mul_lt_mul_of_pos_left _ hC₀
  apply Real.exp_lt_exp_of_lt
  nlinarith

-- ============================================================
-- Theorem 2: At t=0, concentration equals initial
-- ============================================================

theorem deg_at_zero (C₀ k_deg : ℝ) :
    firstOrderDeg C₀ k_deg 0 = C₀ := by
  unfold firstOrderDeg; simp [Real.exp_zero]

-- ============================================================
-- Theorem 3: Concentration is always positive
-- ============================================================

theorem deg_positive (C₀ k_deg t : ℝ) (hC₀ : C₀ > 0) :
    firstOrderDeg C₀ k_deg t > 0 := by
  unfold firstOrderDeg
  exact mul_pos hC₀ (Real.exp_pos _)

-- ============================================================
-- Theorem 4: Fraction remaining is in (0, 1]
-- ============================================================

theorem fraction_pos (k_deg t : ℝ) :
    fractionRemaining k_deg t > 0 := by
  unfold fractionRemaining; exact Real.exp_pos _

theorem fraction_le_one (k_deg t : ℝ) (hk : k_deg ≥ 0) (ht : t ≥ 0) :
    fractionRemaining k_deg t ≤ 1 := by
  unfold fractionRemaining
  rw [← Real.exp_zero]
  exact Real.exp_le_exp_of_le (by nlinarith)

-- ============================================================
-- Theorem 5: Higher temperature → faster degradation
-- ============================================================

theorem higher_temp_faster_deg (A Ea R T₁ T₂ : ℝ)
    (hA : A > 0) (hEa : Ea > 0) (hR : R > 0)
    (hT₁ : T₁ > 0) (hT₂ : T₂ > 0) (hT : T₁ < T₂) :
    arrheniusRate A Ea R T₁ < arrheniusRate A Ea R T₂ := by
  unfold arrheniusRate
  apply mul_lt_mul_of_pos_left _ hA
  apply Real.exp_lt_exp_of_lt
  have hRT₁ : R * T₁ > 0 := mul_pos hR hT₁
  have hRT_lt : R * T₁ < R * T₂ := mul_lt_mul_of_pos_left hT hR
  have h : Ea / (R * T₂) < Ea / (R * T₁) := div_lt_div_of_pos_left hEa hRT₁ hRT_lt
  simp only [neg_div] at *
  exact neg_lt_neg h

-- ============================================================
-- Theorem 6: Shelf life is positive
-- ============================================================

theorem shelf_life_pos (k_deg : ℝ) (hk : k_deg > 0) :
    shelfLife90 k_deg > 0 := by
  unfold shelfLife90
  apply div_pos
  · exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  · exact hk

-- ============================================================
-- Theorem 7: Higher rate → shorter shelf life
-- ============================================================

theorem faster_deg_shorter_shelf (k₁ k₂ : ℝ)
    (hk₁ : k₁ > 0) (hk₂ : k₂ > 0) (hlt : k₁ < k₂) :
    shelfLife90 k₂ < shelfLife90 k₁ := by
  unfold shelfLife90
  have hnum : -Real.log (9/10) > 0 :=
    neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  exact div_lt_div_of_pos_left hnum hk₁ hlt

-- ============================================================
-- Theorem 8: Q10 > 1 when temperature increases rate
-- ============================================================

theorem q10_gt_one (k_T k_T10 : ℝ)
    (hkT : k_T > 0) (hlt : k_T < k_T10) :
    q10Factor k_T k_T10 > 1 := by
  unfold q10Factor
  rw [gt_iff_lt, lt_div_iff₀ hkT]
  linarith

-- ============================================================
-- Theorem 9: Double the rate → half the shelf life
-- ============================================================

theorem double_rate_half_shelf (k : ℝ) (hk : k > 0) :
    shelfLife90 (2 * k) = shelfLife90 k / 2 := by
  unfold shelfLife90; field_simp

-- ============================================================
-- Theorem 10: Sequential first-order degradation
-- ============================================================

theorem sequential_degradation (C₀ k₁ k₂ t : ℝ) :
    firstOrderDeg (firstOrderDeg C₀ k₁ t) k₂ t =
    C₀ * Real.exp (-(k₁ + k₂) * t) := by
  unfold firstOrderDeg
  rw [mul_assoc, ← Real.exp_add]
  congr 1; ring

-- ============================================================
-- Theorem 11: Arrhenius rate ratio
-- ============================================================

/-- Arrhenius rate ratio: pre-exponential factor A cancels out. -/
theorem arrhenius_ratio (A Ea R T₁ T₂ : ℝ)
    (hA : A > 0) :
    arrheniusRate A Ea R T₂ / arrheniusRate A Ea R T₁ =
    Real.exp (-Ea / (R * T₂)) / Real.exp (-Ea / (R * T₁)) := by
  unfold arrheniusRate
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have he₁_ne : Real.exp (-Ea / (R * T₁)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp

-- ============================================================
-- Theorem 12: At shelf life, exactly 90% remains
-- ============================================================

theorem at_shelf_life_90_percent (k_deg : ℝ) (hk : k_deg > 0) :
    fractionRemaining k_deg (shelfLife90 k_deg) = 9/10 := by
  unfold fractionRemaining shelfLife90
  have hk_ne : k_deg ≠ 0 := ne_of_gt hk
  rw [show -k_deg * (-Real.log (9/10) / k_deg) = Real.log (9/10) by field_simp]
  exact Real.exp_log (by norm_num)
