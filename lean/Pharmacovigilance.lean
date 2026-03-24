/-
  Pharmacovigilance — Signal Detection Statistics

  Formalizes the mathematical foundations of adverse drug reaction (ADR)
  signal detection: proportional reporting ratio (PRR), reporting odds ratio (ROR),
  and basic 2×2 contingency table properties.

  These are pure statistical/mathematical results, not clinical judgment.
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Proportional Reporting Ratio: PRR = (a/(a+b)) / (c/(c+d)) -/
noncomputable def PRR (a b c d : ℝ) : ℝ :=
  (a / (a + b)) / (c / (c + d))

/-- Reporting Odds Ratio: ROR = (a*d) / (b*c) -/
noncomputable def ROR (a b c d : ℝ) : ℝ :=
  (a * d) / (b * c)

/-- Expected count under independence: E = (a+b)(a+c)/(a+b+c+d) -/
noncomputable def expectedCount (a b c d : ℝ) : ℝ :=
  (a + b) * (a + c) / (a + b + c + d)

-- ============================================================
-- Theorem 1: PRR = 1 when rates are equal
-- ============================================================

theorem prr_eq_one_when_independent (a b c d : ℝ)
    (hcd : c + d > 0) (hc : c > 0)
    (hindep : a / (a + b) = c / (c + d)) :
    PRR a b c d = 1 := by
  unfold PRR
  rw [hindep, div_self (ne_of_gt (div_pos (by linarith) hcd))]

-- ============================================================
-- Theorem 2: ROR cross-product form
-- ============================================================

theorem ror_is_cross_ratio (a b c d : ℝ) :
    ROR a b c d = (a * d) / (b * c) := by
  rfl

-- ============================================================
-- Theorem 3: ROR > 1 iff ad > bc
-- ============================================================

theorem ror_gt_one_iff (a b c d : ℝ) (hb : b > 0) (hc : c > 0) :
    ROR a b c d > 1 ↔ a * d > b * c := by
  unfold ROR
  rw [gt_iff_lt, lt_div_iff₀ (mul_pos hb hc)]
  constructor <;> intro h <;> linarith

-- ============================================================
-- Theorem 4: Swapping groups inverts ROR
-- ============================================================

theorem ror_swap_inverse (a b c d : ℝ) (ha : a > 0) (hb : b > 0)
    (hc : c > 0) (hd : d > 0) :
    ROR c d a b = 1 / ROR a b c d := by
  unfold ROR
  have had : a * d ≠ 0 := ne_of_gt (mul_pos ha hd)
  field_simp

-- ============================================================
-- Theorem 5: PRR and ROR relationship
-- ============================================================

theorem prr_ror_relation (a b c d : ℝ)
    (hab : a + b > 0) (hcd : c + d > 0) (hb : b > 0) (hc : c > 0) (hd : d > 0) :
    PRR a b c d = ROR a b c d * ((c + d) / (a + b)) * (b / d) := by
  unfold PRR ROR
  field_simp

-- ============================================================
-- Theorem 6: Observed = expected → ratio = 1
-- ============================================================

theorem obs_eq_exp_no_signal (a b c d : ℝ)
    (ha : a > 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0)
    (hindep : a * (a + b + c + d) = (a + b) * (a + c)) :
    a / expectedCount a b c d = 1 := by
  unfold expectedCount
  have hN : a + b + c + d > 0 := by linarith
  have hab : a + b > 0 := by linarith
  have hac : a + c > 0 := by linarith
  have hexp_pos : (a + b) * (a + c) / (a + b + c + d) > 0 :=
    div_pos (mul_pos hab hac) hN
  rw [div_eq_one_iff_eq (ne_of_gt hexp_pos)]
  field_simp
  linarith

-- ============================================================
-- Theorem 7: ROR nonneg
-- ============================================================

theorem ror_nonneg (a b c d : ℝ) (ha : a ≥ 0) (hb : b > 0) (hc : c > 0) (hd : d ≥ 0) :
    ROR a b c d ≥ 0 := by
  unfold ROR
  exact div_nonneg (mul_nonneg ha hd) (le_of_lt (mul_pos hb hc))

-- ============================================================
-- Theorem 8: No events → ROR = 0
-- ============================================================

theorem no_events_no_signal (b c d : ℝ) (hb : b > 0) (hc : c > 0) :
    ROR 0 b c d = 0 := by
  unfold ROR; simp

-- ============================================================
-- Theorem 9: Higher drug event count → higher ROR
-- ============================================================

theorem more_events_higher_ror (a₁ a₂ b c d : ℝ)
    (hb : b > 0) (hc : c > 0) (hd : d > 0)
    (hlt : a₁ < a₂) :
    ROR a₁ b c d < ROR a₂ b c d := by
  unfold ROR
  have hbc : b * c > 0 := mul_pos hb hc
  exact div_lt_div_of_pos_right (by nlinarith) hbc

-- ============================================================
-- Theorem 10: ROR product rule — combining independent evidence
-- ============================================================

theorem ror_product (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ)
    (hb₁ : b₁ > 0) (hc₁ : c₁ > 0) (hb₂ : b₂ > 0) (hc₂ : c₂ > 0) :
    ROR a₁ b₁ c₁ d₁ * ROR a₂ b₂ c₂ d₂ =
    (a₁ * d₁ * (a₂ * d₂)) / (b₁ * c₁ * (b₂ * c₂)) := by
  unfold ROR
  rw [div_mul_div_comm]
