/-
  PKVariability.lean — PK Variability & Confidence Intervals

  Formalizes key mathematical relationships in pharmacokinetic variability
  assessment and bioequivalence studies:

  - Coefficient of Variation (CV = SD/mean)
  - Geometric Mean Ratio (GMR) and its properties
  - 90% CI bioequivalence criterion (80–125%)
  - Confidence interval width drivers (variability, sample size)
  - AM-GM inequality application to PK means

  Pure mathematical PK — no clinical judgment required.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Coefficient of Variation: CV = SD / mean.
    Measures relative dispersion of PK parameter estimates. -/
def cv (sd mean : ℝ) : ℝ := sd / mean

/-- Geometric Mean Ratio: GMR = geometric_mean_test / geometric_mean_ref.
    Primary endpoint in bioequivalence studies. -/
def gmr (gm_test gm_ref : ℝ) : ℝ := gm_test / gm_ref

/-- Log-transformed GMR: ln(test) - ln(ref).
    Bioequivalence analysis is conducted on the log scale. -/
def logGMR (gm_test gm_ref : ℝ) : ℝ := Real.log gm_test - Real.log gm_ref

/-- Bioequivalence acceptance criterion: 0.80 ≤ GMR ≤ 1.25.
    The 90% CI for GMR must fall entirely within this range. -/
def bioequivalent (g : ℝ) : Prop := 4 / 5 ≤ g ∧ g ≤ 5 / 4

/-- CI lower bound: point estimate minus half-width. -/
def ciLower (pe hw : ℝ) : ℝ := pe - hw

/-- CI upper bound: point estimate plus half-width. -/
def ciUpper (pe hw : ℝ) : ℝ := pe + hw

/-- CI half-width (normal approximation): hw = z · SD / √n.
    z = 1.645 for 90% CI (one-sided 5%). -/
def ciHalfWidth (z sd sqrtN : ℝ) : ℝ := z * sd / sqrtN

/-- Geometric mean of two positive reals: √(a · b). -/
def geomMean2 (a b : ℝ) : ℝ := Real.sqrt (a * b)

/-- Arithmetic mean of two reals: (a + b) / 2. -/
def arithMean2 (a b : ℝ) : ℝ := (a + b) / 2

-- ============================================================
-- Theorem 1: CV Positivity
-- CV > 0 when SD > 0 and mean > 0.
-- ============================================================

theorem cv_pos (sd mean : ℝ) (hsd : sd > 0) (hmean : mean > 0) :
    cv sd mean > 0 := by
  unfold cv
  exact div_pos hsd hmean

-- ============================================================
-- Theorem 2: CV = 0 iff SD = 0 (given positive mean)
-- No variability ⟺ zero standard deviation.
-- ============================================================

theorem cv_zero_iff_sd_zero (sd mean : ℝ) (hmean : mean > 0) :
    cv sd mean = 0 ↔ sd = 0 := by
  unfold cv
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · linarith
  · intro h
    left; exact h

-- ============================================================
-- Theorem 3: GMR of Identical Formulations = 1
-- When test and reference are the same, GMR = 1.
-- ============================================================

theorem gmr_identical (gm : ℝ) (hgm : gm ≠ 0) :
    gmr gm gm = 1 := by
  unfold gmr
  exact div_self hgm

-- ============================================================
-- Theorem 4: GMR Reciprocal Symmetry
-- GMR(T/R) × GMR(R/T) = 1.
-- ============================================================

theorem gmr_reciprocal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    gmr a b * gmr b a = 1 := by
  unfold gmr
  field_simp

-- ============================================================
-- Theorem 5: Log-Transformed GMR Equals log(GMR)
-- ln(T) - ln(R) = ln(T/R).
-- ============================================================

theorem logGMR_eq_log_gmr (a b : ℝ) (ha : a > 0) (hb : b > 0) :
    logGMR a b = Real.log (gmr a b) := by
  unfold logGMR gmr
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]

-- ============================================================
-- Theorem 6: Log GMR Additivity (Transitivity)
-- ln(A/B) + ln(B/C) = ln(A/C).
-- Chain comparisons in crossover studies.
-- ============================================================

theorem logGMR_add (a b c : ℝ) :
    logGMR a b + logGMR b c = logGMR a c := by
  unfold logGMR
  ring

-- ============================================================
-- Theorem 7: GMR = 1 Satisfies Bioequivalence
-- A ratio of exactly 1 (identical exposure) is always BE.
-- ============================================================

theorem gmr_one_bioequivalent : bioequivalent 1 := by
  unfold bioequivalent
  constructor <;> norm_num

-- ============================================================
-- Theorem 8: Higher Variability → Wider CI
-- If SD₁ < SD₂ (same z, same n), then hw₁ < hw₂.
-- ============================================================

theorem higher_var_wider_ci (z sd₁ sd₂ sqrtN : ℝ) (hz : z > 0)
    (hsn : sqrtN > 0) (hlt : sd₁ < sd₂) :
    ciHalfWidth z sd₁ sqrtN < ciHalfWidth z sd₂ sqrtN := by
  unfold ciHalfWidth
  apply div_lt_div_of_pos_right _ hsn
  exact mul_lt_mul_of_pos_left hlt hz

-- ============================================================
-- Theorem 9: Larger √n → Narrower CI
-- Increasing sample size (represented by √n) shrinks the CI.
-- ============================================================

theorem larger_sample_narrower_ci (z sd sn₁ sn₂ : ℝ) (hz : z > 0) (hsd : sd > 0)
    (hsn₁ : sn₁ > 0) (_hsn₂ : sn₂ > 0) (hlt : sn₁ < sn₂) :
    ciHalfWidth z sd sn₂ < ciHalfWidth z sd sn₁ := by
  unfold ciHalfWidth
  have hzsd : z * sd > 0 := mul_pos hz hsd
  exact div_lt_div_of_pos_left hzsd hsn₁ hlt

-- ============================================================
-- Theorem 10: Point Estimate Lies Within CI
-- pe ∈ [pe - hw, pe + hw] for hw ≥ 0.
-- ============================================================

theorem point_in_ci (pe hw : ℝ) (hhw : hw ≥ 0) :
    ciLower pe hw ≤ pe ∧ pe ≤ ciUpper pe hw := by
  unfold ciLower ciUpper
  constructor <;> linarith

-- ============================================================
-- Theorem 11: Bioequivalence Range Symmetry on Log Scale
-- ln(0.80) = -ln(1.25), i.e., the BE bounds are symmetric
-- around 0 on the log scale.
-- ============================================================

theorem be_log_symmetry :
    Real.log (4 / 5) = -Real.log (5 / 4) := by
  rw [Real.log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
  rw [Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
  ring

-- ============================================================
-- Theorem 12: AM-GM Inequality (Two Variables)
-- For a, b ≥ 0: √(a·b) ≤ (a + b) / 2.
-- Geometric mean ≤ arithmetic mean — fundamental to
-- understanding why geometric mean bioequivalence uses
-- a conservative comparison.
-- ============================================================

theorem am_gm_two (a b : ℝ) (ha : a ≥ 0) (hb : b ≥ 0) :
    geomMean2 a b ≤ arithMean2 a b := by
  unfold geomMean2 arithMean2
  have key : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
  have expand : (Real.sqrt a - Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 := by ring
  rw [expand] at key
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at key
  have hab : a * b ≥ 0 := mul_nonneg ha hb
  rw [Real.sqrt_le_left]
  constructor
  · exact Real.sqrt_nonneg _
  · calc Real.sqrt (a * b)
        = Real.sqrt a * Real.sqrt b := by rw [Real.sqrt_mul ha b]
      _ ≤ (a + b) / 2 := by linarith

end
