/-
  TransitTime.lean — Compartmental Transit Time Analysis

  Quantitative analysis of transit time in serial compartment models
  (Savic et al. 2007). Builds on TransitAbsorption.lean and
  TransitCompartment.lean.

  Key results:
  - Mean residence time per compartment = 1/ktr
  - Mean Transit Time (MTT) = n / ktr (additive property)
  - Transit time variance = n / ktr²
  - Coefficient of variation CV² = 1/n (more compartments → less variability)
  - Savic formula: ktr = (n+1) / MTT
  - Doubling ktr halves MTT, quarters variance
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Mean residence time for a single compartment with rate ktr. -/
noncomputable def singleResidenceTime (ktr : ℝ) : ℝ := 1 / ktr

/-- Mean transit time through n serial compartments with rate ktr. -/
noncomputable def meanTransitTime' (n : ℕ) (ktr : ℝ) : ℝ := (↑n : ℝ) / ktr

/-- Transit time variance for n compartments with rate ktr.
    Each compartment contributes 1/ktr² variance; total = n/ktr². -/
noncomputable def transitVariance (n : ℕ) (ktr : ℝ) : ℝ := (↑n : ℝ) / ktr ^ 2

/-- Squared coefficient of variation: Var / MTT². -/
noncomputable def transitCV2 (n : ℕ) : ℝ := 1 / (↑n : ℝ)

/-- Savic transit rate: ktr = (n+1) / MTT. -/
noncomputable def savicRate (n : ℕ) (MTT : ℝ) : ℝ := ((↑n : ℝ) + 1) / MTT

-- ============================================================
-- Theorem 1: Single compartment residence time is positive
-- ============================================================

theorem single_residence_time_pos (ktr : ℝ) (hktr : ktr > 0) :
    singleResidenceTime ktr > 0 := by
  unfold singleResidenceTime
  exact div_pos one_pos hktr

-- ============================================================
-- Theorem 2: MTT = n × single residence time (additivity)
-- ============================================================

theorem mtt_additive (n : ℕ) (ktr : ℝ) (_hktr : ktr > 0) :
    meanTransitTime' n ktr = (↑n : ℝ) * singleResidenceTime ktr := by
  unfold meanTransitTime' singleResidenceTime
  ring

-- ============================================================
-- Theorem 3: MTT is positive when n ≥ 1 and ktr > 0
-- ============================================================

theorem mtt_pos (n : ℕ) (ktr : ℝ) (hn : n ≥ 1) (hktr : ktr > 0) :
    meanTransitTime' n ktr > 0 := by
  unfold meanTransitTime'
  exact div_pos (Nat.cast_pos.mpr (by omega)) hktr

-- ============================================================
-- Theorem 4: Transit variance is positive when n ≥ 1, ktr > 0
-- ============================================================

theorem transit_variance_pos (n : ℕ) (ktr : ℝ) (hn : n ≥ 1) (hktr : ktr > 0) :
    transitVariance n ktr > 0 := by
  unfold transitVariance
  exact div_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hktr 2)

-- ============================================================
-- Theorem 5: More compartments → larger total variance
-- ============================================================

theorem more_compartments_more_variance (n₁ n₂ : ℕ) (ktr : ℝ)
    (hktr : ktr > 0) (hlt : n₁ < n₂) :
    transitVariance n₁ ktr < transitVariance n₂ ktr := by
  unfold transitVariance
  apply div_lt_div_of_pos_right _ (pow_pos hktr 2)
  exact Nat.cast_lt.mpr hlt

-- ============================================================
-- Theorem 6: CV² = Variance / MTT² = 1/n
-- ============================================================

theorem cv2_eq_inv_n (n : ℕ) (ktr : ℝ) (hn : (↑n : ℝ) > 0) (hktr : ktr > 0) :
    transitVariance n ktr / (meanTransitTime' n ktr) ^ 2 = transitCV2 n := by
  unfold transitVariance meanTransitTime' transitCV2
  field_simp

-- ============================================================
-- Theorem 7: More compartments → smaller CV² (less variability)
-- ============================================================

theorem more_compartments_less_cv2 (n₁ n₂ : ℕ) (hn₁ : (↑n₁ : ℝ) > 0)
    (_hn₂ : (↑n₂ : ℝ) > 0) (hlt : n₁ < n₂) :
    transitCV2 n₂ < transitCV2 n₁ := by
  unfold transitCV2
  apply div_lt_div_of_pos_left one_pos hn₁ (Nat.cast_lt.mpr hlt)

-- ============================================================
-- Theorem 8: Savic rate is positive
-- ============================================================

theorem savic_rate_pos (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    savicRate n MTT > 0 := by
  unfold savicRate
  exact div_pos (by positivity) hMTT

-- ============================================================
-- Theorem 9: Savic formula consistency: savicRate × MTT = n + 1
-- ============================================================

theorem savic_rate_times_mtt (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    savicRate n MTT * MTT = (↑n : ℝ) + 1 := by
  unfold savicRate
  field_simp

-- ============================================================
-- Theorem 10: Doubling ktr halves MTT
-- ============================================================

theorem double_ktr_halves_mtt (n : ℕ) (ktr : ℝ) (hktr : ktr > 0) :
    meanTransitTime' n (2 * ktr) = meanTransitTime' n ktr / 2 := by
  unfold meanTransitTime'
  field_simp

-- ============================================================
-- Theorem 11: Doubling ktr quarters variance
-- ============================================================

theorem double_ktr_quarters_variance (n : ℕ) (ktr : ℝ) (hktr : ktr > 0) :
    transitVariance n (2 * ktr) = transitVariance n ktr / 4 := by
  unfold transitVariance
  field_simp
  ring

-- ============================================================
-- Theorem 12: Savic ktr with n compartments recovers MTT
--   meanTransitTime' n (savicRate n MTT) = n * MTT / (n + 1)
--   i.e., transit through n of (n+1) compartments
-- ============================================================

theorem savic_mtt_recovery (n : ℕ) (MTT : ℝ) (hMTT : MTT > 0)
    (_hn : (↑n : ℝ) + 1 > 0) :
    meanTransitTime' n (savicRate n MTT) = (↑n : ℝ) * MTT / ((↑n : ℝ) + 1) := by
  unfold meanTransitTime' savicRate
  field_simp
