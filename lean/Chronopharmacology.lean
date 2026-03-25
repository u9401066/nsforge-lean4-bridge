/-
  Chronopharmacology.lean — Circadian Rhythm Effects on Pharmacokinetics

  Formalizes the mathematical basis of chronopharmacology:
  - Circadian modulation of drug clearance: CL(t) = CL_mean × (1 + A·cos(ωt - φ))
  - Bounds on time-varying clearance (positivity, max, min)
  - Clearance ratio and its monotonicity in amplitude
  - Chronopharmacokinetic variability index

  Clinical relevance:
  - Diurnal variation in hepatic/renal clearance affects drug exposure
  - Dosing time optimization (chronotherapy) for narrow TI drugs
  - Morning vs evening dosing differences in aminoglycosides, methotrexate
  - Circadian rhythm disruption in ICU patients alters PK predictions
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Circadian-modulated clearance.
    CL(t) = CL_mean × (1 + A·cos(ω·t - φ))
    where A ∈ [0,1) is the amplitude of circadian variation,
    ω is the angular frequency (2π/24h), φ is the acrophase. -/
noncomputable def circadianCL (CL_mean A ω φ t : ℝ) : ℝ :=
  CL_mean * (1 + A * cos (ω * t - φ))

/-- Maximum clearance over the circadian cycle (when cos = 1). -/
noncomputable def clMax (CL_mean A : ℝ) : ℝ :=
  CL_mean * (1 + A)

/-- Minimum clearance over the circadian cycle (when cos = -1). -/
noncomputable def clMin (CL_mean A : ℝ) : ℝ :=
  CL_mean * (1 - A)

/-- Peak-to-trough clearance ratio: CL_max/CL_min = (1+A)/(1-A). -/
noncomputable def clRatio (A : ℝ) : ℝ :=
  (1 + A) / (1 - A)

/-- Chronopharmacokinetic index: fractional difference between
    morning and evening peak concentrations, normalized by average.
    CPI = (C_morning - C_evening) / C_average -/
noncomputable def chronoPKIndex (C_morning C_evening C_average : ℝ) : ℝ :=
  (C_morning - C_evening) / C_average

-- ============================================================
-- Theorem 1: Circadian CL is strictly positive (A < 1)
-- ============================================================

theorem circadianCL_pos (CL_mean A ω φ t : ℝ)
    (hCL : CL_mean > 0) (hA_nn : 0 ≤ A) (hA_lt : A < 1) :
    circadianCL CL_mean A ω φ t > 0 := by
  unfold circadianCL
  apply mul_pos hCL
  have hcos : -1 ≤ cos (ω * t - φ) := neg_one_le_cos _
  have hbound : A * (-1) ≤ A * cos (ω * t - φ) :=
    mul_le_mul_of_nonneg_left hcos hA_nn
  nlinarith

-- ============================================================
-- Theorem 2: CL(t) ≤ CL_max for all t
-- ============================================================

theorem circadianCL_le_max (CL_mean A ω φ t : ℝ)
    (hCL : CL_mean > 0) (hA_nn : 0 ≤ A) :
    circadianCL CL_mean A ω φ t ≤ clMax CL_mean A := by
  unfold circadianCL clMax
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hCL)
  have hcos : cos (ω * t - φ) ≤ 1 := cos_le_one _
  have hbound : A * cos (ω * t - φ) ≤ A * 1 :=
    mul_le_mul_of_nonneg_left hcos hA_nn
  linarith

-- ============================================================
-- Theorem 3: CL(t) ≥ CL_min for all t
-- ============================================================

theorem circadianCL_ge_min (CL_mean A ω φ t : ℝ)
    (hCL : CL_mean > 0) (hA_nn : 0 ≤ A) :
    clMin CL_mean A ≤ circadianCL CL_mean A ω φ t := by
  unfold circadianCL clMin
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hCL)
  have hcos : -1 ≤ cos (ω * t - φ) := neg_one_le_cos _
  have hbound : A * (-1) ≤ A * cos (ω * t - φ) :=
    mul_le_mul_of_nonneg_left hcos hA_nn
  nlinarith

-- ============================================================
-- Theorem 4: CL_max is attained at t = φ/ω
-- ============================================================

theorem clMax_attained (CL_mean A ω φ : ℝ) (hω : ω ≠ 0) :
    circadianCL CL_mean A ω φ (φ / ω) = clMax CL_mean A := by
  unfold circadianCL clMax
  have h : ω * (φ / ω) - φ = 0 := by field_simp
  rw [h, cos_zero]
  ring

-- ============================================================
-- Theorem 5: CL_min is attained at t = (π + φ)/ω
-- ============================================================

theorem clMin_attained (CL_mean A ω φ : ℝ) (hω : ω ≠ 0) :
    circadianCL CL_mean A ω φ ((π + φ) / ω) = clMin CL_mean A := by
  unfold circadianCL clMin
  have h : ω * ((π + φ) / ω) - φ = π := by field_simp; ring
  rw [h, cos_pi]
  ring

-- ============================================================
-- Theorem 6: Zero amplitude → constant clearance
-- ============================================================

theorem zero_amplitude_constant (CL_mean ω φ t : ℝ) :
    circadianCL CL_mean 0 ω φ t = CL_mean := by
  unfold circadianCL
  ring

-- ============================================================
-- Theorem 7: CL_max / CL_min = (1+A)/(1-A)
-- ============================================================

theorem cl_ratio_eq (CL_mean A : ℝ) (hCL : CL_mean > 0) (hA : A < 1) :
    clMax CL_mean A / clMin CL_mean A = clRatio A := by
  unfold clMax clMin clRatio
  have h1 : CL_mean ≠ 0 := ne_of_gt hCL
  have h2 : (1 : ℝ) - A ≠ 0 := by linarith
  rw [mul_div_mul_left₀ _ _ h1]

-- ============================================================
-- Theorem 8: CL_max > CL_min when amplitude is positive
-- ============================================================

theorem clMax_gt_clMin (CL_mean A : ℝ)
    (hCL : CL_mean > 0) (hA : A > 0) :
    clMax CL_mean A > clMin CL_mean A := by
  unfold clMax clMin
  have : 1 + A > 1 - A := by linarith
  exact mul_lt_mul_of_pos_left this hCL

-- ============================================================
-- Theorem 9: Peak-to-trough ratio ≥ 1
-- ============================================================

theorem cl_ratio_ge_one (A : ℝ) (hA_nn : 0 ≤ A) (hA_lt : A < 1) :
    1 ≤ clRatio A := by
  unfold clRatio
  rw [le_div_iff (by linarith : (1 : ℝ) - A > 0)]
  linarith

-- ============================================================
-- Theorem 10: Ratio is monotonically increasing in A
-- ============================================================

theorem cl_ratio_monotone (A₁ A₂ : ℝ)
    (hA₁_nn : 0 ≤ A₁) (hlt : A₁ < A₂) (hA₂_lt : A₂ < 1) :
    clRatio A₁ < clRatio A₂ := by
  unfold clRatio
  have hd1 : (1 : ℝ) - A₁ > 0 := by linarith
  have hd2 : (1 : ℝ) - A₂ > 0 := by linarith
  rw [div_lt_div_iff hd2 hd1]
  nlinarith

-- ============================================================
-- Theorem 11: CPI = 0 when no morning-evening difference
-- ============================================================

theorem chronoPK_zero_when_equal (C C_avg : ℝ) (hC : C_avg ≠ 0) :
    chronoPKIndex C C C_avg = 0 := by
  unfold chronoPKIndex
  simp [sub_self]

-- ============================================================
-- Theorem 12: CPI > 0 when morning concentration exceeds evening
-- ============================================================

theorem chronoPK_pos_when_morning_higher (C_m C_e C_avg : ℝ)
    (hgt : C_m > C_e) (hC : C_avg > 0) :
    chronoPKIndex C_m C_e C_avg > 0 := by
  unfold chronoPKIndex
  exact div_pos (by linarith) hC
