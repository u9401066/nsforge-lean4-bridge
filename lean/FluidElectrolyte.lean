import Mathlib.Tactic

/-!
# Experiment 043: Fluid & Electrolyte Balance

Formal verification of perioperative fluid therapy and electrolyte homeostasis.

## Clinical Context
- Plasma osmolality ≈ 2×Na + glucose/18 + BUN/2.8
- Tonicity (effective osmolality) excludes urea (freely permeable)
- Fluid shifts: water moves toward higher osmolality (osmosis)
- Isotonic crystalloid: no net water shift between ICF/ECF
- Hypertonic saline: draws water from ICF → ECF (brain edema Rx)
- Maintenance fluids: 4-2-1 rule (Holliday-Segar)
- Third-space losses in major surgery
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Plasma osmolality (mOsm/kg) from Na, glucose, BUN -/
noncomputable def plasmaOsmolality (Na glucose BUN : ℝ) : ℝ :=
  2 * Na + glucose / 18 + BUN / 2.8

/-- Effective osmolality (tonicity) — excludes urea -/
noncomputable def tonicity (Na glucose : ℝ) : ℝ :=
  2 * Na + glucose / 18

/-- Holliday-Segar maintenance rate (mL/hr) for weight in kg -/
noncomputable def maintenanceRate (weight : ℝ) : ℝ :=
  if weight ≤ 10 then 4 * weight
  else if weight ≤ 20 then 40 + 2 * (weight - 10)
  else 60 + (weight - 20)

/-- Osmotic water shift: positive = water into compartment -/
noncomputable def waterShift (osmIn osmOut reflectionCoeff : ℝ) : ℝ :=
  reflectionCoeff * (osmOut - osmIn)

/-- Dilutional effect on Na after adding volume of fluid with Na content -/
noncomputable def postInfusionNa (Na₀ TBW addedVol addedNa : ℝ) : ℝ :=
  (Na₀ * TBW + addedNa * addedVol) / (TBW + addedVol)

-- ============================================================
-- Theorem 1: Osmolality increases with Na
-- ============================================================

theorem osm_increases_with_Na (Na₁ Na₂ glucose BUN : ℝ)
    (h : Na₁ < Na₂) :
    plasmaOsmolality Na₁ glucose BUN < plasmaOsmolality Na₂ glucose BUN := by
  unfold plasmaOsmolality; linarith

-- ============================================================
-- Theorem 2: Tonicity ≤ osmolality (urea ≥ 0)
-- ============================================================

theorem tonicity_le_osmolality (Na glucose BUN : ℝ) (hBUN : BUN ≥ 0) :
    tonicity Na glucose ≤ plasmaOsmolality Na glucose BUN := by
  unfold tonicity plasmaOsmolality
  have : BUN / 2.8 ≥ 0 := div_nonneg hBUN (by norm_num)
  linarith

-- ============================================================
-- Theorem 3: Equal osmolality → no water shift
-- ============================================================

theorem no_shift_isotonic (osm σ : ℝ) :
    waterShift osm osm σ = 0 := by
  unfold waterShift; ring

-- ============================================================
-- Theorem 4: Hypertonic outside → water flows out (positive shift)
-- ============================================================

theorem hypertonic_draws_water (osmIn osmOut σ : ℝ)
    (hσ : σ > 0) (h : osmOut > osmIn) :
    waterShift osmIn osmOut σ > 0 := by
  unfold waterShift
  exact mul_pos hσ (by linarith)

-- ============================================================
-- Theorem 5: Water shift is antisymmetric
-- ============================================================

theorem shift_antisymmetric (osmIn osmOut σ : ℝ) :
    waterShift osmIn osmOut σ = -waterShift osmOut osmIn σ := by
  unfold waterShift; ring

-- ============================================================
-- Theorem 6: Infusing isotonic saline doesn't change Na
-- ============================================================

theorem isotonic_preserves_Na (Na₀ TBW vol : ℝ) (hTBW : TBW > 0) (hVol : vol > 0) :
    postInfusionNa Na₀ TBW vol Na₀ = Na₀ := by
  unfold postInfusionNa
  have hne : TBW + vol ≠ 0 := by linarith
  field_simp

-- ============================================================
-- Theorem 7: Infusing free water (Na=0) dilutes plasma Na
-- ============================================================

theorem free_water_dilutes_Na (Na₀ TBW vol : ℝ)
    (hNa : Na₀ > 0) (hTBW : TBW > 0) (hVol : vol > 0) :
    postInfusionNa Na₀ TBW vol 0 < Na₀ := by
  unfold postInfusionNa
  simp
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

-- ============================================================
-- Theorem 8: Infusing hypertonic saline raises Na
-- ============================================================

theorem hypertonic_raises_Na (Na₀ TBW vol NaInfusate : ℝ)
    (hTBW : TBW > 0) (hVol : vol > 0) (hHyper : NaInfusate > Na₀) :
    postInfusionNa Na₀ TBW vol NaInfusate > Na₀ := by
  unfold postInfusionNa
  rw [gt_iff_lt, lt_div_iff₀ (by linarith)]
  nlinarith

-- ============================================================
-- Theorem 9: Larger reflection coefficient → larger shift
-- ============================================================

theorem larger_sigma_larger_shift (osmIn osmOut σ₁ σ₂ : ℝ)
    (hgrad : osmOut > osmIn) (hσ : σ₁ < σ₂) :
    waterShift osmIn osmOut σ₁ < waterShift osmIn osmOut σ₂ := by
  unfold waterShift
  exact mul_lt_mul_of_pos_right hσ (by linarith)

-- ============================================================
-- Theorem 10: Post-infusion Na is between Na₀ and NaInfusate
-- ============================================================

theorem post_Na_between (Na₀ TBW vol NaInf : ℝ)
    (hTBW : TBW > 0) (hVol : vol > 0) (hLt : Na₀ < NaInf) :
    Na₀ < postInfusionNa Na₀ TBW vol NaInf ∧
    postInfusionNa Na₀ TBW vol NaInf < NaInf := by
  unfold postInfusionNa
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
