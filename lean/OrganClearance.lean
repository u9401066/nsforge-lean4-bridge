/-
  Experiment 060: Clearance Organ Models (Hepatic & Renal)

  Formalizes organ-level clearance mathematics:
  - Well-stirred hepatic clearance model: CLh = Q × E
  - Extraction ratio: E = fu × CLint / (Q + fu × CLint)
  - Flow-limited vs capacity-limited drugs
  - Renal clearance: CLr = GFR × fu (filtration) + secretion - reabsorption

  Pure mathematical models — rate and flow equations.
-/
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- Hepatic extraction ratio (well-stirred model).
    E = fu × CLint / (Q + fu × CLint) -/
noncomputable def extractionRatio (q fu clint : ℝ) : ℝ :=
  fu * clint / (q + fu * clint)

/-- Hepatic clearance: CLh = Q × E. -/
noncomputable def hepaticClearance (q fu clint : ℝ) : ℝ :=
  q * extractionRatio q fu clint

/-- Renal clearance by filtration: CLr = GFR × fu. -/
noncomputable def renalFiltrationCL (gfr fu : ℝ) : ℝ := gfr * fu

/-- Total systemic clearance. -/
noncomputable def totalClearance (clh clr : ℝ) : ℝ := clh + clr

/-- Bioavailability after first pass: F = 1 - E. -/
noncomputable def oralBioavail (q fu clint : ℝ) : ℝ :=
  1 - extractionRatio q fu clint

-- ============================================================
-- Theorem 1: Extraction ratio is between 0 and 1
-- ============================================================

theorem extraction_nonneg (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0) (hcl : clint > 0) :
    extractionRatio q fu clint ≥ 0 := by
  unfold extractionRatio
  apply div_nonneg
  · exact le_of_lt (mul_pos hfu hcl)
  · have : fu * clint > 0 := mul_pos hfu hcl; linarith

theorem extraction_lt_one (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0) (hcl : clint > 0) :
    extractionRatio q fu clint < 1 := by
  unfold extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  rw [div_lt_one (by linarith)]
  linarith

-- ============================================================
-- Theorem 2: CLh ≤ Q (clearance cannot exceed blood flow)
-- ============================================================

theorem clh_le_flow (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0) (hcl : clint > 0) :
    hepaticClearance q fu clint ≤ q := by
  unfold hepaticClearance extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  have hdenom : q + fu * clint > 0 := by linarith
  have hE : fu * clint / (q + fu * clint) ≤ 1 := by
    rw [div_le_one hdenom]; linarith
  have hEnn : fu * clint / (q + fu * clint) ≥ 0 :=
    div_nonneg (le_of_lt hfcl) (le_of_lt hdenom)
  nlinarith

-- ============================================================
-- Theorem 3: Higher CLint → higher extraction (capacity-limited)
-- ============================================================

theorem higher_clint_higher_extraction (q fu cl₁ cl₂ : ℝ)
    (hq : q > 0) (hfu : fu > 0) (hcl₁ : cl₁ > 0) (hcl : cl₁ < cl₂) :
    extractionRatio q fu cl₁ < extractionRatio q fu cl₂ := by
  unfold extractionRatio
  have hfc1 : fu * cl₁ > 0 := mul_pos hfu hcl₁
  have hfc2 : fu * cl₂ > fu * cl₁ := by nlinarith
  have hd1 : q + fu * cl₁ > 0 := by linarith
  have hd2 : q + fu * cl₂ > 0 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

-- ============================================================
-- Theorem 4: Zero intrinsic clearance → zero extraction
-- ============================================================

theorem zero_clint_zero_extraction (q fu : ℝ) :
    extractionRatio q fu 0 = 0 := by
  unfold extractionRatio; simp

-- ============================================================
-- Theorem 5: Oral bioavailability + extraction = 1
-- ============================================================

theorem bioavail_plus_extraction (q fu clint : ℝ) :
    oralBioavail q fu clint + extractionRatio q fu clint = 1 := by
  unfold oralBioavail; ring

-- ============================================================
-- Theorem 6: High extraction → low oral bioavailability
-- ============================================================

theorem high_extract_low_bioavail (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0)
    (hcl : clint > 0) :
    oralBioavail q fu clint < 1 := by
  unfold oralBioavail extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  have hdenom : q + fu * clint > 0 := by linarith
  have : fu * clint / (q + fu * clint) > 0 := div_pos hfcl hdenom
  linarith

-- ============================================================
-- Theorem 7: Renal CL proportional to GFR
-- ============================================================

theorem renal_cl_scales_gfr (gfr₁ gfr₂ fu : ℝ) (hfu : fu > 0) (hgfr : gfr₁ < gfr₂) :
    renalFiltrationCL gfr₁ fu < renalFiltrationCL gfr₂ fu := by
  unfold renalFiltrationCL
  exact mul_lt_mul_of_pos_right hgfr hfu

-- ============================================================
-- Theorem 8: Total CL is sum of organ clearances
-- ============================================================

theorem total_cl_additive (clh clr : ℝ) :
    totalClearance clh clr = clh + clr := rfl

-- ============================================================
-- Theorem 9: Higher fu → higher renal clearance
-- ============================================================

theorem higher_fu_higher_renal_cl (gfr fu₁ fu₂ : ℝ) (hgfr : gfr > 0) (hfu : fu₁ < fu₂) :
    renalFiltrationCL gfr fu₁ < renalFiltrationCL gfr fu₂ := by
  unfold renalFiltrationCL
  exact mul_lt_mul_of_pos_left hfu hgfr

-- ============================================================
-- Theorem 10: Hepatic CL positive for positive parameters
-- ============================================================

theorem clh_pos (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0) (hcl : clint > 0) :
    hepaticClearance q fu clint > 0 := by
  unfold hepaticClearance extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  have hdenom : q + fu * clint > 0 := by linarith
  exact mul_pos hq (div_pos hfcl hdenom)

-- ============================================================
-- Theorem 11: Flow-limited drug: CLh ≈ Q when CLint >> Q
-- (We show: as CLint → ∞, extraction → 1, so CLh → Q)
-- Here: extraction > 1/2 when fu×CLint > Q
-- ============================================================

theorem high_clint_high_extraction (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0)
    (hcl : clint > 0) (hdom : fu * clint > q) :
    extractionRatio q fu clint > 1 / 2 := by
  unfold extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  have hdenom : q + fu * clint > 0 := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hdenom]
  nlinarith

-- ============================================================
-- Theorem 12: Oral bioavailability is positive
-- ============================================================

theorem bioavail_pos (q fu clint : ℝ) (hq : q > 0) (hfu : fu > 0) (hcl : clint > 0) :
    oralBioavail q fu clint > 0 := by
  unfold oralBioavail extractionRatio
  have hfcl : fu * clint > 0 := mul_pos hfu hcl
  have hdenom : q + fu * clint > 0 := by linarith
  have hlt : fu * clint / (q + fu * clint) < 1 := by
    rw [div_lt_one hdenom]; linarith
  linarith
