import Mathlib.Tactic

/-!
# Experiment 024: Renal Function & Drug Dose Adjustment

Formal verification of renal-dependent drug clearance adjustment.

## Clinical Context
- Many drugs eliminated renally: antibiotics, muscle relaxants, opioids
- GFR (glomerular filtration rate) quantifies kidney function
- Normal GFR ~ 90-120 mL/min; renal failure < 15 mL/min
- Dose must be adjusted proportionally to avoid toxicity
- Cockcroft-Gault equation estimates creatinine clearance

## Model
  CL_adjusted = CL_normal × (GFR_patient / GFR_normal)
  For drugs with mixed elimination:
    CL_total = CL_hepatic + CL_renal × (GFR / GFR_normal)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Drug clearance parameters -/
structure RenalDrugParams where
  CL_hepatic : ℝ   -- Hepatic clearance (not affected by renal function)
  CL_renal : ℝ     -- Renal clearance at normal GFR
  GFR_normal : ℝ   -- Reference GFR (120 mL/min)
  hCLh : CL_hepatic ≥ 0
  hCLr : CL_renal > 0
  hGFR : GFR_normal > 0

/-- Adjusted total clearance based on patient's GFR -/
noncomputable def adjustedClearance (p : RenalDrugParams) (GFR : ℝ) : ℝ :=
  p.CL_hepatic + p.CL_renal * (GFR / p.GFR_normal)

/-- Renal fraction: what percentage is renally cleared -/
noncomputable def renalFraction (p : RenalDrugParams) : ℝ :=
  p.CL_renal / (p.CL_hepatic + p.CL_renal)

/-- Dose adjustment factor relative to normal -/
noncomputable def doseAdjustment (p : RenalDrugParams) (GFR : ℝ) : ℝ :=
  adjustedClearance p GFR / adjustedClearance p p.GFR_normal

-- ============================================================
-- Theorem 1: Normal GFR → normal clearance
-- ============================================================

theorem normal_gfr_normal_cl (p : RenalDrugParams) :
    adjustedClearance p p.GFR_normal = p.CL_hepatic + p.CL_renal := by
  unfold adjustedClearance
  rw [div_self (ne_of_gt p.hGFR), mul_one]

-- ============================================================
-- Theorem 2: Clearance decreases with lower GFR
-- ============================================================

theorem lower_gfr_lower_cl (p : RenalDrugParams) (GFR₁ GFR₂ : ℝ)
    (h : GFR₁ < GFR₂) :
    adjustedClearance p GFR₁ < adjustedClearance p GFR₂ := by
  unfold adjustedClearance
  have : p.CL_renal * (GFR₁ / p.GFR_normal) < p.CL_renal * (GFR₂ / p.GFR_normal) := by
    apply mul_lt_mul_of_pos_left _ p.hCLr
    exact div_lt_div_of_pos_right h p.hGFR
  linarith

-- ============================================================
-- Theorem 3: Zero GFR → only hepatic clearance remains
-- ============================================================

theorem anuria_hepatic_only (p : RenalDrugParams) :
    adjustedClearance p 0 = p.CL_hepatic := by
  unfold adjustedClearance
  simp [zero_div, mul_zero]

-- ============================================================
-- Theorem 4: Clearance is always ≥ hepatic component
-- ============================================================

theorem cl_ge_hepatic (p : RenalDrugParams) (GFR : ℝ) (hGFR : GFR ≥ 0) :
    adjustedClearance p GFR ≥ p.CL_hepatic := by
  unfold adjustedClearance
  have : p.CL_renal * (GFR / p.GFR_normal) ≥ 0 :=
    mul_nonneg (le_of_lt p.hCLr) (div_nonneg hGFR (le_of_lt p.hGFR))
  linarith

-- ============================================================
-- Theorem 5: Dose adjustment at normal GFR = 1
-- ============================================================

theorem dose_adj_normal (p : RenalDrugParams) :
    doseAdjustment p p.GFR_normal = 1 := by
  unfold doseAdjustment
  exact div_self (ne_of_gt (by
    rw [normal_gfr_normal_cl]
    linarith [p.hCLh, p.hCLr]))

-- ============================================================
-- Theorem 6: Dose adjustment < 1 for impaired renal function
-- ============================================================

theorem dose_adj_reduced (p : RenalDrugParams) (GFR : ℝ)
    (hGFR_pos : GFR ≥ 0) (hGFR_low : GFR < p.GFR_normal) :
    adjustedClearance p GFR < adjustedClearance p p.GFR_normal := by
  exact lower_gfr_lower_cl p GFR p.GFR_normal hGFR_low

-- ============================================================
-- Theorem 7: Purely renal drug → clearance proportional to GFR
-- ============================================================

theorem purely_renal_proportional (p : RenalDrugParams) (GFR : ℝ)
    (hHep : p.CL_hepatic = 0) :
    adjustedClearance p GFR = p.CL_renal * (GFR / p.GFR_normal) := by
  unfold adjustedClearance
  rw [hHep, zero_add]

-- ============================================================
-- Theorem 8: Renal fraction is between 0 and 1
-- ============================================================

theorem renal_fraction_le_one (p : RenalDrugParams) :
    renalFraction p ≤ 1 := by
  unfold renalFraction
  rw [div_le_one (by linarith [p.hCLh, p.hCLr])]
  linarith [p.hCLh]

theorem renal_fraction_pos (p : RenalDrugParams) :
    renalFraction p > 0 := by
  unfold renalFraction
  exact div_pos p.hCLr (by linarith [p.hCLh, p.hCLr])

-- ============================================================
-- Theorem 10: Clearance is linear in GFR
-- ============================================================

theorem cl_linear_in_gfr (p : RenalDrugParams) (GFR₁ GFR₂ α : ℝ)
    (hα₀ : α ≥ 0) (hα₁ : α ≤ 1) :
    adjustedClearance p (α * GFR₁ + (1 - α) * GFR₂) =
    α * adjustedClearance p GFR₁ + (1 - α) * adjustedClearance p GFR₂ := by
  unfold adjustedClearance
  field_simp
  ring
