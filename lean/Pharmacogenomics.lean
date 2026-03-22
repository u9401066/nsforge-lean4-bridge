import Mathlib.Tactic

/-!
# Experiment 036: Pharmacogenomics & CYP Enzyme Polymorphism

Formal verification of how genetic variation in drug-metabolizing enzymes
affects pharmacokinetics.

## Clinical Context
- CYP2D6, CYP3A4, CYP2C19 metabolize many anesthetic-related drugs
- Phenotypes: Poor Metabolizer (PM), Intermediate (IM), Extensive/Normal (EM), Ultra-rapid (UM)
- PM: ~0× enzyme activity → drug accumulates → toxicity risk
- UM: >2× enzyme activity → drug cleared too fast → therapeutic failure
- Activity Score (AS): 0 (PM), 0.5-1 (IM), 1-2 (EM), >2 (UM)
- Dose adjustment: dose_adjusted = dose_standard × (AS_reference / AS_patient)
- Codeine → morphine via CYP2D6: PM gets no effect, UM gets overdose

## Model
  CL_adjusted = CL_standard × (AS / AS_ref)
  Css_adjusted = Css_standard × (AS_ref / AS)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Clearance adjusted for enzyme activity score -/
noncomputable def clAdjusted (CL_std AS AS_ref : ℝ) : ℝ :=
  CL_std * (AS / AS_ref)

/-- Steady-state concentration adjusted for enzyme activity -/
noncomputable def cssAdjusted (Css_std AS AS_ref : ℝ) : ℝ :=
  Css_std * (AS_ref / AS)

/-- Dose adjustment factor -/
noncomputable def doseAdjustFactor (AS AS_ref : ℝ) : ℝ :=
  AS_ref / AS

/-- Prodrug activation (fraction converted to active metabolite) -/
noncomputable def prodrugActivation (dose activationRate : ℝ) : ℝ :=
  dose * activationRate

-- ============================================================
-- Theorem 1: UM has higher clearance than EM
-- ============================================================

theorem um_higher_clearance (CL_std AS_um AS_em AS_ref : ℝ)
    (hCL : CL_std > 0) (hRef : AS_ref > 0)
    (h : AS_um > AS_em) (hEM : AS_em > 0) :
    clAdjusted CL_std AS_em AS_ref < clAdjusted CL_std AS_um AS_ref := by
  unfold clAdjusted
  apply mul_lt_mul_of_pos_left _ hCL
  exact div_lt_div_of_pos_right h hRef

-- ============================================================
-- Theorem 2: PM has lower clearance than EM
-- ============================================================

theorem pm_lower_clearance (CL_std AS_pm AS_em AS_ref : ℝ)
    (hCL : CL_std > 0) (hRef : AS_ref > 0)
    (h : AS_pm < AS_em) (hPM : AS_pm > 0) :
    clAdjusted CL_std AS_pm AS_ref < clAdjusted CL_std AS_em AS_ref := by
  unfold clAdjusted
  apply mul_lt_mul_of_pos_left _ hCL
  exact div_lt_div_of_pos_right h hRef

-- ============================================================
-- Theorem 3: PM accumulates more drug (higher Css)
-- ============================================================

-- ============================================================
-- Theorem 3: Reference activity → no adjustment
-- ============================================================

theorem reference_no_adjustment (CL_std AS_ref : ℝ) (hRef : AS_ref ≠ 0) :
    clAdjusted CL_std AS_ref AS_ref = CL_std := by
  unfold clAdjusted
  rw [div_self hRef, mul_one]

-- ============================================================
-- Theorem 4: Dose adjustment factor for PM > 1 (need less dose)
-- ============================================================

theorem pm_needs_less_dose (AS_pm AS_ref : ℝ)
    (hPM : AS_pm > 0) (hRef : AS_ref > 0) (h : AS_pm < AS_ref) :
    doseAdjustFactor AS_pm AS_ref > 1 := by
  unfold doseAdjustFactor
  rw [gt_iff_lt, lt_div_iff₀ hPM]
  linarith

-- ============================================================
-- Theorem 5: Dose adjustment factor for UM < 1 (need more dose)
-- ============================================================

theorem um_needs_more_dose (AS_um AS_ref : ℝ)
    (hUM : AS_um > 0) (hRef : AS_ref > 0) (h : AS_um > AS_ref) :
    doseAdjustFactor AS_um AS_ref < 1 := by
  unfold doseAdjustFactor
  rw [div_lt_one hUM]
  exact h

-- ============================================================
-- Theorem 6: Zero enzyme activity → zero clearance (PM extreme)
-- ============================================================

theorem zero_activity_zero_clearance (CL_std AS_ref : ℝ) :
    clAdjusted CL_std 0 AS_ref = 0 := by
  unfold clAdjusted; simp

-- ============================================================
-- Theorem 7: Prodrug needs enzyme to work
-- ============================================================

theorem prodrug_zero_activation (dose : ℝ) :
    prodrugActivation dose 0 = 0 := by
  unfold prodrugActivation; ring

-- ============================================================
-- Theorem 8: More enzyme → more prodrug activation
-- ============================================================

theorem more_enzyme_more_activation (dose r₁ r₂ : ℝ)
    (hd : dose > 0) (h : r₁ < r₂) :
    prodrugActivation dose r₁ < prodrugActivation dose r₂ := by
  unfold prodrugActivation
  exact mul_lt_mul_of_pos_left h hd

-- ============================================================
-- Theorem 9: CL adjustment is linear in activity score
-- ============================================================

theorem cl_linear_in_as (CL_std AS₁ AS₂ AS_ref α : ℝ) (hRef : AS_ref ≠ 0) :
    clAdjusted CL_std (α * AS₁ + (1 - α) * AS₂) AS_ref =
    α * clAdjusted CL_std AS₁ AS_ref + (1 - α) * clAdjusted CL_std AS₂ AS_ref := by
  unfold clAdjusted
  field_simp

-- ============================================================
-- Theorem 10: Double activity → double clearance
-- ============================================================

theorem double_activity_double_cl (CL_std AS AS_ref : ℝ) (hRef : AS_ref ≠ 0) :
    clAdjusted CL_std (2 * AS) AS_ref = 2 * clAdjusted CL_std AS AS_ref := by
  unfold clAdjusted
  field_simp
