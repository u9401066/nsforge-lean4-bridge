import Mathlib.Tactic

/-
  Experiment 140: Physiological Pharmacokinetics — Flow Model

  Formalizes core physiological PK relationships:
  - Cardiac output as sum of organ blood flows
  - Well-stirred hepatic extraction and clearance
  - Tissue partition coefficient λ = C_tissue / C_plasma
  - Flow-limited tissue concentration proportionality
  - Organ flow fractions and first-pass escape fraction

  Pure PK math — no clinical judgment needed.
-/

open Real

-- ============================================================
-- Section 1: Flow and cardiac output
-- ============================================================

/-- Cardiac output equals the sum of representative organ flows. -/
def cardiacOutputBalance
    (Q_total Q_liver Q_kidney Q_brain Q_muscle : ℝ) : Prop :=
  Q_total = Q_liver + Q_kidney + Q_brain + Q_muscle

/-- Fraction of total cardiac output delivered to one organ. -/
noncomputable def organFlowFraction (Q_i Q_total : ℝ) : ℝ :=
  Q_i / Q_total

-- ============================================================
-- Section 2: Well-stirred hepatic model
-- ============================================================

/-- Well-stirred hepatic extraction ratio:
    E = fu * CL_int / (Q_h + fu * CL_int). -/
noncomputable def extractionRatioWells (Q_h fu CL_int : ℝ) : ℝ :=
  fu * CL_int / (Q_h + fu * CL_int)

/-- Well-stirred hepatic clearance:
    CL_h = Q_h * E. -/
noncomputable def hepaticClearanceWells (Q_h fu CL_int : ℝ) : ℝ :=
  Q_h * extractionRatioWells Q_h fu CL_int

/-- Fraction escaping first pass through the liver. -/
noncomputable def firstPassFraction (Q_h fu CL_int : ℝ) : ℝ :=
  1 - extractionRatioWells Q_h fu CL_int

-- ============================================================
-- Section 3: Tissue partition / flow-limited tissue
-- ============================================================

/-- Tissue:plasma partition coefficient λ = C_tissue / C_plasma. -/
noncomputable def partitionCoeff (C_tissue C_plasma : ℝ) : ℝ :=
  C_tissue / C_plasma

/-- Flow-limited tissue concentration: C_tissue = λ * C_plasma. -/
noncomputable def tissueConcFlowLimited (C_plasma lambda : ℝ) : ℝ :=
  lambda * C_plasma

-- ============================================================
-- Theorems
-- ============================================================

/-- Theorem 1: Cardiac output balance is just the defining equality. -/
theorem cardiac_output_balance_holds
    (Q_total Q_liver Q_kidney Q_brain Q_muscle : ℝ)
    (h : cardiacOutputBalance Q_total Q_liver Q_kidney Q_brain Q_muscle) :
    Q_total = Q_liver + Q_kidney + Q_brain + Q_muscle := h

/-- Theorem 2: Hepatic clearance equals Q_h × extraction ratio. -/
theorem hepatic_clearance_eq_flow_times_extraction (Q_h fu CL_int : ℝ) :
    hepaticClearanceWells Q_h fu CL_int =
      Q_h * extractionRatioWells Q_h fu CL_int := rfl

/-- Theorem 3: Extraction ratio is positive for positive parameters. -/
theorem extraction_ratio_pos (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    0 < extractionRatioWells Q_h fu CL_int := by
  unfold extractionRatioWells
  exact div_pos (mul_pos hfu hCL) (add_pos hQ (mul_pos hfu hCL))

/-- Theorem 4: Extraction ratio is strictly less than 1. -/
theorem extraction_ratio_lt_one (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    extractionRatioWells Q_h fu CL_int < 1 := by
  unfold extractionRatioWells
  have hden : 0 < Q_h + fu * CL_int := by
    exact add_pos hQ (mul_pos hfu hCL)
  rw [div_lt_one hden]
  linarith

/-- Theorem 5: Hepatic clearance is positive. -/
theorem hepatic_clearance_pos (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    0 < hepaticClearanceWells Q_h fu CL_int := by
  unfold hepaticClearanceWells
  exact mul_pos hQ (extraction_ratio_pos Q_h fu CL_int hQ hfu hCL)

/-- Theorem 6: Hepatic clearance cannot exceed hepatic blood flow. -/
theorem hepatic_clearance_le_flow (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    hepaticClearanceWells Q_h fu CL_int ≤ Q_h := by
  unfold hepaticClearanceWells
  have hE_le : extractionRatioWells Q_h fu CL_int ≤ 1 := by
    have hlt : extractionRatioWells Q_h fu CL_int < 1 :=
      extraction_ratio_lt_one Q_h fu CL_int hQ hfu hCL
    linarith
  calc
    Q_h * extractionRatioWells Q_h fu CL_int ≤ Q_h * 1 := by
      exact mul_le_mul_of_nonneg_left hE_le (le_of_lt hQ)
    _ = Q_h := by ring

/-- Theorem 7: Partition coefficient is 1 when tissue and plasma concentrations are equal. -/
theorem partition_one_when_equal_conc (C : ℝ) (hC : C ≠ 0) :
    partitionCoeff C C = 1 := by
  unfold partitionCoeff
  rw [div_self hC]

/-- Theorem 8: Partition coefficient is positive for positive concentrations. -/
theorem partition_coeff_pos (C_tissue C_plasma : ℝ)
    (hT : 0 < C_tissue) (hP : 0 < C_plasma) :
    0 < partitionCoeff C_tissue C_plasma := by
  unfold partitionCoeff
  exact div_pos hT hP

/-- Theorem 9: Flow-limited tissue concentration is proportional to plasma concentration. -/
theorem tissue_conc_proportional (C_plasma lambda : ℝ) :
    tissueConcFlowLimited C_plasma lambda = lambda * C_plasma := rfl

/-- Theorem 10: Higher partition coefficient gives higher tissue concentration. -/
theorem tissue_conc_increases_with_lambda (C_plasma lambda1 lambda2 : ℝ)
    (hC : 0 < C_plasma) (hLt : lambda1 < lambda2) :
    tissueConcFlowLimited C_plasma lambda1 < tissueConcFlowLimited C_plasma lambda2 := by
  unfold tissueConcFlowLimited
  exact mul_lt_mul_of_pos_right hLt hC

/-- Theorem 11: Organ flow fraction is positive for positive flows. -/
theorem organ_flow_fraction_pos (Q_i Q_total : ℝ)
    (hQi : 0 < Q_i) (hQt : 0 < Q_total) :
    0 < organFlowFraction Q_i Q_total := by
  unfold organFlowFraction
  exact div_pos hQi hQt

/-- Theorem 12: Organ flow fraction is less than 1 if organ flow is less than total flow. -/
theorem organ_flow_fraction_lt_one (Q_i Q_total : ℝ)
    (hQt : 0 < Q_total) (h : Q_i < Q_total) :
    organFlowFraction Q_i Q_total < 1 := by
  unfold organFlowFraction
  rw [div_lt_one hQt]
  linarith

/-- Theorem 13: First-pass fraction is positive. -/
theorem first_pass_fraction_pos (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    0 < firstPassFraction Q_h fu CL_int := by
  unfold firstPassFraction
  have hlt : extractionRatioWells Q_h fu CL_int < 1 :=
    extraction_ratio_lt_one Q_h fu CL_int hQ hfu hCL
  linarith

/-- Theorem 14: First-pass fraction is less than 1. -/
theorem first_pass_fraction_lt_one (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hCL : 0 < CL_int) :
    firstPassFraction Q_h fu CL_int < 1 := by
  unfold firstPassFraction
  have hpos : 0 < extractionRatioWells Q_h fu CL_int :=
    extraction_ratio_pos Q_h fu CL_int hQ hfu hCL
  linarith

/-- Theorem 15: High intrinsic clearance implies hepatic clearance exceeds half the flow. -/
theorem high_intrinsic_clearance_clearance_gt_half_flow (Q_h fu CL_int : ℝ)
    (hQ : 0 < Q_h) (hfu : 0 < fu) (hE : 1 / 2 < extractionRatioWells Q_h fu CL_int) :
    Q_h / 2 < hepaticClearanceWells Q_h fu CL_int := by
  unfold hepaticClearanceWells
  have hQ2 : 0 < Q_h / 2 := by exact half_pos hQ
  calc
    Q_h / 2 = Q_h * (1 / 2 : ℝ) := by ring
    _ < Q_h * extractionRatioWells Q_h fu CL_int := by
      exact mul_lt_mul_of_pos_left hE hQ

/-- Theorem 16: Flow fractions preserve equality of organ and total flow at unity. -/
theorem organ_flow_fraction_eq_one_when_equal (Q : ℝ) (hQ : Q ≠ 0) :
    organFlowFraction Q Q = 1 := by
  unfold organFlowFraction
  rw [div_self hQ]

/-- Theorem 17: Equal partition coefficient 1 preserves plasma concentration. -/
theorem tissue_conc_same_when_lambda_one (C_plasma : ℝ) :
    tissueConcFlowLimited C_plasma 1 = C_plasma := by
  unfold tissueConcFlowLimited
  ring

/-- Theorem 18: Hepatic clearance is zero if extraction ratio is zero. -/
theorem zero_extraction_zero_clearance (Q_h : ℝ) :
    hepaticClearanceWells Q_h 0 1 = 0 := by
  unfold hepaticClearanceWells extractionRatioWells
  ring
