/-
  Experiment 098: Maturation Function & Pediatric Scaling
  ========================================================
  Sigmoid maturation function for enzyme ontogeny in pediatric PK.

  Core relation (Hill-based maturation):
    MF(PMA) = PMA^γ / (PMA^γ + TM50^γ)

  Where:
  - PMA  = postmenstrual age (weeks)
  - TM50 = PMA at 50% maturation
  - γ    = Hill exponent (sigmoidicity)

  Weight-normalized clearance with maturation:
    CL = CL_std × (WT/70)^0.75 × MF(PMA)

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Hill-type sigmoid maturation function:
    MF(PMA) = PMA^γ / (PMA^γ + TM50^γ) -/
def maturationFn (PMA TM50 γ : ℝ) : ℝ :=
  PMA ^ γ / (PMA ^ γ + TM50 ^ γ)

/-- Allometric weight scaling: (WT/70)^0.75 -/
def wtScale (WT : ℝ) : ℝ := (WT / 70) ^ (3/4 : ℝ)

/-- Pediatric clearance: CL_std × wtScale × maturation -/
def pedClearance (CL_std WT PMA TM50 γ : ℝ) : ℝ :=
  CL_std * wtScale WT * maturationFn PMA TM50 γ

/-- Maturation half-point condition: MF(TM50) = 0.5 -/
def isHalfPoint (TM50 γ : ℝ) : Prop :=
  maturationFn TM50 TM50 γ = 1 / 2

-- ============================================================
-- Theorem 1: Maturation at PMA = 0 is zero
-- ============================================================

theorem maturation_zero (TM50 γ : ℝ) (hγ : γ > 0) (hTM : TM50 > 0) :
    maturationFn 0 TM50 γ = 0 := by
  unfold maturationFn
  simp [Real.zero_rpow (ne_of_gt hγ)]
  exact ne_of_gt (rpow_pos_of_pos hTM γ)

-- ============================================================
-- Theorem 2: Maturation denominator is positive
-- ============================================================

theorem maturation_denom_pos (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    PMA ^ γ + TM50 ^ γ > 0 := by
  have h1 : PMA ^ γ > 0 := rpow_pos_of_pos hP γ
  have h2 : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  linarith

-- ============================================================
-- Theorem 3: Maturation is non-negative
-- ============================================================

theorem maturation_nonneg (PMA TM50 γ : ℝ) (hP : PMA ≥ 0) (hTM : TM50 > 0)
    (hγ : γ > 0) :
    maturationFn PMA TM50 γ ≥ 0 := by
  unfold maturationFn
  apply div_nonneg
  · exact rpow_nonneg hP γ
  · have : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
    linarith [rpow_nonneg hP γ]

-- ============================================================
-- Theorem 4: Maturation is ≤ 1
-- ============================================================

theorem maturation_le_one (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    maturationFn PMA TM50 γ ≤ 1 := by
  unfold maturationFn
  rw [div_le_one (maturation_denom_pos PMA TM50 γ hP hTM)]
  linarith [rpow_pos_of_pos hTM γ]

-- ============================================================
-- Theorem 5: At TM50, maturation = 1/2
-- ============================================================

theorem maturation_at_TM50 (TM50 γ : ℝ) (hTM : TM50 > 0) (hγ : γ > 0) :
    maturationFn TM50 TM50 γ = 1 / 2 := by
  unfold maturationFn
  have hd : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  field_simp
  ring

-- ============================================================
-- Theorem 6: isHalfPoint holds for any positive TM50, γ
-- ============================================================

theorem halfPoint_holds (TM50 γ : ℝ) (hTM : TM50 > 0) (hγ : γ > 0) :
    isHalfPoint TM50 γ := by
  exact maturation_at_TM50 TM50 γ hTM hγ

-- ============================================================
-- Theorem 7: Weight scaling at 70 kg is 1
-- ============================================================

theorem wtScale_at_70 : wtScale 70 = 1 := by
  unfold wtScale
  rw [div_self (by norm_num : (70:ℝ) ≠ 0)]
  exact one_rpow (3/4 : ℝ)

-- ============================================================
-- Theorem 8: Weight scaling is positive for positive weight
-- ============================================================

theorem wtScale_pos (WT : ℝ) (hW : WT > 0) :
    wtScale WT > 0 := by
  unfold wtScale
  exact rpow_pos_of_pos (div_pos hW (by norm_num : (70:ℝ) > 0)) _

-- ============================================================
-- Theorem 9: Pediatric clearance is non-negative
-- ============================================================

theorem pedClearance_nonneg (CL_std WT PMA TM50 γ : ℝ)
    (hCL : CL_std ≥ 0) (hW : WT > 0) (hP : PMA ≥ 0) (hTM : TM50 > 0)
    (hγ : γ > 0) :
    pedClearance CL_std WT PMA TM50 γ ≥ 0 := by
  unfold pedClearance
  apply mul_nonneg
  · apply mul_nonneg hCL
    exact le_of_lt (wtScale_pos WT hW)
  · exact maturation_nonneg PMA TM50 γ hP hTM hγ

-- ============================================================
-- Theorem 10: At 70 kg adult with full maturation, CL = CL_std × MF
-- ============================================================

theorem pedCL_at_70 (CL_std PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    pedClearance CL_std 70 PMA TM50 γ = CL_std * maturationFn PMA TM50 γ := by
  unfold pedClearance
  rw [wtScale_at_70]
  ring

-- ============================================================
-- Theorem 11: Pediatric CL bounded by CL_std
-- ============================================================

theorem pedCL_bounded (CL_std WT PMA TM50 γ : ℝ)
    (hCL : CL_std > 0) (hW : WT > 0) (hP : PMA > 0) (hTM : TM50 > 0)
    (hWT_le : WT ≤ 70) :
    pedClearance CL_std WT PMA TM50 γ ≤ CL_std := by
  unfold pedClearance
  have hm : maturationFn PMA TM50 γ ≤ 1 := maturation_le_one PMA TM50 γ hP hTM
  have hm0 : maturationFn PMA TM50 γ ≥ 0 := maturation_nonneg PMA TM50 γ (le_of_lt hP) hTM (by linarith [maturation_denom_pos PMA TM50 γ hP hTM])
  have hws : wtScale WT ≤ 1 := by
    unfold wtScale
    apply rpow_le_one
    · exact div_nonneg (le_of_lt hW) (by norm_num)
    · rw [div_le_one (by norm_num : (70:ℝ) > 0)]
      exact hWT_le
    · norm_num
  have hws0 : wtScale WT > 0 := wtScale_pos WT hW
  calc CL_std * wtScale WT * maturationFn PMA TM50 γ
      ≤ CL_std * 1 * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hws (le_of_lt hCL)
        · exact hm
        · exact hm0
        · exact mul_nonneg (le_of_lt hCL) (by linarith)
    _ = CL_std := by ring

-- ============================================================
-- Theorem 12: Log maturation identity
-- ============================================================

theorem log_maturation (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    Real.log (maturationFn PMA TM50 γ) =
    Real.log (PMA ^ γ) - Real.log (PMA ^ γ + TM50 ^ γ) := by
  unfold maturationFn
  rw [Real.log_div (ne_of_gt (rpow_pos_of_pos hP γ))
      (ne_of_gt (maturation_denom_pos PMA TM50 γ hP hTM))]

end
