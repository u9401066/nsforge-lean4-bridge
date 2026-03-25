/-
  Experiment 115: Pediatric Dose Scaling
  =======================================
  Formal verification of pediatric dose scaling methods:
  - Age-based CL maturation via Hill (sigmoid) function of PMA
  - BSA-based dosing (Du Bois formula)
  - Weight-band dosing monotonicity
  - Young's rule approximation

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section
open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Hill-type sigmoid CL maturation:
    MF(PMA) = PMA^γ / (PMA^γ + T50^γ)
    where PMA = post-menstrual age, T50 = age at 50% maturation -/
def clMaturation (PMA T50 γ : ℝ) : ℝ :=
  PMA ^ γ / (PMA ^ γ + T50 ^ γ)

/-- Mature (adult) clearance scaled by maturation fraction:
    CL_child = CL_adult × MF(PMA) -/
def pediatricCL (CLadult PMA T50 γ : ℝ) : ℝ :=
  CLadult * clMaturation PMA T50 γ

/-- Du Bois BSA formula (simplified power-law form):
    BSA = 0.007184 × W^0.5378 × H^0.3964 -/
def bsaDuBois (W H : ℝ) : ℝ :=
  0.007184 * W ^ (0.5378 : ℝ) * H ^ (0.3964 : ℝ)

/-- BSA-based pediatric dose:
    Dose_child = Dose_adult × BSA_child / 1.73 -/
def bsaDose (doseAdult bsaChild : ℝ) : ℝ :=
  doseAdult * bsaChild / 1.73

/-- Weight-band dose: dose = rate × weight
    (linear dose-per-kg model within a band) -/
def weightBandDose (rate W : ℝ) : ℝ := rate * W

/-- Young's rule: dose_child = dose_adult × age / (age + 12) -/
def youngsRule (doseAdult age : ℝ) : ℝ :=
  doseAdult * age / (age + 12)

-- ============================================================
-- Helper lemmas
-- ============================================================

private theorem maturation_denom_pos (PMA T50 γ : ℝ) (hP : PMA > 0) (hT : T50 > 0) :
    PMA ^ γ + T50 ^ γ > 0 := by
  linarith [rpow_pos_of_pos hP γ, rpow_pos_of_pos hT γ]

-- ============================================================
-- Theorem 1: Maturation at PMA = T50 yields 50%
-- ============================================================

theorem maturation_half_at_T50 (T50 γ : ℝ) (hT : T50 > 0) (_hγ : γ > 0) :
    clMaturation T50 T50 γ = 1 / 2 := by
  unfold clMaturation
  have hd : T50 ^ γ > 0 := rpow_pos_of_pos hT γ
  field_simp
  ring

-- ============================================================
-- Theorem 2: Maturation bounded in [0, 1]
-- ============================================================

theorem maturation_mem_Icc (PMA T50 γ : ℝ) (hP : PMA > 0) (hT : T50 > 0) :
    clMaturation PMA T50 γ ∈ Set.Icc 0 1 := by
  constructor
  · unfold clMaturation
    exact div_nonneg (rpow_nonneg (le_of_lt hP) γ)
      (le_of_lt (maturation_denom_pos PMA T50 γ hP hT))
  · unfold clMaturation
    rw [div_le_one (maturation_denom_pos PMA T50 γ hP hT)]
    linarith [rpow_pos_of_pos hT γ]

-- ============================================================
-- Theorem 3: Full maturation — CL equals adult CL when MF = 1
-- ============================================================

theorem full_maturation_cl (CLadult : ℝ) :
    CLadult * (1 : ℝ) = CLadult := by ring

/-- When maturation is complete (MF = 1), pediatric CL = adult CL. -/
theorem pediatricCL_at_full_maturation (CLadult T50 γ : ℝ)
    (h : clMaturation PMA T50 γ = 1) :
    pediatricCL CLadult PMA T50 γ = CLadult := by
  unfold pediatricCL
  rw [h]; ring

-- ============================================================
-- Theorem 4: Neonatal CL < adult CL (when MF < 1)
-- ============================================================

theorem neonatal_cl_lt_adult (CLadult PMA T50 γ : ℝ) (hCL : CLadult > 0)
    (hP : PMA > 0) (hT : T50 > 0) :
    pediatricCL CLadult PMA T50 γ < CLadult := by
  unfold pediatricCL
  have hMF := (maturation_mem_Icc PMA T50 γ hP hT).2
  have hMF0 := (maturation_mem_Icc PMA T50 γ hP hT).1
  have hMFlt : clMaturation PMA T50 γ < 1 := by
    unfold clMaturation
    rw [div_lt_one (maturation_denom_pos PMA T50 γ hP hT)]
    linarith [rpow_pos_of_pos hT γ]
  linarith [mul_lt_mul_of_pos_left hMFlt hCL]

-- ============================================================
-- Theorem 5: BSA-based dose < adult dose when BSA < 1.73
-- ============================================================

theorem bsa_dose_lt_adult (doseAdult bsaChild : ℝ) (hD : doseAdult > 0)
    (hB : 0 < bsaChild) (hBlt : bsaChild < 1.73) :
    bsaDose doseAdult bsaChild < doseAdult := by
  unfold bsaDose
  rw [div_lt_iff (by norm_num : (1.73 : ℝ) > 0)]
  nlinarith

-- ============================================================
-- Theorem 6: BSA-based dose is positive for positive inputs
-- ============================================================

theorem bsa_dose_pos (doseAdult bsaChild : ℝ) (hD : doseAdult > 0) (hB : bsaChild > 0) :
    bsaDose doseAdult bsaChild > 0 := by
  unfold bsaDose
  exact div_pos (mul_pos hD hB) (by norm_num : (1.73 : ℝ) > 0)

-- ============================================================
-- Theorem 7: Weight-band dose monotone in weight
-- ============================================================

theorem weightBand_mono (rate W₁ W₂ : ℝ) (hr : rate > 0) (hlt : W₁ < W₂) :
    weightBandDose rate W₁ < weightBandDose rate W₂ := by
  unfold weightBandDose
  exact mul_lt_mul_of_pos_left hlt hr

-- ============================================================
-- Theorem 8: Dose per kg higher in children
--   If total dose scales sub-linearly (dose = k × W^α, 0 < α < 1),
--   then dose/kg = k × W^(α-1) decreases with weight.
-- ============================================================

/-- Per-kg dose from power-law total dose -/
def dosePerKg (k W α : ℝ) : ℝ := k * W ^ (α - 1)

theorem dose_per_kg_decreasing (k W₁ W₂ α : ℝ) (hk : k > 0)
    (hW₁ : W₁ > 0) (_hW₂ : W₂ > 0) (hα : α < 1) (hlt : W₁ < W₂) :
    dosePerKg k W₂ α < dosePerKg k W₁ α := by
  unfold dosePerKg
  apply mul_lt_mul_of_pos_left _ hk
  apply rpow_lt_rpow_of_exponent_neg (by linarith)
  · exact hlt
  · linarith

-- ============================================================
-- Theorem 9: Young's rule bounded below adult dose
-- ============================================================

theorem youngs_rule_lt_adult (doseAdult age : ℝ) (hD : doseAdult > 0) (hA : age > 0) :
    youngsRule doseAdult age < doseAdult := by
  unfold youngsRule
  rw [div_lt_iff (by linarith : age + 12 > 0)]
  nlinarith

-- ============================================================
-- Theorem 10: Young's rule approaches adult dose as age → large
--   We show: for age > 0, Young's dose > doseAdult / 2 iff age > 12
-- ============================================================

theorem youngs_rule_gt_half_iff (doseAdult age : ℝ) (hD : doseAdult > 0) (hA : age > 0) :
    youngsRule doseAdult age > doseAdult / 2 ↔ age > 12 := by
  unfold youngsRule
  rw [gt_iff_lt, div_lt_div_iff (by norm_num : (0:ℝ) < 2) (by linarith : age + 12 > 0)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

-- ============================================================
-- Theorem 11: BSA Du Bois is positive for positive W, H
-- ============================================================

theorem bsa_duBois_pos (W H : ℝ) (hW : W > 0) (hH : H > 0) :
    bsaDuBois W H > 0 := by
  unfold bsaDuBois
  apply mul_pos (mul_pos (by norm_num : (0.007184 : ℝ) > 0) (rpow_pos_of_pos hW _))
  exact rpow_pos_of_pos hH _

-- ============================================================
-- Theorem 12: Maturation vanishes at PMA = 0
-- ============================================================

theorem maturation_zero (T50 γ : ℝ) (hγ : γ > 0) (_hT : T50 > 0) :
    clMaturation 0 T50 γ = 0 := by
  unfold clMaturation
  simp [Real.zero_rpow (ne_of_gt hγ)]

end
