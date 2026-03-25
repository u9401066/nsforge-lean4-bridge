/-
  Experiment 111: Pediatric Maturation Functions — Extended Theory
  ================================================================
  Extended sigmoid maturation theory for CYP enzyme ontogeny.

  Builds on Experiment 098 with:
  - Monotonicity (weak and strict) of maturation with PMA
  - Anti-monotonicity in TM50 (later-maturing enzymes have lower MF)
  - Complement symmetry identity
  - Odds ratio identity: MF/(1-MF) = PMA^γ / TM50^γ
  - Multi-enzyme (CYP3A4/CYP2D6) composite clearance model
  - Log-domain maturation identity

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
def maturFn (PMA TM50 γ : ℝ) : ℝ :=
  PMA ^ γ / (PMA ^ γ + TM50 ^ γ)

/-- Composite clearance from two metabolic pathways (e.g. CYP3A4 + CYP2D6):
    CL = (CL₁·MF₁ + CL₂·MF₂) × (WT/70)^0.75 -/
def compositeCL (CL1 CL2 WT PMA TM50_1 γ1 TM50_2 γ2 : ℝ) : ℝ :=
  (CL1 * maturFn PMA TM50_1 γ1 + CL2 * maturFn PMA TM50_2 γ2) *
    (WT / 70) ^ (3 / 4 : ℝ)

-- ============================================================
-- Helper: Denominator positivity
-- ============================================================

private theorem denom_pos (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    PMA ^ γ + TM50 ^ γ > 0 := by
  linarith [rpow_pos_of_pos hP γ, rpow_pos_of_pos hTM γ]

-- ============================================================
-- Theorem 1: Maturation vanishes at PMA = 0
-- ============================================================

theorem maturFn_zero (TM50 γ : ℝ) (hγ : γ > 0) (_hTM : TM50 > 0) :
    maturFn 0 TM50 γ = 0 := by
  unfold maturFn
  simp [Real.zero_rpow (ne_of_gt hγ)]

-- ============================================================
-- Theorem 2: Maturation bounded in [0, 1]
-- ============================================================

theorem maturFn_mem_Icc (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) (_hγ : γ > 0) :
    maturFn PMA TM50 γ ∈ Set.Icc 0 1 := by
  constructor
  · unfold maturFn
    apply div_nonneg (rpow_nonneg (le_of_lt hP) γ)
    linarith [rpow_pos_of_pos hP γ, rpow_pos_of_pos hTM γ]
  · unfold maturFn
    rw [div_le_one (denom_pos PMA TM50 γ hP hTM)]
    linarith [rpow_pos_of_pos hTM γ]

-- ============================================================
-- Theorem 3: Half-maturation at PMA = TM50
-- ============================================================

theorem maturFn_at_TM50 (TM50 γ : ℝ) (hTM : TM50 > 0) (_hγ : γ > 0) :
    maturFn TM50 TM50 γ = 1 / 2 := by
  unfold maturFn
  have : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  field_simp
  ring

-- ============================================================
-- Theorem 4: Complement identity — 1 - MF = TM50^γ / denom
-- ============================================================

theorem maturFn_complement (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    1 - maturFn PMA TM50 γ = TM50 ^ γ / (PMA ^ γ + TM50 ^ γ) := by
  unfold maturFn
  have : PMA ^ γ + TM50 ^ γ ≠ 0 := ne_of_gt (denom_pos PMA TM50 γ hP hTM)
  field_simp
  ring

-- ============================================================
-- Theorem 5: Symmetry — MF(a,b,γ) + MF(b,a,γ) = 1
-- ============================================================

theorem maturFn_symmetry (a b γ : ℝ) (ha : a > 0) (hb : b > 0) :
    maturFn a b γ + maturFn b a γ = 1 := by
  unfold maturFn
  have hd1 : a ^ γ + b ^ γ > 0 := denom_pos a b γ ha hb
  have hd2 : b ^ γ + a ^ γ > 0 := by linarith
  field_simp
  ring

-- ============================================================
-- Theorem 6: Weak monotonicity in PMA
-- ============================================================

theorem maturFn_mono (PMA1 PMA2 TM50 γ : ℝ)
    (hP1 : PMA1 > 0) (hP2 : PMA2 > 0) (hTM : TM50 > 0) (hγ : γ > 0)
    (hle : PMA1 ≤ PMA2) :
    maturFn PMA1 TM50 γ ≤ maturFn PMA2 TM50 γ := by
  unfold maturFn
  have hTg : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  have hd1 : PMA1 ^ γ + TM50 ^ γ > 0 := denom_pos PMA1 TM50 γ hP1 hTM
  have hd2 : PMA2 ^ γ + TM50 ^ γ > 0 := denom_pos PMA2 TM50 γ hP2 hTM
  rw [div_le_div_iff₀ hd1 hd2]
  have : PMA1 ^ γ ≤ PMA2 ^ γ := rpow_le_rpow (le_of_lt hP1) hle (le_of_lt hγ)
  nlinarith

-- ============================================================
-- Theorem 7: Strict monotonicity in PMA
-- ============================================================

theorem maturFn_strict_mono (PMA1 PMA2 TM50 γ : ℝ)
    (hP1 : PMA1 > 0) (hP2 : PMA2 > 0) (hTM : TM50 > 0) (hγ : γ > 0)
    (hlt : PMA1 < PMA2) :
    maturFn PMA1 TM50 γ < maturFn PMA2 TM50 γ := by
  unfold maturFn
  have hTg : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  have hd1 : PMA1 ^ γ + TM50 ^ γ > 0 := denom_pos PMA1 TM50 γ hP1 hTM
  have hd2 : PMA2 ^ γ + TM50 ^ γ > 0 := denom_pos PMA2 TM50 γ hP2 hTM
  rw [div_lt_div_iff₀ hd1 hd2]
  have : PMA1 ^ γ < PMA2 ^ γ := rpow_lt_rpow (le_of_lt hP1) hlt hγ
  nlinarith

-- ============================================================
-- Theorem 8: Anti-monotonicity in TM50 (later TM50 → lower maturation)
-- ============================================================

theorem maturFn_anti_TM50 (PMA TM50_1 TM50_2 γ : ℝ)
    (hP : PMA > 0) (hTM1 : TM50_1 > 0) (hTM2 : TM50_2 > 0) (hγ : γ > 0)
    (hle : TM50_1 ≤ TM50_2) :
    maturFn PMA TM50_2 γ ≤ maturFn PMA TM50_1 γ := by
  unfold maturFn
  have hPg : PMA ^ γ > 0 := rpow_pos_of_pos hP γ
  have hd1 : PMA ^ γ + TM50_1 ^ γ > 0 := denom_pos PMA TM50_1 γ hP hTM1
  have hd2 : PMA ^ γ + TM50_2 ^ γ > 0 := denom_pos PMA TM50_2 γ hP hTM2
  rw [div_le_div_iff₀ hd2 hd1]
  have : TM50_1 ^ γ ≤ TM50_2 ^ γ := rpow_le_rpow (le_of_lt hTM1) hle (le_of_lt hγ)
  nlinarith

-- ============================================================
-- Theorem 9: Odds ratio identity — MF/(1−MF) = PMA^γ / TM50^γ
-- ============================================================

theorem maturFn_odds_eq (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    maturFn PMA TM50 γ / (1 - maturFn PMA TM50 γ) = PMA ^ γ / TM50 ^ γ := by
  rw [maturFn_complement PMA TM50 γ hP hTM]
  unfold maturFn
  have hPg : PMA ^ γ > 0 := rpow_pos_of_pos hP γ
  have hTg : TM50 ^ γ > 0 := rpow_pos_of_pos hTM γ
  have hd : PMA ^ γ + TM50 ^ γ ≠ 0 := ne_of_gt (denom_pos PMA TM50 γ hP hTM)
  field_simp

-- ============================================================
-- Theorem 10: Composite CL is non-negative
-- ============================================================

theorem compositeCL_nonneg (CL1 CL2 WT PMA TM50_1 γ1 TM50_2 γ2 : ℝ)
    (hCL1 : CL1 ≥ 0) (hCL2 : CL2 ≥ 0) (hW : WT > 0)
    (hP : PMA > 0) (hTM1 : TM50_1 > 0) (hTM2 : TM50_2 > 0)
    (hγ1 : γ1 > 0) (hγ2 : γ2 > 0) :
    compositeCL CL1 CL2 WT PMA TM50_1 γ1 TM50_2 γ2 ≥ 0 := by
  unfold compositeCL
  apply mul_nonneg
  · apply add_nonneg
    · exact mul_nonneg hCL1 (maturFn_mem_Icc PMA TM50_1 γ1 hP hTM1 hγ1).1
    · exact mul_nonneg hCL2 (maturFn_mem_Icc PMA TM50_2 γ2 hP hTM2 hγ2).1
  · exact rpow_nonneg (div_nonneg (le_of_lt hW) (by norm_num)) _

-- ============================================================
-- Theorem 11: Log-domain maturation decomposition
-- ============================================================

theorem maturFn_log (PMA TM50 γ : ℝ) (hP : PMA > 0) (hTM : TM50 > 0) :
    Real.log (maturFn PMA TM50 γ) =
    Real.log (PMA ^ γ) - Real.log (PMA ^ γ + TM50 ^ γ) := by
  unfold maturFn
  exact Real.log_div (ne_of_gt (rpow_pos_of_pos hP γ))
    (ne_of_gt (denom_pos PMA TM50 γ hP hTM))

-- ============================================================
-- Theorem 12: Composite CL at reference weight 70 kg
-- ============================================================

theorem compositeCL_at_70 (CL1 CL2 PMA TM50_1 γ1 TM50_2 γ2 : ℝ) :
    compositeCL CL1 CL2 70 PMA TM50_1 γ1 TM50_2 γ2 =
    CL1 * maturFn PMA TM50_1 γ1 + CL2 * maturFn PMA TM50_2 γ2 := by
  unfold compositeCL
  have h70 : (70 : ℝ) / 70 = 1 := div_self (by norm_num : (70 : ℝ) ≠ 0)
  rw [h70, one_rpow]
  ring

end
