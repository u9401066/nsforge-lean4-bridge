/-
  Experiment 070: Drug Partition Coefficient (logP/logD)

  Formalizes lipophilicity and membrane permeability:
  - Partition coefficient P = [organic] / [aqueous]
  - logP = log₁₀(P) measures lipophilicity
  - logD accounts for ionization state (logD ≤ logP)
  - Higher P → higher membrane permeability (monotone model)
  - Lipinski Rule of 5: logP ≤ 5 for druglikeness

  Pure physicochemical math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- log base 10 using natural log -/
noncomputable def log10 (x : ℝ) : ℝ :=
  Real.log x / Real.log 10

/-- Partition coefficient: concentration ratio organic/aqueous -/
noncomputable def partCoeff (c_org c_aq : ℝ) : ℝ :=
  c_org / c_aq

/-- Simple linear membrane permeability model: Perm = k × P -/
noncomputable def membPerm (k P : ℝ) : ℝ :=
  k * P

/-- Distribution coefficient accounts for ionization:
    P_d = P × f_union where f_union is the unionized fraction -/
noncomputable def distCoeff (P f_union : ℝ) : ℝ :=
  P * f_union

-- ============================================================
-- Theorem 1: log10(1) = 0 — neutral partition means logP = 0
-- ============================================================

theorem log10_one : log10 1 = 0 := by
  unfold log10
  simp [Real.log_one]

-- ============================================================
-- Theorem 2: P > 1 (lipophilic) → logP > 0
-- ============================================================

theorem log10_pos_of_gt_one (P : ℝ) (hP : P > 1) : log10 P > 0 := by
  unfold log10
  apply div_pos
  · exact Real.log_pos hP
  · exact Real.log_pos (by norm_num : (10 : ℝ) > 1)

-- ============================================================
-- Theorem 3: 0 < P < 1 (hydrophilic) → logP < 0
-- ============================================================

theorem log10_neg_of_lt_one (P : ℝ) (hP0 : 0 < P) (hP1 : P < 1) :
    log10 P < 0 := by
  unfold log10
  apply div_neg_of_neg_of_pos
  · exact Real.log_neg hP0 hP1
  · exact Real.log_pos (by norm_num : (10 : ℝ) > 1)

-- ============================================================
-- Theorem 4: Monotonicity — higher P → higher logP
-- ============================================================

theorem log10_lt_log10 (P₁ P₂ : ℝ) (h1 : 0 < P₁) (h2 : P₁ < P₂) :
    log10 P₁ < log10 P₂ := by
  unfold log10
  apply div_lt_div_of_pos_right
  · exact Real.log_lt_log h1 h2
  · exact Real.log_pos (by norm_num : (10 : ℝ) > 1)

-- ============================================================
-- Theorem 5: Distribution coefficient ≤ partition coefficient
--   (ionization always reduces apparent lipophilicity)
-- ============================================================

theorem distCoeff_le_partCoeff (P f : ℝ) (hP : 0 ≤ P) (_hf0 : 0 < f) (hf1 : f ≤ 1) :
    distCoeff P f ≤ P := by
  unfold distCoeff
  have : P * f ≤ P * 1 := by
    exact mul_le_mul_of_nonneg_left hf1 hP
  linarith

-- ============================================================
-- Theorem 6: logD ≤ logP (log₁₀ is monotone + distCoeff ≤ P)
--   We prove: log10(P × f) ≤ log10(P) when 0 < f ≤ 1, P > 0
-- ============================================================

theorem logD_le_logP (P f : ℝ) (hP : 0 < P) (hf0 : 0 < f) (hf1 : f ≤ 1) :
    log10 (distCoeff P f) ≤ log10 P := by
  unfold log10 distCoeff
  apply div_le_div_of_nonneg_right
  · exact Real.log_le_log (mul_pos hP hf0) (by nlinarith)
  · exact le_of_lt (Real.log_pos (by norm_num : (10 : ℝ) > 1))

-- ============================================================
-- Theorem 7: Membrane permeability is non-negative
-- ============================================================

theorem membPerm_nonneg (k P : ℝ) (hk : 0 ≤ k) (hP : 0 ≤ P) :
    membPerm k P ≥ 0 := by
  unfold membPerm
  exact mul_nonneg hk hP

-- ============================================================
-- Theorem 8: Higher P → higher membrane permeability (monotonicity)
-- ============================================================

theorem membPerm_mono (k P₁ P₂ : ℝ) (hk : k > 0) (h : P₁ < P₂) :
    membPerm k P₁ < membPerm k P₂ := by
  unfold membPerm
  exact mul_lt_mul_of_pos_left h hk

-- ============================================================
-- Theorem 9: Partition coefficient is positive from positive concentrations
-- ============================================================

theorem partCoeff_pos (c_org c_aq : ℝ) (ho : c_org > 0) (ha : c_aq > 0) :
    partCoeff c_org c_aq > 0 := by
  unfold partCoeff
  exact div_pos ho ha

-- ============================================================
-- Theorem 10: Scaling — doubling both concentrations preserves P
-- ============================================================

theorem partCoeff_scale (c_org c_aq α : ℝ) (ha : c_aq ≠ 0) (hα : α ≠ 0) :
    partCoeff (α * c_org) (α * c_aq) = partCoeff c_org c_aq := by
  unfold partCoeff
  field_simp

-- ============================================================
-- Theorem 11: logD = logP when fully unionized (f = 1)
-- ============================================================

theorem logD_eq_logP_when_unionized (P : ℝ) :
    log10 (distCoeff P 1) = log10 P := by
  unfold distCoeff
  ring_nf

-- ============================================================
-- Theorem 12: Lipinski bound — P ≤ 10^5 ↔ logP ≤ 5
--   We prove one direction: P ≤ 10^5 → log10 P ≤ 5, for P > 0
-- ============================================================

theorem lipinski_logP_bound (P : ℝ) (hP : 0 < P) (hPle : P ≤ 10 ^ 5) :
    log10 P ≤ 5 := by
  unfold log10
  have hlog10 : Real.log 10 > 0 := Real.log_pos (by norm_num : (10 : ℝ) > 1)
  have h1 : Real.log P ≤ Real.log (10 ^ 5) := Real.log_le_log hP hPle
  have h2 : Real.log (10 ^ 5) = 5 * Real.log 10 := by
    rw [Real.log_pow]; ring
  have h3 : Real.log P ≤ 5 * Real.log 10 := le_trans h1 (le_of_eq h2)
  exact (div_le_iff₀ hlog10).mpr h3
