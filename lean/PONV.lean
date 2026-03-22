import Mathlib.Tactic

/-!
# Experiment 046: PONV Risk Model (Apfel Score)

Formal verification of postoperative nausea & vomiting risk assessment.

## Clinical Context
- Apfel simplified risk score: 4 independent risk factors
  1. Female sex
  2. Non-smoker
  3. History of PONV or motion sickness
  4. Postoperative opioid use
- Each factor adds ~20% to baseline risk
- Score 0→1→2→3→4 corresponds to ~10%→20%→40%→60%→80% risk
- Each antiemetic reduces relative risk by ~25%
- Multiple antiemetics have additive log-risk reduction
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Apfel score (0-4) mapped to approximate PONV risk -/
noncomputable def apfelRisk (score : ℕ) : ℝ :=
  match score with
  | 0 => 0.10
  | 1 => 0.20
  | 2 => 0.40
  | 3 => 0.60
  | _ => 0.80

/-- Relative risk reduction after n antiemetics (each reduces by factor r) -/
noncomputable def residualRisk (baseRisk reductionFactor : ℝ) (n : ℕ) : ℝ :=
  baseRisk * reductionFactor ^ n

/-- Number needed to treat: 1/ARR -/
noncomputable def nnt (baseRisk treatedRisk : ℝ) : ℝ :=
  1 / (baseRisk - treatedRisk)

-- ============================================================
-- Theorem 1: Score monotonicity (0 < 1)
-- ============================================================

theorem risk_0_lt_1 : apfelRisk 0 < apfelRisk 1 := by
  simp [apfelRisk]; norm_num

-- ============================================================
-- Theorem 2: Score monotonicity (1 < 2)
-- ============================================================

theorem risk_1_lt_2 : apfelRisk 1 < apfelRisk 2 := by
  simp [apfelRisk]; norm_num

-- ============================================================
-- Theorem 3: Score monotonicity (2 < 3)
-- ============================================================

theorem risk_2_lt_3 : apfelRisk 2 < apfelRisk 3 := by
  simp [apfelRisk]; norm_num

-- ============================================================
-- Theorem 4: Score monotonicity (3 < 4)
-- ============================================================

theorem risk_3_lt_4 : apfelRisk 3 < apfelRisk 4 := by
  simp [apfelRisk]; norm_num

-- ============================================================
-- Theorem 5: All risks are between 0 and 1
-- ============================================================

theorem risk_bounded (s : ℕ) : apfelRisk s > 0 ∧ apfelRisk s ≤ 1 := by
  cases s with
  | zero => simp [apfelRisk]; norm_num
  | succ n => cases n with
    | zero => simp [apfelRisk]; norm_num
    | succ n => cases n with
      | zero => simp [apfelRisk]; norm_num
      | succ n => cases n with
        | zero => simp [apfelRisk]; norm_num
        | succ n => simp [apfelRisk]; norm_num

-- ============================================================
-- Theorem 6: Antiemetic reduces risk (factor < 1)
-- ============================================================

theorem antiemetic_reduces (base r : ℝ) (hb : base > 0) (hr : 0 < r) (hr1 : r < 1) :
    residualRisk base r 1 < base := by
  unfold residualRisk
  simp [pow_one]
  exact mul_lt_of_lt_one_right hb hr1

-- ============================================================
-- Theorem 7: More antiemetics → lower risk
-- ============================================================

theorem more_antiemetics_lower_risk (base r : ℝ) (n : ℕ)
    (hb : base > 0) (hr : 0 < r) (hr1 : r < 1) :
    residualRisk base r (n + 1) < residualRisk base r n := by
  unfold residualRisk
  have hpow : r ^ n > 0 := pow_pos hr n
  have hbr : base * r ^ n > 0 := mul_pos hb hpow
  calc base * r ^ (n + 1) = base * (r ^ n * r) := by ring_nf
    _ = (base * r ^ n) * r := by ring
    _ < base * r ^ n := mul_lt_of_lt_one_right hbr hr1

-- ============================================================
-- Theorem 8: Zero antiemetics → unchanged risk
-- ============================================================

theorem zero_antiemetics_unchanged (base r : ℝ) :
    residualRisk base r 0 = base := by
  unfold residualRisk; simp

-- ============================================================
-- Theorem 9: NNT decreases with higher baseline risk
-- ============================================================

theorem higher_risk_lower_nnt (base₁ base₂ treated : ℝ)
    (h1 : base₁ > treated) (h2 : base₂ > treated) (h : base₁ < base₂) :
    nnt base₂ treated < nnt base₁ treated := by
  unfold nnt
  have hd1 : base₁ - treated > 0 := by linarith
  have hd2 : base₂ - treated > 0 := by linarith
  exact div_lt_div_of_pos_left one_pos hd1 (by linarith)

-- ============================================================
-- Theorem 10: Residual risk is always positive
-- ============================================================

theorem residual_risk_pos (base r : ℝ) (n : ℕ) (hb : base > 0) (hr : r > 0) :
    residualRisk base r n > 0 := by
  unfold residualRisk
  exact mul_pos hb (pow_pos hr n)
