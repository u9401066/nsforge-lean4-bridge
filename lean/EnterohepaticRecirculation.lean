/-
  Experiment 095: Enterohepatic Recirculation

  Formalizes the pharmacokinetics of enterohepatic recycling:
  - Drug excreted in bile → reabsorbed from gut → returns to systemic circulation
  - Secondary peaks in plasma concentration-time profile
  - Recycling fraction (fr): proportion reabsorbed per cycle
  - AUC amplification by factor 1/(1 − fr)
  - Effective clearance reduced by recycling: CL_eff = CL × (1 − fr)
  - Effective half-life extended: t½_eff = t½ / (1 − fr)

  Clinical relevance:
  - Drugs with significant EHC: morphine, ethinylestradiol, mycophenolate
  - Antibiotics disrupting gut flora can break the cycle → ↓ AUC
  - Secondary peaks may cause unexpected pharmacodynamic effects
  - Recycling can significantly prolong drug action beyond predicted t½

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Recycling fraction: proportion of biliary-excreted drug reabsorbed from GI tract.
    Must satisfy 0 ≤ fr < 1 for convergence. -/
structure RecyclingParams where
  fr : ℝ            -- Recycling fraction
  hfr_nonneg : fr ≥ 0
  hfr_lt_one : fr < 1

/-- AUC amplification factor due to enterohepatic recycling.
    Total AUC = AUC_single_pass × 1/(1 − fr). -/
noncomputable def aucAmplification (fr : ℝ) : ℝ :=
  1 / (1 - fr)

/-- Effective clearance with recycling: CL_eff = CL × (1 − fr).
    Recycling reduces the net elimination rate. -/
noncomputable def effectiveCL (CL fr : ℝ) : ℝ :=
  CL * (1 - fr)

/-- Effective half-life with recycling: t½_eff = t½ / (1 − fr).
    Recycling prolongs the apparent elimination half-life. -/
noncomputable def effectiveHalfLife (t_half fr : ℝ) : ℝ :=
  t_half / (1 - fr)

/-- Amount remaining after n recycling cycles.
    After n passes through the bile-gut loop, remaining = Dose × fr^n. -/
noncomputable def amountAfterCycles (Dose fr : ℝ) (n : ℕ) : ℝ :=
  Dose * fr ^ n

/-- Total AUC with recycling from single-pass AUC. -/
noncomputable def totalAUC (auc_single fr : ℝ) : ℝ :=
  auc_single * aucAmplification fr

/-- Biliary excretion rate: fraction of elimination going to bile. -/
noncomputable def biliaryExcretion (CL_biliary CL_total : ℝ) : ℝ :=
  CL_biliary / CL_total

/-- Net biliary loss per cycle: excreted × (1 − fr). -/
noncomputable def netBiliaryLoss (amount_excreted fr : ℝ) : ℝ :=
  amount_excreted * (1 - fr)

-- ============================================================
-- Theorem 1: AUC amplification factor > 1 when recycling occurs
-- ============================================================

theorem auc_amplification_gt_one (p : RecyclingParams) (hpos : p.fr > 0) :
    aucAmplification p.fr > 1 := by
  unfold aucAmplification
  rw [gt_iff_lt, lt_div_iff₀ (by linarith [p.hfr_lt_one])]
  linarith

-- ============================================================
-- Theorem 2: AUC amplification factor ≥ 1 for all valid fr
-- ============================================================

theorem auc_amplification_ge_one (p : RecyclingParams) :
    aucAmplification p.fr ≥ 1 := by
  unfold aucAmplification
  rw [ge_iff_le, le_div_iff₀ (by linarith [p.hfr_lt_one])]
  linarith [p.hfr_nonneg]

-- ============================================================
-- Theorem 3: No recycling → amplification = 1
-- ============================================================

theorem no_recycling_no_amplification :
    aucAmplification 0 = 1 := by
  unfold aucAmplification; norm_num

-- ============================================================
-- Theorem 4: Effective CL < true CL when recycling occurs
-- ============================================================

theorem effective_cl_lt (CL : ℝ) (p : RecyclingParams)
    (hCL : CL > 0) (hpos : p.fr > 0) :
    effectiveCL CL p.fr < CL := by
  unfold effectiveCL
  have h1m : 1 - p.fr < 1 := by linarith
  have h1m_pos : 1 - p.fr > 0 := by linarith [p.hfr_lt_one]
  nlinarith

-- ============================================================
-- Theorem 5: Effective CL is positive
-- ============================================================

theorem effective_cl_pos (CL : ℝ) (p : RecyclingParams) (hCL : CL > 0) :
    effectiveCL CL p.fr > 0 := by
  unfold effectiveCL
  apply mul_pos hCL
  linarith [p.hfr_lt_one]

-- ============================================================
-- Theorem 6: Effective half-life > true half-life when fr > 0
-- ============================================================

theorem effective_halflife_gt (t_half : ℝ) (p : RecyclingParams)
    (ht : t_half > 0) (hpos : p.fr > 0) :
    effectiveHalfLife t_half p.fr > t_half := by
  unfold effectiveHalfLife
  have h1m : 1 - p.fr > 0 := by linarith [p.hfr_lt_one]
  rw [gt_iff_lt, lt_div_iff₀ h1m]
  nlinarith

-- ============================================================
-- Theorem 7: Higher recycling fraction → greater AUC amplification
-- ============================================================

theorem higher_fr_greater_amplification (fr₁ fr₂ : ℝ)
    (_hfr₁ : fr₁ < 1) (_hfr₂ : fr₂ < 1) (hlt : fr₁ < fr₂) :
    aucAmplification fr₁ < aucAmplification fr₂ := by
  unfold aucAmplification
  have hd1 : (1 : ℝ) - fr₁ > 0 := by linarith
  have hd2 : (1 : ℝ) - fr₂ > 0 := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  linarith

-- ============================================================
-- Theorem 8: Amount after cycles decreases geometrically
-- ============================================================

theorem amount_decreases_per_cycle (Dose fr : ℝ) (n : ℕ)
    (hD : Dose > 0) (hfr : 0 < fr) (hfr1 : fr < 1) :
    amountAfterCycles Dose fr (n + 1) < amountAfterCycles Dose fr n := by
  unfold amountAfterCycles
  rw [pow_succ]
  have hfr_n_pos : fr ^ n > 0 := pow_pos hfr n
  have hDfr : Dose * fr ^ n > 0 := mul_pos hD hfr_n_pos
  calc Dose * (fr ^ n * fr)
      = (Dose * fr ^ n) * fr := by ring
    _ < (Dose * fr ^ n) * 1 := by exact mul_lt_mul_of_pos_left hfr1 hDfr
    _ = Dose * fr ^ n := by ring

-- ============================================================
-- Theorem 9: Amount after 0 cycles = Dose
-- ============================================================

theorem amount_at_zero_cycles (Dose fr : ℝ) :
    amountAfterCycles Dose fr 0 = Dose := by
  unfold amountAfterCycles; simp

-- ============================================================
-- Theorem 10: AUC amplification × effective CL = true CL
-- (recycling effects on AUC and CL are reciprocal)
-- ============================================================

theorem amplification_cl_reciprocal (CL : ℝ) (p : RecyclingParams) (hCL : CL > 0) :
    effectiveCL CL p.fr * aucAmplification p.fr = CL := by
  unfold effectiveCL aucAmplification
  have h1m : (1 : ℝ) - p.fr ≠ 0 := by
    linarith [p.hfr_lt_one]
  field_simp

-- ============================================================
-- Theorem 11: Net biliary loss is positive when fr < 1
-- ============================================================

theorem net_biliary_loss_pos (amount : ℝ) (p : RecyclingParams)
    (ha : amount > 0) :
    netBiliaryLoss amount p.fr > 0 := by
  unfold netBiliaryLoss
  apply mul_pos ha
  linarith [p.hfr_lt_one]

-- ============================================================
-- Theorem 12: Total AUC > single-pass AUC when recycling occurs
-- ============================================================

theorem total_auc_gt_single (auc_single : ℝ) (p : RecyclingParams)
    (hauc : auc_single > 0) (hpos : p.fr > 0) :
    totalAUC auc_single p.fr > auc_single := by
  unfold totalAUC
  have hamp : aucAmplification p.fr > 1 := auc_amplification_gt_one p hpos
  nlinarith
