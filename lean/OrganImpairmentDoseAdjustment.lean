import Mathlib.Tactic

/-!
# Experiment 116: Organ Impairment Dose Adjustment

Formal verification of dose adjustment for renal and hepatic impairment.

## Clinical Context
- Organ impairment reduces drug clearance → requires dose reduction
- Renal: Cockcroft-Gault estimates creatinine clearance (CrCl)
  CrCl = (140 - age) × weight / (72 × SCr)
- Hepatic: Child-Pugh score (5-15) classifies liver function
  Class A (5-6): mild, Class B (7-9): moderate, Class C (10-15): severe
- Combined impairment: multiply individual adjustment factors
- Goal: prevent drug accumulation and toxicity

## Key Equations
  CrCl (Cockcroft-Gault, male) = (140 - age) × weight / (72 × SCr)
  Renal adjustment factor = CrCl_patient / CrCl_normal
  Hepatic adjustment factor = minScore / score  (normalized Child-Pugh)
  Combined adjustment = renal_factor × hepatic_factor

## References
- Cockcroft DW, Gault MH. Nephron 1976;16:31-41
- Pugh RN et al. Br J Surg 1973;60:646-649
-/

-- ============================================================
-- Part 1: Cockcroft-Gault Creatinine Clearance
-- ============================================================

/-- Parameters for Cockcroft-Gault equation -/
structure CGParams where
  age : ℝ         -- Patient age in years
  weight : ℝ      -- Body weight in kg
  SCr : ℝ         -- Serum creatinine in mg/dL
  hAge_pos : age > 0
  hAge_lt : age < 140
  hWeight : weight > 0
  hSCr : SCr > 0

/-- Cockcroft-Gault CrCl (mL/min, male) -/
noncomputable def cockcroftGaultCrCl (p : CGParams) : ℝ :=
  (140 - p.age) * p.weight / (72 * p.SCr)

-- ============================================================
-- Theorem 1: CrCl is always positive
-- ============================================================

theorem crCl_pos (p : CGParams) : cockcroftGaultCrCl p > 0 := by
  unfold cockcroftGaultCrCl
  apply div_pos
  · exact mul_pos (by linarith [p.hAge_lt]) p.hWeight
  · exact mul_pos (by norm_num) p.hSCr

-- ============================================================
-- Theorem 2: CrCl decreases with age (older → lower CrCl)
-- ============================================================

theorem crCl_decreases_with_age (w SCr : ℝ) (hw : w > 0) (hSCr : SCr > 0)
    (a₁ a₂ : ℝ) (_ha₁ : a₁ < 140) (_ha₂ : a₂ < 140) (hlt : a₁ < a₂) :
    (140 - a₂) * w / (72 * SCr) < (140 - a₁) * w / (72 * SCr) := by
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num : (72 : ℝ) > 0) hSCr)
  exact mul_lt_mul_of_pos_right (by linarith) hw

-- ============================================================
-- Theorem 3: CrCl increases with weight (heavier → higher CrCl)
-- ============================================================

theorem crCl_increases_with_weight (age SCr : ℝ) (hAge : age < 140) (hSCr : SCr > 0)
    (w₁ w₂ : ℝ) (_hw₁ : w₁ > 0) (hlt : w₁ < w₂) :
    (140 - age) * w₁ / (72 * SCr) < (140 - age) * w₂ / (72 * SCr) := by
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num : (72 : ℝ) > 0) hSCr)
  exact mul_lt_mul_of_pos_left hlt (by linarith)

-- ============================================================
-- Theorem 4: CrCl is proportional to (140 - age)
-- ============================================================

theorem crCl_proportional (p : CGParams) :
    cockcroftGaultCrCl p = (p.weight / (72 * p.SCr)) * (140 - p.age) := by
  unfold cockcroftGaultCrCl; ring

-- ============================================================
-- Part 2: Renal Dose Adjustment
-- ============================================================

/-- Renal dose adjustment factor = patient CrCl / normal CrCl -/
noncomputable def renalDoseAdj (CrCl_patient CrCl_normal : ℝ) : ℝ :=
  CrCl_patient / CrCl_normal

-- ============================================================
-- Theorem 5: Normal renal function → adjustment factor = 1
-- ============================================================

theorem renalAdj_normal (CrCl : ℝ) (h : CrCl > 0) :
    renalDoseAdj CrCl CrCl = 1 := by
  unfold renalDoseAdj
  exact div_self (ne_of_gt h)

-- ============================================================
-- Theorem 6: Impaired renal function → adjustment ≤ 1
-- ============================================================

theorem renalAdj_le_one (CrCl_patient CrCl_normal : ℝ)
    (hNorm : CrCl_normal > 0) (hle : CrCl_patient ≤ CrCl_normal) :
    renalDoseAdj CrCl_patient CrCl_normal ≤ 1 := by
  unfold renalDoseAdj
  rw [div_le_one hNorm]
  exact hle

-- ============================================================
-- Part 3: Hepatic (Child-Pugh) Adjustment
-- ============================================================

/-- Child-Pugh hepatic adjustment factor: minScore / score
    minScore = 5 (best possible), score ∈ [5, 15] -/
noncomputable def childPughAdj (score minScore : ℝ) : ℝ :=
  minScore / score

-- ============================================================
-- Theorem 7: Higher Child-Pugh score → lower adjustment
--            (monotone decreasing in severity)
-- ============================================================

theorem childPugh_monotone (s₁ s₂ ms : ℝ) (hms : ms ≥ 0)
    (hs₁ : s₁ > 0) (hle : s₁ ≤ s₂) :
    childPughAdj s₂ ms ≤ childPughAdj s₁ ms := by
  unfold childPughAdj
  have hs₂ : s₂ > 0 := lt_of_lt_of_le hs₁ hle
  rw [div_le_div_iff₀ hs₂ hs₁]
  nlinarith

-- ============================================================
-- Theorem 8: Hepatic adjustment factor ≤ 1
--            (when score ≥ minScore, i.e., any impairment)
-- ============================================================

theorem childPugh_le_one (score minScore : ℝ)
    (hScore : score > 0) (hle : minScore ≤ score) :
    childPughAdj score minScore ≤ 1 := by
  unfold childPughAdj
  rw [div_le_one hScore]
  exact hle

-- ============================================================
-- Part 4: Combined Organ Impairment
-- ============================================================

/-- Combined dose adjustment = product of individual factors -/
noncomputable def combinedAdj (renal hepatic : ℝ) : ℝ := renal * hepatic

-- ============================================================
-- Theorem 9: Combined adjustment is product of individual factors
--            (definitional — but proves the clinical rule)
-- ============================================================

theorem combined_is_product (r h : ℝ) :
    combinedAdj r h = r * h := by
  unfold combinedAdj; ring

-- ============================================================
-- Theorem 10: Combined factor ≤ min of individual factors
--             (when both factors ∈ [0, 1])
-- ============================================================

theorem combined_le_min (r h : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    combinedAdj r h ≤ min r h := by
  unfold combinedAdj
  apply le_min
  · nlinarith [mul_le_of_le_one_right hr hh1]
  · nlinarith [mul_le_of_le_one_left hh hr1]

-- ============================================================
-- Theorem 11: Normal organs → no dose adjustment needed
--             (combined factor = 1 when both organs normal)
-- ============================================================

theorem normal_no_adjustment (CrCl : ℝ) (hCrCl : CrCl > 0)
    (ms : ℝ) (hms : ms > 0) :
    combinedAdj (renalDoseAdj CrCl CrCl) (childPughAdj ms ms) = 1 := by
  unfold combinedAdj renalDoseAdj childPughAdj
  rw [div_self (ne_of_gt hCrCl), div_self (ne_of_gt hms), mul_one]
