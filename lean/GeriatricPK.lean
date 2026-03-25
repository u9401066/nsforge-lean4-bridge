/-
  Experiment 099: Geriatric Pharmacokinetic Adjustments
  =====================================================
  Formal verification of age-related PK changes in elderly patients.

  Core relations:
  1. Cockcroft-Gault CrCl estimation:
       CrCl = (140 - age) × weight / (72 × SCr)  [× 0.85 for female]
  2. Organ function decline:
       organ(age) = max(1 - decay × max(age - age₀, 0), 0)
  3. Mixed clearance with renal impairment:
       CL_total = CL_hepatic × hepaticFactor + CL_renal × (CrCl / CrCl_ref)
  4. Sensitivity adjustment:
       EC50_geriatric = EC50_young × max(1 - sigma × max(age - 65, 0), 0)

  Clinical context:
  - After age ~40, GFR declines ~1 mL/min/year
  - Hepatic blood flow declines ~0.5-1.5%/year after 25
  - Elderly patients show increased sensitivity (lower EC50) to many drugs
  - Cockcroft-Gault remains widely used for dose adjustment despite limitations

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Cockcroft-Gault estimated creatinine clearance (male).
    CrCl = (140 - age) × weight / (72 × SCr) -/
def cockcroftGault (age weight SCr : ℝ) : ℝ :=
  (140 - age) * weight / (72 * SCr)

/-- Female adjustment factor for Cockcroft-Gault (× 0.85) -/
def cockcroftGaultF (age weight SCr : ℝ) : ℝ :=
  0.85 * cockcroftGault age weight SCr

/-- Organ function decline model:
    organ(age) = max(1 - decay × max(age - age0, 0), 0) -/
def organDecline (decay age0 age : ℝ) : ℝ :=
  max (1 - decay * max (age - age0) 0) 0

/-- Parameters for geriatric mixed-clearance model -/
structure GeriatricPKParams where
  CL_hepatic : ℝ    -- Baseline hepatic clearance
  CL_renal : ℝ      -- Baseline renal clearance at reference CrCl
  CrCl_ref : ℝ      -- Reference CrCl (e.g. 120 mL/min)
  decayH : ℝ        -- Hepatic decline rate per year
  ageOnset : ℝ      -- Age at which decline begins
  hCLh : CL_hepatic ≥ 0
  hCLr : CL_renal ≥ 0
  hRef : CrCl_ref > 0
  hDecay : decayH ≥ 0
  hOnset : ageOnset > 0

/-- Total clearance adjusted for both hepatic decline and renal impairment -/
def geriatricClearance (p : GeriatricPKParams) (age CrCl : ℝ) : ℝ :=
  p.CL_hepatic * organDecline p.decayH p.ageOnset age +
  p.CL_renal * (CrCl / p.CrCl_ref)

/-- Sensitivity shift: EC50 decreases with age (increased sensitivity) -/
def geriatricEC50 (EC50_young sigma age : ℝ) : ℝ :=
  EC50_young * max (1 - sigma * max (age - 65) 0) 0

-- ============================================================
-- Theorem 1: CG is positive for age < 140 with positive inputs
-- ============================================================

theorem cg_pos_of_young_heavy (age weight SCr : ℝ)
    (hAge : age < 140) (hW : weight > 0) (hSCr : SCr > 0) :
    cockcroftGault age weight SCr > 0 := by
  unfold cockcroftGault
  apply div_pos
  · exact mul_pos (by linarith) hW
  · exact mul_pos (by norm_num) hSCr

-- ============================================================
-- Theorem 2: Female CG ≤ male CG
-- ============================================================

theorem cg_female_le_male (age weight SCr : ℝ)
    (hAge : age < 140) (hW : weight > 0) (hSCr : SCr > 0) :
    cockcroftGaultF age weight SCr ≤ cockcroftGault age weight SCr := by
  unfold cockcroftGaultF
  have hcg : cockcroftGault age weight SCr > 0 :=
    cg_pos_of_young_heavy age weight SCr hAge hW hSCr
  nlinarith

-- ============================================================
-- Theorem 3: CG decreases with increasing age
-- ============================================================

theorem cg_decreases_with_age (age₁ age₂ weight SCr : ℝ)
    (h12 : age₁ < age₂) (hW : weight > 0) (hSCr : SCr > 0) :
    cockcroftGault age₂ weight SCr < cockcroftGault age₁ weight SCr := by
  unfold cockcroftGault
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) hSCr)
  exact mul_lt_mul_of_pos_right (by linarith) hW

-- ============================================================
-- Theorem 4: CG increases with weight
-- ============================================================

theorem cg_increases_with_weight (age w₁ w₂ SCr : ℝ)
    (hAge : age < 140) (hw : w₁ < w₂) (_hW1 : w₁ > 0) (hSCr : SCr > 0) :
    cockcroftGault age w₁ SCr < cockcroftGault age w₂ SCr := by
  unfold cockcroftGault
  apply div_lt_div_of_pos_right _ (mul_pos (by norm_num) hSCr)
  exact mul_lt_mul_of_pos_left hw (by linarith)

-- ============================================================
-- Theorem 5: Organ decline is non-negative
-- ============================================================

theorem organDecline_nonneg (decay age0 age : ℝ) :
    organDecline decay age0 age ≥ 0 := by
  unfold organDecline
  exact le_max_right _ _

-- ============================================================
-- Theorem 6: Organ decline ≤ 1
-- ============================================================

theorem organDecline_le_one (decay age0 age : ℝ) (hd : decay ≥ 0) :
    organDecline decay age0 age ≤ 1 := by
  unfold organDecline
  apply max_le _ zero_le_one
  have : decay * max (age - age0) 0 ≥ 0 := mul_nonneg hd (le_max_right _ _)
  linarith

-- ============================================================
-- Theorem 7: No organ decline before onset age
-- ============================================================

theorem organDecline_before_onset (decay age0 age : ℝ) (h : age ≤ age0) :
    organDecline decay age0 age = 1 := by
  unfold organDecline
  have : max (age - age0) 0 = 0 := max_eq_right (by linarith)
  simp [this]

-- ============================================================
-- Theorem 8: Geriatric clearance is non-negative
-- ============================================================

theorem geriatricCL_nonneg (p : GeriatricPKParams) (age CrCl : ℝ) (hCrCl : CrCl ≥ 0) :
    geriatricClearance p age CrCl ≥ 0 := by
  unfold geriatricClearance
  apply add_nonneg
  · exact mul_nonneg p.hCLh (organDecline_nonneg _ _ _)
  · exact mul_nonneg p.hCLr (div_nonneg hCrCl (le_of_lt p.hRef))

-- ============================================================
-- Theorem 9: At young age with reference CrCl, total CL = CL_h + CL_r
-- ============================================================

theorem geriatricCL_at_reference (p : GeriatricPKParams) (age : ℝ)
    (hAge : age ≤ p.ageOnset) :
    geriatricClearance p age p.CrCl_ref = p.CL_hepatic + p.CL_renal := by
  unfold geriatricClearance
  rw [organDecline_before_onset p.decayH p.ageOnset age hAge]
  rw [div_self (ne_of_gt p.hRef)]
  ring

-- ============================================================
-- Theorem 10: EC50 sensitivity shift is non-negative
-- ============================================================

theorem geriatricEC50_nonneg (EC50_young sigma age : ℝ) (hEC : EC50_young ≥ 0) :
    geriatricEC50 EC50_young sigma age ≥ 0 := by
  unfold geriatricEC50
  exact mul_nonneg hEC (le_max_right _ _)

-- ============================================================
-- Theorem 11: No sensitivity shift before age 65
-- ============================================================

theorem ec50_unchanged_before_65 (EC50_young sigma age : ℝ) (h : age ≤ 65) :
    geriatricEC50 EC50_young sigma age = EC50_young := by
  unfold geriatricEC50
  have : max (age - 65) 0 = 0 := max_eq_right (by linarith)
  simp [this]

-- ============================================================
-- Theorem 12: Geriatric CL is linear in CrCl
-- ============================================================

theorem geriatricCL_linear_in_crcl (p : GeriatricPKParams) (age CrCl₁ CrCl₂ a : ℝ) :
    geriatricClearance p age (a * CrCl₁ + (1 - a) * CrCl₂) =
    a * geriatricClearance p age CrCl₁ + (1 - a) * geriatricClearance p age CrCl₂ := by
  unfold geriatricClearance
  field_simp
  ring

end
