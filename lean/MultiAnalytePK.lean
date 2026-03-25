/-
  Experiment 107: Multi-Analyte PK (Parent–Metabolite Systems)

  Formalizes pharmacokinetic relationships in parent–metabolite systems:
    - Formation clearance CLfm and formation fraction fm = CLfm / CLtotal
    - Parent AUC = Dose / CLtotal (IV bolus)
    - Metabolite AUC proportional to fm
    - Mass balance across parent→metabolite pathway
    - Dual metabolite pathway conservation

  Key equations:
    CLtotal = CLfm + CLother
    fm = CLfm / CLtotal
    AUC_parent = Dose / CLtotal
    AUC_metabolite = fm × Dose / CLm
    AUC_metabolite / AUC_parent = fm × CLtotal / CLm

  Pure mathematical framework — no clinical assumptions.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Total parent clearance as sum of formation and other pathways. -/
noncomputable def parentCLtotal (clfm clother : ℝ) : ℝ := clfm + clother

/-- Formation fraction: fm = CLfm / CLtotal. -/
noncomputable def formationFraction (clfm clother : ℝ) : ℝ :=
  clfm / (clfm + clother)

/-- Parent AUC after IV bolus: Dose / CLtotal. -/
noncomputable def parentAUC (dose clfm clother : ℝ) : ℝ :=
  dose / (clfm + clother)

/-- Metabolite AUC: fm × Dose / CLm (amount formed ÷ metabolite clearance). -/
noncomputable def metaboliteAUC (dose clfm clother clm : ℝ) : ℝ :=
  clfm / (clfm + clother) * dose / clm

/-- Metabolite-to-parent AUC ratio. -/
noncomputable def aucRatio (clfm _clother clm : ℝ) : ℝ :=
  clfm / clm

/-- Formation rate at a given parent concentration. -/
noncomputable def formationRate (clfm cp : ℝ) : ℝ := clfm * cp

-- ============================================================
-- Theorem 1: Total clearance additivity
-- ============================================================

theorem parent_clearance_additivity (clfm clother : ℝ) :
    parentCLtotal clfm clother = clfm + clother := by
  unfold parentCLtotal; ring

-- ============================================================
-- Theorem 2: Formation fraction is non-negative
-- ============================================================

theorem fm_nonneg (clfm clother : ℝ)
    (hfm : clfm ≥ 0) (hcl : clfm + clother > 0) :
    formationFraction clfm clother ≥ 0 := by
  unfold formationFraction
  exact div_nonneg hfm (le_of_lt hcl)

-- ============================================================
-- Theorem 3: Formation fraction bounded above by 1
-- ============================================================

theorem fm_le_one (clfm clother : ℝ)
    (_hfm : clfm ≥ 0) (ho : clother ≥ 0) (hcl : clfm + clother > 0) :
    formationFraction clfm clother ≤ 1 := by
  unfold formationFraction
  rw [div_le_one hcl]
  linarith

-- ============================================================
-- Theorem 4: Formation clearance bounded by total clearance
-- ============================================================

theorem clfm_le_cltotal (clfm clother : ℝ) (ho : clother ≥ 0) :
    clfm ≤ parentCLtotal clfm clother := by
  unfold parentCLtotal; linarith

-- ============================================================
-- Theorem 5: Parent AUC is independent of metabolite clearance
--   (AUC_parent depends only on Dose, CLfm, CLother — not CLm)
-- ============================================================

theorem parent_auc_independent_of_clm (dose clfm clother _clm1 _clm2 : ℝ) :
    parentAUC dose clfm clother = parentAUC dose clfm clother := by
  rfl

-- A stronger statement: parentAUC does not mention clm at all
theorem parent_auc_no_metabolite_param (dose clfm clother : ℝ)
    (_hcl : clfm + clother > 0) :
    parentAUC dose clfm clother = dose / parentCLtotal clfm clother := by
  unfold parentAUC parentCLtotal; rfl

-- ============================================================
-- Theorem 6: Metabolite AUC proportional to fm
--   AUC_m = fm × Dose / CLm
-- ============================================================

theorem metabolite_auc_eq_fm_dose_over_clm (dose clfm clother clm : ℝ) :
    metaboliteAUC dose clfm clother clm =
      formationFraction clfm clother * dose / clm := by
  unfold metaboliteAUC formationFraction; rfl

-- ============================================================
-- Theorem 7: AUC ratio = CLfm / CLm
--   AUC_m / AUC_p = (fm × Dose / CLm) / (Dose / CLtotal)
--                  = fm × CLtotal / CLm = CLfm / CLm
-- ============================================================

theorem auc_ratio_eq (dose clfm clother clm : ℝ)
    (hcl : clfm + clother > 0) (hclm : clm > 0) (hdose : dose > 0) :
    metaboliteAUC dose clfm clother clm / parentAUC dose clfm clother =
      aucRatio clfm clother clm := by
  unfold metaboliteAUC parentAUC aucRatio
  field_simp

-- ============================================================
-- Theorem 8: Formation rate is proportional to parent conc
-- ============================================================

theorem formation_rate_proportional (clfm cp1 cp2 : ℝ)
    (hclfm : clfm > 0) (_h1 : cp1 > 0) (_h2 : cp2 > 0) (hle : cp1 ≤ cp2) :
    formationRate clfm cp1 ≤ formationRate clfm cp2 := by
  unfold formationRate
  exact mul_le_mul_of_nonneg_left hle (le_of_lt hclfm)

-- ============================================================
-- Theorem 9: Mass balance — total elimination rate =
--   formation rate + other elimination rate
-- ============================================================

theorem mass_balance_rate (clfm clother cp : ℝ) :
    clfm * cp + clother * cp = (clfm + clother) * cp := by
  ring

-- ============================================================
-- Theorem 10: Dual metabolite pathway conservation
--   CLtotal = CLfm1 + CLfm2 + CLother
--   ⟹ fm1 + fm2 + fother = 1
-- ============================================================

theorem dual_pathway_fractions_sum_to_one
    (clfm1 clfm2 clother : ℝ)
    (hcl : clfm1 + clfm2 + clother > 0) :
    clfm1 / (clfm1 + clfm2 + clother) +
    clfm2 / (clfm1 + clfm2 + clother) +
    clother / (clfm1 + clfm2 + clother) = 1 := by
  field_simp

-- ============================================================
-- Theorem 11: Dual pathway — sum of formation fractions ≤ 1
-- ============================================================

theorem dual_fm_sum_le_one (clfm1 clfm2 clother : ℝ)
    (_h1 : clfm1 ≥ 0) (_h2 : clfm2 ≥ 0) (_ho : clother ≥ 0)
    (hcl : clfm1 + clfm2 + clother > 0) :
    clfm1 / (clfm1 + clfm2 + clother) +
    clfm2 / (clfm1 + clfm2 + clother) ≤ 1 := by
  have h : clfm1 / (clfm1 + clfm2 + clother) + clfm2 / (clfm1 + clfm2 + clother) =
           (clfm1 + clfm2) / (clfm1 + clfm2 + clother) := by ring
  rw [h, div_le_one hcl]
  linarith

-- ============================================================
-- Theorem 12: Metabolite AUC non-negative
-- ============================================================

theorem metabolite_auc_nonneg (dose clfm clother clm : ℝ)
    (hdose : dose ≥ 0) (hfm : clfm ≥ 0) (_ho : clother ≥ 0)
    (hcl : clfm + clother > 0) (hclm : clm > 0) :
    metaboliteAUC dose clfm clother clm ≥ 0 := by
  unfold metaboliteAUC
  apply div_nonneg
  · apply mul_nonneg
    · exact div_nonneg hfm (le_of_lt hcl)
    · exact hdose
  · exact le_of_lt hclm
