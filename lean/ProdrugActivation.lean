/-
  Experiment 101: Prodrug Activation Kinetics

  Formalizes the pharmacokinetics of prodrug activation:
  - Sequential metabolism: prodrug → active metabolite → inactive
  - Activation ratio and fraction converted
  - Parent-metabolite AUC relationship
  - First-pass activation (presystemic conversion)
  - Bioavailability of the active form

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Fraction of prodrug converted to active metabolite (0 ≤ fm ≤ 1). -/
noncomputable def activationFraction (CLact CLtotal : ℝ) : ℝ :=
  CLact / CLtotal

/-- AUC of metabolite from parent AUC, dose fraction, and metabolite clearance.
    AUC_m = fm × Dose / CL_m  or equivalently  AUC_m = fm × AUC_parent × CL_parent / CL_m -/
noncomputable def metaboliteAUC (fm auc_parent cl_parent cl_m : ℝ) : ℝ :=
  fm * auc_parent * cl_parent / cl_m

/-- Activation ratio: AUC_metabolite / AUC_parent. -/
noncomputable def activationRatio (auc_m auc_parent : ℝ) : ℝ :=
  auc_m / auc_parent

/-- Bioavailability of active form from oral prodrug:
    F_active = F_abs × (E_activation + F_gut × fh × fm)
    Simplified: fraction absorbed × activation fraction × hepatic escape of active form. -/
noncomputable def activeFormF (f_abs fm fh_active : ℝ) : ℝ :=
  f_abs * fm * fh_active

/-- First-pass activation fraction: how much prodrug converts during first pass. -/
noncomputable def firstPassActivation (e_h fm : ℝ) : ℝ :=
  e_h * fm

/-- Total systemic active metabolite from presystemic + systemic pathways.
    M_total = Dose × (E_fp × fm + F_parent × fm_sys) -/
noncomputable def totalActiveExposure (dose e_fp fm_fp f_parent fm_sys : ℝ) : ℝ :=
  dose * (e_fp * fm_fp + f_parent * fm_sys)

/-- Sequential elimination: active metabolite → inactive.
    Rate of inactivation clearance. -/
noncomputable def inactivationRate (cl_inact conc : ℝ) : ℝ :=
  cl_inact * conc

/-- Steady-state metabolite-to-parent ratio at constant infusion.
    Css_m / Css_parent = fm × CL_parent / CL_m -/
noncomputable def ssMetaboliteRatio (fm cl_parent cl_m : ℝ) : ℝ :=
  fm * cl_parent / cl_m

-- ============================================================
-- Theorem 1: Activation fraction ≤ 1 when CLact ≤ CLtotal
-- ============================================================

theorem activation_fraction_le_one (CLact CLtotal : ℝ)
    (_hact : 0 ≤ CLact) (htot : 0 < CLtotal) (hle : CLact ≤ CLtotal) :
    activationFraction CLact CLtotal ≤ 1 := by
  unfold activationFraction
  rw [div_le_one htot]
  exact hle

-- ============================================================
-- Theorem 2: Activation fraction ≥ 0
-- ============================================================

theorem activation_fraction_nonneg (CLact CLtotal : ℝ)
    (hact : 0 ≤ CLact) (htot : 0 < CLtotal) :
    activationFraction CLact CLtotal ≥ 0 := by
  unfold activationFraction
  exact div_nonneg hact (le_of_lt htot)

-- ============================================================
-- Theorem 3: Metabolite AUC = 0 when fm = 0 (no activation)
-- ============================================================

theorem no_activation_no_metabolite (auc_p cl_p cl_m : ℝ) :
    metaboliteAUC 0 auc_p cl_p cl_m = 0 := by
  unfold metaboliteAUC; ring

-- ============================================================
-- Theorem 4: Higher activation fraction → higher metabolite AUC
-- ============================================================

theorem higher_fm_higher_auc (fm₁ fm₂ auc_p cl_p cl_m : ℝ)
    (hauc : auc_p ≥ 0) (hclp : cl_p ≥ 0) (hclm : cl_m > 0)
    (hlt : fm₁ < fm₂) :
    metaboliteAUC fm₁ auc_p cl_p cl_m ≤ metaboliteAUC fm₂ auc_p cl_p cl_m := by
  unfold metaboliteAUC
  apply div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hauc hclp]) (le_of_lt hclm)

-- ============================================================
-- Theorem 5: Activation ratio = fm × CL_parent / CL_m
-- ============================================================

theorem activation_ratio_formula (fm auc_p cl_p cl_m : ℝ)
    (hauc : auc_p ≠ 0) (hclm : cl_m ≠ 0) :
    activationRatio (metaboliteAUC fm auc_p cl_p cl_m) auc_p = fm * cl_p / cl_m := by
  unfold activationRatio metaboliteAUC
  field_simp

-- ============================================================
-- Theorem 6: Active form bioavailability ≤ absorption fraction
-- ============================================================

theorem active_f_le_absorption (f_abs fm fh : ℝ)
    (habs : 0 ≤ f_abs) (_habs1 : f_abs ≤ 1)
    (_hfm : 0 ≤ fm) (hfm1 : fm ≤ 1)
    (hfh : 0 ≤ fh) (hfh1 : fh ≤ 1) :
    activeFormF f_abs fm fh ≤ f_abs := by
  unfold activeFormF
  have h1 : fm * fh ≤ 1 := by nlinarith [mul_le_of_le_one_right hfh hfm1]
  nlinarith [mul_nonneg habs (mul_nonneg (by linarith : (0 : ℝ) ≤ fm) hfh)]

-- ============================================================
-- Theorem 7: Perfect activation (fm=1) and no hepatic loss gives F_active = F_abs
-- ============================================================

theorem perfect_activation (f_abs : ℝ) :
    activeFormF f_abs 1 1 = f_abs := by
  unfold activeFormF; ring

-- ============================================================
-- Theorem 8: First-pass activation is zero when extraction is zero
-- ============================================================

theorem no_extraction_no_fp_activation (fm : ℝ) :
    firstPassActivation 0 fm = 0 := by
  unfold firstPassActivation; ring

-- ============================================================
-- Theorem 9: Higher hepatic extraction → more first-pass activation
-- ============================================================

theorem higher_extraction_more_activation (e₁ e₂ fm : ℝ)
    (hfm : fm ≥ 0) (hlt : e₁ < e₂) :
    firstPassActivation e₁ fm ≤ firstPassActivation e₂ fm := by
  unfold firstPassActivation; nlinarith

-- ============================================================
-- Theorem 10: Steady-state metabolite ratio scales linearly with fm
-- ============================================================

theorem ss_ratio_linear (fm₁ fm₂ cl_p cl_m : ℝ)
    (hclp : cl_p ≥ 0) (hclm : cl_m > 0) (hfm : fm₁ < fm₂) :
    ssMetaboliteRatio fm₁ cl_p cl_m ≤ ssMetaboliteRatio fm₂ cl_p cl_m := by
  unfold ssMetaboliteRatio
  apply div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hclm)

-- ============================================================
-- Theorem 11: Inactivation rate is zero at zero concentration
-- ============================================================

theorem inactivation_zero_at_zero_conc (cl_inact : ℝ) :
    inactivationRate cl_inact 0 = 0 := by
  unfold inactivationRate; ring

-- ============================================================
-- Theorem 12: Total active exposure is additive (presystemic + systemic)
-- ============================================================

theorem total_exposure_additive (dose e_fp fm_fp f_parent fm_sys : ℝ) :
    totalActiveExposure dose e_fp fm_fp f_parent fm_sys =
    dose * e_fp * fm_fp + dose * f_parent * fm_sys := by
  unfold totalActiveExposure; ring
