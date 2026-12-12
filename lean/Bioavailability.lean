/-
  Experiment 064: Bioavailability & First-Pass Effect

  Formalizes oral drug absorption math:
  - Bioavailability F = fraction reaching systemic circulation
  - First-pass extraction: F = fa × fg × fh
  - Apparent clearance CL/F and apparent volume Vd/F
  - IV vs oral AUC relationship

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Bioavailability: product of absorption, gut wall, and hepatic fractions. -/
noncomputable def bioavailability (fa fg fh : ℝ) : ℝ :=
  fa * fg * fh

/-- Oral AUC from IV AUC and bioavailability. -/
noncomputable def oralAUC (auc_iv f : ℝ) : ℝ :=
  auc_iv * f

/-- Apparent clearance: CL / F. -/
noncomputable def apparentCL (cl f : ℝ) : ℝ :=
  cl / f

/-- Apparent volume: Vd / F. -/
noncomputable def apparentVd (vd f : ℝ) : ℝ :=
  vd / f

/-- Hepatic extraction ratio. -/
noncomputable def extractionRatio (cl qh : ℝ) : ℝ :=
  cl / qh

/-- Hepatic bioavailability from extraction ratio. -/
noncomputable def hepaticF (eh : ℝ) : ℝ :=
  1 - eh

-- ============================================================
-- Theorem 1: Perfect absorption gives F = fh (IV-like)
-- ============================================================

theorem perfect_absorption (fh : ℝ) :
    bioavailability 1 1 fh = fh := by
  unfold bioavailability; ring

-- ============================================================
-- Theorem 2: No first-pass gives F = fa
-- ============================================================

theorem no_first_pass (fa : ℝ) :
    bioavailability fa 1 1 = fa := by
  unfold bioavailability; ring

-- ============================================================
-- Theorem 3: F ≤ 1 when all fractions ≤ 1
-- ============================================================

theorem bioavailability_le_one (fa fg fh : ℝ)
    (hfa : 0 ≤ fa) (hfa1 : fa ≤ 1)
    (hfg : 0 ≤ fg) (hfg1 : fg ≤ 1)
    (hfh : 0 ≤ fh) (hfh1 : fh ≤ 1) :
    bioavailability fa fg fh ≤ 1 := by
  have hfgut := unitInterval.mul_mem (x := fa) (y := fg) ⟨hfa, hfa1⟩ ⟨hfg, hfg1⟩
  exact (unitInterval.mul_mem (y := fh) hfgut ⟨hfh, hfh1⟩).2

-- ============================================================
-- Theorem 4: F ≥ 0 when fractions ≥ 0
-- ============================================================

theorem bioavailability_nonneg (fa fg fh : ℝ)
    (hfa : fa ≥ 0) (hfg : fg ≥ 0) (hfh : fh ≥ 0) :
    bioavailability fa fg fh ≥ 0 := by
  unfold bioavailability; exact mul_nonneg (mul_nonneg hfa hfg) hfh

-- ============================================================
-- Theorem 5: Oral AUC = IV AUC when F = 1
-- ============================================================

theorem iv_equals_oral_at_full_f (auc_iv : ℝ) :
    oralAUC auc_iv 1 = auc_iv := by
  unfold oralAUC; ring

-- ============================================================
-- Theorem 6: CL/F > CL when F < 1
-- ============================================================

theorem apparent_cl_greater (cl f : ℝ) (hcl : cl > 0) (hf : 0 < f) (hf1 : f < 1) :
    apparentCL cl f > cl := by
  unfold apparentCL
  rw [gt_iff_lt, lt_div_iff₀ hf]
  nlinarith

-- ============================================================
-- Theorem 7: Vd/F > Vd when F < 1
-- ============================================================

theorem apparent_vd_greater (vd f : ℝ) (hvd : vd > 0) (hf : 0 < f) (hf1 : f < 1) :
    apparentVd vd f > vd := by
  unfold apparentVd
  rw [gt_iff_lt, lt_div_iff₀ hf]
  nlinarith

-- ============================================================
-- Theorem 8: Hepatic F + extraction = 1
-- ============================================================

theorem fh_plus_eh (eh : ℝ) :
    hepaticF eh + eh = 1 := by
  unfold hepaticF; ring

-- ============================================================
-- Theorem 9: Higher extraction → lower bioavailability
-- ============================================================

theorem higher_extraction_lower_f (eh₁ eh₂ : ℝ) (h : eh₁ < eh₂) :
    hepaticF eh₂ < hepaticF eh₁ := by
  unfold hepaticF; linarith

-- ============================================================
-- Theorem 10: F from AUC ratio
-- ============================================================

theorem f_from_auc (auc_oral auc_iv : ℝ) (hiv : auc_iv ≠ 0) :
    oralAUC auc_iv (auc_oral / auc_iv) = auc_oral := by
  unfold oralAUC; field_simp

-- ============================================================
-- Theorem 11: Apparent CL at F = 1 equals true CL
-- ============================================================

theorem apparent_cl_at_full_f (cl : ℝ) :
    apparentCL cl 1 = cl := by
  unfold apparentCL; simp

-- ============================================================
-- Theorem 12: Reducing any fraction reduces F
-- ============================================================

theorem lower_fa_lower_f (fa₁ fa₂ fg fh : ℝ) (hfg : fg ≥ 0) (hfh : fh ≥ 0)
    (hlt : fa₁ < fa₂) :
    bioavailability fa₁ fg fh ≤ bioavailability fa₂ fg fh := by
  unfold bioavailability; nlinarith [mul_nonneg hfg hfh]

namespace OralIdentifiability

/-- Observing both apparent quantities still admits a second positive triple
with a different admissible bioavailability and different true clearance. -/
theorem apparent_pair_ambiguous {cl vd f : ℝ}
    (hc : 0 < cl) (hv : 0 < vd) (hf : 0 < f) (hmax : f ≤ 1) :
    ∃ c' v' f' : ℝ, 0 < c' ∧ 0 < v' ∧ 0 < f' ∧ f' ≤ 1 ∧ f' ≠ f ∧ c' ≠ cl ∧
      apparentCL c' f' = apparentCL cl f ∧ apparentVd v' f' = apparentVd vd f := by
  refine ⟨(1/2)*cl, (1/2)*vd, (1/2)*f, by positivity, by positivity, by positivity,
    by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact mul_div_mul_left cl f (by norm_num : (1/2 : ℝ) ≠ 0)
  · exact mul_div_mul_left vd f (by norm_num : (1/2 : ℝ) ≠ 0)

/-- Under the common dose-normalized IV reference assumption of oralAUC,
matching oral exposure and both apparent quantities fixes the whole triple. -/
theorem identified_with_reference {iv c₁ c₂ v₁ v₂ f₁ f₂ : ℝ}
    (hi : 0 < iv) (hf : 0 < f₁)
    (ha : oralAUC iv f₁ = oralAUC iv f₂)
    (hc : apparentCL c₁ f₁ = apparentCL c₂ f₂)
    (hv : apparentVd v₁ f₁ = apparentVd v₂ f₂) :
    f₁ = f₂ ∧ c₁ = c₂ ∧ v₁ = v₂ := by
  have eq : f₁ = f₂ := mul_left_cancel₀ hi.ne' ha
  subst f₂
  exact ⟨rfl, (div_left_inj' hf.ne').mp hc, (div_left_inj' hf.ne').mp hv⟩

end OralIdentifiability
