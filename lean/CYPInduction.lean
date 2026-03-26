/-
  CYPInduction.lean — Drug Interactions: CYP Enzyme Induction

  Formalizes the pharmacokinetic consequences of cytochrome P450 (CYP)
  enzyme induction — the upregulation of enzyme expression by xenobiotics,
  leading to increased drug metabolism and decreased exposure.

  Key concepts:
  - Enzyme turnover: steady-state enzyme level = ksyn / kdeg
  - Emax induction model: fold-induction = 1 + Emax × [I] / (EC50 + [I])
  - Induced enzyme level: E_ss_new = ksyn × (1 + Emax × [I]/(EC50 + [I])) / kdeg
  - Time-course of induction: E(t) = E_ss_new − (E_ss_new − E0) × exp(−kdeg × t)
  - AUC ratio under induction: AUC_ind / AUC_0 = 1 / fold_induction (for fm = 1)
  - Fraction metabolized (fm) modulates induction magnitude
  - Autoinduction: drug induces its own metabolism (e.g., carbamazepine)
  - Recovery after inducer withdrawal governed by kdeg (t½ = ln2/kdeg)

  Clinical relevance:
  - Rifampicin is the prototypical strong CYP3A4 inducer (Emax ~16-fold)
  - Carbamazepine autoinduction: t½ decreases from ~36h to ~16h over 2-4 weeks
  - Enzyme half-life governs onset/offset: CYP3A4 t½ ~ 36h, CYP1A2 t½ ~ 39h
  - FDA classifies inducers: strong (≥80% ↓AUC), moderate (50-80%), weak (20-50%)

  References:
  - FDA Guidance: Clinical DDI Studies (2020)
  - Rowland & Tozer, Clinical Pharmacokinetics (5th ed.), Ch. 17
  - Lin, Drug Metab Rev 2006;38:651-690
  - Fahmi et al., Drug Metab Dispos 2008;36:1698-1708
-/
import Mathlib

-- ============================================================
-- Section 1: Enzyme Turnover and Induction Definitions
-- ============================================================

/-- Basal enzyme level at steady state: E0 = ksyn / kdeg
    where ksyn = zero-order synthesis rate, kdeg = first-order degradation rate. -/
noncomputable def basalEnzyme (ksyn kdeg : ℝ) : ℝ :=
  ksyn / kdeg

/-- Emax induction fold-factor: fold = 1 + Emax × [I] / (EC50 + [I])
    Models the magnitude of enzyme upregulation by inducer concentration [I].
    Emax = maximum fold-induction above baseline, EC50 = concentration for half-max induction. -/
noncomputable def inductionFold (Emax I EC50 : ℝ) : ℝ :=
  1 + Emax * I / (EC50 + I)

/-- Induced enzyme synthesis rate: ksyn_ind = ksyn × (1 + Emax × [I]/(EC50 + [I]))
    Enzyme induction increases the transcription/translation rate. -/
noncomputable def inducedSynthRate (ksyn Emax I EC50 : ℝ) : ℝ :=
  ksyn * inductionFold Emax I EC50

/-- New steady-state enzyme level under induction:
    E_ss_new = ksyn × fold / kdeg = E0 × fold -/
noncomputable def inducedEnzyme (ksyn kdeg Emax I EC50 : ℝ) : ℝ :=
  inducedSynthRate ksyn Emax I EC50 / kdeg

/-- AUC ratio under induction (when fraction metabolized fm = 1):
    AUC_ind / AUC_0 = 1 / fold_induction
    More enzyme → faster clearance → lower AUC. -/
noncomputable def aucRatioInduction (Emax I EC50 : ℝ) : ℝ :=
  1 / inductionFold Emax I EC50

/-- AUC ratio under induction with fraction metabolized:
    AUC_ratio = 1 / (fm × fold + (1 − fm))
    Only the fm-fraction is affected by induction. -/
noncomputable def aucRatioInductionFm (fm Emax I EC50 : ℝ) : ℝ :=
  1 / (fm * inductionFold Emax I EC50 + (1 - fm))

/-- Autoinduction clearance: CL(t) depends on enzyme level which increases
    as the drug itself induces CYP enzymes.
    CL_auto(t) = CL0 × E(t)/E0 = CL0 × fold(C(t))
    At steady state with constant concentration C_ss: -/
noncomputable def autoinductionCL (CL0 Emax C EC50 : ℝ) : ℝ :=
  CL0 * inductionFold Emax C EC50

/-- Enzyme half-life from degradation rate constant: t½ = ln2 / kdeg -/
noncomputable def enzymeHalfLife (kdeg : ℝ) : ℝ :=
  Real.log 2 / kdeg

-- ============================================================
-- Theorem 1: No inducer → fold-induction = 1 (no effect)
-- ============================================================

/-- Without inducer ([I] = 0), fold-induction is 1 — no change in enzyme. -/
theorem inductionFold_no_inducer (Emax EC50 : ℝ) (_hEC50 : EC50 ≠ 0) :
    inductionFold Emax 0 EC50 = 1 := by
  unfold inductionFold
  simp

-- ============================================================
-- Theorem 2: Fold-induction is always ≥ 1 for positive parameters
-- ============================================================

/-- Fold-induction ≥ 1 when Emax ≥ 0, I ≥ 0, EC50 > 0. -/
theorem inductionFold_ge_one (Emax I EC50 : ℝ)
    (hEmax : Emax ≥ 0) (hI : I ≥ 0) (hEC50 : EC50 > 0) :
    inductionFold Emax I EC50 ≥ 1 := by
  unfold inductionFold
  have hden : EC50 + I > 0 := by linarith
  have hfrac : Emax * I / (EC50 + I) ≥ 0 := by
    apply div_nonneg
    · exact mul_nonneg hEmax hI
    · linarith
  linarith

-- ============================================================
-- Theorem 3: Maximum induction at saturating inducer concentration
--   As [I] → ∞, fold → 1 + Emax. At [I] = EC50, fold = 1 + Emax/2.
-- ============================================================

/-- At [I] = EC50, fold-induction = 1 + Emax/2 (half-maximal induction). -/
theorem inductionFold_at_EC50 (Emax EC50 : ℝ) (hEC50 : EC50 > 0) :
    inductionFold Emax EC50 EC50 = 1 + Emax / 2 := by
  unfold inductionFold
  have hne : EC50 + EC50 ≠ 0 := by linarith
  field_simp
  ring

-- ============================================================
-- Theorem 4: Induced enzyme = basal enzyme × fold
-- ============================================================

/-- Induced steady-state enzyme level equals basal level times fold-induction. -/
theorem inducedEnzyme_eq_basal_times_fold (ksyn kdeg Emax I EC50 : ℝ)
    (hkdeg : kdeg ≠ 0) :
    inducedEnzyme ksyn kdeg Emax I EC50 =
    basalEnzyme ksyn kdeg * inductionFold Emax I EC50 := by
  unfold inducedEnzyme inducedSynthRate basalEnzyme inductionFold
  field_simp

-- ============================================================
-- Theorem 5: No inducer → induced enzyme = basal enzyme
-- ============================================================

/-- Without inducer, induced enzyme level equals basal level. -/
theorem inducedEnzyme_no_inducer (ksyn kdeg Emax EC50 : ℝ)
    (hkdeg : kdeg ≠ 0) (hEC50 : EC50 ≠ 0) :
    inducedEnzyme ksyn kdeg Emax 0 EC50 = basalEnzyme ksyn kdeg := by
  rw [inducedEnzyme_eq_basal_times_fold _ _ _ _ _ hkdeg]
  rw [inductionFold_no_inducer _ _ hEC50]
  ring

-- ============================================================
-- Theorem 6: AUC ratio ≤ 1 under induction (exposure decreases)
-- ============================================================

/-- AUC ratio ≤ 1 when fold ≥ 1, i.e., induction decreases drug exposure. -/
theorem aucRatio_le_one (Emax I EC50 : ℝ)
    (hEmax : Emax ≥ 0) (hI : I ≥ 0) (hEC50 : EC50 > 0) :
    aucRatioInduction Emax I EC50 ≤ 1 := by
  unfold aucRatioInduction
  have hfold := inductionFold_ge_one Emax I EC50 hEmax hI hEC50
  rw [div_le_one (by linarith : inductionFold Emax I EC50 > 0)]
  exact hfold

-- ============================================================
-- Theorem 7: No inducer → AUC ratio = 1
-- ============================================================

/-- Without inducer, AUC ratio is 1 (no change). -/
theorem aucRatio_no_inducer (Emax EC50 : ℝ) (hEC50 : EC50 ≠ 0) :
    aucRatioInduction Emax 0 EC50 = 1 := by
  unfold aucRatioInduction
  rw [inductionFold_no_inducer _ _ hEC50]
  simp

-- ============================================================
-- Theorem 8: AUC ratio with fm: when fm = 1, reduces to simple ratio
-- ============================================================

/-- When fm = 1, the fm-adjusted AUC ratio equals the simple AUC ratio. -/
theorem aucRatioFm_at_fm_one (Emax I EC50 : ℝ) :
    aucRatioInductionFm 1 Emax I EC50 = aucRatioInduction Emax I EC50 := by
  unfold aucRatioInductionFm aucRatioInduction
  ring_nf

-- ============================================================
-- Theorem 9: AUC ratio with fm = 0 → ratio = 1 (drug not metabolized by induced CYP)
-- ============================================================

/-- When fm = 0, induction has no effect — AUC ratio = 1. -/
theorem aucRatioFm_at_fm_zero (Emax I EC50 : ℝ) :
    aucRatioInductionFm 0 Emax I EC50 = 1 := by
  unfold aucRatioInductionFm
  simp

-- ============================================================
-- Theorem 10: Autoinduction clearance ≥ basal clearance
-- ============================================================

/-- Autoinduction increases clearance: CL_auto ≥ CL0 for non-negative parameters. -/
theorem autoinductionCL_ge_basal (CL0 Emax C EC50 : ℝ)
    (hCL0 : CL0 ≥ 0) (hEmax : Emax ≥ 0) (hC : C ≥ 0) (hEC50 : EC50 > 0) :
    autoinductionCL CL0 Emax C EC50 ≥ CL0 := by
  unfold autoinductionCL
  have hfold := inductionFold_ge_one Emax C EC50 hEmax hC hEC50
  nlinarith [mul_le_mul_of_nonneg_left hfold hCL0]

-- ============================================================
-- Theorem 11: Autoinduction clearance without drug = basal clearance
-- ============================================================

/-- Without drug present (C = 0), autoinduction clearance equals basal clearance. -/
theorem autoinductionCL_no_drug (CL0 Emax EC50 : ℝ) (hEC50 : EC50 ≠ 0) :
    autoinductionCL CL0 Emax 0 EC50 = CL0 := by
  unfold autoinductionCL
  rw [inductionFold_no_inducer _ _ hEC50]
  ring

-- ============================================================
-- Theorem 12: Enzyme half-life is positive when kdeg > 0
-- ============================================================

/-- Enzyme half-life is positive when kdeg > 0. -/
theorem enzymeHalfLife_pos (kdeg : ℝ) (hkdeg : kdeg > 0) :
    enzymeHalfLife kdeg > 0 := by
  unfold enzymeHalfLife
  apply div_pos
  · exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · exact hkdeg
