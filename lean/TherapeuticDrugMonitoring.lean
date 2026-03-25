/-
  Experiment 113: Therapeutic Drug Monitoring — Trough-Based & AUC-Guided Dosing

  Formalizes precision dosing mathematics for TDM:
  - Trough concentration formula: Cmin = Css × e^{-k·τ}
  - Trough is always below steady-state concentration
  - AUC calculation: AUC = Dose · F / CL
  - Bayesian posterior as precision-weighted average
  - Dose adjustment via target/observed ratio
  - Therapeutic range bounds
  - Trough monotonicity in dose
  - AUC-guided dose proportionality
  - Precision improvement with additional samples

  Uses exponential decay pharmacokinetics with Real.exp.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Trough concentration: Cmin = Css × exp(-k × τ)
    where Css is steady-state peak, k is elimination rate constant,
    and τ is dosing interval. -/
noncomputable def troughConc (Css k τ : ℝ) : ℝ :=
  Css * exp (-k * τ)

/-- Area under the curve for a single dose interval:
    AUC = Dose × F / CL
    where F is bioavailability and CL is clearance. -/
noncomputable def aucDose (dose F CL : ℝ) : ℝ :=
  dose * F / CL

/-- Bayesian posterior estimate as precision-weighted average
    of prior (population) and observed values.
    posteriorEst = (prior/τ² + observed/σ²) / (1/τ² + 1/σ²) -/
noncomputable def bayesPosterior (prior observed τ σ : ℝ) : ℝ :=
  (prior / τ ^ 2 + observed / σ ^ 2) / (1 / τ ^ 2 + 1 / σ ^ 2)

/-- Posterior precision = 1/τ² + 1/σ² (sum of prior and data precision). -/
noncomputable def posteriorPrec (τ σ : ℝ) : ℝ :=
  1 / τ ^ 2 + 1 / σ ^ 2

/-- Dose adjustment factor = target concentration / observed concentration. -/
noncomputable def doseAdjustFactor (Ctarget Cobserved : ℝ) : ℝ :=
  Ctarget / Cobserved

/-- Adjusted dose = current dose × adjustment factor. -/
noncomputable def adjustedDose (currentDose Ctarget Cobserved : ℝ) : ℝ :=
  currentDose * doseAdjustFactor Ctarget Cobserved

-- ============================================================
-- Theorem 1: Trough concentration is below steady-state peak
-- Cmin < Css when Css > 0, k > 0, τ > 0
-- ============================================================

theorem trough_lt_Css (Css k τ : ℝ) (hCss : Css > 0) (hk : k > 0) (hτ : τ > 0) :
    troughConc Css k τ < Css := by
  unfold troughConc
  have hkτ : -k * τ < 0 := by nlinarith
  have hexp : exp (-k * τ) < 1 := exp_lt_one_of_neg hkτ
  have hexp_pos : exp (-k * τ) > 0 := exp_pos _
  nlinarith

-- ============================================================
-- Theorem 2: Trough concentration is positive
-- ============================================================

theorem trough_pos (Css k τ : ℝ) (hCss : Css > 0) :
    troughConc Css k τ > 0 := by
  unfold troughConc
  exact mul_pos hCss (exp_pos _)

-- ============================================================
-- Theorem 3: AUC is positive when dose, F, CL are positive
-- ============================================================

theorem auc_pos (dose F CL : ℝ) (hd : dose > 0) (hF : F > 0) (hCL : CL > 0) :
    aucDose dose F CL > 0 := by
  unfold aucDose
  exact div_pos (mul_pos hd hF) hCL

-- ============================================================
-- Theorem 4: AUC is proportional to dose (double dose → double AUC)
-- ============================================================

theorem auc_dose_proportional (dose F CL : ℝ) (hCL : CL ≠ 0) (c : ℝ) :
    aucDose (c * dose) F CL = c * aucDose dose F CL := by
  unfold aucDose
  ring

-- ============================================================
-- Theorem 5: Bayesian posterior lies between prior and observed
-- (when both precisions are positive)
-- ============================================================

theorem bayesPosterior_between_min (prior observed τ σ : ℝ)
    (hτ : τ > 0) (hσ : σ > 0) (hle : prior ≤ observed) :
    prior ≤ bayesPosterior prior observed τ σ := by
  unfold bayesPosterior
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hp : 1 / τ ^ 2 > 0 := div_pos one_pos hτ2
  have hd : 1 / σ ^ 2 > 0 := div_pos one_pos hσ2
  have hden : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := add_pos hp hd
  rw [le_div_iff hden]
  have : prior * (1 / τ ^ 2 + 1 / σ ^ 2) = prior / τ ^ 2 + prior / σ ^ 2 := by ring
  rw [this]
  have : prior / σ ^ 2 ≤ observed / σ ^ 2 := by
    exact div_le_div_of_nonneg_right hle (le_of_lt hσ2)
  linarith

-- ============================================================
-- Theorem 6: Bayesian posterior ≤ observed (upper bound)
-- ============================================================

theorem bayesPosterior_between_max (prior observed τ σ : ℝ)
    (hτ : τ > 0) (hσ : σ > 0) (hle : prior ≤ observed) :
    bayesPosterior prior observed τ σ ≤ observed := by
  unfold bayesPosterior
  have hτ2 : τ ^ 2 > 0 := pow_pos hτ 2
  have hσ2 : σ ^ 2 > 0 := pow_pos hσ 2
  have hp : 1 / τ ^ 2 > 0 := div_pos one_pos hτ2
  have hd : 1 / σ ^ 2 > 0 := div_pos one_pos hσ2
  have hden : 1 / τ ^ 2 + 1 / σ ^ 2 > 0 := add_pos hp hd
  rw [div_le_iff hden]
  have : observed * (1 / τ ^ 2 + 1 / σ ^ 2) = observed / τ ^ 2 + observed / σ ^ 2 := by ring
  rw [this]
  have : prior / τ ^ 2 ≤ observed / τ ^ 2 := by
    exact div_le_div_of_nonneg_right hle (le_of_lt hτ2)
  linarith

-- ============================================================
-- Theorem 7: Dose adjustment achieves target (linear PK)
-- Under linear PK, adjustedDose produces Ctarget
-- ============================================================

theorem dose_adjust_achieves_target (currentDose Ctarget Cobserved : ℝ)
    (hCobs : Cobserved > 0) :
    adjustedDose currentDose Ctarget Cobserved / currentDose * Cobserved = Ctarget := by
  unfold adjustedDose doseAdjustFactor
  have hCobs_ne : Cobserved ≠ 0 := ne_of_gt hCobs
  field_simp

-- ============================================================
-- Theorem 8: Trough is monotone increasing in Css (higher Css → higher trough)
-- ============================================================

theorem trough_mono_Css (Css₁ Css₂ k τ : ℝ)
    (h : Css₁ ≤ Css₂) :
    troughConc Css₁ k τ ≤ troughConc Css₂ k τ := by
  unfold troughConc
  have hexp : exp (-k * τ) > 0 := exp_pos _
  exact mul_le_mul_of_nonneg_right h (le_of_lt hexp)

-- ============================================================
-- Theorem 9: Therapeutic range bounds — trough in [Cmin_low, Cmin_high]
-- if Css is in [Css_low, Css_high]
-- ============================================================

theorem therapeutic_range_bounds (Css Css_low Css_high k τ : ℝ)
    (hlo : Css_low ≤ Css) (hhi : Css ≤ Css_high) :
    troughConc Css_low k τ ≤ troughConc Css k τ ∧
    troughConc Css k τ ≤ troughConc Css_high k τ := by
  exact ⟨trough_mono_Css Css_low Css k τ hlo, trough_mono_Css Css Css_high k τ hhi⟩

-- ============================================================
-- Theorem 10: Posterior precision increases with additional data
-- Adding a second observation increases precision
-- ============================================================

theorem precision_increases_with_samples (τ σ₁ σ₂ : ℝ)
    (hτ : τ > 0) (hσ₁ : σ₁ > 0) (hσ₂ : σ₂ > 0) :
    posteriorPrec τ σ₁ < posteriorPrec τ σ₁ + 1 / σ₂ ^ 2 := by
  have hσ₂2 : σ₂ ^ 2 > 0 := pow_pos hσ₂ 2
  linarith [div_pos one_pos hσ₂2]

-- ============================================================
-- Theorem 11: Trough decreases with longer dosing interval
-- exp(-k·τ₂) < exp(-k·τ₁) when τ₂ > τ₁ and k > 0,
-- so trough with longer interval is lower
-- ============================================================

theorem trough_decreases_longer_interval (Css k τ₁ τ₂ : ℝ)
    (hCss : Css > 0) (hk : k > 0) (hτ : τ₁ < τ₂) :
    troughConc Css k τ₂ < troughConc Css k τ₁ := by
  unfold troughConc
  have : -k * τ₂ < -k * τ₁ := by nlinarith
  have hexp : exp (-k * τ₂) < exp (-k * τ₁) := exp_lt_exp.mpr this
  exact mul_lt_mul_of_pos_left hexp hCss

-- ============================================================
-- Theorem 12: AUC-guided dose: to achieve target AUC, dose = AUC_target × CL / F
-- ============================================================

theorem auc_guided_dose (AUC_target F CL : ℝ)
    (hF : F > 0) (hCL : CL > 0) :
    aucDose (AUC_target * CL / F) F CL = AUC_target := by
  unfold aucDose
  have hF_ne : F ≠ 0 := ne_of_gt hF
  have hCL_ne : CL ≠ 0 := ne_of_gt hCL
  field_simp
  ring
