import Mathlib.Tactic

/-!
# Experiment 112: Drug-Disease Interaction — Hepatic Impairment

Formal verification of hepatic impairment effects on pharmacokinetics.

## Clinical Context
- Liver disease (cirrhosis) impairs drug clearance via reduced metabolic capacity
- Child-Pugh score (5–15) classifies hepatic impairment severity:
  - A (5–6): mild, B (7–9): moderate, C (10–15): severe
- Hepatic CL decreases with increasing Child-Pugh score
- Ascites (fluid accumulation) expands Vd for hydrophilic drugs
- Combined CL↓ + Vd↑ → half-life ↑ → prolonged drug effect
- Dose adjustment proportional to CL ratio (impaired/normal)
- AUC increases inversely with CL reduction

## Model
  CL_impaired = CL_normal × impairment_factor(score)
  where impairment_factor ∈ (0, 1], monotonically decreasing with score
  Vd_ascites = Vd_baseline + ascites_volume
  t½ = ln(2) × Vd / CL
  AUC = Dose / CL
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Hepatic impairment parameters -/
structure HepaticImpairmentParams where
  CL_normal : ℝ      -- Normal hepatic clearance
  Vd_baseline : ℝ     -- Baseline volume of distribution
  hCL : CL_normal > 0
  hVd : Vd_baseline > 0

/-- Impairment factor: fraction of normal CL retained at a given severity.
    factor ∈ (0, 1] where 1 = normal liver, lower = more impaired -/
structure ImpairmentFactor where
  factor : ℝ
  hpos : factor > 0
  hle : factor ≤ 1

/-- Impaired clearance -/
noncomputable def impairedCL (p : HepaticImpairmentParams) (f : ImpairmentFactor) : ℝ :=
  p.CL_normal * f.factor

/-- Ascites-expanded volume of distribution -/
noncomputable def ascitesVd (p : HepaticImpairmentParams) (ascites_vol : ℝ) : ℝ :=
  p.Vd_baseline + ascites_vol

/-- Half-life (proportional model: t½ ∝ Vd / CL) -/
noncomputable def halfLife (Vd CL : ℝ) : ℝ :=
  Vd / CL

/-- AUC for a single dose: AUC = Dose / CL -/
noncomputable def auc (dose CL : ℝ) : ℝ :=
  dose / CL

/-- Dose adjustment factor: ratio of impaired CL to normal CL -/
noncomputable def doseAdjustment (f : ImpairmentFactor) : ℝ :=
  f.factor

-- ============================================================
-- Theorem 1: Normal liver retains full clearance
-- ============================================================

theorem normal_liver_full_CL (p : HepaticImpairmentParams) :
    impairedCL p ⟨1, one_pos, le_refl 1⟩ = p.CL_normal := by
  unfold impairedCL
  ring

-- ============================================================
-- Theorem 2: Impaired CL is positive
-- ============================================================

theorem impairedCL_pos (p : HepaticImpairmentParams) (f : ImpairmentFactor) :
    impairedCL p f > 0 := by
  unfold impairedCL
  exact mul_pos p.hCL f.hpos

-- ============================================================
-- Theorem 3: Impaired CL ≤ normal CL (CL floor)
-- ============================================================

theorem impairedCL_le_normal (p : HepaticImpairmentParams) (f : ImpairmentFactor) :
    impairedCL p f ≤ p.CL_normal := by
  unfold impairedCL
  have h : p.CL_normal * f.factor ≤ p.CL_normal * 1 :=
    mul_le_mul_of_nonneg_left f.hle (le_of_lt p.hCL)
  linarith

-- ============================================================
-- Theorem 4: More severe impairment → lower CL (monotonicity)
-- ============================================================

theorem impairedCL_monotone (p : HepaticImpairmentParams)
    (f₁ f₂ : ImpairmentFactor) (h : f₁.factor < f₂.factor) :
    impairedCL p f₁ < impairedCL p f₂ := by
  unfold impairedCL
  exact mul_lt_mul_of_pos_left h p.hCL

-- ============================================================
-- Theorem 5: Ascites expands Vd beyond baseline
-- ============================================================

theorem ascites_Vd_gt_baseline (p : HepaticImpairmentParams)
    (ascites_vol : ℝ) (hasc : ascites_vol > 0) :
    ascitesVd p ascites_vol > p.Vd_baseline := by
  unfold ascitesVd
  linarith

-- ============================================================
-- Theorem 6: Half-life increases when CL decreases (same Vd)
-- ============================================================

theorem halfLife_increases_with_lower_CL (Vd CL₁ CL₂ : ℝ)
    (hVd : Vd > 0) (hCL₁ : CL₁ > 0) (_hCL₂ : CL₂ > 0)
    (h : CL₁ < CL₂) :
    halfLife Vd CL₁ > halfLife Vd CL₂ := by
  unfold halfLife
  exact div_lt_div_of_pos_left hVd hCL₁ h

-- ============================================================
-- Theorem 7: Half-life increases when Vd increases (same CL)
-- ============================================================

theorem halfLife_increases_with_higher_Vd (Vd₁ Vd₂ CL : ℝ)
    (hCL : CL > 0) (h : Vd₁ < Vd₂) :
    halfLife Vd₁ CL < halfLife Vd₂ CL := by
  unfold halfLife
  exact div_lt_div_of_pos_right h hCL

-- ============================================================
-- Theorem 8: AUC increases inversely with CL
-- ============================================================

theorem auc_increases_with_lower_CL (dose CL₁ CL₂ : ℝ)
    (hdose : dose > 0) (hCL₁ : CL₁ > 0) (_hCL₂ : CL₂ > 0)
    (h : CL₁ < CL₂) :
    auc dose CL₁ > auc dose CL₂ := by
  unfold auc
  exact div_lt_div_of_pos_left hdose hCL₁ h

-- ============================================================
-- Theorem 9: Dose adjustment factor ≤ 1
-- ============================================================

theorem doseAdjustment_le_one (f : ImpairmentFactor) :
    doseAdjustment f ≤ 1 := by
  unfold doseAdjustment
  exact f.hle

-- ============================================================
-- Theorem 10: Combined CL↓ + Vd↑ → half-life increases
-- ============================================================

theorem combined_impairment_halflife (p : HepaticImpairmentParams)
    (f : ImpairmentFactor) (ascites_vol : ℝ)
    (hasc : ascites_vol > 0) (hf : f.factor < 1) :
    halfLife (ascitesVd p ascites_vol) (impairedCL p f) >
    halfLife p.Vd_baseline p.CL_normal := by
  unfold halfLife ascitesVd impairedCL
  have hCL_imp : p.CL_normal * f.factor > 0 := mul_pos p.hCL f.hpos
  have hCL_imp_lt : p.CL_normal * f.factor < p.CL_normal := by
    have : p.CL_normal * f.factor < p.CL_normal * 1 :=
      mul_lt_mul_of_pos_left hf p.hCL
    linarith
  -- Need: Vd_baseline / CL_normal < (Vd_baseline + ascites_vol) / (CL_normal * factor)
  rw [gt_iff_lt]
  apply div_lt_div_of_pos_left p.hVd hCL_imp hCL_imp_lt |>.trans_le
  apply div_le_div_of_nonneg_right _ (le_of_lt hCL_imp)
  linarith

-- ============================================================
-- Theorem 11: AUC doubles when CL halves
-- ============================================================

theorem auc_doubles_when_CL_halves (dose CL : ℝ)
    (_hdose : dose > 0) (hCL : CL > 0) :
    auc dose (CL / 2) = 2 * auc dose CL := by
  unfold auc
  have hCL_ne : CL ≠ 0 := ne_of_gt hCL
  field_simp

-- ============================================================
-- Theorem 12: Dose adjustment is the impairment factor
-- ============================================================

theorem dose_adjustment_equals_factor (p : HepaticImpairmentParams)
    (f : ImpairmentFactor) :
    impairedCL p f / p.CL_normal = f.factor := by
  unfold impairedCL
  rw [mul_div_cancel_left₀]
  exact ne_of_gt p.hCL
