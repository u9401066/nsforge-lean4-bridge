import Mathlib.Tactic

/-!
# Experiment 038: Coagulation & Anticoagulation Model

**Status: ANCILLARY / OUT-OF-SCOPE for World Model core**

Formal verification of anticoagulant pharmacokinetics and coagulation cascade thresholds.

## Scope Note (project team review 2026-03-22)
This module covers simplified coagulation/anticoagulation relationships.
The full Hockin-Mann coagulation cascade model requires 34+ coupled ODEs
(thrombin generation, factor activation, inhibitor dynamics) — investment vs
payoff is poor for our World Model's primary focus (PK/PD of anesthetics +
hemodynamic simulation). These simplified algebraic relationships remain
valid as **guard conditions** (e.g., "ACT must be > 400 for CPB") but do
NOT constitute a mechanistic coagulation model.

## Clinical Context
- Heparin: anti-Xa activity, monitored by ACT (Activated Clotting Time)
- ACT must be >400s for cardiopulmonary bypass (CPB), >200s for ECMO
- Protamine reverses heparin: 1mg protamine per 100U heparin
- Coagulation cascade: factor activity must be >30% for hemostasis
- Dilutional coagulopathy: massive transfusion dilutes factors
- Warfarin: INR target 2-3

## Model
  ACT(heparin) = ACT_baseline + k × [heparin]
  factor_activity_after_dilution = initial × (blood_remaining/total_volume)
  protamine_dose = heparin_dose / 100
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- ACT as function of heparin concentration -/
noncomputable def actFromHeparin (ACT₀ k hepConc : ℝ) : ℝ :=
  ACT₀ + k * hepConc

/-- Factor activity after hemodilution -/
noncomputable def factorAfterDilution (initial bloodVol totalVol : ℝ) : ℝ :=
  initial * (bloodVol / totalVol)

/-- Protamine dose to reverse heparin (1:100 ratio) -/
noncomputable def protamineDose (heparinUnits : ℝ) : ℝ :=
  heparinUnits / 100

/-- INR as function of warfarin effect (simplified inverse of factor activity) -/
noncomputable def inrFromFactor (factorActivity : ℝ) : ℝ :=
  1 / factorActivity

-- ============================================================
-- Theorem 1: More heparin → higher ACT
-- ============================================================

theorem more_heparin_higher_act (ACT₀ k h₁ h₂ : ℝ)
    (hk : k > 0) (h : h₁ < h₂) :
    actFromHeparin ACT₀ k h₁ < actFromHeparin ACT₀ k h₂ := by
  unfold actFromHeparin
  linarith [mul_lt_mul_of_pos_left h hk]

-- ============================================================
-- Theorem 2: No heparin → baseline ACT
-- ============================================================

theorem no_heparin_baseline (ACT₀ k : ℝ) :
    actFromHeparin ACT₀ k 0 = ACT₀ := by
  unfold actFromHeparin; ring

-- ============================================================
-- Theorem 3: Dilution reduces factor activity
-- ============================================================

theorem dilution_reduces_factor (initial bloodVol addedVol : ℝ)
    (hI : initial > 0) (hB : bloodVol > 0) (hA : addedVol > 0) :
    factorAfterDilution initial bloodVol (bloodVol + addedVol) < initial := by
  unfold factorAfterDilution
  have htot : bloodVol + addedVol > 0 := by linarith
  have hfrac : bloodVol / (bloodVol + addedVol) < 1 := by
    rw [div_lt_one htot]; linarith
  calc initial * (bloodVol / (bloodVol + addedVol))
      < initial * 1 := by exact mul_lt_mul_of_pos_left hfrac hI
    _ = initial := mul_one initial

-- ============================================================
-- Theorem 4: No dilution → full factor activity
-- ============================================================

theorem no_dilution_full_factor (initial vol : ℝ) (hV : vol ≠ 0) :
    factorAfterDilution initial vol vol = initial := by
  unfold factorAfterDilution
  rw [div_self hV, mul_one]

-- ============================================================
-- Theorem 5: Protamine dose proportional to heparin
-- ============================================================

theorem more_heparin_more_protamine (h₁ h₂ : ℝ) (h : h₁ < h₂) :
    protamineDose h₁ < protamineDose h₂ := by
  unfold protamineDose
  exact div_lt_div_of_pos_right h (by norm_num : (100:ℝ) > 0)

-- ============================================================
-- Theorem 6: Zero heparin → zero protamine
-- ============================================================

theorem zero_heparin_zero_protamine :
    protamineDose 0 = 0 := by
  unfold protamineDose; simp

-- ============================================================
-- Theorem 7: Factor dilution is always positive (if initial > 0)
-- ============================================================

theorem factor_dilution_pos (initial bloodVol totalVol : ℝ)
    (hI : initial > 0) (hB : bloodVol > 0) (hT : totalVol > 0) :
    factorAfterDilution initial bloodVol totalVol > 0 := by
  unfold factorAfterDilution
  exact mul_pos hI (div_pos hB hT)

-- ============================================================
-- Theorem 8: Lower factor activity → higher INR
-- ============================================================

theorem lower_factor_higher_inr (f₁ f₂ : ℝ)
    (hf1 : f₁ > 0) (hf2 : f₂ > 0) (h : f₁ < f₂) :
    inrFromFactor f₁ > inrFromFactor f₂ := by
  unfold inrFromFactor
  exact div_lt_div_of_pos_left one_pos hf1 h

-- ============================================================
-- Theorem 9: ACT is linear in heparin concentration
-- ============================================================

theorem act_linear_sum (ACT₀ k h₁ h₂ : ℝ) :
    actFromHeparin ACT₀ k (h₁ + h₂) =
    actFromHeparin ACT₀ k h₁ + k * h₂ := by
  unfold actFromHeparin; ring

-- ============================================================
-- Theorem 10: Sequential dilutions compose multiplicatively
-- ============================================================

theorem sequential_dilution (initial r₁ r₂ totalVol : ℝ) (hT : totalVol ≠ 0) :
    factorAfterDilution (factorAfterDilution initial r₁ totalVol) r₂ totalVol =
    initial * (r₁ / totalVol) * (r₂ / totalVol) := by
  unfold factorAfterDilution
  ring
