import Mathlib.Tactic

/-!
# Experiment 026: Target-Controlled Infusion (TCI) Algorithm

Formal verification of the TCI control algorithm properties.

## Clinical Context
- TCI pump adjusts infusion rate to maintain target plasma/effect-site concentration
- Plasma-targeting (Marsh): simpler, faster onset, overshoot at effect site
- Effect-site targeting (Schnider/Eleveld): initial bolus spike then settles
- The pump recalculates every 10s based on PK model predictions

## Key Properties
- Positive target → positive infusion rate
- Higher target → higher rate
- Rate = 0 when predicted = target (steady state)
- Decreasing target → rate = 0 (wait for redistribution)
- Rate is bounded (safety limit)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- TCI system state -/
structure TCIState where
  C_target : ℝ    -- Target concentration (μg/mL)
  C_predicted : ℝ  -- Model-predicted concentration
  CL : ℝ          -- Total clearance (L/min)
  V1 : ℝ          -- Central volume (L)
  hCL : CL > 0
  hV1 : V1 > 0

/-- Basic TCI rate: compensate for elimination + correct the gap -/
noncomputable def tciRate (s : TCIState) (kGain : ℝ) : ℝ :=
  s.CL * s.C_target + kGain * s.V1 * (s.C_target - s.C_predicted)

/-- Clamped TCI rate (no negative infusion, bounded above) -/
noncomputable def clampedRate (rate maxRate : ℝ) : ℝ :=
  max 0 (min rate maxRate)

/-- Bolus dose to instantly reach target from zero -/
noncomputable def bolusDose (V1 C_target : ℝ) : ℝ := V1 * C_target

/-- Time to effect-site equilibration (simplified) -/
noncomputable def tPeakEffect (ke0 : ℝ) : ℝ := 1 / ke0

-- ============================================================
-- Theorem 1: At steady state (predicted = target), rate = maintenance
-- ============================================================

theorem steady_state_maintenance (s : TCIState) (kGain : ℝ)
    (hSS : s.C_predicted = s.C_target) :
    tciRate s kGain = s.CL * s.C_target := by
  unfold tciRate
  rw [hSS, sub_self]
  ring

-- ============================================================
-- Theorem 2: Higher target → higher rate (at same predicted)
-- ============================================================

theorem higher_target_higher_rate (CL V1 C_pred t₁ t₂ kGain : ℝ)
    (hCL : CL > 0) (hV1 : V1 > 0) (hk : kGain > 0) (ht : t₁ < t₂) :
    CL * t₁ + kGain * V1 * (t₁ - C_pred) < CL * t₂ + kGain * V1 * (t₂ - C_pred) := by
  nlinarith [mul_pos hk hV1]

-- ============================================================
-- Theorem 3: Bolus dose is proportional to V1
-- ============================================================

theorem bolus_proportional_V1 (V1₁ V1₂ C_target : ℝ)
    (hC : C_target > 0) (hV : V1₁ < V1₂) :
    bolusDose V1₁ C_target < bolusDose V1₂ C_target := by
  unfold bolusDose
  exact mul_lt_mul_of_pos_right hV hC

-- ============================================================
-- Theorem 4: Bolus dose is proportional to target
-- ============================================================

theorem bolus_proportional_target (V1 t₁ t₂ : ℝ)
    (hV : V1 > 0) (ht : t₁ < t₂) :
    bolusDose V1 t₁ < bolusDose V1 t₂ := by
  unfold bolusDose
  exact mul_lt_mul_of_pos_left ht hV

-- ============================================================
-- Theorem 5: Zero target → zero maintenance rate
-- ============================================================

theorem zero_target_zero_rate (s : TCIState) (kGain : ℝ)
    (hT : s.C_target = 0) :
    tciRate s kGain = -(kGain * s.V1 * s.C_predicted) := by
  unfold tciRate
  rw [hT, mul_zero, zero_sub, zero_add, mul_neg, mul_assoc]

-- ============================================================
-- Theorem 6: Clamped rate is non-negative
-- ============================================================

theorem clamped_nonneg (rate maxRate : ℝ) :
    clampedRate rate maxRate ≥ 0 := by
  unfold clampedRate
  exact le_max_left 0 _

-- ============================================================
-- Theorem 7: Clamped rate ≤ max rate
-- ============================================================

theorem clamped_le_max (rate maxRate : ℝ) (hMax : maxRate ≥ 0) :
    clampedRate rate maxRate ≤ maxRate := by
  unfold clampedRate
  exact max_le hMax (min_le_right _ _)

-- ============================================================
-- Theorem 8: Bolus dose positive for positive target and volume
-- ============================================================

theorem bolus_pos (V1 C_target : ℝ) (hV : V1 > 0) (hC : C_target > 0) :
    bolusDose V1 C_target > 0 := by
  unfold bolusDose
  exact mul_pos hV hC

-- ============================================================
-- Theorem 9: When predicted > target, correction term is negative
-- ============================================================

theorem overshoot_negative_correction (s : TCIState) (kGain : ℝ)
    (hk : kGain > 0) (hOver : s.C_predicted > s.C_target) :
    kGain * s.V1 * (s.C_target - s.C_predicted) < 0 := by
  have h1 : s.C_target - s.C_predicted < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos hk s.hV1) h1

-- ============================================================
-- Theorem 10: tPeakEffect decreases with higher ke0
-- ============================================================

theorem faster_ke0_shorter_peak (ke0₁ ke0₂ : ℝ)
    (h1 : ke0₁ > 0) (h2 : ke0₂ > 0) (hk : ke0₁ < ke0₂) :
    tPeakEffect ke0₂ < tPeakEffect ke0₁ := by
  unfold tPeakEffect
  exact div_lt_div_of_pos_left one_pos h1 hk
