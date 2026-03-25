/-
  ScalingLaws.lean — Pharmacokinetic Scaling Laws (Unified)

  Formalizes the mathematical basis of how PK parameters scale:
  - Allometric scaling: P = P_ref × (W/W_ref)^α
  - Time scaling: half-life ∝ V/CL
  - Concentration scaling under proportional dosing
  - Dimensional consistency of PK relationships

  This unifies ideas from AllometricScaling, ObesityDosing, AgePK
  into fundamental scaling theorems.
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Generic allometric scaling: P = P_ref × (W/W_ref)^α -/
noncomputable def allometricScale (P_ref W W_ref α : ℝ) : ℝ :=
  P_ref * (W / W_ref) ^ α

/-- Half-life from volume and clearance: t½ = ln(2) × V / CL -/
noncomputable def halfLife (V CL : ℝ) : ℝ :=
  log 2 * V / CL

/-- Steady-state concentration: Css = DoseRate / CL -/
noncomputable def steadyStateConc (doseRate CL : ℝ) : ℝ :=
  doseRate / CL

-- ============================================================
-- Theorem 1: Scaling preserves positivity
-- ============================================================

theorem scaling_pos (P_ref W W_ref α : ℝ)
    (hP : P_ref > 0) (hW : W > 0) (hWref : W_ref > 0) :
    allometricScale P_ref W W_ref α > 0 := by
  unfold allometricScale
  apply mul_pos hP
  apply rpow_pos_of_pos
  exact div_pos hW hWref

-- ============================================================
-- Theorem 2: Identity scaling (W = W_ref → P = P_ref)
-- ============================================================

theorem scaling_identity (P_ref W_ref α : ℝ) (hWref : W_ref > 0) :
    allometricScale P_ref W_ref W_ref α = P_ref := by
  unfold allometricScale
  rw [div_self (ne_of_gt hWref), one_rpow]
  ring

-- ============================================================
-- Theorem 3: Heavier weight → larger parameter (for α > 0)
-- ============================================================

theorem heavier_larger_param (P_ref W₁ W₂ W_ref α : ℝ)
    (hP : P_ref > 0) (hW₁ : W₁ > 0) (hW₂ : W₂ > 0)
    (hWref : W_ref > 0) (hα : α > 0) (hlt : W₁ < W₂) :
    allometricScale P_ref W₁ W_ref α < allometricScale P_ref W₂ W_ref α := by
  unfold allometricScale
  apply mul_lt_mul_of_pos_left _ hP
  apply rpow_lt_rpow (le_of_lt (div_pos hW₁ hWref))
  · exact div_lt_div_of_pos_right hlt hWref
  · exact hα

-- ============================================================
-- Theorem 4: Half-life increases with volume
-- ============================================================

theorem larger_volume_longer_halflife (V₁ V₂ CL : ℝ)
    (hV₁ : V₁ > 0) (hV₂ : V₂ > 0) (hCL : CL > 0) (hlt : V₁ < V₂) :
    halfLife V₁ CL < halfLife V₂ CL := by
  unfold halfLife
  have hln2 : log 2 > 0 := log_pos (by norm_num)
  apply div_lt_div_of_pos_right _ hCL
  exact mul_lt_mul_of_pos_left hlt hln2

-- ============================================================
-- Theorem 5: Higher clearance → shorter half-life
-- ============================================================

theorem higher_cl_shorter_halflife (V CL₁ CL₂ : ℝ)
    (hV : V > 0) (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > 0) (hlt : CL₁ < CL₂) :
    halfLife V CL₂ < halfLife V CL₁ := by
  unfold halfLife
  have hln2 : log 2 > 0 := log_pos (by norm_num)
  have hnum : log 2 * V > 0 := mul_pos hln2 hV
  exact div_lt_div_of_pos_left hnum hCL₁ hlt

-- ============================================================
-- Theorem 6: Double CL → half the Css
-- ============================================================

theorem double_cl_half_css (doseRate CL : ℝ) (hCL : CL > 0) :
    steadyStateConc doseRate (2 * CL) = steadyStateConc doseRate CL / 2 := by
  unfold steadyStateConc
  field_simp

-- ============================================================
-- Theorem 7: Css is linear in dose rate
-- ============================================================

theorem css_linear_in_dose (r₁ r₂ CL : ℝ)
    (hr₁ : r₁ > 0) (hr₂ : r₂ > 0) (hCL : CL > 0) (hlt : r₁ < r₂) :
    steadyStateConc r₁ CL < steadyStateConc r₂ CL := by
  unfold steadyStateConc
  exact div_lt_div_of_pos_right hlt hCL

-- ============================================================
-- Theorem 8: Scaling is multiplicative in P_ref
-- ============================================================

theorem scaling_multiplicative (P_ref c W W_ref α : ℝ)
    (hW : W > 0) (hWref : W_ref > 0) :
    allometricScale (c * P_ref) W W_ref α =
    c * allometricScale P_ref W W_ref α := by
  unfold allometricScale
  ring

-- ============================================================
-- Theorem 9: Half-life is positive
-- ============================================================

theorem halflife_pos (V CL : ℝ) (hV : V > 0) (hCL : CL > 0) :
    halfLife V CL > 0 := by
  unfold halfLife
  exact div_pos (mul_pos (log_pos (by norm_num)) hV) hCL

-- ============================================================
-- Theorem 10: Weight-adjusted dose preserves Css
-- ============================================================

theorem weight_adjusted_dose_preserves_css (CL_ref W W_ref α doseRate_ref : ℝ)
    (hCL : CL_ref > 0) (hW : W > 0) (hWref : W_ref > 0) (hD : doseRate_ref > 0) :
    steadyStateConc (allometricScale doseRate_ref W W_ref α)
                    (allometricScale CL_ref W W_ref α) =
    steadyStateConc doseRate_ref CL_ref := by
  unfold steadyStateConc allometricScale
  have hrpow_pos : (W / W_ref) ^ α > 0 := rpow_pos_of_pos (div_pos hW hWref) α
  field_simp
