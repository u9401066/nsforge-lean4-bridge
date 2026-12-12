import Mathlib.Tactic

/-!
# Experiment 028: Cardiac Output & Drug Distribution

Formal verification of cardiac output effects on pharmacokinetics.

## Clinical Context
- Cardiac output (CO) determines drug delivery to organs
- Higher CO → faster distribution → lower peak plasma concentration
- Lower CO (shock, heart failure) → slower distribution → higher peaks
- Propofol induction dose should be REDUCED in low-CO patients
- Arm-brain circulation time ∝ 1/CO

## Model
  First-pass peak concentration: C_peak = Dose / (V1_eff)
  where V1_eff = V1 × (CO / CO_normal) for rapid bolus
  Circulation time: t_circ = blood_volume / CO
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Cardiac output parameters -/
structure COParams where
  CO : ℝ           -- Cardiac output (L/min)
  CO_normal : ℝ    -- Normal CO reference (5 L/min)
  V1 : ℝ           -- Central compartment volume (L)
  blood_vol : ℝ    -- Total blood volume (L)
  hCO : CO > 0
  hCOnorm : CO_normal > 0
  hV1 : V1 > 0
  hBV : blood_vol > 0

/-- Effective central volume adjusted for CO -/
noncomputable def effectiveV1 (p : COParams) : ℝ :=
  p.V1 * (p.CO / p.CO_normal)

/-- Peak plasma concentration after bolus -/
noncomputable def peakConc (dose : ℝ) (V_eff : ℝ) : ℝ := dose / V_eff

/-- Circulation time (one full circuit) -/
noncomputable def circTime (blood_vol CO : ℝ) : ℝ := blood_vol / CO

/-- CO-adjusted clearance (flow-limited organs) -/
noncomputable def coAdjustedCL (CL_normal CO CO_normal : ℝ) : ℝ :=
  CL_normal * (CO / CO_normal)

-- ============================================================
-- Theorem 1: Effective V1 is positive
-- ============================================================

theorem effectiveV1_pos (p : COParams) : effectiveV1 p > 0 := by
  unfold effectiveV1
  exact mul_pos p.hV1 (div_pos p.hCO p.hCOnorm)

-- ============================================================
-- Theorem 2: Higher CO → larger effective V1
-- ============================================================

theorem higher_co_larger_v1 (V1 CO_normal CO₁ CO₂ : ℝ)
    (hV : V1 > 0) (hN : CO_normal > 0) (hCO₁ : CO₁ > 0) (hCO₂ : CO₂ > 0) (h : CO₁ < CO₂) :
    V1 * (CO₁ / CO_normal) < V1 * (CO₂ / CO_normal) := by
  apply mul_lt_mul_of_pos_left _ hV
  exact div_lt_div_of_pos_right h hN

-- ============================================================
-- Theorem 3: Higher CO → lower peak concentration (same dose)
-- ============================================================

theorem higher_co_lower_peak (dose V_eff₁ V_eff₂ : ℝ)
    (hd : dose > 0) (hV₁ : V_eff₁ > 0) (hV₂ : V_eff₂ > 0) (hV : V_eff₁ < V_eff₂) :
    peakConc dose V_eff₂ < peakConc dose V_eff₁ := by
  unfold peakConc
  exact div_lt_div_of_pos_left hd hV₁ hV

-- ============================================================
-- Theorem 4: Circulation time decreases with higher CO
-- ============================================================

theorem higher_co_faster_circ (BV CO₁ CO₂ : ℝ)
    (hBV : BV > 0) (hCO₁ : CO₁ > 0) (hCO₂ : CO₂ > 0) (h : CO₁ < CO₂) :
    circTime BV CO₂ < circTime BV CO₁ := by
  unfold circTime
  exact div_lt_div_of_pos_left hBV hCO₁ h

-- ============================================================
-- Theorem 5: Circulation time is positive
-- ============================================================

theorem circ_time_pos (BV CO : ℝ) (hBV : BV > 0) (hCO : CO > 0) :
    circTime BV CO > 0 := by
  unfold circTime
  exact div_pos hBV hCO

-- ============================================================
-- Theorem 6: Normal CO → effective V1 = anatomical V1
-- ============================================================

theorem normal_co_normal_v1 (p : COParams) (hNorm : p.CO = p.CO_normal) :
    effectiveV1 p = p.V1 := by
  unfold effectiveV1
  rw [hNorm, div_self (ne_of_gt p.hCOnorm), mul_one]

-- ============================================================
-- Theorem 7: CO-adjusted CL is proportional to CO
-- ============================================================

theorem cl_proportional_co (CL_n CO_n CO₁ CO₂ : ℝ)
    (hCL : CL_n > 0) (hN : CO_n > 0) (h : CO₁ < CO₂) :
    coAdjustedCL CL_n CO₁ CO_n < coAdjustedCL CL_n CO₂ CO_n := by
  unfold coAdjustedCL
  apply mul_lt_mul_of_pos_left _ hCL
  exact div_lt_div_of_pos_right h hN

-- ============================================================
-- Theorem 8: Zero CO is impossible (but dose/0 = ∞ conceptually)
-- Peak concentration scales inversely with effective V1
-- ============================================================

theorem peak_scales_with_dose (dose₁ dose₂ V_eff : ℝ) (hV : V_eff > 0) (hd : dose₁ < dose₂) :
    peakConc dose₁ V_eff < peakConc dose₂ V_eff := by
  unfold peakConc
  exact div_lt_div_of_pos_right hd hV

-- ============================================================
-- Theorem 9: Double CO → half circulation time
-- ============================================================

theorem double_co_half_circ (BV CO : ℝ) (hBV : BV > 0) (hCO : CO > 0) :
    circTime BV (2 * CO) = circTime BV CO / 2 := by
  unfold circTime
  field_simp

-- ============================================================
-- Theorem 10: CO-adjusted CL at normal CO = CL_normal
-- ============================================================

theorem cl_at_normal_co (CL_n CO_n : ℝ) (hN : CO_n > 0) :
    coAdjustedCL CL_n CO_n CO_n = CL_n := by
  unfold coAdjustedCL
  rw [div_self (ne_of_gt hN), mul_one]

namespace FlowAllocation

/-- Expose the effect of using an approximate reciprocal before any rounding
in the multiplications. This holds even if a bed has zero conductance. -/
theorem split_residual {n : ℕ} (g : Fin n → ℝ) (flow inv : ℝ) :
    (∑ i, (g i * inv) * flow) - flow = ((∑ i, g i) * inv - 1) * flow := by
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

theorem exact_split {n : ℕ} (g : Fin n → ℝ) (flow : ℝ) (h : 0 < ∑ i, g i) :
    (∑ i, (g i * (∑ j, g j)⁻¹) * flow) = flow := by
  apply sub_eq_zero.mp
  rw [split_residual, mul_inv_cancel₀ h.ne', sub_self, zero_mul]

end FlowAllocation
