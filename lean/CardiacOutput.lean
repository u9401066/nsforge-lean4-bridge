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

/-! ## V3. A signed shift of equilibrium volumes, not a transfer of blood.
The driving pressure is right minus left. Positive displacement adds to
the right reference and subtracts from the left reference. -/
namespace SeptalShift

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((((x0 * x1) * x2) * x3) / (x2 + x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ ((x2 + x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * (x3 + x2)) = (((x0 * x1) * x3) * x2))
end NSForgeExport

open NSForgeExport

theorem equilibrium {gain gradient left right : ℝ} (h : admissible gain gradient left right) :
    satisfies gain gradient left right ∧
    value gain gradient left right = gain * gradient / (1 / right + 1 / left) ∧
    (value gain gradient left right = 0 ↔ gain = 0 ∨ gradient = 0) := by
  obtain ⟨hr, hl, _, _, hn⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold satisfies value
    rw [add_comm right left, div_mul_cancel₀ _ hn]
    ring
  · unfold value
    field_simp <;> ring
  · simp [value, div_eq_zero_iff, hn, mul_eq_zero, hl.ne', hr.ne']

/-- With a positive gain the raw displacement follows the pressure gradient. -/
theorem direction {gain gradient left right : ℝ} (h : admissible gain gradient left right)
    (hg : 0 < gain) :
    (0 < value gain gradient left right ↔ 0 < gradient) ∧
    (value gain gradient left right < 0 ↔ gradient < 0) := by
  have hr := h.1
  have hl := h.2.1
  have hp : 0 < 1 / right + 1 / left := by positivity
  rw [(equilibrium h).2.1, lt_div_iff₀ hp, div_lt_iff₀ hp, zero_mul,
    ← mul_zero gain, mul_lt_mul_iff_right₀ hg, mul_lt_mul_iff_right₀ hg]
  simp

/-- Clamp the single displacement once, before applying opposite signs.
The nonnegative volumes bound its two directions independently. -/
theorem bounded_pair (gain gradient left right : ℝ) {rv lv : ℝ}
    (hr : 0 ≤ rv) (hl : 0 ≤ lv) :
    let raw := value gain gradient left right
    let shift := min lv (max (-rv) raw)
    shift ∈ Set.Icc (-rv) lv ∧
    0 ≤ rv + shift ∧ 0 ≤ lv - shift ∧ (rv + shift) + (lv - shift) = rv + lv ∧
    (raw ∈ Set.Icc (-rv) lv → shift = raw) := by
  let raw := value gain gradient left right
  have hlo : -rv ≤ min lv (max (-rv) raw) := le_min (by linarith) (le_max_left _ _)
  have hhi : min lv (max (-rv) raw) ≤ lv := min_le_left _ _
  refine ⟨⟨hlo, hhi⟩, by linarith only [hlo], sub_nonneg.mpr hhi, by ring, ?_⟩
  intro h
  rw [max_eq_right h.1, min_eq_right h.2]

end SeptalShift

/-! ## V4. A low-shear multiplier matched to a constant unit reference.
Shear and threshold are rates in reciprocal seconds. -/
namespace LowShear

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((((((0 : ℝ) - x0) * x1) * x2) / x3) + (x0 * x1)) + (1 : ℝ))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ x3) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x3 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((x3 * ((value x0 x1 x2 x3) - (1 : ℝ))) = ((x0 * x1) * (x3 - x2)))
end NSForgeExport

open NSForgeExport

theorem multiplier {gain hematocrit shear threshold : ℝ}
    (h : admissible gain hematocrit shear threshold) :
    satisfies gain hematocrit shear threshold ∧
    value gain hematocrit shear threshold =
      1 + gain * hematocrit * (1 - shear / threshold) ∧
    value gain hematocrit shear threshold ∈ Set.Icc 1 (1 + gain * hematocrit) ∧
    value gain hematocrit shear threshold ≤ 1 + gain := by
  obtain ⟨ht, hs, hb, hg, hh, hu, _⟩ := h
  have eq : value gain hematocrit shear threshold =
      1 + gain * hematocrit * (1 - shear / threshold) := by
    unfold value
    ring
  have hm := mul_nonneg hg hh
  have hlo := mul_nonneg hm (sub_nonneg.mpr ((div_le_one ht).mpr hb))
  have hhi := mul_le_of_le_one_right hm (sub_le_self 1 (div_nonneg hs ht.le))
  refine ⟨?_, eq, ?_, ?_⟩
  · unfold satisfies
    rw [eq]
    field_simp <;> ring
  · rw [eq]
    exact ⟨le_add_of_nonneg_right hlo, add_le_add_right hhi 1⟩
  · rw [eq]
    exact add_le_add_right (hhi.trans (mul_le_of_le_one_right hg hu)) 1

theorem antitone {gain hematocrit a b threshold : ℝ}
    (ha : admissible gain hematocrit a threshold)
    (hb : admissible gain hematocrit b threshold) (hle : a ≤ b) :
    value gain hematocrit b threshold ≤ value gain hematocrit a threshold := by
  rw [(multiplier ha).2.1, (multiplier hb).2.1]
  have hm := mul_nonneg ha.2.2.2.1 ha.2.2.2.2.1
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hle ha.1.le) _) hm) 1

/-- Evaluate the low-shear branch at the threshold for every higher rate.
Continuity concerns this multiplier only. No differentiability is asserted. -/
theorem transition {gain hematocrit threshold : ℝ} (ht : 0 < threshold) :
    let ratio := fun s : ℝ => value gain hematocrit (min s threshold) threshold
    ContinuousAt ratio threshold ∧
    (∀ s ≤ threshold, ratio s = value gain hematocrit s threshold) ∧
    (∀ s ≥ threshold, ratio s = 1) ∧
    ratio 0 = 1 + gain * hematocrit := by
  have hc : Continuous (fun s : ℝ => min s threshold) := continuous_id.inf continuous_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp := (continuous_const (y := (0 - gain) * hematocrit)).mul hc
    exact (((hp.div_const threshold).add continuous_const).add continuous_const).continuousAt
  · intro s hs
    simp only [min_eq_left hs]
  · intro s hs
    simp only [min_eq_right hs]
    unfold value
    rw [mul_div_cancel_right₀ _ ht.ne']
    ring
  · simp only [min_eq_left ht.le]
    unfold value
    ring

end LowShear
