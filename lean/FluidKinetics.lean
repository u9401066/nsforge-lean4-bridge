import Mathlib.Tactic

/-!
# Experiment 039: Fluid Kinetics & Volume Kinetics

Formal verification of IV fluid distribution and elimination (Hahn's volume kinetics).

## Clinical Context
- IV fluids distribute between central (plasma) and peripheral (interstitial) compartments
- Crystalloid vs colloid: different volume expansion ratios
- Elimination via kidneys: proportional to plasma volume expansion
- Starling equation: fluid flux across capillary depends on hydrostatic/oncotic pressure
- Goal: predict plasma volume at any time during resuscitation
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Plasma volume expansion from crystalloid (distributes ~25% stays intravascular) -/
noncomputable def crystalloidExpansion (volume : ℝ) (ratio : ℝ) : ℝ :=
  volume * ratio

/-- Colloid expansion (stays mostly intravascular) -/
noncomputable def colloidExpansion (volume : ℝ) (ratio : ℝ) : ℝ :=
  volume * ratio

/-- Renal elimination rate: proportional to plasma expansion above baseline -/
noncomputable def renalElimRate (kr expansion : ℝ) : ℝ :=
  kr * expansion

/-- Starling flux: net fluid movement = Kf × ((Pc - Pi) - σ(πp - πi)) -/
noncomputable def starlingFlux (Kf Pc Pi σ πp πi : ℝ) : ℝ :=
  Kf * ((Pc - Pi) - σ * (πp - πi))

/-- Effective plasma volume after infusion and distribution -/
noncomputable def effectivePlasmaVol (V₀ infused ratio eliminated : ℝ) : ℝ :=
  V₀ + infused * ratio - eliminated

-- ============================================================
-- Theorem 1: More fluid → more expansion (monotonicity)
-- ============================================================

theorem more_fluid_more_expansion (r v₁ v₂ : ℝ)
    (hr : r > 0) (h : v₁ < v₂) :
    crystalloidExpansion v₁ r < crystalloidExpansion v₂ r := by
  unfold crystalloidExpansion
  exact mul_lt_mul_of_pos_right h hr

-- ============================================================
-- Theorem 2: Colloid expands more than crystalloid (same volume)
-- ============================================================

theorem colloid_better_expansion (vol rCryst rColl : ℝ)
    (hV : vol > 0) (hr : rCryst < rColl) :
    crystalloidExpansion vol rCryst < colloidExpansion vol rColl := by
  unfold crystalloidExpansion colloidExpansion
  exact mul_lt_mul_of_pos_left hr hV

-- ============================================================
-- Theorem 3: Zero infusion → no expansion
-- ============================================================

theorem zero_infusion_no_expansion (r : ℝ) :
    crystalloidExpansion 0 r = 0 := by
  unfold crystalloidExpansion; ring

-- ============================================================
-- Theorem 4: Higher expansion → faster elimination
-- ============================================================

theorem more_expansion_faster_elim (kr e₁ e₂ : ℝ)
    (hkr : kr > 0) (h : e₁ < e₂) :
    renalElimRate kr e₁ < renalElimRate kr e₂ := by
  unfold renalElimRate
  exact mul_lt_mul_of_pos_left h hkr

-- ============================================================
-- Theorem 5: No expansion → no elimination
-- ============================================================

theorem no_expansion_no_elim (kr : ℝ) :
    renalElimRate kr 0 = 0 := by
  unfold renalElimRate; ring

-- ============================================================
-- Theorem 6: Starling equilibrium (no net flux when pressures balance)
-- ============================================================

theorem starling_equilibrium (Kf Pc Pi σ πp πi : ℝ)
    (heq : (Pc - Pi) = σ * (πp - πi)) :
    starlingFlux Kf Pc Pi σ πp πi = 0 := by
  unfold starlingFlux
  rw [heq, sub_self, mul_zero]

-- ============================================================
-- Theorem 7: Higher hydrostatic pressure → more filtration
-- ============================================================

theorem higher_Pc_more_filtration (Kf Pc₁ Pc₂ Pi σ πp πi : ℝ)
    (hKf : Kf > 0) (h : Pc₁ < Pc₂) :
    starlingFlux Kf Pc₁ Pi σ πp πi < starlingFlux Kf Pc₂ Pi σ πp πi := by
  unfold starlingFlux
  have : (Pc₁ - Pi) - σ * (πp - πi) < (Pc₂ - Pi) - σ * (πp - πi) := by linarith
  exact mul_lt_mul_of_pos_left this hKf

-- ============================================================
-- Theorem 8: Effective volume after no infusion = baseline
-- ============================================================

theorem no_infusion_baseline_vol (V₀ ratio elim : ℝ) :
    effectivePlasmaVol V₀ 0 ratio elim = V₀ - elim := by
  unfold effectivePlasmaVol; ring

-- ============================================================
-- Theorem 9: Volume is linear in infusion amount
-- ============================================================

theorem volume_linear_in_infusion (V₀ v₁ v₂ ratio elim : ℝ) :
    effectivePlasmaVol V₀ (v₁ + v₂) ratio elim =
    effectivePlasmaVol V₀ v₁ ratio elim + v₂ * ratio := by
  unfold effectivePlasmaVol; ring

-- ============================================================
-- Theorem 10: Higher oncotic pressure → fluid reabsorption
-- ============================================================

theorem higher_oncotic_reabsorption (Kf Pc Pi σ πp₁ πp₂ πi : ℝ)
    (hKf : Kf > 0) (hσ : σ > 0) (h : πp₁ < πp₂) :
    starlingFlux Kf Pc Pi σ πp₂ πi < starlingFlux Kf Pc Pi σ πp₁ πi := by
  unfold starlingFlux
  have : σ * (πp₁ - πi) < σ * (πp₂ - πi) := by nlinarith
  nlinarith

namespace MixingReservoir

/-- A line or indicator reservoir with positive hold-up cannot discharge more
than its available amount. The result concerns the exact reciprocal. -/
theorem output_bounds {available volume displacement : ℝ}
    (ha : 0 ≤ available) (hv : 0 < volume) (hd : 0 ≤ displacement) :
    displacement * (available / (volume + displacement)) ∈ Set.Icc 0 available := by
  have hp : 0 < volume + displacement := by positivity
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_nonneg ha hv.le]

/-- The actual capped output preserves both the stock floor and the cumulative
accounting residual, even when the electronic estimate is inexact. -/
theorem capped_step (stock supplied delivered input estimate : ℝ) :
    let out := min (stock + input) estimate
    0 ≤ stock + input - out ∧
      (stock + input - out) + (delivered + out) - (supplied + input) =
        stock + delivered - supplied := by
  exact ⟨sub_nonneg.mpr (min_le_left _ _), by ring⟩

/-- Each sensor step contributes an endpoint correction to a finite-window area.
Dropping the final tail generally changes the inferred flow. -/
theorem sensor_area (old signal : ℝ) {dt tau : ℝ} (hd : 0 < dt) (ht : 0 < tau) :
    let measured := old + dt / (dt + tau) * (signal - old)
    dt * signal = dt * measured + tau * (measured - old) := by
  dsimp
  have hp : 0 < dt + tau := by positivity
  field_simp
  ring

/-- For a constant time constant, the sensor correction telescopes. Only the
samples in this finite window are constrained. This does not assume washout. -/
theorem window_area (n : ℕ) (signal sensor : ℕ → ℝ) {dt tau : ℝ}
    (hd : 0 < dt) (ht : 0 < tau)
    (step : ∀ i < n, sensor (i+1) = sensor i + dt / (dt+tau) * (signal i - sensor i)) :
    (∑ i ∈ Finset.range n, dt * signal i) =
    (∑ i ∈ Finset.range n, dt * sensor (i+1)) + tau * (sensor n - sensor 0) := by
  rw [← Finset.sum_range_sub sensor n, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [step i (Finset.mem_range.mp hi)]
  exact sensor_area (sensor i) (signal i) hd ht

end MixingReservoir
