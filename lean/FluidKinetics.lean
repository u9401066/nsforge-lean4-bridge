import Mathlib.Tactic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

-- Core Definitions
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

/-! ## W1. Closed water-only substep after external fluxes.
The two exports retain NSForge's positional argument order. Amounts (mOsm)
are fixed during this substep. A positive shift (mL) enters the cells.
See docs/physiology-queue.md for the input revisions and model hashes. -/
namespace TissueWater

namespace Alpha
namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 / (x0 + x1))
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ ((x0 + x1) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((x1 + x0) * (value x0 x1)) = x0)
end NSForgeExport
end Alpha

namespace Shift
namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((x0 * ((((0 : ℝ) - x1) * x4) + (x2 * x3))) / (x1 + x2))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x2 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x4 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ ((x1 + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((x2 + x1) * (value x0 x1 x2 x3 x4)) = (x0 * ((x2 * x3) - (x1 * x4))))
end NSForgeExport
end Shift

/-- Nonnegative elapsed time and a positive time constant, both in seconds.
A finite step cannot reach the full-equilibrium endpoint. -/
theorem relaxation_fraction {dt tau : ℝ} (hd : 0 ≤ dt) (ht : 0 < tau) :
    Alpha.NSForgeExport.admissible dt tau ∧ Alpha.NSForgeExport.satisfies dt tau ∧
    Alpha.NSForgeExport.value dt tau ∈ Set.Ico 0 1 ∧
    (Alpha.NSForgeExport.value dt tau = 0 ↔ dt = 0) := by
  have hp : 0 < dt + tau := by positivity
  refine ⟨⟨hd, ht, hp.ne'⟩, ?_, ⟨div_nonneg hd hp.le, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
  · unfold Alpha.NSForgeExport.satisfies Alpha.NSForgeExport.value
    rw [add_comm tau dt, mul_div_cancel₀ _ hp.ne']
  · simp [Alpha.NSForgeExport.value, div_eq_zero_iff, hp.ne']

open Shift.NSForgeExport

variable {alpha ne ni ve vi : ℝ}

/-- The time node's output discharges the fraction assumptions at the transfer node. -/
theorem step_admissible {dt tau : ℝ} (hd : 0 ≤ dt) (ht : 0 < tau)
    (hi : 0 < ni) (he : 0 < ne) (hvi : 0 < vi) (hve : 0 < ve) :
    admissible (Alpha.NSForgeExport.value dt tau) ne ni ve vi := by
  obtain ⟨_, _, ⟨ha, hb⟩, _⟩ := relaxation_fraction hd ht
  exact ⟨hi, he, hvi, hve, ha, hb.le, (add_pos he hi).ne'⟩

theorem solves_transfer (h : admissible alpha ne ni ve vi) :
    satisfies alpha ne ni ve vi := by
  obtain ⟨_, _, _, _, _, _, hn⟩ := h
  unfold satisfies value
  rw [add_comm ni ne, mul_div_cancel₀ _ hn]
  ring

/-- Both ledgers use exactly the same signed quantity. -/
theorem water_conserved (alpha ne ni ve vi : ℝ) :
    let shift := value alpha ne ni ve vi
    (vi + shift) + (ve - shift) = vi + ve := by
  dsimp
  ring

/-- No clipping is required in exact arithmetic, including at full relaxation. -/
theorem positive_volumes (h : admissible alpha ne ni ve vi) :
    let shift := value alpha ne ni ve vi
    0 < vi + shift ∧ 0 < ve - shift := by
  have eq := solves_transfer h
  unfold satisfies at eq
  obtain ⟨hi, he, hvi, hve, ha, hb, _⟩ := h
  have hc := sub_nonneg.mpr hb
  have hp := add_pos hi he
  constructor
  · apply pos_of_mul_pos_right _ hp.le
    linarith only [eq, show 0 < ni * vi + (1 - alpha) * ne * vi + alpha * ni * ve by positivity]
  · apply pos_of_mul_pos_right _ hp.le
    linarith only [eq, show 0 < ne * ve + (1 - alpha) * ni * ve + alpha * ne * vi by positivity]

/-- Under positive relaxation the sign is the sign of the concentration gap.
The extracellular side is the donor when its concentration is lower. -/
theorem transfer_direction (h : admissible alpha ne ni ve vi) (ha : 0 < alpha) :
    let shift := value alpha ne ni ve vi
    (0 < shift ↔ ne / ve < ni / vi) ∧ (shift < 0 ↔ ni / vi < ne / ve) ∧
    (shift = 0 ↔ ni / vi = ne / ve) := by
  have eq := solves_transfer h
  unfold satisfies at eq
  obtain ⟨hi, he, hvi, hve, _⟩ := h
  have hp := add_pos hi he
  dsimp
  rw [div_lt_div_iff₀ hve hvi, div_lt_div_iff₀ hvi hve, div_eq_div_iff hvi.ne' hve.ne']
  constructor
  · rw [← mul_lt_mul_iff_right₀ hp, mul_zero, eq, ← mul_zero alpha, mul_lt_mul_iff_right₀ ha]
    exact sub_pos
  constructor
  · rw [← mul_lt_mul_iff_right₀ hp, mul_zero, eq, ← mul_zero alpha, mul_lt_mul_iff_right₀ ha]
    exact sub_neg
  · rw [← mul_right_inj' hp.ne', mul_zero, eq, mul_eq_zero, or_iff_right ha.ne', sub_eq_zero]

/-- This residual is the cross product gap, not the concentration difference. -/
theorem residual (h : admissible alpha ne ni ve vi) :
    let shift := value alpha ne ni ve vi
    ni * (ve - shift) - ne * (vi + shift) = (1 - alpha) * (ni * ve - ne * vi) := by
  have eq := solves_transfer h
  unfold satisfies at eq
  dsimp
  linarith only [eq]

theorem zero_fraction (ne ni ve vi : ℝ) : value 0 ne ni ve vi = 0 := by
  simp [value]

/-- The ideal endpoint equalizes concentrations with strictly positive denominators. -/
theorem full_equilibrium (h : admissible 1 ne ni ve vi) :
    let shift := value 1 ne ni ve vi
    ni / (vi + shift) = ne / (ve - shift) := by
  obtain ⟨hi, he⟩ := positive_volumes h
  apply (div_eq_div_iff hi.ne' he.ne').mpr
  exact sub_eq_zero.mp (by simpa only [sub_self, zero_mul] using residual h)

end TissueWater

/-! ## R1. One filtered amount at a time. Water and solute share the
same exported expression but carry separate units, stocks and fractions. -/
namespace RenalBalance

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 * ((1 : ℝ) - x1))
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) + (x1 * x0)) = x0)
end NSForgeExport

open NSForgeExport

/-- Debit only what was not returned. The source can also be computed
by removing the entire filtrate and then posting the return. -/
theorem step {available filtered fraction : ℝ}
    (h : admissible filtered fraction) (ha : filtered ≤ available) :
    let out := value filtered fraction
    satisfies filtered fraction ∧ out ∈ Set.Icc 0 filtered ∧
    0 ≤ available - out ∧
    available - out = (available - filtered) + fraction * filtered ∧
    (available - out) + out = available := by
  obtain ⟨hf, ho, hi⟩ := h
  have hb : value filtered fraction ≤ filtered :=
    mul_le_of_le_one_right hf (sub_le_self _ ho)
  refine ⟨?_, ⟨mul_nonneg hf (sub_nonneg.mpr hi), hb⟩, sub_nonneg.mpr (hb.trans ha), ?_,
    sub_add_cancel _ _⟩
  · unfold satisfies value
    ring
  · unfold value
    ring

theorem endpoints (filtered : ℝ) :
    value filtered 0 = filtered ∧ value filtered 1 = 0 := by
  simp [value]

/-- Even perfect observation of a positive filtrate does not identify the output. -/
theorem filtration_ambiguous {filtered : ℝ} (hf : 0 < filtered) :
    ∃ a b, admissible filtered a ∧ admissible filtered b ∧ value filtered a ≠ value filtered b := by
  refine ⟨0, 1, ⟨hf.le, le_rfl, zero_le_one⟩, ⟨hf.le, zero_le_one, le_rfl⟩, ?_⟩
  rw [(endpoints filtered).1, (endpoints filtered).2]
  exact hf.ne'

end RenalBalance

/-! ## T1. A nonnegative missing area after finite-window correction. -/
namespace ThermalBias

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x1 / x0)
def admissible (x0 x1 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x0 ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((x0 * (value x0 x1)) = x1)
end NSForgeExport

open NSForgeExport

/-- Compare the truncated inverse-area estimate with the full estimate,
using the latter as reference and the same positive numerator in both. -/
theorem relative_bias {area tail k : ℝ} (h : admissible area tail) (hk : 0 < k) :
    satisfies area tail ∧
    (k / area - k / (area + tail)) / (k / (area + tail)) = value area tail ∧
    (value area tail = 0 ↔ tail = 0) := by
  obtain ⟨ha, ht, hn⟩ := h
  have hp : 0 < area + tail := by positivity
  refine ⟨mul_div_cancel₀ _ hn, ?_, ?_⟩
  · unfold value
    field_simp
    ring
  · simp [value, div_eq_zero_iff, hn]

/-- Neither the lower bound on measured area nor the upper bound on
missing area can be inferred from the final sensor value alone. -/
theorem bias_bounds {area tail lower upper : ℝ} (hl : 0 < lower) (ha : lower ≤ area)
    (ht : 0 ≤ tail) (hu : tail ≤ upper) :
    admissible area tail ∧ value area tail ∈ Set.Icc 0 (upper / lower) := by
  have hp := hl.trans_le ha
  exact ⟨⟨hp, ht, hp.ne'⟩, div_nonneg ht hp.le, div_le_div₀ (ht.trans hu) hu hl ha⟩

/-- Correct the in-window area first. The independently supplied tail
is the unobserved integral of the signal, not the sensor endpoint term. -/
theorem corrected_window (n : ℕ) (signal sensor : ℕ → ℝ) {dt tau tail lower upper : ℝ}
    (hd : 0 < dt) (ht : 0 < tau)
    (step : ∀ i < n, sensor (i+1) = sensor i + dt / (dt+tau) * (signal i - sensor i))
    (hl : 0 < lower) (ha : lower ≤ ∑ i ∈ Finset.range n, dt * signal i)
    (hb : 0 ≤ tail) (hu : tail ≤ upper) :
    let corrected := (∑ i ∈ Finset.range n, dt * sensor (i+1)) + tau * (sensor n - sensor 0)
    admissible corrected tail ∧ value corrected tail ∈ Set.Icc 0 (upper / lower) := by
  rw [MixingReservoir.window_area n signal sensor hd ht step] at ha
  exact bias_bounds hl ha hb hu

end ThermalBias

/-! ## O1. Oxygen deficit bookkeeping in mL. No physiological law for
repayment, demand or organ injury is assumed by this accounting model. -/
namespace OxygenBalance

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((0 : ℝ) - x0) + x1) + x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ x2)
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) + x0) = (x2 + x1))
end NSForgeExport

open NSForgeExport

/-- Credits can retire only outstanding debt from the start of the step. -/
theorem step {credit deficit prior : ℝ} (h : admissible credit deficit prior) :
    satisfies credit deficit prior ∧ 0 ≤ value credit deficit prior ∧
    value credit deficit prior ∈ Set.Icc deficit (prior + deficit) := by
  obtain ⟨_, hd, hc, hp⟩ := h
  unfold satisfies value
  simp only [Set.mem_Icc]
  exact ⟨by ring, by linarith, by linarith, by linarith⟩

/-- Optional policy. The discount cannot create extra oxygen credit. -/
theorem capped_credit {prior deficit surplus efficiency : ℝ}
    (hp : 0 ≤ prior) (hd : 0 ≤ deficit) (hs : 0 ≤ surplus) (he : efficiency ∈ Set.Icc 0 1) :
    let credit := min prior (efficiency * surplus)
    admissible credit deficit prior ∧ credit ≤ surplus := by
  exact ⟨⟨hp, hd, le_min hp (mul_nonneg he.1 hs), min_le_left _ _⟩,
    (min_le_right _ _).trans (mul_le_of_le_one_left hs he.2)⟩

/-- Full repayment also requires no new deficit in this step. -/
theorem repayment_iff {prior deficit surplus efficiency : ℝ}
    (hp : 0 ≤ prior) (hd : 0 ≤ deficit) (hs : 0 ≤ surplus) (he : efficiency ∈ Set.Icc 0 1) :
    value (min prior (efficiency * surplus)) deficit prior = 0 ↔
    deficit = 0 ∧ prior ≤ efficiency * surplus := by
  have h := (capped_credit hp hd hs he).1
  obtain ⟨eq, _, hbound⟩ := step h
  unfold satisfies at eq
  constructor
  · intro hz
    have hz' := le_antisymm (hbound.1.trans_eq hz) hd
    exact ⟨hz', (show prior = min prior (efficiency * surplus) by linarith).le.trans
      (min_le_right _ _)⟩
  · rintro ⟨hz, hc⟩
    rw [min_eq_left hc] at eq ⊢
    linarith

end OxygenBalance

/-! ## D1. The flow split has the identical dimensionless fraction and
retained-amount export as R1. Here all amounts are inspiratory rates (L/s).
The first shortfall is never supplied, so only the second loss can leak. -/
namespace RenalBalance

open NSForgeExport

theorem two_stage {command missing leak : ℝ}
    (h : admissible command missing) (hl : leak ∈ Set.Icc 0 1) :
    let supplied := value command missing
    let retained := value supplied leak
    let unsupplied := missing * command
    let escaped := leak * supplied
    admissible supplied leak ∧
    supplied ∈ Set.Icc 0 command ∧ retained ∈ Set.Icc 0 supplied ∧
    unsupplied ∈ Set.Icc 0 command ∧ escaped ∈ Set.Icc 0 supplied ∧
    retained + escaped = supplied ∧ retained + escaped + unsupplied = command := by
  obtain ⟨first, hsupplied, _⟩ := step h le_rfl
  have hs : admissible (value command missing) leak := ⟨hsupplied.1, hl.1, hl.2⟩
  obtain ⟨second, hretained, _⟩ := step hs le_rfl
  unfold satisfies at first second
  exact ⟨hs, hsupplied, hretained,
    ⟨mul_nonneg h.2.1 h.1, mul_le_of_le_one_left h.1 h.2.2⟩,
    ⟨mul_nonneg hl.1 hsupplied.1, mul_le_of_le_one_left hsupplied.1 hl.2⟩,
    second, by rw [second, first]⟩

/-- Outage and complete leak both give zero retained flow. Their escaped
flows differ whenever the command is positive. -/
theorem outage (command leak : ℝ) :
    value (value command 1) leak = 0 ∧ leak * value command 1 = 0 ∧
    value (value command 0) 1 = 0 ∧ 1 * value command 0 = command := by
  rw [(endpoints command).1, (endpoints command).2]
  simp [value]

end RenalBalance

/-! ## W2. Simultaneous regional filtration from one plasma snapshot.
All amounts are mL. Shares need not exhaust the available amount.
Returns are debited against regional stores before any new filtration. -/
namespace BedGrant

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 * x1)
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((value x0 x1) = (x0 * x1))
end NSForgeExport

open NSForgeExport

variable {n : ℕ} {available : ℝ} {share filtered returned stock : Fin n → ℝ}

/-- The global share constraint discharges the upper bound at every node. -/
theorem regional_cap (ha : 0 ≤ available) (hs : ∀ i, 0 ≤ share i)
    (ht : ∑ i, share i ≤ 1) (i : Fin n) :
    admissible available (share i) ∧ satisfies available (share i) ∧
    value available (share i) ∈ Set.Icc 0 available := by
  have hi : share i ≤ 1 :=
    (Finset.single_le_sum (f := share) (fun j _ => hs j) (Finset.mem_univ i)).trans ht
  exact ⟨⟨ha, hs i, hi⟩, rfl, mul_nonneg ha (hs i), mul_le_of_le_one_right ha hi⟩

/-- The total withdrawal stays below the common budget, even before any returns. -/
theorem total_budget (ha : 0 ≤ available) (hs : ∀ i, 0 ≤ share i)
    (ht : ∑ i, share i ≤ 1)
    (hf : ∀ i, filtered i ∈ Set.Icc 0 (value available (share i))) :
    (∑ i, filtered i) ∈ Set.Icc 0 available ∧
    (∑ i, value available (share i)) = available * ∑ i, share i := by
  have eq : (∑ i, value available (share i)) = available * ∑ i, share i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (regional_cap ha hs ht i).2.1
  refine ⟨⟨Finset.sum_nonneg (fun i _ => (hf i).1), ?_⟩, eq⟩
  calc
    (∑ i, filtered i) ≤ ∑ i, value available (share i) :=
      Finset.sum_le_sum (fun i _ => (hf i).2)
    _ = _ := eq
    _ ≤ available := mul_le_of_le_one_right ha ht

/-- Both sides post each edge exactly once. Incoming returns cannot
increase the budget used to authorize filtration within the same step. -/
theorem bank_balance {plasma : ℝ} (ha : 0 ≤ available) (hp : available ≤ plasma)
    (hs : ∀ i, 0 ≤ share i) (ht : ∑ i, share i ≤ 1)
    (hf : ∀ i, filtered i ∈ Set.Icc 0 (value available (share i)))
    (hr : ∀ i, returned i ∈ Set.Icc 0 (stock i)) :
    let bank := plasma - (∑ i, filtered i) + ∑ i, returned i
    let region := fun i => stock i - returned i + filtered i
    0 ≤ bank ∧ (∀ i, 0 ≤ region i) ∧ bank + (∑ i, region i) = plasma + ∑ i, stock i := by
  have hbudget := (total_budget ha hs ht hf).1.2
  refine ⟨add_nonneg (sub_nonneg.mpr (hbudget.trans hp))
      (Finset.sum_nonneg fun i _ => (hr i).1),
    fun i => add_nonneg (sub_nonneg.mpr (hr i).2) (hf i).1, ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end BedGrant

/-! ## C1. Signed change in extravascular water relative to a fixed
reference. No intracranial pressure law is assumed. -/
namespace CranialWater

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 - x1) + x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) + x1) = (x2 + x0))
end NSForgeExport

open NSForgeExport

theorem signed_change {cellular initial interstitial : ℝ}
    (h : admissible cellular initial interstitial) :
    satisfies cellular initial interstitial ∧
    -initial ≤ value cellular initial interstitial ∧
    (0 < value cellular initial interstitial ↔ initial < cellular + interstitial) ∧
    (value cellular initial interstitial = 0 ↔ initial = cellular + interstitial) ∧
    (value cellular initial interstitial < 0 ↔ cellular + interstitial < initial) := by
  obtain ⟨_, he, hi⟩ := h
  unfold satisfies value
  refine ⟨by ring, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> linarith

/-- An admissible W1 transfer changes neither the reference nor total
extravascular water. Both updated amounts remain in the export domain. -/
theorem transfer_invariant {alpha ne ni ve vi initial : ℝ} (hi : 0 ≤ initial)
    (h : TissueWater.Shift.NSForgeExport.admissible alpha ne ni ve vi) :
    let shift := TissueWater.Shift.NSForgeExport.value alpha ne ni ve vi
    admissible vi initial ve ∧ admissible (vi + shift) initial (ve - shift) ∧
    value (vi + shift) initial (ve - shift) = value vi initial ve := by
  obtain ⟨hcell, houter⟩ := TissueWater.positive_volumes h
  have hsum := TissueWater.water_conserved alpha ne ni ve vi
  obtain ⟨_, _, hvi, hve, _⟩ := h
  refine ⟨⟨hi, hve.le, hvi.le⟩, ⟨hi, houter.le, hcell.le⟩, ?_⟩
  unfold value
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub vi, hsum]

end CranialWater

/-! ## R2. Filtered and recovered glucose amounts (mmol) in one interval.
A urinary carrier is a separate downstream requirement. -/
namespace RenalGlucose

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 - x1)
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ x0)
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) + x1) = x0)
end NSForgeExport

open NSForgeExport

/-- The same arithmetic as the zero-deficit ledger, with a donor debited
once for the unrecovered part only. -/
theorem donor_balance {available filtered recovered : ℝ}
    (h : admissible filtered recovered) (ha : filtered ≤ available) :
    let out := value filtered recovered
    satisfies filtered recovered ∧ out ∈ Set.Icc 0 filtered ∧
    0 ≤ available - out ∧ available - out = available - filtered + recovered ∧
    available - out + out = available := by
  have ho : OxygenBalance.NSForgeExport.admissible recovered 0 filtered :=
    ⟨h.1, le_rfl, h.2⟩
  obtain ⟨eq, _, hb⟩ := OxygenBalance.step ho
  have hm : OxygenBalance.NSForgeExport.value recovered 0 filtered = value filtered recovered := by
    unfold OxygenBalance.NSForgeExport.value value
    ring
  unfold OxygenBalance.NSForgeExport.satisfies at eq
  rw [hm, add_zero] at hb eq
  exact ⟨eq, hb, sub_nonneg.mpr (hb.2.trans ha), by unfold value; ring, sub_add_cancel _ _⟩

theorem threshold {filtered capacity : ℝ} (hf : 0 ≤ filtered) (hc : 0 ≤ capacity) :
    let recovered := min filtered capacity
    admissible filtered recovered ∧
    (value filtered recovered = 0 ↔ filtered ≤ capacity) ∧
    (0 < value filtered recovered ↔ capacity < filtered) := by
  have he : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ho := (OxygenBalance.capped_credit hf (le_refl 0) hc he).1
  have hz := OxygenBalance.repayment_iff hf (le_refl 0) hc he
  simp only [one_mul, OxygenBalance.NSForgeExport.admissible] at ho
  have h : admissible filtered (min filtered capacity) := ⟨hf, ho.2.2⟩
  have eq : value filtered (min filtered capacity) = 0 ↔ filtered ≤ capacity := by
    simpa [value, OxygenBalance.NSForgeExport.value, sub_eq_add_neg, add_comm] using hz
  have hn := (donor_balance h le_rfl).2.1.1
  exact ⟨h, eq, by rw [lt_iff_le_and_ne, and_iff_right hn, ne_comm, Ne, eq, not_le]⟩

end RenalGlucose

/-! ## G1. An allocation of lactate already removed from its source.
The unconverted portion is an accounting residual, not another withdrawal. -/
namespace LactateRecycling

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := ((x0 * x1) / (2 : ℝ))
def admissible (x0 x1 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ ((2 : ℝ) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((2 : ℝ) * (value x0 x1)) = (x1 * x0))
end NSForgeExport

open NSForgeExport

theorem allocation {fraction removed : ℝ} (h : admissible fraction removed) :
    satisfies fraction removed ∧ value fraction removed ∈ Set.Icc 0 (removed / 2) ∧
    (fraction = 0 → value fraction removed = 0) ∧
    (fraction = 1 → value fraction removed = removed / 2) := by
  obtain ⟨hr, hf, hu, hn⟩ := h
  have hb : removed * fraction ∈ Set.Icc 0 removed :=
    (BedGrant.regional_cap (share := fun _ : Fin 1 => fraction)
      hr (fun _ => hf) (by simpa using hu) 0).2.2
  have eq : satisfies fraction removed := by
    unfold satisfies value
    rw [mul_div_cancel₀ _ hn, mul_comm]
  refine ⟨eq, ?_, by intro hz; simp [hz, value], by intro hz; simp [hz, value]⟩
  unfold value
  rw [mul_comm fraction removed]
  exact ⟨div_nonneg hb.1 (by norm_num), div_le_div_of_nonneg_right hb.2 (by norm_num)⟩

/-- Three carbons per lactate and six per glucose. Only the allocated
fraction is converted. The fate of the residual is left unspecified. -/
theorem carbon_balance {fraction removed : ℝ} (h : admissible fraction removed) :
    let residual := removed * (1 - fraction)
    residual ∈ Set.Icc 0 removed ∧
    2 * value fraction removed + residual = removed ∧
    6 * value fraction removed + 3 * residual = 3 * removed := by
  have eq := (allocation h).1
  unfold satisfies at eq
  have hsplit : RenalBalance.NSForgeExport.admissible removed fraction :=
    ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨he, hb, _⟩ := RenalBalance.step hsplit le_rfl
  unfold RenalBalance.NSForgeExport.satisfies RenalBalance.NSForgeExport.value at he
  exact ⟨hb, by linarith only [eq, he], by linarith only [eq, he]⟩

end LactateRecycling

/-! ## H1. Shared baseline concentration in two plasma inflows (L) and
one absorbed parcel (mmol) carried by the portal inflow. -/
namespace HepaticInlet

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 + (x1 * x2)) + (x2 * x3)) / (x1 + x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ ((x1 + x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * (x1 + x3)) = (((x2 * x1) + (x2 * x3)) + x0))
end NSForgeExport

open NSForgeExport

theorem mixing {absorbed arterial baseline portal : ℝ}
    (h : admissible absorbed arterial baseline portal) :
    let inlet := value absorbed arterial baseline portal
    satisfies absorbed arterial baseline portal ∧
    inlet = baseline + absorbed / (arterial + portal) ∧
    inlet * (arterial + portal) =
      baseline * arterial + (baseline + absorbed / portal) * portal ∧
    inlet ∈ Set.Icc baseline (baseline + absorbed / portal) := by
  obtain ⟨ha, hp, _, hg, hn⟩ := h
  have eq : value absorbed arterial baseline portal = baseline + absorbed / (arterial + portal) := by
    unfold value
    field_simp
    ring
  have hc : satisfies absorbed arterial baseline portal := by
    unfold satisfies
    rw [eq, add_mul, div_mul_cancel₀ _ hn]
    ring
  refine ⟨hc, eq, ?_, ?_⟩
  · unfold satisfies at hc
    rw [hc, add_mul _ _ portal, div_mul_cancel₀ _ hp.ne']
    ring
  · rw [eq]
    exact ⟨le_add_of_nonneg_right (div_nonneg hg (add_nonneg ha hp.le)),
      add_le_add_right (div_le_div₀ hg le_rfl hp (le_add_of_nonneg_left ha)) _⟩

/-- Even with total plasma volume known, two distinct positive arterial
shares yield the same mixed concentration under the shared baseline. -/
theorem split_ambiguity {absorbed total baseline : ℝ}
    (ht : 0 < total) (hb : 0 ≤ baseline) (hg : 0 ≤ absorbed) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      admissible absorbed a baseline (total - a) ∧
      admissible absorbed b baseline (total - b) ∧
      value absorbed a baseline (total - a) = value absorbed b baseline (total - b) := by
  have good (a : ℝ) (ha : 0 < a) (hu : a < total) :
      admissible absorbed a baseline (total - a) :=
    ⟨ha.le, sub_pos.mpr hu, hb, hg, (add_pos ha (sub_pos.mpr hu)).ne'⟩
  have h1 := good (total / 4) (by positivity) (by linarith)
  have h2 := good (total / 2) (by positivity) (by linarith)
  refine ⟨total / 4, total / 2, by positivity, by linarith, h1, h2, ?_⟩
  rw [(mixing h1).2.1, (mixing h2).2.1, add_sub_cancel, add_sub_cancel]

end HepaticInlet

/-! ## D2 / P2. One export for amount divided by the sum of two
compatible positive/nonnegative weights. The physical interpretation and
units of the two weights must be fixed before invoking a specialization. -/
namespace MixedLevel

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (x0 / (x1 + x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ ((x1 + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * (x1 + x2)) = x0)
end NSForgeExport

open NSForgeExport

theorem balance {amount base extra : ℝ} (h : admissible amount base extra) :
    satisfies amount base extra ∧
    value amount base extra ∈ Set.Icc 0 (amount / base) ∧
    (extra = 0 → value amount base extra = amount / base) := by
  obtain ⟨ha, hb, he, hn⟩ := h
  exact ⟨div_mul_cancel₀ _ hn,
    ⟨div_nonneg ha (add_nonneg hb.le he), div_le_div_of_nonneg_left ha hb
      (le_add_of_nonneg_right he)⟩, by intro hz; simp [value, hz]⟩

/-- D2. Each contribution must equal the level in that source times
its actual carrier mass. In particular a missing carrier contributes zero. -/
theorem source_bounds {base extra retained incoming amount : ℝ}
    (hb : 0 < base) (he : 0 ≤ extra) (hr : 0 ≤ retained) (hi : 0 ≤ incoming)
    (ht : amount = retained * base + incoming * extra) :
    admissible amount base extra ∧
    value amount base extra ∈ Set.Icc (min retained incoming) (max retained incoming) ∧
    (extra = 0 → value amount base extra = retained) := by
  have hp := add_pos_of_pos_of_nonneg hb he
  have h : admissible amount base extra :=
    ⟨ht.symm ▸ add_nonneg (mul_nonneg hr hb.le) (mul_nonneg hi he), hb, he, hp.ne'⟩
  refine ⟨h, ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
  · rw [ht, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) he)
  · rw [ht, mul_add (max retained incoming)]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
  · intro hz
    rw [(balance h).2.2 hz, ht, hz, mul_zero, add_zero, mul_div_cancel_right₀ _ hb.ne']

/-- P2. The volume-equivalent outflow and the final plasma volume
use the same mixed level. Their solute amounts add up to the available stock. -/
theorem stock_bounds {available final outflow : ℝ} (h : admissible available final outflow) :
    let level := value available final outflow
    outflow * level ∈ Set.Icc 0 available ∧ final * level ∈ Set.Icc 0 available ∧
    final * level + outflow * level = available := by
  have ho := MixingReservoir.output_bounds h.1 h.2.1 h.2.2.1
  have eq := (balance h).1
  unfold satisfies at eq
  rw [mul_comm, add_mul] at eq
  refine ⟨ho, ⟨mul_nonneg h.2.1.le (balance h).2.1.1, ?_⟩, eq⟩
  exact (le_add_of_nonneg_right
    (show 0 ≤ outflow * value available final outflow from ho.1)).trans_eq eq

end MixedLevel

/-! ## L3. A supplied free-site concentration after competition.
The exported free fraction is an input to a subsequent binding ledger. -/
namespace UnboundFraction

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x1 / (x0 + x1))
def admissible (x0 x1 : ℝ) : Prop := (x1 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ ((x0 + x1) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) * (x1 + x0)) = x1)
end NSForgeExport

open NSForgeExport

/-- Both concentrations are in the same units. The resulting fraction
satisfies the strict lower and weak upper bounds required for protein binding. -/
theorem as_level {free kd : ℝ} (h : admissible free kd) :
    MixedLevel.NSForgeExport.admissible kd kd free ∧
    value free kd = MixedLevel.NSForgeExport.value kd kd free ∧
    satisfies free kd ∧ value free kd ∈ Set.Ioc 0 1 ∧
    (free = 0 → value free kd = 1) := by
  obtain ⟨hk, hf, _⟩ := h
  have hm : MixedLevel.NSForgeExport.admissible kd kd free :=
    ⟨hk.le, hk, hf, (add_pos_of_pos_of_nonneg hk hf).ne'⟩
  have eq : value free kd = MixedLevel.NSForgeExport.value kd kd free := by
    unfold value MixedLevel.NSForgeExport.value
    rw [add_comm]
  obtain ⟨hs, hb, hz⟩ := MixedLevel.balance hm
  rw [div_self hk.ne'] at hb hz
  refine ⟨hm, eq, ?_, ⟨div_pos hk (add_pos_of_nonneg_of_pos hf hk), eq.le.trans hb.2⟩, ?_⟩
  · unfold satisfies
    rw [eq]
    exact hs
  · exact fun hzero => eq.trans (hz hzero)

/-- At fixed positive dissociation constant, increasing available binding
sites strictly decreases the free fraction. -/
theorem site_dependence {free₁ free₂ kd : ℝ}
    (h : admissible free₁ kd) (hlt : free₁ < free₂) :
    admissible free₂ kd ∧ value free₂ kd < value free₁ kd := by
  obtain ⟨hk, hf, _⟩ := h
  have hp := add_pos_of_nonneg_of_pos hf hk
  have hs : free₁ + kd < free₂ + kd := by linarith
  exact ⟨⟨hk, hf.trans hlt.le, (hp.trans hs).ne'⟩, div_lt_div_of_pos_left hk hp hs⟩

end UnboundFraction

/-! ## A2. Preserve dry gas amount when converting between standard
dry volume and humid volume. Vapour pressure is supplied independently. -/
namespace WetVolume

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := (((x0 * x3) * x4) / (x2 * (x1 - x5)))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 > x5) ∧ (x5 ≥ (0 : ℝ)) ∧ (x4 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ ((x2 * (x1 - x5)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := ((((value x0 x1 x2 x3 x4 x5) * (x1 - x5)) * x2) = ((x0 * x3) * x4))
end NSForgeExport

open NSForgeExport

variable {dry pressure reference standard temperature vapour : ℝ}

/-- Zero dry volume has a well-defined zero wet volume. Only the inverse
change of volume basis is used here, with no division by sample size. -/
theorem roundtrip (h : admissible dry pressure reference standard temperature vapour) :
    let wet := value dry pressure reference standard temperature vapour
    satisfies dry pressure reference standard temperature vapour ∧
    wet * (pressure - vapour) * reference / (standard * temperature) = dry ∧
    (0 < wet ↔ 0 < dry) ∧ (dry = 0 → wet = 0) := by
  obtain ⟨_, hp, _, ht, hs, hr, hn⟩ := h
  have eq : satisfies dry pressure reference standard temperature vapour := by
    unfold satisfies value
    rw [mul_assoc _ (pressure - vapour), mul_comm (pressure - vapour),
      div_mul_cancel₀ _ hn]
  refine ⟨eq, ?_, ?_, ?_⟩
  · unfold satisfies at eq
    rw [eq, mul_assoc dry, mul_div_cancel_right₀ _ (mul_pos hs ht).ne']
  · unfold value
    rw [lt_div_iff₀ (mul_pos hr (sub_pos.mpr hp)), zero_mul,
      ← zero_mul temperature, mul_lt_mul_iff_left₀ ht,
      ← zero_mul standard, mul_lt_mul_iff_left₀ hs]
    simp
  · intro hz
    simp [value, hz]

/-- Each dry component uses the same positive humid sample volume.
The empty sample cannot be used to infer pressure fractions. -/
theorem partial_pressures {n : ℕ} (component : Fin n → ℝ)
    (h : admissible dry pressure reference standard temperature vapour) (hd : 0 < dry)
    (hc : ∀ i, 0 ≤ component i) (htotal : ∑ i, component i = dry) :
    let wet := value dry pressure reference standard temperature vapour
    let pp := fun i => component i * standard * temperature / (wet * reference)
    (∀ i, 0 ≤ pp i) ∧ (∑ i, pp i) + vapour = pressure := by
  obtain ⟨eq, _, hw, _⟩ := roundtrip h
  have hwet := hw.mpr hd
  obtain ⟨_, _, _, ht, hs, hr, _⟩ := h
  unfold satisfies at eq
  refine ⟨fun i => div_nonneg (mul_nonneg (mul_nonneg (hc i) hs.le) ht.le)
    (mul_pos hwet hr).le, ?_⟩
  rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, htotal]
  apply (eq_sub_iff_add_eq).mp
  rw [div_eq_iff (mul_pos hwet hr).ne', ← eq]
  ring

end WetVolume

/-! ## C2. One implicit contact at a fixed local bicarbonate target.
This is a scalar update, not a convergence result for a coupled solver. -/
namespace CapillaryHydration

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (((x0 * x2) + x1) / (x0 + (1 : ℝ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ ((x0 + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) - x1) = (x0 * (x2 - (value x0 x1 x2))))
end NSForgeExport

open NSForgeExport

/-- Map nonnegative concentrations to the existing two-source mixture
with weights one and exposure. Neither concentration has a unit upper bound. -/
theorem mixed_step {exposure prior target : ℝ} (h : admissible exposure prior target) :
    satisfies exposure prior target ∧
    value exposure prior target ∈ Set.Icc (min prior target) (max prior target) ∧
    (exposure = 0 → value exposure prior target = prior) := by
  obtain ⟨hp, ht, he, hn⟩ := h
  obtain ⟨_, hb, hz⟩ := MixedLevel.source_bounds zero_lt_one he hp ht
    (show exposure * target + prior = prior * 1 + target * exposure by ring)
  have eq : value exposure prior target =
      MixedLevel.NSForgeExport.value (exposure * target + prior) 1 exposure := by
    unfold value MixedLevel.NSForgeExport.value
    rw [add_comm exposure 1]
  refine ⟨?_, eq.symm ▸ hb, fun hzero => eq.trans (hz hzero)⟩
  unfold satisfies value
  field_simp
  ring

open Filter Topology

/-- The residual is signed. In the limit only exposure varies. -/
theorem residual {exposure prior target : ℝ} (h : admissible exposure prior target) :
    target - value exposure prior target = (target - prior) / (exposure + 1) ∧
    Tendsto (fun x => value x prior target) atTop (𝓝 target) := by
  obtain ⟨hp, ht, he, _⟩ := h
  have gap (x : ℝ) (hx : 0 ≤ x) :
      target - value x prior target = (target - prior) / (x + 1) := by
    have hn : 0 < x + 1 := by positivity
    have eq := (mixed_step (show admissible x prior target from ⟨hp, ht, hx, hn.ne'⟩)).1
    unfold satisfies at eq
    rw [eq_div_iff hn.ne']
    linarith only [eq]
  have htop : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hz := (htop.const_div_atTop (target - prior)).const_sub target
  rw [sub_zero] at hz
  refine ⟨gap exposure he, hz.congr' ((eventually_ge_atTop (0 : ℝ)).mono ?_)⟩
  intro x hx
  dsimp
  rw [← gap x hx, sub_sub_cancel]

end CapillaryHydration

/-! ## G2 / P3. One signed uptake from a perfused parcel. Gas and parent
drug use distinct physical units and share one scalar export. Positive
uptake enters tissue. The mapping to W1 is algebraic only. -/
namespace PerfusedExchange

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((x2 * ((x0 * x1) - (x3 * x4))) / (x1 + (x2 * x3)))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ ((x1 + (x2 * x3)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) * (x1 + (x2 * x3))) = (x2 * ((x0 * x1) - (x4 * x3))))
end NSForgeExport

open NSForgeExport

/-- The interval is closed because either donor may be empty. For
positive pools and a positive parcel, the W1 result gives strict bounds. -/
theorem donor_bounds {blood capacity contact parcel tissue : ℝ}
    (h : admissible blood capacity contact parcel tissue) :
    let delta := value blood capacity contact parcel tissue
    let alpha := contact * (capacity + parcel) / (capacity + contact * parcel)
    satisfies blood capacity contact parcel tissue ∧
    delta ∈ Set.Icc (-tissue) blood ∧ alpha ∈ Set.Icc 0 1 ∧
    delta = TissueWater.Shift.NSForgeExport.value alpha parcel capacity blood tissue ∧
    (0 < blood → 0 < tissue → 0 < parcel → delta ∈ Set.Ioo (-tissue) blood) := by
  obtain ⟨hb, ht, hv, hk, hc, hu, hn⟩ := h
  have hp := add_pos_of_pos_of_nonneg hk (mul_nonneg hc hv)
  have hs := add_pos_of_nonneg_of_pos hv hk
  let alpha := contact * (capacity + parcel) / (capacity + contact * parcel)
  have ha : alpha ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hc (add_nonneg hk.le hv)) hp.le,
      (div_le_one hp).mpr (by linarith [mul_le_of_le_one_left hk.le hu])⟩
  have hm : value blood capacity contact parcel tissue =
      TissueWater.Shift.NSForgeExport.value alpha parcel capacity blood tissue := by
    unfold value TissueWater.Shift.NSForgeExport.value alpha
    rw [add_comm parcel capacity]
    have hsum : 0 < capacity + parcel := by positivity
    field_simp
    ring
  refine ⟨?_, ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ha, hm, ?_⟩
  · unfold satisfies value
    rw [div_mul_cancel₀ _ hn, mul_comm tissue parcel]
  · linarith only [mul_nonneg ht hk.le, mul_nonneg hc (mul_nonneg hb hk.le)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hb hk.le),
      mul_nonneg (mul_nonneg hc hv) ht, mul_nonneg hb (mul_nonneg hc hv)]
  · intro hb' ht' hv'
    obtain ⟨htissue, hblood⟩ := TissueWater.positive_volumes
      (show TissueWater.Shift.NSForgeExport.admissible alpha parcel capacity blood tissue
        from ⟨hk, hv', ht', hb', ha.1, ha.2, hs.ne'⟩)
    rw [hm]
    exact ⟨by linarith only [htissue], sub_pos.mp hblood⟩

/-- The indexed parcels must not overlap. Each signed amount is posted
once on each side of its regional balance. -/
theorem regional_balance {n : ℕ} (blood capacity contact parcel tissue : Fin n → ℝ)
    (h : ∀ i, admissible (blood i) (capacity i) (contact i) (parcel i) (tissue i)) :
    let delta := fun i => value (blood i) (capacity i) (contact i) (parcel i) (tissue i)
    (∀ i, 0 ≤ blood i - delta i ∧ 0 ≤ tissue i + delta i) ∧
    (∑ i, (tissue i + delta i)) + (∑ i, (blood i - delta i)) =
      (∑ i, tissue i) + ∑ i, blood i := by
  constructor
  · intro i
    have hi := (donor_bounds (h i)).2.1
    exact ⟨sub_nonneg.mpr hi.2, by linarith only [hi.1]⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [(donor_bounds (h i)).2.2.2.1]
    exact TissueWater.water_conserved _ _ _ _ _

/-- Zero blood amount alone is insufficient to exclude reverse transfer
when a positive parcel is passing the tissue. -/
theorem no_flow {blood capacity contact parcel tissue : ℝ}
    (h : admissible blood capacity contact parcel tissue) :
    let delta := value blood capacity contact parcel tissue
    (delta = 0 ↔ contact = 0 ∨ blood * capacity = parcel * tissue) ∧
    (parcel = 0 → blood = 0 → delta = 0) := by
  obtain ⟨_, _, _, _, _, _, hn⟩ := h
  constructor
  · simp [value, div_eq_zero_iff, hn, mul_eq_zero, sub_eq_zero]
  · intro hv hb
    simp [value, hv, hb]

end PerfusedExchange

/-! ## M2. One frozen-load pass. Products and unattributed conversion
are measured in parent equivalents, not unadjusted product masses. -/
namespace SaturablePass

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 * x1) / (x1 + x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ ((x1 + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((x2 * (value x0 x1 x2)) = (x1 * (x0 - (value x0 x1 x2))))
end NSForgeExport

open NSForgeExport

theorem removal_bounds {available drive load : ℝ} (h : admissible available drive load) :
    satisfies available drive load ∧
    value available drive load ∈ Set.Icc 0 available ∧
    (value available drive load = 0 ↔ available = 0 ∨ drive = 0) := by
  obtain ⟨ha, hl, hd, hn⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold satisfies value
    field_simp
    ring
  · have hb := MixingReservoir.output_bounds ha hl hd
    rw [← mul_div_assoc, mul_comm drive available, add_comm load drive] at hb
    exact hb
  · simp [value, div_eq_zero_iff, hn, mul_eq_zero]

theorem products {n : ℕ} (share : Fin n → ℝ) {available drive load : ℝ}
    (h : admissible available drive load) (hs : ∀ i, 0 ≤ share i) (ht : ∑ i, share i ≤ 1) :
    let removed := value available drive load
    let known := ∑ i, removed * share i
    let unassigned := removed * (1 - ∑ i, share i)
    known ∈ Set.Icc 0 removed ∧ 0 ≤ unassigned ∧ 0 ≤ available - removed ∧
    known + unassigned = removed ∧ available - removed + known + unassigned = available := by
  have hm := (removal_bounds h).2.1
  obtain ⟨hb, eq⟩ := BedGrant.total_budget hm.1 hs ht
    (filtered := fun i => value available drive load * share i)
    (fun i => ⟨mul_nonneg hm.1 (hs i), le_rfl⟩)
  unfold BedGrant.NSForgeExport.value at eq
  refine ⟨hb, mul_nonneg hm.1 (sub_nonneg.mpr ht), sub_nonneg.mpr hm.2, ?_, ?_⟩
  · rw [eq]
    ring
  · rw [eq]
    ring

end SaturablePass

/-! ## N2. All depots exchange against the same updated plasma inventory.
The two-depot model is the case n = 2. -/
namespace MixedLevel

open NSForgeExport

theorem shared_plasma {n : ℕ} (depot forward backward : Fin n → ℝ) {plasma : ℝ}
    (hp : 0 ≤ plasma) (hd : ∀ i, 0 ≤ depot i)
    (hf : ∀ i, 0 ≤ forward i) (hb : ∀ i, 0 ≤ backward i) :
    let amount := plasma + ∑ i, forward i * depot i / (1 + forward i)
    let extra := ∑ i, backward i / (1 + forward i)
    let p := value amount 1 extra
    let d := fun i => (depot i + backward i * p) / (1 + forward i)
    admissible amount 1 extra ∧ 0 ≤ p ∧
    (∀ i, 0 ≤ d i ∧ d i - depot i = backward i * p - forward i * d i) ∧
    p + (∑ i, d i) = plasma + ∑ i, depot i := by
  let sent := fun i => forward i * depot i / (1 + forward i)
  let weight := fun i => backward i / (1 + forward i)
  let amount := plasma + ∑ i, sent i
  let extra := ∑ i, weight i
  let p := value amount 1 extra
  let d := fun i => (depot i + backward i * p) / (1 + forward i)
  have hpos (i) := add_pos_of_pos_of_nonneg zero_lt_one (hf i)
  have ha : 0 ≤ amount := add_nonneg hp (Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hf i) (hd i)) (hpos i).le)
  have he : 0 ≤ extra := Finset.sum_nonneg fun i _ => div_nonneg (hb i) (hpos i).le
  have h : admissible amount 1 extra :=
    ⟨ha, zero_lt_one, he, (add_pos_of_pos_of_nonneg zero_lt_one he).ne'⟩
  obtain ⟨eq, hlevel, _⟩ := balance h
  have hn : 0 ≤ p := hlevel.1
  refine ⟨h, hn, ?_, ?_⟩
  · intro i
    have hi := hpos i
    refine ⟨div_nonneg (add_nonneg (hd i) (mul_nonneg (hb i) hn)) hi.le, ?_⟩
    change d i - depot i = backward i * p - forward i * d i
    unfold d
    field_simp
    ring
  · have heq : (∑ i, (d i + sent i)) = ∑ i, (depot i + weight i * p) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hpos i
      unfold d sent weight
      field_simp
      ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at heq
    change p * (1 + ∑ i, weight i) = plasma + ∑ i, sent i at eq
    change p + (∑ i, d i) = plasma + ∑ i, depot i
    linarith only [heq, eq]

end MixedLevel

/-! ## L4. Simultaneous two-way phase transfer. Both nonnegative
exposures are independent and either one may vanish. -/
namespace PhaseTransfer

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) - (x2 * x3)) / ((x1 + x3) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (((x1 + x3) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((value x0 x1 x2 x3) = ((x1 * (x0 - (value x0 x1 x2 x3))) - (x3 * (x2 + (value x0 x1 x2 x3)))))
end NSForgeExport

open NSForgeExport

/-- Express net transfer as the difference of two bounded terms with
the same denominator. Post the net amount only once in each phase. -/
theorem donor_bounds {donor forward receiver backward : ℝ}
    (h : admissible donor forward receiver backward) :
    let delta := value donor forward receiver backward
    satisfies donor forward receiver backward ∧
    delta ∈ Set.Icc (-receiver) donor ∧
    0 ≤ donor - delta ∧ 0 ≤ receiver + delta ∧
    (donor - delta) + (receiver + delta) = donor + receiver := by
  obtain ⟨ha, hb, hf, hr, hn⟩ := h
  have h1 := (SaturablePass.removal_bounds
    (show SaturablePass.NSForgeExport.admissible donor forward (backward + 1)
      from ⟨ha, by positivity, hf, by positivity⟩)).2.1
  have h2 := (SaturablePass.removal_bounds
    (show SaturablePass.NSForgeExport.admissible receiver backward (forward + 1)
      from ⟨hb, by positivity, hr, by positivity⟩)).2.1
  have hm : value donor forward receiver backward =
      SaturablePass.NSForgeExport.value donor forward (backward + 1) -
      SaturablePass.NSForgeExport.value receiver backward (forward + 1) := by
    unfold value SaturablePass.NSForgeExport.value
    rw [← add_assoc forward backward, ← add_assoc backward forward,
      add_comm backward forward, sub_div]
  have lo : -receiver ≤ value donor forward receiver backward := by
    rw [hm]
    linarith only [h1.1, h2.2]
  have hi : value donor forward receiver backward ≤ donor := by
    rw [hm]
    linarith only [h1.2, h2.1]
  refine ⟨?_, ⟨lo, hi⟩, sub_nonneg.mpr hi, by linarith only [lo], by ring⟩
  unfold satisfies value
  field_simp
  ring

/-- A positive second-phase volume permits eliminating the reverse
coefficient's reciprocal. Zero volume requires a separate branch. -/
theorem scaled {donor forward receiver drive volume : ℝ}
    (ha : 0 ≤ donor) (hb : 0 ≤ receiver) (hf : 0 ≤ forward)
    (hd : 0 ≤ drive) (hv : 0 < volume) :
    admissible donor forward receiver (drive / volume) ∧
    0 < (1 + forward) * volume + drive ∧
    value donor forward receiver (drive / volume) =
      (donor * forward * volume - receiver * drive) / ((1 + forward) * volume + drive) := by
  have hr := div_nonneg hd hv.le
  have hp : 0 < forward + drive / volume + 1 := by positivity
  have hs : 0 < (1 + forward) * volume + drive := by positivity
  refine ⟨⟨ha, hb, hf, hr, hp.ne'⟩, hs, ?_⟩
  unfold value
  rw [div_eq_div_iff hp.ne' hs.ne']
  field_simp
  ring

end PhaseTransfer

namespace MixedLevel
open NSForgeExport

/-- S3. Two competing exits use the same retained stock. Each contact
is a nonnegative rate multiplied by the duration of this step. -/
theorem competing_exits {amount a b : ℝ} (hv : 0 ≤ amount) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let retained := value amount 1 (a + b)
    admissible amount 1 (a + b) ∧ retained ∈ Set.Icc 0 amount ∧
    a * retained ∈ Set.Icc 0 amount ∧ b * retained ∈ Set.Icc 0 amount ∧
    retained + a * retained + b * retained = amount ∧ a * retained + b * retained ≤ amount := by
  have h : admissible amount 1 (a + b) := ⟨hv, zero_lt_one, add_nonneg ha hb, by positivity⟩
  obtain ⟨hs, ht, eq⟩ := stock_bounds h
  rw [one_mul] at ht
  rw [one_mul, add_mul] at eq
  rw [add_mul] at hs
  have h₁ := mul_nonneg ha ht.1
  have h₂ := mul_nonneg hb ht.1
  exact ⟨h, ht, ⟨h₁, (le_add_of_nonneg_right h₂).trans hs.2⟩,
    ⟨h₂, (le_add_of_nonneg_left h₁).trans hs.2⟩, (add_assoc _ _ _).trans eq, hs.2⟩

end MixedLevel

/-! ## R4. Response to an efficacy-weighted signal with receptor reserve. -/
namespace ReceptorReserve

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := ((x1 * (x0 + (1 : ℝ))) / ((x0 * x1) + (1 : ℝ)))
def admissible (x0 x1 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (((x0 * x1) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) * ((1 : ℝ) + (x0 * x1))) = (x1 * ((1 : ℝ) + x0)))
end NSForgeExport

open NSForgeExport

/-- A weighted mean of signal and full response. The reserve weight
vanishes at zero signal or zero reserve. -/
theorem response_bounds {reserve signal : ℝ} (h : admissible reserve signal) :
    satisfies reserve signal ∧ value reserve signal ∈ Set.Icc signal 1 ∧
    (signal = 0 → value reserve signal = 0) ∧ (signal = 1 → value reserve signal = 1) ∧
    (reserve = 0 → value reserve signal = signal) := by
  obtain ⟨hs, hu, hr, hn⟩ := h
  obtain ⟨_, hb, hz⟩ := MixedLevel.source_bounds zero_lt_one (mul_nonneg hr hs) hs zero_le_one
    (show signal * (1 + reserve) = signal * 1 + 1 * (reserve * signal) by ring)
  rw [min_eq_left hu, max_eq_right hu] at hb
  have eq : value reserve signal =
      MixedLevel.NSForgeExport.value (signal * (1 + reserve)) 1 (reserve * signal) := by
    unfold value MixedLevel.NSForgeExport.value
    rw [add_comm reserve, add_comm (reserve * signal)]
  refine ⟨?_, eq.symm ▸ hb, ?_, ?_, ?_⟩
  · unfold satisfies value
    rw [add_comm 1 (reserve * signal), div_mul_cancel₀ _ hn, add_comm reserve]
  · intro h0
    simp [value, h0]
  · intro h1
    exact (eq.trans (le_antisymm hb.2 (h1.ge.trans hb.1)))
  · intro h0
    exact eq.trans (hz (by rw [h0, zero_mul]))

open Filter Topology

/-- Positive efficacy gives a unique half-maximal concentration. The peak
is the high-concentration limit and can be below one for a partial agonist. -/
theorem single_ligand {reserve efficacy kd : ℝ}
    (hr : 0 ≤ reserve) (he : 0 < efficacy) (hu : efficacy ≤ 1) (hk : 0 < kd) :
    let response := fun c : ℝ => value reserve (efficacy * c / (kd + c))
    let peak := efficacy * (1 + reserve) / (1 + reserve * efficacy)
    let half := kd / (1 + reserve * efficacy)
    Tendsto response atTop (𝓝 peak) ∧
    ∀ c : ℝ, 0 ≤ c → admissible reserve (efficacy * c / (kd + c)) ∧
      response c = peak * (c / (half + c)) ∧ (response c = peak / 2 ↔ c = half) := by
  let peak := efficacy * (1 + reserve) / (1 + reserve * efficacy)
  let half := kd / (1 + reserve * efficacy)
  have hp : 0 < peak := by unfold peak; positivity
  have hh : 0 < half := by unfold half; positivity
  have form (c : ℝ) (hc : 0 ≤ c) :
      value reserve (efficacy * c / (kd + c)) = peak * (c / (half + c)) := by
    have hd : 0 < kd + c := by positivity
    have hs : 0 < reserve * (efficacy * c / (kd + c)) + 1 := by positivity
    unfold value
    apply (div_eq_iff hs.ne').mpr
    unfold peak half
    field_simp
    ring
  constructor
  · have ht : Tendsto (fun c : ℝ => half + c) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have hz := (ht.const_div_atTop (peak * half)).const_sub peak
    rw [sub_zero] at hz
    refine hz.congr' ((eventually_ge_atTop (0 : ℝ)).mono ?_)
    intro c hc
    change peak - peak * half / (half + c) = value reserve (efficacy * c / (kd + c))
    rw [form c hc]
    have hd : 0 < half + c := by positivity
    field_simp
    ring
  · intro c hc
    have hd : 0 < kd + c := by positivity
    have hs : efficacy * c / (kd + c) ≤ 1 := (div_le_one hd).mpr
      ((mul_le_of_le_one_left hc hu).trans (le_add_of_nonneg_left hk.le))
    refine ⟨⟨by positivity, hs, hr, by positivity⟩, form c hc, ?_⟩
    change value reserve (efficacy * c / (kd + c)) = peak / 2 ↔ c = half
    rw [form c hc, show peak / 2 = peak * (1 / 2) by ring, mul_right_inj' hp.ne',
      div_eq_iff (add_pos_of_pos_of_nonneg hh hc).ne']
    constructor <;> intro h <;> linarith

end ReceptorReserve

/-! ## V5. Dry carrier split for a feasible saturated stream.
Normalize by the strictly positive incoming dry carrier amount. -/
namespace VaporSplit

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := ((x1 * (x0 - (1 : ℝ))) / (x0 * (x1 - (1 : ℝ))))
def admissible (x0 x1 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x1 < (1 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x0 < (1 : ℝ)) ∧ (x1 ≤ x0) ∧ ((x0 * (x1 - (1 : ℝ))) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((((value x0 x1) * x0) * ((1 : ℝ) - x1)) = (x1 * ((1 : ℝ) - x0)))
end NSForgeExport

open NSForgeExport

/-- The export uses a negative numerator for positive targets and a
strictly negative denominator. The saturation bound keeps the split feasible. -/
theorem split_bounds {s t : ℝ} (h : admissible s t) :
    satisfies s t ∧ value s t ∈ Set.Icc 0 1 ∧
    (t = 0 → value s t = 0) ∧ (t = s → value s t = 1) := by
  obtain ⟨ht, htu, hs, hsu, hts, hn⟩ := h
  have hd := mul_neg_of_pos_of_neg hs (sub_neg.mpr htu)
  unfold satisfies value
  refine ⟨?_, ⟨div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht
    (sub_nonpos.mpr hsu.le)) hd.le, (div_le_one_of_neg hd).mpr ?_⟩, ?_, ?_⟩
  · have eq := div_mul_cancel₀ (t * (s - 1)) hn
    linarith only [eq]
  · linarith only [hts]
  · intro hz
    simp [hz]
  · intro he
    rw [← he] at hn ⊢
    exact div_self hn

/-- With a physical split, the normalized outlet cannot exceed saturation.
Matching a requested fraction is equivalent to feasibility and the unique
split returned by the export, including both endpoints. -/
theorem outlet_iff {s x : ℝ} (hs : 0 < s) (hsu : s < 1) (hx : x ∈ Set.Icc 0 1) (t : ℝ) :
    let outlet := x * s / (x * s + (1 - s))
    outlet ∈ Set.Icc 0 s ∧ (outlet = t ↔ admissible s t ∧ x = value s t) := by
  have hxs := mul_nonneg hx.1 hs.le
  have hgap := sub_pos.mpr hsu
  have hd := add_pos_of_nonneg_of_pos hxs hgap
  have hb : x * s / (x * s + (1 - s)) ∈ Set.Icc 0 s := by
    refine ⟨div_nonneg hxs hd.le, (div_le_iff₀ hd).mpr ?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hs.le hgap.le)]
  refine ⟨hb, ?_, ?_⟩
  · intro eq
    rw [eq] at hb
    have htu := hb.2.trans_lt hsu
    have hn := (mul_neg_of_pos_of_neg hs (sub_neg.mpr htu)).ne
    refine ⟨⟨hb.1, htu, hs, hsu, hb.2, hn⟩, (eq_div_iff hn).mpr ?_⟩
    linarith only [(div_eq_iff hd.ne').mp eq]
  · rintro ⟨h, he⟩
    have eq := (split_bounds h).1
    unfold satisfies at eq
    rw [← he] at eq
    apply (div_eq_iff hd.ne').mpr
    linarith only [eq]

end VaporSplit

/-! ## H3. Mix functional binding capacities at a common oxygen tension.
The capacity share stays fixed when comparing two tensions. -/
namespace FetalSaturation

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((0 : ℝ) - x0) * (x2 - (1 : ℝ))) + (x1 * x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((value x0 x1 x2) = ((((1 : ℝ) - x2) * x0) + (x2 * x1)))
end NSForgeExport

open NSForgeExport

/-- A convex combination includes both pure components, even when
the adult capacity vanishes. -/
theorem mix_bounds {a b f : ℝ} (h : admissible a b f) :
    satisfies a b f ∧
    value a b f ∈ Set.Icc (min a b) (max a b) ∧ value a b f ∈ Set.Icc 0 1 ∧
    (f = 0 → value a b f = a) ∧ (f = 1 → value a b f = b) := by
  obtain ⟨ha, hau, hb, hbu, hf, hfu⟩ := h
  have eq : value a b f = (1 - f) * a + f * b := by unfold value; ring
  have hbnd : value a b f ∈ Set.Icc (min a b) (max a b) := by
    rw [eq]
    exact convex_Icc (𝕜 := ℝ) (min a b) (max a b)
      (show a ∈ Set.Icc (min a b) (max a b) from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show b ∈ Set.Icc (min a b) (max a b) from ⟨min_le_right _ _, le_max_right _ _⟩)
      (sub_nonneg.mpr hfu) hf (sub_add_cancel 1 f)
  exact ⟨eq, hbnd, ⟨(le_min ha hb).trans hbnd.1, hbnd.2.trans (max_le hau hbu)⟩,
    by intro hz; simp [value, hz], by intro ho; simp [value, ho]⟩

/-- Both saturation curves must be strictly increasing on the same domain.
Their increments belong to the open positive ray, which is convex. -/
theorem strict_mono {a b : ℝ → ℝ} {domain : Set ℝ} {f : ℝ}
    (ha : StrictMonoOn a domain) (hb : StrictMonoOn b domain) (hf : f ∈ Set.Icc 0 1) :
    StrictMonoOn (fun p => value (a p) (b p) f) domain := by
  intro p hp q hq hlt
  have gap := convex_Ioi (𝕜 := ℝ) (0 : ℝ)
    (show a q - a p ∈ Set.Ioi 0 from sub_pos.mpr (ha hp hq hlt))
    (show b q - b p ∈ Set.Ioi 0 from sub_pos.mpr (hb hp hq hlt))
    (sub_nonneg.mpr hf.2) hf.1 (sub_add_cancel 1 f)
  rw [Set.mem_Ioi, smul_eq_mul, smul_eq_mul] at gap
  change value (a p) (b p) f < value (a q) (b q) f
  unfold value
  linarith only [gap]

end FetalSaturation

/-! ## I1. Interpolate between an independently measured zero and span.
The reference dry fraction is strictly positive. -/
namespace OpticalSpan

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x1 * (x0 - x3)) / (x2 - x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 ≥ (0 : ℝ)) ∧ (x2 > x3) ∧ (x0 ≥ x3) ∧ (x0 ≤ x2) ∧ (x1 > (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ ((x2 - x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * (x2 - x3)) = (x1 * (x0 - x3)))
end NSForgeExport

open NSForgeExport

theorem span_bounds {y r s z : ℝ} (h : admissible y r s z) :
    satisfies y r s z ∧ value y r s z ∈ Set.Icc 0 r ∧
    (y = z → value y r s z = 0) ∧ (y = s → value y r s z = r) := by
  obtain ⟨_, hs, hy, hu, hr, _, hn⟩ := h
  have hd := sub_pos.mpr hs
  exact ⟨div_mul_cancel₀ _ hn, ⟨div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hy)) hd.le,
    (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hu z) hr.le)⟩,
    by intro hz; simp [value, hz], by intro he; rw [value, he, mul_div_cancel_right₀ _ hn]⟩

/-- A candidate fraction reproduces the observation exactly when it
is the value recovered from the two calibration points. -/
theorem inverse_iff {y r s z : ℝ} (h : admissible y r s z) (fraction : ℝ) :
    z + fraction * (s - z) / r = y ↔ fraction = value y r s z := by
  obtain ⟨_, _, _, _, hr, _, hn⟩ := h
  rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hr.ne', value, eq_div_iff hn, mul_comm (y - z)]

end OpticalSpan

/-! ## T2. Remove a signed linear baseline drift from a sampled
temperature decrement. The sampling intervals can have unequal widths. -/
namespace BaselineDrift

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((0 : ℝ) - x0) * x2) + x1)
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (x1 = ((value x0 x1 x2) + (x2 * x0)))
end NSForgeExport

open NSForgeExport

/-- At the supplied right-end sample times, subtracting rate times
the time moment recovers the finite area of the undrifted samples. -/
theorem sample_window {n : ℕ} (clean time dt : Fin n → ℝ) (rate : ℝ)
    (ht : ∀ i, 0 ≤ time i) (hd : ∀ i, 0 ≤ dt i) :
    let moment := ∑ i, time i * dt i
    let observed := ∑ i, (clean i + rate * time i) * dt i
    admissible moment observed rate ∧ satisfies moment observed rate ∧
    value moment observed rate = ∑ i, clean i * dt i := by
  have eq : (∑ i, (clean i + rate * time i) * dt i) =
      (∑ i, clean i * dt i) + rate * ∑ i, time i * dt i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (ht i) (hd i)), ?_, ?_⟩
  · unfold satisfies value
    ring
  · unfold value
    rw [eq]
    ring

/-- The entire area interval is valid even when it straddles zero.
Only a strictly positive lower endpoint permits the inverse-area bounds. -/
theorem inverse_bounds {moment observed rate lower upper : ℝ}
    (h : admissible moment observed rate) (hr : rate ∈ Set.Icc lower upper) :
    let corrected := value moment observed rate
    let low := value moment observed upper
    let high := value moment observed lower
    satisfies moment observed rate ∧ corrected ∈ Set.Icc low high ∧
    ∀ k : ℝ, 0 < k → 0 < low → 0 < corrected ∧ k / corrected ∈ Set.Icc (k / high) (k / low) := by
  have hb : value moment observed rate ∈
      Set.Icc (value moment observed upper) (value moment observed lower) := by
    have hm : 0 ≤ moment := h
    unfold value
    exact ⟨add_le_add_left (mul_le_mul_of_nonpos_left hr.2 (sub_nonpos.mpr hm)) _,
      add_le_add_left (mul_le_mul_of_nonpos_left hr.1 (sub_nonpos.mpr hm)) _⟩
  refine ⟨by unfold satisfies value; ring, hb, ?_⟩
  intro k hk hl
  have hc := hl.trans_le hb.1
  exact ⟨hc, div_le_div_of_nonneg_left hk.le hc hb.2, div_le_div_of_nonneg_left hk.le hl hb.1⟩

end BaselineDrift

/-! ## C5. Separate unpaired citrate and the 1:1 calcium complex.
All terms in each identity have a common volume basis. -/
namespace CitratePair

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (((0 : ℝ) - x0) + x1)
def admissible (x0 x1 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ x1)
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) + x0) = x1)
end NSForgeExport

open NSForgeExport

/-- The unpaired pool is the existing bounded difference with arguments
reversed. No division by total citrate is required for an empty pool. -/
theorem unpaired_bounds {paired total : ℝ} (h : admissible paired total) :
    value paired total = RenalGlucose.NSForgeExport.value total paired ∧
    satisfies paired total ∧ value paired total ∈ Set.Icc 0 total ∧
    (paired = total → value paired total = 0) := by
  have eq : value paired total = RenalGlucose.NSForgeExport.value total paired := by
    unfold value RenalGlucose.NSForgeExport.value
    ring
  obtain ⟨hs, hb, _⟩ := RenalGlucose.donor_balance
    (show RenalGlucose.NSForgeExport.admissible total paired from h) le_rfl
  unfold satisfies
  rw [eq]
  exact ⟨rfl, hs, hb, by intro he; simp [RenalGlucose.NSForgeExport.value, he]⟩

/-- An actual transfer of p complexes debits p calcium and p citrate.
Unpaired citrate can leave independently without using any paired stock. -/
theorem transfer {paired total calcium u p : ℝ}
    (h : admissible paired total) (hc : paired ≤ calcium)
    (hu : u ∈ Set.Icc 0 (value paired total)) (hp : p ∈ Set.Icc 0 paired) :
    let remaining := total - (u + p)
    admissible (paired - p) remaining ∧ paired - p ≤ calcium - p ∧
    value (paired - p) remaining = value paired total - u ∧
    (calcium - p) - (paired - p) = calcium - paired ∧
    remaining + u + p = total ∧ (calcium - p) + p = calcium := by
  have eq := (unpaired_bounds h).2.1
  unfold satisfies at eq
  have hpair := sub_nonneg.mpr hp.2
  have ht : paired - p ≤ total - (u + p) := by linarith only [hu.2, eq]
  refine ⟨⟨hpair.trans ht, hpair, ht⟩, sub_le_sub_right hc p, ?_, ?_, ?_, sub_add_cancel _ _⟩
  · unfold value
    ring
  · ring
  · ring

end CitratePair

/-! ## C4. Fixed formal charges for calcium, magnesium and citrate.
Other ions and the remaining charge of binding partners are separate. -/
namespace CitrateCharge

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((2 : ℝ) * x0) - ((3 : ℝ) * x1)) + ((2 : ℝ) * x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) + ((3 : ℝ) * x1)) = ((2 : ℝ) * (x0 + x2)))
end NSForgeExport

open NSForgeExport

/-- Removing one calcium and one citrate from the separate terms adds
one complex of charge −1. The total charge contribution is unchanged. -/
theorem pair_invariant {ca cit mg paired : ℝ} (h : admissible ca cit mg)
    (hc : paired ≤ ca) (hp : paired ∈ Set.Icc 0 cit) :
    let unpaired := CitratePair.NSForgeExport.value paired cit
    satisfies ca cit mg ∧ admissible (ca - paired) unpaired mg ∧
    value ca cit mg = value (ca - paired) unpaired mg - paired := by
  obtain ⟨_, eq, hb, _⟩ := CitratePair.unpaired_bounds
    (show CitratePair.NSForgeExport.admissible paired cit from ⟨h.2.2, hp⟩)
  unfold CitratePair.NSForgeExport.satisfies at eq
  refine ⟨by unfold satisfies value; ring, ⟨sub_nonneg.mpr hc, h.2.1, hb.1⟩, ?_⟩
  unfold value
  rw [mul_sub]
  linarith only [eq]

/-- Within the donor budgets, withdrawing unpaired citrate u and
complexes p preserves the charge including sodium exactly for 3u+p
sodium equivalents. The condition does not predict sodium availability. -/
theorem neutral_removal {ca cit mg paired u p na : ℝ} (h : admissible ca cit mg)
    (hc : paired ≤ ca) (hpair : paired ∈ Set.Icc 0 cit)
    (hu : u ∈ Set.Icc 0 (CitratePair.NSForgeExport.value paired cit))
    (hp : p ∈ Set.Icc 0 paired) (hna : 3 * u + p ≤ na) :
    admissible (ca - p) (cit - (u + p)) mg ∧ 3 * u + p ∈ Set.Icc 0 na ∧
    ∀ removed : ℝ, (na - removed) + value (ca - p) (cit - (u + p)) mg =
      na + value ca cit mg ↔ removed = 3 * u + p := by
  have hd := CitratePair.transfer
    (show CitratePair.NSForgeExport.admissible paired cit from ⟨h.2.2, hpair⟩) hc hu hp
  refine ⟨⟨hd.1.2.1.trans hd.2.1, h.2.1, hd.1.1⟩,
    ⟨add_nonneg (mul_nonneg (by norm_num) hu.1) hp.1, hna⟩, ?_⟩
  intro removed
  unfold value
  rw [mul_sub, mul_sub]
  constructor <;> intro eq <;> linarith only [eq]

end CitrateCharge

/-! ## H6. Signed pressure drop at fixed start-of-step water loading. -/
namespace WetResistance

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x0 * x1) * ((x2 * x3) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((value x0 x1 x2 x3) = ((x0 * ((1 : ℝ) + (x2 * x3))) * x1))
end NSForgeExport

open NSForgeExport

theorem passive {dry flow gain wet : ℝ} (h : admissible dry flow gain wet) :
    satisfies dry flow gain wet ∧ 0 ≤ value dry flow gain wet * flow ∧
    (dry = 0 → value dry flow gain wet = 0) ∧ (flow = 0 → value dry flow gain wet = 0) ∧
    Monotone (fun q => value dry q gain wet) := by
  obtain ⟨hd, hg, hw, _⟩ := h
  have hm := add_nonneg (mul_nonneg hg hw) zero_le_one
  refine ⟨by unfold satisfies value; ring, ?_, by intro h0; simp [value, h0],
    by intro h0; simp [value, h0], ?_⟩
  · unfold value
    rw [mul_right_comm, mul_assoc dry]
    exact mul_nonneg (mul_nonneg hd (mul_self_nonneg _)) hm
  · intro a b hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hd) hm

end WetResistance

/-! ## V6. Nonnegative forward head, fixed conductance and fixed flow limit. -/
namespace ValveFlow

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 * x1)
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((value x0 x1) = (x0 * x1))
end NSForgeExport

open NSForgeExport

theorem capped {conductance head cap : ℝ} (h : admissible conductance head) (hc : 0 ≤ cap) :
    let flow := value conductance head
    satisfies conductance head ∧ 0 ≤ flow ∧
    min cap flow ∈ Set.Icc 0 cap ∧ min cap flow ≤ flow ∧
    (head = 0 → min cap flow = 0) ∧
    Monotone (value conductance) ∧ Monotone (fun x => min cap (value conductance x)) := by
  have hf : 0 ≤ value conductance head := mul_nonneg h.1 h.2
  have hm : Monotone (value conductance) := fun _ _ hab => mul_le_mul_of_nonneg_left hab h.1
  refine ⟨rfl, hf, ⟨le_min hc hf, min_le_left _ _⟩, min_le_right _ _, ?_, hm, ?_⟩
  · intro hz
    simp [value, hz, min_eq_right hc]
  · intro a b hab
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (hm hab))

/-- Signed outward flows must be nondecreasing, inward supply nonincreasing.
The pressure domain can be restricted to a physically feasible interval.
Strict increase proves uniqueness without requiring a root to exist. -/
theorem residual_strict {domain : Set ℝ} {compliance dt : ℝ} (prior : ℝ)
    {patient leak back supply : ℝ → ℝ} (hc : 0 < compliance) (ht : 0 ≤ dt)
    (hp : MonotoneOn patient domain) (hl : MonotoneOn leak domain)
    (hb : MonotoneOn back domain) (hs : AntitoneOn supply domain) :
    let residual := fun p => compliance * (p - prior) +
      dt * (patient p + leak p + back p - supply p)
    StrictMonoOn residual domain ∧
      ∀ p ∈ domain, ∀ q ∈ domain, residual p = 0 → residual q = 0 → p = q := by
  intro residual
  have hm : StrictMonoOn residual domain := by
    intro p hpd q hqd hlt
    have hle := hlt.le
    have hsum := add_le_add (add_le_add (hp hpd hqd hle) (hl hpd hqd hle)) (hb hpd hqd hle)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt prior) hc)
      (mul_le_mul_of_nonneg_left (sub_le_sub hsum (hs hpd hqd hle)) ht)
  exact ⟨hm, fun _ hpd _ hqd h₁ h₂ => hm.injOn hpd hqd (h₁.trans h₂.symm)⟩

end ValveFlow

/-! ## D3. Three signed displacements and outward leakage on one interval. -/
namespace JunctionLeak

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 + x1) + x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) - x1) = (x2 + x0))
end NSForgeExport

open NSForgeExport

/-- At a closed machine port the patient, storage and leak displacements
must sum to zero. The same identity determines the machine volume uniquely. -/
theorem balance {leak patient stored : ℝ} (h : admissible leak patient stored) :
    satisfies leak patient stored ∧ patient + stored ≤ value leak patient stored ∧
    (value leak patient stored = 0 ↔ patient + stored + leak = 0) ∧
    (leak = 0 → value leak patient stored = patient + stored) ∧
    ∀ machine : ℝ, machine - patient = stored + leak ↔ machine = value leak patient stored := by
  have he : value leak patient stored = patient + stored + leak := by unfold value; ring
  refine ⟨by unfold satisfies; rw [he]; ring, ?_, by rw [he], ?_, ?_⟩
  · rw [he]
    exact le_add_of_nonneg_right h
  · intro hz
    rw [he, hz, add_zero]
  · intro machine
    rw [sub_eq_iff_eq_add, he, show stored + leak + patient = patient + stored + leak by ring]

end JunctionLeak

/-! ## N4. Isothermal inventory at fixed saturated molar densities.
The fully liquid endpoint is only a mathematical limit. -/
namespace PhaseVolume

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x0 - (x1 * x3)) / (x2 - x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x1 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x2 > x3) ∧ (x0 ≥ (x3 * x1)) ∧ (x0 ≤ (x2 * x1)) ∧ ((x2 - x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (x0 = ((x2 * (value x0 x1 x2 x3)) + (x3 * (x1 - (value x0 x1 x2 x3)))))
end NSForgeExport

open NSForgeExport

/-- Normalize inventory between the all-vapor and all-liquid endpoints,
then scale the unit interpolation back to the vessel volume. -/
theorem inventory {amount capacity liquid vapor : ℝ} (h : admissible amount capacity liquid vapor) :
    let filled := value amount capacity liquid vapor
    satisfies amount capacity liquid vapor ∧ filled ∈ Set.Icc 0 capacity ∧
    (amount = vapor * capacity → filled = 0) ∧
    (amount = liquid * capacity → filled = capacity) := by
  obtain ⟨hc, hv, hl, ha, hu, hn⟩ := h
  have hs := mul_lt_mul_of_pos_right hl hc
  have hi : OpticalSpan.NSForgeExport.admissible amount 1 (liquid * capacity) (vapor * capacity) :=
    ⟨(mul_pos hv hc).le, hs, ha, hu, zero_lt_one, le_rfl, (sub_pos.mpr hs).ne'⟩
  obtain ⟨_, hb, hz, hf⟩ := OpticalSpan.span_bounds hi
  have eq : value amount capacity liquid vapor =
      capacity * OpticalSpan.NSForgeExport.value amount 1 (liquid * capacity) (vapor * capacity) := by
    unfold value OpticalSpan.NSForgeExport.value
    rw [← sub_mul, mul_comm vapor capacity, one_mul]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold satisfies value
    linarith only [div_mul_cancel₀ (amount - capacity * vapor) hn]
  · rw [eq]
    exact ⟨mul_nonneg hc.le hb.1, mul_le_of_le_one_right hc.le hb.2⟩
  · intro he
    rw [eq, hz he, mul_zero]
  · intro he
    rw [eq, hf he, mul_one]

end PhaseVolume

/-! ## V7. End-inspiratory pressure with flow fixed at volume / duration. -/
namespace BreathLoad

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) * x2) / ((x0 * x3) + x1))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (((x0 * x3) + x1) ≠ (0 : ℝ)) ∧ (x0 ≠ (0 : ℝ)) ∧ (x1 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (x2 = (((value x0 x1 x2 x3) / x0) + ((x3 * (value x0 x1 x2 x3)) / x1)))
end NSForgeExport

open NSForgeExport

/-- A volume meets the pressure budget exactly when it does not exceed
the exported maximum. With no resistance only the elastic load remains. -/
theorem feasible {c t p r : ℝ} (h : admissible c t p r) :
    let limit := value c t p r
    satisfies c t p r ∧ limit ∈ Set.Icc 0 (p * c) ∧
    (r = 0 → limit = p * c) ∧
    ∀ volume : ℝ, volume / c + r * volume / t ≤ p ↔ volume ≤ limit := by
  obtain ⟨hp, hc, ht, hr, hn, _, _⟩ := h
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg hc.le hr) ht
  have hm : MixedLevel.NSForgeExport.admissible (c * t * p) t (c * r) :=
    ⟨by positivity, ht, mul_nonneg hc.le hr, by positivity⟩
  obtain ⟨_, hb, hz⟩ := MixedLevel.balance hm
  have eq : value c t p r = MixedLevel.NSForgeExport.value (c * t * p) t (c * r) := by
    unfold value MixedLevel.NSForgeExport.value
    rw [add_comm (c * r)]
  have he : c * t * p / t = p * c := by field_simp
  rw [he] at hb hz
  refine ⟨?_, eq.symm ▸ hb, fun hr0 => eq.trans (hz (by rw [hr0, mul_zero])), ?_⟩
  · unfold satisfies value
    field_simp
    ring
  · intro volume
    rw [value, le_div_iff₀ hd]
    field_simp
    constructor <;> intro hineq <;> linarith only [hineq]

end BreathLoad

/-! ## S4. Apply a fixed nonnegative gain once to the current baseline. -/
namespace VascularGain

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (x0 * ((x1 * x2) + (1 : ℝ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) - x0) = ((x0 * x1) * x2))
end NSForgeExport

open NSForgeExport

/-- The delayed tone is supplied independently and is held in the unit
interval. A previously amplified resistance must not replace the baseline. -/
theorem bounds {baseline gain tone : ℝ} (h : admissible baseline gain tone) :
    satisfies baseline gain tone ∧ value baseline gain tone ∈ Set.Icc baseline (baseline * (1 + gain)) ∧
    (gain = 0 → value baseline gain tone = baseline) ∧
    (tone = 0 → value baseline gain tone = baseline) ∧ Monotone (value baseline gain) := by
  obtain ⟨hb, hg, ht, hu⟩ := h
  have hm : Monotone (value baseline gain) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hxy hg) 1) hb.le
  have hz : value baseline gain 0 = baseline := by simp [value]
  have hf : value baseline gain 1 = baseline * (1 + gain) := by simp [value, add_comm]
  exact ⟨by unfold satisfies value; ring,
    ⟨hz.ge.trans (hm ht), (hm hu).trans_eq hf⟩,
    by intro he; simp [value, he], fun he => he.symm ▸ hz, hm⟩

end VascularGain

/-! ## O2. Demand and extractable delivery at the same integration stage. -/
namespace BedUptake

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (((x0 / (2 : ℝ)) + (x1 / (2 : ℝ))) - (x2 / (2 : ℝ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (x1 + x0)) ∧ ((2 : ℝ) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((((2 : ℝ) * (value x0 x1 x2)) + x2) = (x1 + x0))
end NSForgeExport

open NSForgeExport

/-- The mismatch is the absolute difference, not an arbitrary bounded input. -/
theorem minimum {capacity demand mismatch : ℝ} (hc : 0 ≤ capacity) (hd : 0 ≤ demand)
    (hm : mismatch = |demand - capacity|) :
    let used := value capacity demand mismatch
    admissible capacity demand mismatch ∧ satisfies capacity demand mismatch ∧
    used = min demand capacity ∧ 0 ≤ used ∧ used ≤ demand ∧ used ≤ capacity ∧
    ∀ extraction flow : ℝ, extraction ∈ Set.Icc 0 1 → 0 ≤ flow →
      capacity = extraction * flow → 0 ≤ flow - used := by
  have hmin := two_nsmul_inf_eq_add_sub_abs_sub capacity demand
  rw [two_smul, ← hm] at hmin
  change min capacity demand + min capacity demand = capacity + demand - mismatch at hmin
  rw [min_comm] at hmin
  have hpos := le_min hd hc
  have eq : value capacity demand mismatch = min demand capacity := by
    unfold value
    linarith only [hmin]
  refine ⟨⟨hd, hc, hm.symm ▸ abs_nonneg _, by linarith only [hmin, hpos], by norm_num⟩,
    by unfold satisfies value; ring, eq, hpos.trans eq.ge, eq.le.trans (min_le_left _ _),
    eq.le.trans (min_le_right _ _), ?_⟩
  intro extraction flow he hf heq
  exact sub_nonneg.mpr ((eq.le.trans (min_le_right _ _)).trans
    (heq.le.trans (mul_le_of_le_one_left hf he.2)))

end BedUptake

/-! ## O3. Pooling delivery before applying individual demand limits
can transfer unused capacity between beds that do not share it. -/
namespace PoolingBias

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (((0 : ℝ) - x0) + x1)
def admissible (x0 x1 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ x1)
def satisfies (x0 x1 : ℝ) : Prop := (x1 = (x0 + (value x0 x1)))
end NSForgeExport

open NSForgeExport

/-- At a single instant the bias is the smaller of total unmet demand
and total spare delivery. Both must occur for a strictly positive bias. -/
theorem identity {n : ℕ} (d c : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, 0 ≤ c i) :
    let regional := ∑ i, min (d i) (c i)
    let pooled := min (∑ i, d i) (∑ i, c i)
    let bias := value regional pooled
    admissible regional pooled ∧ satisfies regional pooled ∧ 0 ≤ bias ∧
    bias = min (∑ i, max (d i - c i) 0) (∑ i, max (c i - d i) 0) ∧
    (0 < bias ↔ (∃ i, c i < d i) ∧ (∃ j, d j < c j)) := by
  intro regional pooled bias
  have hr : 0 ≤ regional := Finset.sum_nonneg fun i _ => le_min (hd i) (hc i)
  have hp : regional ≤ pooled := le_min
    (Finset.sum_le_sum fun i _ => min_le_left (d i) (c i))
    (Finset.sum_le_sum fun i _ => min_le_right (d i) (c i))
  have ha : admissible regional pooled := ⟨hr.trans hp, hr, hp⟩
  obtain ⟨eq, _, hb, _⟩ := CitratePair.unpaired_bounds
    (show CitratePair.NSForgeExport.admissible regional pooled from ha)
  have diff : bias = pooled - regional := eq
  have gap (a b : ℝ) : a - min a b = max (a - b) 0 := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have he : bias = min (∑ i, max (d i - c i) 0) (∑ i, max (c i - d i) 0) := by
    rw [diff]
    unfold pooled regional
    rw [← min_sub_sub_right, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => gap (d i) (c i)
    · exact Finset.sum_congr rfl fun i _ => by rw [min_comm, gap]
  have pos (a b : Fin n → ℝ) :
      0 < ∑ i, max (a i - b i) 0 ↔ ∃ i, b i < a i := by
    rw [Finset.sum_pos_iff_of_nonneg (fun i _ => le_max_right _ _)]
    simp [lt_max_iff]
  refine ⟨ha, by unfold satisfies value; ring, hb.1, he, ?_⟩
  rw [he, lt_min_iff, pos, pos]

end PoolingBias

/-! ## G4. Circulating glucose available during the given plasma transit. -/
namespace BedGlycolysis

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 * x1) * x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((value x0 x1 x2) = ((x2 * x0) * x1))
end NSForgeExport

open NSForgeExport

theorem local_bounds {concentration extraction plasma : ℝ}
    (h : admissible concentration extraction plasma) :
    satisfies concentration extraction plasma ∧
    value concentration extraction plasma ∈ Set.Icc 0 (plasma * concentration) ∧
    (plasma = 0 → value concentration extraction plasma = 0) := by
  obtain ⟨hc, hp, he, hu⟩ := h
  have eq : value concentration extraction plasma = plasma * concentration * extraction := by
    unfold value
    ring
  exact ⟨eq, eq.symm ▸ (show plasma * concentration * extraction ∈
    Set.Icc 0 (plasma * concentration) from
      ⟨mul_nonneg (mul_nonneg hp hc) he, mul_le_of_le_one_right (mul_nonneg hp hc) hu⟩),
    by intro hz; simp [value, hz]⟩

/-- First clip each request to its own supply. If their sum exceeds
the shared stock, every clipped request receives the same proportional cut.
The no-request case takes the first branch, with no division by zero. -/
theorem proportional {n : ℕ} (need supply : Fin n → ℝ) {stock : ℝ}
    (hn : ∀ i, 0 ≤ need i) (hs : ∀ i, 0 ≤ supply i) (ha : 0 ≤ stock) :
    let request := fun i => min (need i) (supply i)
    let total := ∑ i, request i
    let scale := if total ≤ stock then (1 : ℝ) else stock / total
    let used := fun i => scale * request i
    scale ∈ Set.Icc 0 1 ∧
    (∀ i, 0 ≤ used i ∧ used i ≤ need i ∧ used i ≤ supply i) ∧
    (∑ i, used i) = min total stock ∧ 0 ≤ stock - ∑ i, used i := by
  intro request total scale used
  have hr (i : Fin n) : 0 ≤ request i := (RenalGlucose.threshold (hn i) (hs i)).1.2.1
  have hscale : scale ∈ Set.Icc 0 1 ∧ scale * total = min total stock := by
    unfold scale
    split_ifs with h
    · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [one_mul, min_eq_left h]⟩
    · have hlt := lt_of_not_ge h
      have ht := ha.trans_lt hlt
      exact ⟨⟨div_nonneg ha ht.le, (div_le_one ht).mpr hlt.le⟩,
        by rw [min_eq_right hlt.le, div_mul_cancel₀ _ ht.ne']⟩
  have heq : (∑ i, used i) = min total stock := by
    rw [← hscale.2]
    exact (Finset.mul_sum _ _ _).symm
  refine ⟨hscale.1, ?_, heq, sub_nonneg.mpr (heq.le.trans (min_le_right _ _))⟩
  intro i
  have hm := mul_le_of_le_one_left (hr i) hscale.1.2
  exact ⟨mul_nonneg hscale.1.1 (hr i), hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩

end BedGlycolysis

/-! ## M4. Reserve one demand share for muscle, then normalize the other
weights on the remaining budget. The weights need not equal perfusion. -/
namespace MuscleShare

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x2 * ((1 : ℝ) - x0)) / x1)
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 ≤ x1) ∧ (x1 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * x1) = (((1 : ℝ) - x0) * x2))
end NSForgeExport

open NSForgeExport

theorem allocation {n : ℕ} {muscle : ℝ} (weight : Fin n → ℝ)
    (hm : muscle ∈ Set.Icc 0 1) (hw : ∀ i, 0 ≤ weight i) (hs : 0 < ∑ i, weight i) :
    let total := ∑ i, weight i
    let part := fun i => value muscle total (weight i)
    (∀ i, admissible muscle total (weight i) ∧ satisfies muscle total (weight i) ∧
      part i ∈ Set.Icc 0 (1 - muscle)) ∧
    (∑ i, part i) = 1 - muscle ∧ muscle + ∑ i, part i = 1 := by
  intro total part
  let share := fun i => weight i / total
  have he : ∑ i, share i = 1 := by
    unfold share total
    rw [← Finset.sum_div, div_self hs.ne']
  have hr := sub_nonneg.mpr hm.2
  have bound (i : Fin n) := (BedGrant.regional_cap hr
    (show ∀ j, 0 ≤ share j from fun j => div_nonneg (hw j) hs.le) he.le i).2.2
  have eq (i : Fin n) : part i = BedGrant.NSForgeExport.value (1 - muscle) (share i) := by
    unfold part value BedGrant.NSForgeExport.value share
    rw [mul_comm (weight i) (1 - muscle), mul_div_assoc]
  have hsum : (∑ i, part i) = 1 - muscle := by
    simp_rw [eq, BedGrant.NSForgeExport.value]
    rw [← Finset.mul_sum, he, mul_one]
  refine ⟨?_, hsum, by rw [hsum]; ring⟩
  intro i
  have hi : weight i ≤ total :=
    Finset.single_le_sum (f := weight) (fun j _ => hw j) (Finset.mem_univ i)
  refine ⟨⟨hm.1, hm.2, hw i, hs, hi, hs.ne'⟩, ?_, (eq i).symm ▸ bound i⟩
  unfold satisfies value
  rw [div_mul_cancel₀ _ (show total ≠ 0 from hs.ne'), mul_comm]

end MuscleShare

/-! ## M5. ATP amounts are accepted transfers in mmol in the same step.
Net storage can be negative. Only its positive part restores the old deficit. -/
namespace AtpRecovery

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 - x1) + x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) + x1) = (x2 + x0))
end NSForgeExport

open NSForgeExport

theorem storage {glycolytic hydrolysis oxidative prior : ℝ}
    (h : admissible glycolytic hydrolysis oxidative) (hp : 0 ≤ prior)
    (hc : oxidative + glycolytic ≤ hydrolysis + prior) :
    let net := value glycolytic hydrolysis oxidative
    let restored := max net 0
    satisfies glycolytic hydrolysis oxidative ∧ net = oxidative + glycolytic - hydrolysis ∧
    restored ∈ Set.Icc 0 prior ∧
    max (oxidative - hydrolysis) 0 ∈ Set.Icc 0 restored ∧
    max (oxidative - hydrolysis) 0 ≤ oxidative := by
  obtain ⟨ho, hg, hh⟩ := h
  have eq : value glycolytic hydrolysis oxidative = oxidative + glycolytic - hydrolysis := by
    unfold value
    ring
  refine ⟨by unfold satisfies; rw [eq, sub_add_cancel], eq, ⟨le_max_right _ _, max_le ?_ hp⟩,
    ⟨le_max_right _ _, max_le ?_ (le_max_right _ _)⟩, max_le (sub_le_self _ hh) ho⟩
  · linarith only [eq, hc]
  · exact (show oxidative - hydrolysis ≤ value glycolytic hydrolysis oxidative by
      linarith only [eq, hg]).trans (le_max_left _ _)

end AtpRecovery

/-! ## O4. Defer unserved restoration requests instead of charging them
as a new deficit. Requests and actual uptake use the same time interval. -/
namespace BedRecovery

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((0 : ℝ) - x0) + x1) - x2)
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ ((x2 + x0) ≤ x1)
def satisfies (x0 x1 x2 : ℝ) : Prop := ((((value x0 x1 x2) + x2) + x0) = x1)
end NSForgeExport

open NSForgeExport

theorem fresh_deficit {request recovery uptake : ℝ}
    (hr : recovery ∈ Set.Icc 0 request) (hu : uptake ∈ Set.Icc 0 request) :
    let deferred := min recovery (request - uptake)
    let fresh := value deferred request uptake
    admissible deferred request uptake ∧ satisfies deferred request uptake ∧
    fresh = max (request - recovery - uptake) 0 ∧
    fresh ∈ Set.Icc 0 (request - recovery) ∧
    recovery - deferred ∈ Set.Icc 0 uptake := by
  intro deferred fresh
  have hm := (RenalGlucose.threshold hr.1 (sub_nonneg.mpr hu.2)).1
  have hf : 0 ≤ deferred := hm.2.1
  have hl : deferred ≤ recovery := hm.2.2
  have hupp : deferred ≤ request - uptake := min_le_right _ _
  have eq : fresh = max (request - recovery - uptake) 0 := by
    unfold fresh value deferred
    rcases le_total recovery (request - uptake) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith only [h])]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith only [h])]
      ring
  refine ⟨⟨hr.1.trans hr.2, hu.1, hf, by linarith only [hupp]⟩,
    by unfold satisfies value; ring, eq, ?_, ⟨sub_nonneg.mpr hl, ?_⟩⟩
  · rw [eq]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hu.1) (sub_nonneg.mpr hr.2)⟩
  · apply sub_le_comm.mp
    exact le_min (sub_le_self _ hu.1) (sub_le_sub_right hr.2 _)

/-- The supplied restoration measurement is already in oxygen equivalents.
It cannot exceed served recovery. The discount and prior-debt cap only
reduce that amount, and unspent delivery never enters the credit. -/
theorem credit {request recovery uptake prior actual efficiency : ℝ}
    (hr : recovery ∈ Set.Icc 0 request) (hu : uptake ∈ Set.Icc 0 request)
    (hp : 0 ≤ prior) (he : efficiency ∈ Set.Icc 0 1)
    (ha : actual ∈ Set.Icc 0 (recovery - min recovery (request - uptake))) :
    let fresh := value (min recovery (request - uptake)) request uptake
    let paid := min prior (efficiency * actual)
    let next := OxygenBalance.NSForgeExport.value paid fresh prior
    paid ∈ Set.Icc 0 prior ∧ paid ≤ actual ∧ paid ≤ uptake ∧
    next + paid = prior + fresh ∧ next ∈ Set.Icc fresh (prior + fresh) ∧
    (next = 0 ↔ fresh = 0 ∧ prior ≤ efficiency * actual) := by
  have hb := (fresh_deficit hr hu).2.2.2
  obtain ⟨hc, hl⟩ := OxygenBalance.capped_credit hp hb.1.1 ha.1 he
  obtain ⟨hs, _, hn⟩ := OxygenBalance.step hc
  exact ⟨hc.2.2, hl, hl.trans (ha.2.trans hb.2.2), hs, hn,
    OxygenBalance.repayment_iff hp hb.1.1 ha.1 he⟩

end BedRecovery

/-! ## P4. A uniform positive carrier fraction in both the chamber and
the withdrawn parcel. The full-drain endpoint has no remaining volume. -/
namespace CarrierShare

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x0 * x2) / x3)
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ x3) ∧ (x3 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((((value x0 x1 x2 x3) * x1) * x3) = ((x2 * x1) * x0))
end NSForgeExport

open NSForgeExport

theorem withdrawal {draw fraction stock volume : ℝ}
    (h : admissible draw fraction stock volume) :
    let out := value draw fraction stock volume
    satisfies draw fraction stock volume ∧
    stock * (fraction * draw) / (fraction * volume) = out ∧
    out ∈ Set.Icc 0 stock ∧ (draw = 0 → out = 0) ∧ (draw = volume → out = stock) := by
  obtain ⟨hs, hf, _, _, hd, hu, hn⟩ := h
  have full (he : draw = volume) : value draw fraction stock volume = stock := by
    rw [value, he, mul_comm volume stock, mul_div_cancel_right₀ _ hn]
  refine ⟨?_, ?_, ?_, by intro hz; simp [value, hz], full⟩
  · unfold satisfies value
    rw [mul_right_comm, div_mul_cancel₀ _ hn]
    ring
  · rw [mul_left_comm stock fraction, mul_div_mul_left _ _ hf.ne', mul_comm stock draw]
    rfl
  · rcases hu.eq_or_lt with he | hlt
    · rw [full he]
      exact ⟨hs, le_rfl⟩
    have hm : MixedLevel.NSForgeExport.admissible stock (volume - draw) draw :=
      ⟨hs, sub_pos.mpr hlt, hd, by rwa [sub_add_cancel]⟩
    have hb := (MixedLevel.stock_bounds hm).1
    unfold MixedLevel.NSForgeExport.value at hb
    rw [sub_add_cancel, ← mul_div_assoc] at hb
    exact hb

end CarrierShare

/-! ## P5. Mix the inlet before drawing from a homogeneous chamber.
At draws above the original volume the comparison is only algebraic. -/
namespace MixingOrder

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((x0 * x2) * (x1 - x3)) / (x2 + x4))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x4 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (x4 + x2)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ ((x2 + x4) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) * (x4 + x2)) = ((x0 * x2) * (x1 - x3)))
end NSForgeExport

open NSForgeExport

/-- The mixed withdrawal uses the combined inventory exactly once.
The contrast to the opening level is a signed difference, not a transfer. -/
theorem contrast {draw incoming inlet opening volume : ℝ}
    (h : admissible draw incoming inlet opening volume) :
    let stock := volume * opening + inlet * incoming
    let mixed := MixedLevel.NSForgeExport.value stock volume inlet
    satisfies draw incoming inlet opening volume ∧
    mixed ∈ Set.Icc (min opening incoming) (max opening incoming) ∧
    draw * mixed ∈ Set.Icc 0 stock ∧
    draw * mixed - draw * opening = value draw incoming inlet opening volume := by
  obtain ⟨hv, hf, hd, hu, hi, ho, hn⟩ := h
  intro stock mixed
  obtain ⟨hm, hb, _⟩ := MixedLevel.source_bounds hv hf ho hi
    (show stock = opening * volume + incoming * inlet by unfold stock; ring)
  have hp := add_pos_of_pos_of_nonneg hv hf
  have hc : CarrierShare.NSForgeExport.admissible draw 1 stock (volume + inlet) :=
    ⟨hm.1, zero_lt_one, le_rfl, hp, hd, hu, hp.ne'⟩
  have hdraw := (CarrierShare.withdrawal hc).2.2.1
  refine ⟨?_, hb, ?_, ?_⟩
  · unfold satisfies value
    rw [add_comm volume inlet, div_mul_cancel₀ _ hn]
  · unfold mixed MixedLevel.NSForgeExport.value
    rw [← mul_div_assoc]
    exact hdraw
  · unfold mixed MixedLevel.NSForgeExport.value stock value
    rw [add_comm inlet volume]
    field_simp
    ring

/-- Equality includes either zero volume. With both positive, only
the ordering of the two concentrations determines the direction. -/
theorem direction {draw incoming inlet opening volume : ℝ}
    (h : admissible draw incoming inlet opening volume) :
    let excess := value draw incoming inlet opening volume
    (excess = 0 ↔ draw = 0 ∨ inlet = 0 ∨ incoming = opening) ∧
    (0 < draw → 0 < inlet →
      (0 < excess ↔ opening < incoming) ∧ (excess < 0 ↔ incoming < opening)) := by
  obtain ⟨hv, hf, _, _, _, _, hn⟩ := h
  have hp := add_pos_of_nonneg_of_pos hf hv
  dsimp only [value]
  constructor
  · simp [div_eq_zero_iff, hn, mul_eq_zero, sub_eq_zero, or_assoc]
  · intro hd hi
    have hm := mul_pos hd hi
    constructor
    · rw [lt_div_iff₀ hp, zero_mul, ← mul_zero (draw * inlet), mul_lt_mul_iff_right₀ hm, sub_pos]
    · rw [div_lt_iff₀ hp, zero_mul, ← mul_zero (draw * inlet), mul_lt_mul_iff_right₀ hm, sub_neg]

end MixingOrder

/-! ## H7. Signed enthalpy of unequal blood transfers at a shared datum.
Gain and loss are accepted heat capacities in J/K, not volumes. -/
namespace BypassEnthalpy

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((((((0 : ℝ) - x0) * x4) - (x1 * x2)) + (x1 * x4)) + (x2 * x3))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x1 > (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) + (x4 * (x0 - x1))) = (x2 * (x3 - x1)))
end NSForgeExport

open NSForgeExport

/-- A change of reference cancels in patient enthalpy alone precisely
when gain matches loss or the reference stays fixed. -/
theorem reference_shift {core datum gain inlet loss : ℝ}
    (h : admissible core datum gain inlet loss) {shift : ℝ} (hs : 0 < datum + shift) :
    let net := value core datum gain inlet loss
    let shifted := value core (datum + shift) gain inlet loss
    satisfies core datum gain inlet loss ∧ admissible core (datum + shift) gain inlet loss ∧
    shifted - net = (loss - gain) * shift ∧
    (shifted = net ↔ loss = gain ∨ shift = 0) := by
  obtain ⟨hg, hl, hi, hc, _⟩ := h
  intro net shifted
  have eq : shifted - net = (loss - gain) * shift := by unfold shifted net value; ring
  refine ⟨by unfold satisfies value; ring, ⟨hg, hl, hi, hc, hs⟩, eq, ?_⟩
  rw [← sub_eq_zero, eq, mul_eq_zero, sub_eq_zero]

/-- Each accepted blood transfer is entered at both endpoints, with
the same temperature datum. Only the external bath contributes net heat. -/
theorem circuit_balance {core datum gain inlet loss : ℝ}
    (h : admissible core datum gain inlet loss) (mixed bath : ℝ) :
    let tank := loss * (core - datum) - gain * (mixed - datum)
    let membrane := gain * (mixed - inlet) + bath
    value core datum gain inlet loss + tank + membrane = bath := by
  have eq := (reference_shift h (shift := 0) (by simpa using h.2.2.2.2)).1
  unfold satisfies at eq
  dsimp
  linarith only [eq]

end BypassEnthalpy

/-! ## H8. The core heat capacity changes when bypass volumes differ.
Other heat includes only exchanges outside these two blood transfers. -/
namespace CoreCapacity

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := ((((((0 : ℝ) - x1) * x2) + (x2 * x3)) + x5) / ((x0 + x2) - x4))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 < x0) ∧ (x3 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (((x0 + x2) - x4) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5) * ((x0 + x2) - x4)) = (x5 + (x2 * (x3 - x1))))
end NSForgeExport

open NSForgeExport

/-- The temperature increment is independent of the chosen datum.
The terminal capacity, rather than the initial one, multiplies the rise. -/
theorem energy_balance {capacity core gain inlet loss other : ℝ}
    (h : admissible capacity core gain inlet loss other) :
    let final := capacity + gain - loss
    let rise := value capacity core gain inlet loss other
    0 < final ∧ satisfies capacity core gain inlet loss other ∧
    rise = (other + gain * (inlet - core)) / final ∧
    ∀ datum : ℝ, final * (core + rise - datum) = capacity * (core - datum) +
      BypassEnthalpy.NSForgeExport.value core datum gain inlet loss + other := by
  obtain ⟨_, hg, _, hl, _, _, hn⟩ := h
  intro final rise
  have hp : 0 < final := by unfold final; linarith only [hg, hl]
  have eq : rise * final = other + gain * (inlet - core) := by
    unfold rise value final
    rw [div_mul_cancel₀ _ hn]
    ring
  refine ⟨hp, eq, (eq_div_iff hp.ne').mpr eq, ?_⟩
  intro datum
  unfold BypassEnthalpy.NSForgeExport.value
  unfold final at eq ⊢
  linarith only [eq]

/-- Without other heat, use the retained core as the base weight in
the existing mixing step. A pure withdrawal leaves temperature unchanged. -/
theorem mixing_bounds {capacity core gain inlet loss : ℝ}
    (h : admissible capacity core gain inlet loss 0) :
    let rise := value capacity core gain inlet loss 0
    let exposure := gain / (capacity - loss)
    core + rise = CapillaryHydration.NSForgeExport.value exposure core inlet ∧
    core + rise ∈ Set.Icc (min core inlet) (max core inlet) ∧
    (gain = 0 → rise = 0) := by
  have he := (energy_balance h).2.2.1
  obtain ⟨_, hg, _, hl, hi, hc, _⟩ := h
  intro rise exposure
  have hd := sub_pos.mpr hl
  have hx : 0 ≤ exposure := div_nonneg hg hd.le
  have hm : CapillaryHydration.NSForgeExport.admissible exposure core inlet :=
    ⟨hc.le, hi.le, hx, by positivity⟩
  obtain ⟨_, hb, hz⟩ := CapillaryHydration.mixed_step hm
  have eq : core + rise = CapillaryHydration.NSForgeExport.value exposure core inlet := by
    unfold rise exposure CapillaryHydration.NSForgeExport.value
    rw [he, show capacity + gain - loss = gain + (capacity - loss) by ring]
    field_simp
    ring
  refine ⟨eq, eq.symm ▸ hb, ?_⟩
  intro hzero
  have unchanged := eq.trans (hz (by unfold exposure; rw [hzero, zero_div]))
  exact add_left_cancel (unchanged.trans (add_zero core).symm)

end CoreCapacity

/-! ## C6. Coupled bicarbonate hydration and chloride countertransport.
P and R are the two zero-exchange hydration outputs. U and V are initial
chloride amounts per unit blood volume. Positive J moves bicarbonate into
plasma and chloride into cells. The transfer itself may be negative. -/
namespace AnionExchange

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ := ((((2 : ℝ) * x4) * ((x2 * x6) - (x5 * x7))) / (((((((x0 * x4) * x5) + ((x1 * x4) * x6)) + (x2 * x4)) + x3) + (x4 * x7)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x7 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x6 ≥ (0 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x3 ≥ (1 : ℝ)) ∧ ((((((((x0 * x4) * x5) + ((x1 * x4) * x6)) + (x2 * x4)) + x3) + (x4 * x7)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5 x6 x7) * (((1 : ℝ) + (x4 * (((x7 + x2) + (x1 * x6)) + (x0 * x5)))) + x3)) = (((2 : ℝ) * x4) * ((x2 * x6) - (x7 * x5))))
end NSForgeExport

open NSForgeExport

noncomputable def delta (a b P R U V g : ℝ) : ℝ :=
  1 + 2 * g * (P + R + b * U + a * V) +
    g ^ 2 * ((P + R - b * U - a * V) ^ 2 + 4 * (a * R + b * P) * (U + V))

def feasible (a b P R U V g J : ℝ) : Prop :=
  0 ≤ P + a * J ∧ 0 ≤ R - b * J ∧ 0 ≤ U - J ∧ 0 ≤ V + J ∧
    J = g * ((R - b * J) * (U - J) - (P + a * J) * (V + J))

variable {a b P R U V g : ℝ}

/-- A donor is exhausted at each end of the allowed interval. -/
theorem feasible_root (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ P) (hr : 0 ≤ R)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hg : 0 ≤ g) :
    ∃ J, feasible a b P R U V g J := by
  let l := max (-(P / a)) (-V)
  let r := min (R / b) U
  let H := fun x : ℝ => x - g * ((R - b * x) * (U - x) - (P + a * x) * (V + x))
  have hl : l ≤ 0 := max_le (neg_nonpos.mpr (div_nonneg hp ha.le)) (neg_nonpos.mpr hv)
  have hr' : 0 ≤ r := le_min (div_nonneg hr hb.le) hu
  have bound (x : ℝ) (hx : x ∈ Set.Icc l r) :
      0 ≤ P + a * x ∧ 0 ≤ R - b * x ∧ 0 ≤ U - x ∧ 0 ≤ V + x := by
    obtain ⟨h1, h2⟩ := max_le_iff.mp hx.1
    obtain ⟨h3, h4⟩ := le_min_iff.mp hx.2
    have h5 := (le_div_iff₀ ha).mp (neg_le.mp h1)
    have h6 := (le_div_iff₀ hb).mp h3
    exact ⟨by linarith only [h5], by linarith only [h6], sub_nonneg.mpr h4,
      by linarith only [h2]⟩
  have hle : l ≤ r := hl.trans hr'
  have low : H l ≤ 0 := by
    obtain ⟨_, h1, h2, _⟩ := bound l ⟨le_rfl, hle⟩
    have z : (P + a * l) * (V + l) = 0 := by
      dsimp [l]
      rcases le_total (-(P / a)) (-V) with h | h
      · rw [max_eq_right h, add_neg_cancel, mul_zero]
      · rw [max_eq_left h, mul_neg, mul_div_cancel₀ _ ha.ne', add_neg_cancel, zero_mul]
    dsimp [H]
    rw [z, sub_zero]
    exact (sub_le_self _ (mul_nonneg hg (mul_nonneg h1 h2))).trans hl
  have high : 0 ≤ H r := by
    obtain ⟨h1, _, _, h2⟩ := bound r ⟨hle, le_rfl⟩
    have z : (R - b * r) * (U - r) = 0 := by
      dsimp [r]
      rcases le_total (R / b) U with h | h
      · rw [min_eq_left h, mul_div_cancel₀ _ hb.ne', sub_self, zero_mul]
      · rw [min_eq_right h, sub_self, mul_zero]
    dsimp [H]
    rw [z, zero_sub, mul_neg, sub_neg_eq_add]
    exact add_nonneg hr' (mul_nonneg hg (mul_nonneg h1 h2))
  have hc : Continuous H := by unfold H; fun_prop
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hle hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (H l) (H r) from ⟨low, high⟩)
  obtain ⟨h1, h2, h3, h4⟩ := bound x hx
  exact ⟨x, h1, h2, h3, h4, sub_eq_zero.mp he⟩

/-- Every feasible root selects the same nonnegative square root. The
quadratic coefficient can vanish, so no division by g or a-b is used. -/
theorem closed_form (ha : 0 < a) (hb : 0 < b) (hg : 0 ≤ g) {J : ℝ}
    (h : feasible a b P R U V g J) :
    let L := 1 + g * (P + R + b * U + a * V)
    let d := Real.sqrt (delta a b P R U V g)
    d = L + 2 * g * (a - b) * J ∧ 1 ≤ d ∧
    J * (L + d) = 2 * g * (R * U - P * V) := by
  obtain ⟨h1, h2, h3, h4, he⟩ := h
  intro L d
  have hq : g * (a - b) * (J * J) + L * J + -(g * (R * U - P * V)) = 0 := by
    unfold L
    linear_combination he
  have hs : 1 ≤ 2 * (g * (a - b)) * J + L := by
    have hz := mul_nonneg hg (add_nonneg (add_nonneg h1 h2)
      (add_nonneg (mul_nonneg hb.le h3) (mul_nonneg ha.le h4)))
    unfold L
    linarith only [hz]
  have hd : delta a b P R U V g = discrim (g * (a - b)) L (-(g * (R * U - P * V))) := by
    unfold delta discrim L
    ring
  have root : d = 2 * (g * (a - b)) * J + L := by
    unfold d
    rw [hd, discrim_eq_sq_of_quadratic_eq_zero hq, Real.sqrt_sq (zero_le_one.trans hs)]
  rw [root]
  exact ⟨by ring, hs, by linear_combination 2 * hq⟩

/-- The untrusted auxiliary input of the rational export is instantiated
with the actual square root. Uniqueness is relative to the four stocks. -/
theorem unique_solution (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hp : 0 ≤ P) (hr : 0 ≤ R) (hu : 0 ≤ U) (hv : 0 ≤ V) (hg : 0 ≤ g) :
    let d := Real.sqrt (delta a b P R U V g)
    let J := value a b R d g V U P
    admissible a b R d g V U P ∧ satisfies a b R d g V U P ∧
    feasible a b P R U V g J ∧ (∀ x, feasible a b P R U V g x → x = J) := by
  intro d J
  obtain ⟨r, hr'⟩ := feasible_root ha hb hp hr hu hv hg
  obtain ⟨_, hd, he⟩ := closed_form ha hb hg hr'
  have hden : a * g * V + b * g * U + R * g + d + g * P + 1 ≠ 0 := by
    have hpos : 0 < d := zero_lt_one.trans_le hd
    positivity
  have uniq (x : ℝ) (hx : feasible a b P R U V g x) : x = J := by
    have eq := (closed_form ha hb hg hx).2.2
    unfold J value
    rw [eq_div_iff hden]
    dsimp [d]
    linear_combination eq
  rw [uniq r hr'] at he hr'
  exact ⟨⟨ha, ha', hb, hb', hp, hr, hu, hv, hg, hd, hden⟩, he, hr', uniq⟩

/-- Use J from unique_solution. The bookkeeping holds for any signed J.
Hydration is evaluated at the exchanged output in each phase. -/
theorem phase_balance {ep er p r tp tr : ℝ}
    (hp : CapillaryHydration.NSForgeExport.admissible ep p tp)
    (hr : CapillaryHydration.NSForgeExport.admissible er r tr) (U V J : ℝ) :
    let Bp := CapillaryHydration.NSForgeExport.value ep p tp + 1 / (ep + 1) * J
    let Br := CapillaryHydration.NSForgeExport.value er r tr - 1 / (er + 1) * J
    let Rp := ep * (tp - Bp)
    let Rr := er * (tr - Br)
    Bp = p + Rp + J ∧ Br = r + Rr - J ∧
    Bp + (U - J) = p + U + Rp ∧ Br + (V + J) = r + V + Rr ∧
    (U - J) + (V + J) = U + V ∧ Bp + Br - (p + r) = Rp + Rr := by
  intro Bp Br Rp Rr
  have phase {e x t : ℝ} (h : CapillaryHydration.NSForgeExport.admissible e x t)
      (j : ℝ) :
      let B := CapillaryHydration.NSForgeExport.value e x t + 1 / (e + 1) * j
      B = x + e * (t - B) + j := by
    have h0 := (CapillaryHydration.mixed_step h).1
    unfold CapillaryHydration.NSForgeExport.satisfies at h0
    have hi := one_div_mul_cancel h.2.2.2
    dsimp
    linear_combination h0 + j * hi
  have h1 : Bp = p + Rp + J := phase hp J
  have h2 : Br = r + Rr - J := by
    simpa only [mul_neg, ← sub_eq_add_neg] using phase hr (-J)
  exact ⟨h1, h2, by linarith only [h1], by linarith only [h2], by ring,
    by linarith only [h1, h2]⟩

end AnionExchange

/-! ## W4. Erythrocyte water at a proposed outlet.
Effective amounts depend on the outlet. No claim of conservation is
made for these amounts when the outlet changes. -/
namespace ErythrocyteTransit

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : ℝ := (((((((((((0 : ℝ) - x0) * x1) * x2) * x4) * x8) + ((((x0 * x1) * x3) * x4) * x8)) + ((x0 * x5) * x6)) - ((x0 * x5) * x7)) - (x5 * x6)) + (x5 * x7))
def admissible (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : Prop := (x2 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x5 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x4 > (0 : ℝ)) ∧ (x8 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5 x6 x7 x8) + ((((x0 * x8) * x1) * x4) * (x2 - x3))) = ((((1 : ℝ) - x0) * x5) * (x7 - x6)))
end NSForgeExport

open NSForgeExport

noncomputable def wr (p r x : ℝ) : ℝ := r * (1 + x * p / (p + r))
noncomputable def wp (p r x : ℝ) : ℝ := p * (1 - x * r / (p + r))

variable {p r u v α I O : ℝ}

/-- The scale factor between coordinate change and water transfer is
strictly positive. Both exports are instantiated at the same trial u. -/
theorem coordinate_iff (hp : 0 < p) (hr : 0 < r)
    (hin : 0 < wr p r v) (hen : 0 < wp p r v)
    (hout : 0 < wr p r u) (heo : 0 < wp p r u)
    (hi : 0 < I) (ho : 0 < O) (ha : α ∈ Set.Icc (0 : ℝ) 1) :
    let ni := wr p r u * I
    let ne := wp p r u * O
    let Er := wr p r u / r
    let Ep := wp p r u / p
    admissible α Er I O Ep (ni + ne) v u (p + r) ∧
    satisfies α Er I O Ep (ni + ne) v u (p + r) ∧
    TissueWater.Shift.NSForgeExport.admissible α ne ni (wp p r v) (wr p r v) ∧
    wr p r u - wr p r v = r * p / (p + r) * (u - v) ∧
    (value α Er I O Ep (ni + ne) v u (p + r) = 0 ↔
      wr p r u - wr p r v = TissueWater.Shift.NSForgeExport.value α ne ni (wp p r v) (wr p r v)) := by
  intro ni ne Er Ep
  have hn : 0 < ni := mul_pos hout hi
  have hm : 0 < ne := mul_pos heo ho
  have h := show TissueWater.Shift.NSForgeExport.admissible α ne ni (wp p r v) (wr p r v)
    from ⟨hn, hm, hin, hen, ha.1, ha.2, (add_pos hm hn).ne'⟩
  let c := r * p / (p + r)
  have hc : 0 < c := by unfold c; positivity
  have hw : wr p r u - wr p r v = c * (u - v) := by unfold wr c; ring
  refine ⟨⟨hi, ho, add_pos hn hm, div_pos hout hr, div_pos heo hp, add_pos hp hr,
    ha.1, ha.2⟩, ?_, h, hw, ?_⟩
  · unfold satisfies value
    ring
  have hscale : c * (p + r) * Er * Ep = wr p r u * wp p r u := by
    unfold c Er Ep
    have hw' : 0 < p + r := add_pos hp hr
    field_simp
  have ht : wr p r u - wr p r v + wp p r u - wp p r v = 0 := by unfold wr wp; ring
  have he := TissueWater.solves_transfer h
  unfold TissueWater.Shift.NSForgeExport.satisfies at he
  have key : c * value α Er I O Ep (ni + ne) v u (p + r) =
      (ni + ne) * (wr p r u - wr p r v -
        TissueWater.Shift.NSForgeExport.value α ne ni (wp p r v) (wr p r v)) := by
    calc
      _ = (1 - α) * (ni + ne) * (wr p r u - wr p r v) -
          α * wr p r u * wp p r u * (I - O) := by
        unfold value
        linear_combination -(1 - α) * (ni + ne) * hw - α * (I - O) * hscale
      _ = _ := by
        unfold ni ne at he ⊢
        linear_combination he - α * (wr p r u * I) * ht
  rw [← mul_right_inj' hc.ne', mul_zero, key, mul_eq_zero,
    or_iff_right (add_pos hn hm).ne', sub_eq_zero]

/-- Use the transfer equation from coordinate_iff or a directly supplied
shift. The same signed amount appears on both sides. -/
theorem phase_volumes {ne ni : ℝ}
    (h : TissueWater.Shift.NSForgeExport.admissible α ne ni (wp p r v) (wr p r v))
    (he : wr p r u - wr p r v =
      TissueWater.Shift.NSForgeExport.value α ne ni (wp p r v) (wr p r v)) :
    let d := TissueWater.Shift.NSForgeExport.value α ne ni (wp p r v) (wr p r v)
    wr p r u = wr p r v + d ∧ wp p r u = wp p r v - d ∧
    0 < wr p r u ∧ 0 < wp p r u ∧ wr p r u + wp p r u = p + r := by
  intro d
  have hx (x : ℝ) : wr p r x + wp p r x = p + r := by unfold wr wp; ring
  have h1 : wr p r u = wr p r v + d := by linarith only [he]
  have h2 : wp p r u = wp p r v - d := by linarith only [hx u, hx v, h1]
  obtain ⟨h3, h4⟩ := TissueWater.positive_volumes h
  have h5 := TissueWater.water_conserved α ne ni (wp p r v) (wr p r v)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact ⟨h3, h4, h5.trans (hx v)⟩

/-- The sign is measured against the outlet concentrations. W1 alone
compares effective amounts divided by the inlet volumes. -/
theorem outlet_direction {Er Ep N W : ℝ}
    (h : admissible α Er I O Ep N v u W)
    (hz : value α Er I O Ep N v u W = 0) :
    (α = 0 → u = v) ∧ (α = 1 → I = O) ∧
    (0 < α → α < 1 → (v < u ↔ O < I) ∧ (u < v ↔ I < O) ∧ (u = v ↔ I = O)) := by
  obtain ⟨_, _, hn, hr, hp, hw, _⟩ := h
  have he : (1 - α) * N * (u - v) = α * W * Er * Ep * (I - O) := by
    unfold value at hz
    linear_combination hz
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [h0, sub_zero, one_mul, zero_mul, zero_mul, zero_mul, zero_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn.ne')
  · intro h1
    rw [h1, sub_self, zero_mul, zero_mul, one_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
      (mul_pos (mul_pos hw hr) hp).ne')
  intro ha hb
  have hl := mul_pos (sub_pos.mpr hb) hn
  have hg := mul_pos (mul_pos (mul_pos ha hw) hr) hp
  constructor
  · rw [← sub_pos, ← mul_lt_mul_iff_right₀ hl, mul_zero, he,
      ← mul_zero (α * W * Er * Ep), mul_lt_mul_iff_right₀ hg, sub_pos]
  constructor
  · rw [← sub_neg, ← mul_lt_mul_iff_right₀ hl, mul_zero, he,
      ← mul_zero (α * W * Er * Ep), mul_lt_mul_iff_right₀ hg, sub_neg]
  · rw [← sub_eq_zero, ← mul_right_inj' hl.ne', mul_zero, he,
      mul_eq_zero, or_iff_right hg.ne', sub_eq_zero]

end ErythrocyteTransit

/-! ## C7. A passive inventory with withdrawal before admission.
Rows are in chronological order. O is surviving opening stock, A is
surviving stock from earlier admissions and F is the present admission. -/
namespace VenousCohorts

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x2) + x1) + (x2 * x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) + (((1 : ℝ) - x2) * (x3 + x0))) = ((x3 + x0) + x1))
end NSForgeExport

open NSForgeExport

/-- The empty case is permitted only without stock or draw. A fresh
admission is independent of the volume before admission. -/
theorem withdrawal_map {O A D V : ℝ} (ho : 0 ≤ O) (ha : 0 ≤ A)
    (hd : 0 ≤ D) (hu : D ≤ V) (empty : V = 0 → O = 0 ∧ A = 0) :
    let r := 1 - D / V
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 - r) * (O + A) = CarrierShare.NSForgeExport.value D 1 (O + A) V ∧
    (1 - r) * (O + A) ∈ Set.Icc 0 (O + A) ∧
    (V = 0 → D = 0 ∧ r = 1 ∧ (1 - r) * (O + A) = 0) := by
  intro r
  rcases (hd.trans hu).eq_or_lt with hz | hv
  · have hD := le_antisymm (hu.trans hz.ge) hd
    obtain ⟨hO, hA⟩ := empty hz.symm
    simp [r, hO, hA, hD, hz.symm, CarrierShare.NSForgeExport.value]
  have h := show CarrierShare.NSForgeExport.admissible D 1 (O + A) V
    from ⟨add_nonneg ho ha, zero_lt_one, le_rfl, hv, hd, hu, hv.ne'⟩
  have he : (1 - r) * (O + A) = CarrierShare.NSForgeExport.value D 1 (O + A) V := by
    unfold r CarrierShare.NSForgeExport.value
    rw [sub_sub_cancel, div_mul_eq_mul_div]
  exact ⟨⟨sub_nonneg.mpr ((div_le_one hv).mpr hu), sub_le_self _ (div_nonneg hd hv.le)⟩,
    he, he.symm ▸ (CarrierShare.withdrawal h).2.2.1, fun hz => (hv.ne' hz).elim⟩

theorem row_balance {O A F r : ℝ} (h : admissible A F r O) :
    satisfies A F r O ∧ value A F r O = r * O + (r * A + F) ∧
    0 ≤ r * O ∧ 0 ≤ r * A + F ∧ 0 ≤ (1 - r) * (O + A) ∧
    (r = 0 → value A F r O = F) := by
  obtain ⟨ho, ha, hf, hr, hu⟩ := h
  exact ⟨by unfold satisfies value; ring, by unfold value; ring,
    mul_nonneg hr ho, add_nonneg (mul_nonneg hr ha) hf,
    mul_nonneg (sub_nonneg.mpr hu) (add_nonneg ho ha), by intro hz; simp [value, hz]⟩

structure Row where
  kept : ℝ
  fresh : ℝ
  valid : kept ∈ Set.Icc (0 : ℝ) 1
  nonneg : 0 ≤ fresh

/-- Chronological updates return opening survivors, later survivors
and cumulative withdrawals, in that order. -/
noncomputable def ledger : List Row → ℝ → ℝ → ℝ × ℝ × ℝ
  | [], O, A => (O, A, 0)
  | q :: qs, O, A =>
    let rest := ledger qs (q.kept * O) (q.kept * A + q.fresh)
    (rest.1, rest.2.1, (1 - q.kept) * (O + A) + rest.2.2)

/-- Independent single-pool replay of the exported update. -/
noncomputable def joined : List Row → ℝ → ℝ
  | [], stock => stock
  | q :: qs, stock => joined qs (value 0 q.fresh q.kept stock)

/-- Each fresh amount is multiplied only by the strictly later factors. -/
noncomputable def admissions : List Row → ℝ
  | [] => 0
  | q :: qs => q.fresh * (qs.map Row.kept).prod + admissions qs

/-- Set A to zero when starting from the initial inventory. The more
general statement also permits a restart after any prefix. -/
theorem sequence_balance (rows : List Row) {O A : ℝ} (ho : 0 ≤ O) (ha : 0 ≤ A) :
    let result := ledger rows O A
    let k := (rows.map Row.kept).prod
    result.1 = O * k ∧ result.2.1 = A * k + admissions rows ∧
    0 ≤ result.1 ∧ 0 ≤ result.2.1 ∧ 0 ≤ result.2.2 ∧
    result.1 + result.2.1 = joined rows (O + A) ∧
    result.1 + result.2.1 + result.2.2 = O + A + (rows.map Row.fresh).sum := by
  induction rows generalizing O A with
  | nil => simp [ledger, joined, admissions, ho, ha]
  | cons q qs ih =>
    obtain ⟨he, hs, h1, h2, h3, _⟩ := row_balance
      (show admissible A q.fresh q.kept O from ⟨ho, ha, q.nonneg, q.valid.1, q.valid.2⟩)
    unfold satisfies at he
    rw [hs] at he
    have merge : value 0 q.fresh q.kept (O + A) = q.kept * O + (q.kept * A + q.fresh) := by
      unfold value
      ring
    obtain ⟨h4, h5, h6, h7, h8, h9, h10⟩ := ih h1 h2
    simp only [ledger, joined, admissions, List.map_cons, List.prod_cons, List.sum_cons, merge]
    refine ⟨?_, ?_, h6, h7, add_nonneg h3 h8, h9, ?_⟩
    · rw [h4]
      ring
    · rw [h5]
      ring
    · linarith only [he, h10]

/-- Any positive draw and inlet with unequal concentrations give a
counterexample to replacing the ordered row by a mix-first withdrawal. -/
theorem order_counterexample {D I L C V : ℝ}
    (h : MixingOrder.NSForgeExport.admissible D I L C V)
    (hd : 0 < D) (hu : D ≤ V) (hl : 0 < L) (hne : I ≠ C) :
    let stock := V * C + L * I
    let mixed := MixedLevel.NSForgeExport.value stock V L
    admissible 0 (L * I) (1 - D / V) (V * C) ∧
    value 0 (L * I) (1 - D / V) (V * C) ≠ stock - D * mixed := by
  intro stock mixed
  have eq : D * mixed - D * C = MixingOrder.NSForgeExport.value D I L C V :=
    (MixingOrder.contrast h).2.2.2
  have nz : MixingOrder.NSForgeExport.value D I L C V ≠ 0 := by
    rw [Ne, (MixingOrder.direction h).1]
    simp [hd.ne', hl.ne', hne]
  obtain ⟨hv, _, _, _, hi, hc, _⟩ := h
  have diff : value 0 (L * I) (1 - D / V) (V * C) = stock - D * C := by
    unfold value stock
    field_simp
    ring
  refine ⟨⟨mul_nonneg hv.le hc, le_rfl, mul_nonneg hl.le hi, sub_nonneg.mpr
    ((div_le_one hv).mpr hu), sub_le_self _ (div_nonneg hd.le hv.le)⟩, ?_⟩
  rw [diff]
  intro he
  exact nz (by linarith only [eq, he])

end VenousCohorts

/-! ## P6. Charge change for triprotic phosphate at fixed free hydrogen.
The mathematical order a, b, c means K₁, K₂, K₃. The exported argument
order after h is a, c, b. Concentration is measured after mixing. -/
namespace PhosphateCharge

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := ((x3 * ((((((((0 : ℝ) - x0) * (x2 ^ (2 : ℕ))) - ((((2 : ℝ) * x0) * x2) * x5)) - ((((3 : ℝ) * x0) * x4) * x5)) + (x1 * (x2 ^ (2 : ℕ)))) + ((((2 : ℝ) * x1) * x2) * x5)) + ((((3 : ℝ) * x1) * x4) * x5))) / ((((x2 ^ (3 : ℕ)) + ((x2 ^ (2 : ℕ)) * x3)) + ((x2 * x3) * x5)) + ((x3 * x4) * x5)))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x2 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x5 > (0 : ℝ)) ∧ (x4 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (((((x2 ^ (3 : ℕ)) + ((x2 ^ (2 : ℕ)) * x3)) + ((x2 * x3) * x5)) + ((x3 * x4) * x5)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5) * ((((x2 ^ (3 : ℕ)) + (x3 * (x2 ^ (2 : ℕ)))) + ((x3 * x5) * x2)) + ((x3 * x5) * x4))) = ((x1 - x0) * (((x3 * (x2 ^ (2 : ℕ))) + ((((2 : ℝ) * x3) * x5) * x2)) + ((((3 : ℝ) * x3) * x5) * x4))))
end NSForgeExport

open NSForgeExport

noncomputable def den (h a b c : ℝ) : ℝ :=
  h ^ 3 + a * h ^ 2 + a * b * h + a * b * c

noncomputable def num (h a b c : ℝ) : ℝ :=
  a * h ^ 2 + 2 * a * b * h + 3 * a * b * c

noncomputable def z (h a b c : ℝ) : ℝ := num h a b c / den h a b c

variable {h a b c current baseline : ℝ}

/-- The same hydrogen concentration determines both charge coefficients. -/
theorem unique_value (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 ≤ current) (hr : 0 ≤ baseline) :
    admissible baseline current h a c b ∧ satisfies baseline current h a c b ∧
    (∀ x : ℝ, x * den h a b c = (current - baseline) * num h a b c →
      x = value baseline current h a c b) ∧
    value baseline current h a c b = z h a b c * (current - baseline) := by
  have hd : 0 < den h a b c := by unfold den; positivity
  have he : value baseline current h a c b * den h a b c =
      (current - baseline) * num h a b c := by
    unfold value
    rw [show h ^ 3 + h ^ 2 * a + h * a * b + a * c * b = den h a b c by unfold den; ring,
      div_mul_cancel₀ _ hd.ne']
    unfold num
    ring
  refine ⟨⟨hh, ha, hb, hc, ht, hr, by positivity⟩, he,
    fun _ hx => (mul_left_inj' hd.ne').mp (hx.trans he.symm), ?_⟩
  apply (mul_left_inj' hd.ne').mp
  unfold z
  rw [he, mul_right_comm, div_mul_cancel₀ _ hd.ne', mul_comm]

/-- Distribute any nonnegative total over four species. The same
scaling applies to all three successive mass-action equations. -/
theorem speciation (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {total : ℝ} (ht : 0 ≤ total) :
    let scale := total / den h a b c
    let p0 := scale * h ^ 3
    let p1 := scale * (a * h ^ 2)
    let p2 := scale * (a * b * h)
    let p3 := scale * (a * b * c)
    0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p3 ∧ p0 + p1 + p2 + p3 = total ∧
    h * p1 = a * p0 ∧ h * p2 = b * p1 ∧ h * p3 = c * p2 ∧
    p1 + 2 * p2 + 3 * p3 = z h a b c * total := by
  intro scale p0 p1 p2 p3
  obtain ⟨he, hbounds, _⟩ := MixedLevel.balance (show
    MixedLevel.NSForgeExport.admissible total (h ^ 3 + a * h ^ 2 + a * b * h) (a * b * c)
    from ⟨ht, by positivity, by positivity, by positivity⟩)
  have hs : 0 ≤ scale := hbounds.1
  refine ⟨mul_nonneg hs (by positivity), mul_nonneg hs (by positivity),
    mul_nonneg hs (by positivity), mul_nonneg hs (by positivity), ?_, ?_, ?_, ?_, ?_⟩
  · change scale * den h a b c = total at he
    unfold p0 p1 p2 p3
    rw [← he]
    unfold den
    ring
  · unfold p0 p1; ring
  · unfold p1 p2; ring
  · unfold p2 p3; ring
  · unfold p1 p2 p3 scale z num
    ring

/-- Mean charge lies strictly between the endpoint charges. In
particular, negative increments must not be clipped to zero. -/
theorem charge_bounds (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 ≤ current) (hr : 0 ≤ baseline) :
    z h a b c ∈ Set.Ioo 0 3 ∧
    (value baseline current h a c b = 0 ↔ current = baseline) ∧
    (0 < value baseline current h a c b ↔ baseline < current) ∧
    (value baseline current h a c b < 0 ↔ current < baseline) := by
  have hd : 0 < den h a b c := by unfold den; positivity
  have hz : 0 < z h a b c := div_pos (by unfold num; positivity) hd
  have mid := (MixedLevel.source_bounds (show 0 < a * h ^ 2 by positivity)
    (show 0 ≤ a * b * h by positivity) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 2 by norm_num) rfl).2.1.2
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), MixedLevel.NSForgeExport.value,
    div_le_iff₀ (by positivity)] at mid
  have upper : z h a b c < 3 := by
    apply (div_lt_iff₀ hd).mpr
    unfold num den
    linarith only [mid, show 0 < 3 * h ^ 3 + a * h ^ 2 + a * b * h by positivity]
  rw [(unique_value hh ha hb hc ht hr).2.2.2]
  refine ⟨⟨hz, upper⟩, ?_, ?_, ?_⟩
  · rw [mul_eq_zero, or_iff_right hz.ne', sub_eq_zero]
  · rw [← mul_zero (z h a b c), mul_lt_mul_iff_right₀ hz, sub_pos]
  · rw [← mul_zero (z h a b c), mul_lt_mul_iff_right₀ hz, sub_neg]

/-- Compare two positive hydrogen concentrations with fixed constants.
All terms in the factored cross-product gap are positive. -/
theorem hydrogen_antitone (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn (fun h => z h a b c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have dx : 0 < den x a b c := by unfold den; positivity
  have dy : 0 < den y a b c := by unfold den; positivity
  apply (div_lt_div_iff₀ dy dx).mpr
  rw [← sub_pos]
  have diff : num x a b c * den y a b c - num y a b c * den x a b c =
      (y - x) * (a * x ^ 2 * y ^ 2 + 2 * a * b * x * y * (x + y) +
      a ^ 2 * b * x * y + 3 * a * b * c * (x ^ 2 + x * y + y ^ 2) +
      2 * a ^ 2 * b * c * (x + y) + a ^ 2 * b ^ 2 * c) := by
    unfold num den
    ring
  rw [diff]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

end PhosphateCharge

/-! ## R6. Plasma-limited filtration.
B (mL) and total Hb mass H (g) must describe the same delivered parcel.
ρ is packed-cell Hb concentration (g/mL), s the renal share, and u the
chosen upper bound on the fraction of renal plasma filtered. -/
namespace RenalCapacity

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((x3 * x4) * ((x0 * x1) - x2)) / x1)
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (x0 * x1)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 ≤ (1 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ)) ∧ (x1 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) * x1) = ((x4 * x3) * ((x0 * x1) - x2)))
end NSForgeExport

open NSForgeExport

variable {B ρ H u s : ℝ}

/-- The cap is unique. Zero capacity is possible even with a positive
blood supply when the entire delivered volume is packed cells. -/
theorem plasma_bounds (h : admissible B ρ H u s) :
    let Q := s * (B - H / ρ)
    let A := value B ρ H u s
    satisfies B ρ H u s ∧
    (∀ x : ℝ, x * ρ = s * u * (B * ρ - H) → x = A) ∧
    A = u * Q ∧ Q ∈ Set.Icc 0 (s * B) ∧ A ∈ Set.Icc 0 Q ∧
    (A = 0 ↔ u = 0 ∨ s = 0 ∨ H = B * ρ) := by
  obtain ⟨_, hr, hh, hh', hs, _, hu, hu', hn⟩ := h
  intro Q A
  have he : A * ρ = s * u * (B * ρ - H) := by
    unfold A value
    rw [div_mul_cancel₀ _ hn, mul_comm u s]
  have hq : 0 ≤ Q := mul_nonneg hs (sub_nonneg.mpr ((div_le_iff₀ hr).mpr hh'))
  have cap : A = u * Q := by
    unfold A value Q
    field_simp <;> ring
  refine ⟨he, fun _ hx => (mul_left_inj' hn).mp (hx.trans he.symm), cap,
    ⟨hq, mul_le_mul_of_nonneg_left (sub_le_self B (div_nonneg hh hr.le)) hs⟩,
    cap.symm ▸ (show u * Q ∈ Set.Icc 0 Q from ⟨mul_nonneg hu hq, mul_le_of_le_one_left hq hu'⟩),
    ?_⟩
  unfold A value
  simp only [div_eq_zero_iff, hn, or_false, mul_eq_zero, sub_eq_zero, or_assoc,
    eq_comm (a := B * ρ)]

/-- Demand, cap, filtration, return and excretion refer to the same
step. Unmet demand never enters the filtrate or the source ledger. -/
theorem filtration_balance (h : admissible B ρ H u s)
    {G fraction : ℝ} (hg : 0 ≤ G) (hf : fraction ∈ Set.Icc (0 : ℝ) 1) :
    let Q := s * (B - H / ρ)
    let A := value B ρ H u s
    let F := min G A
    let out := RenalBalance.NSForgeExport.value F fraction
    let unmet := G - F
    F ∈ Set.Icc 0 A ∧ F ≤ Q ∧ out ∈ Set.Icc 0 F ∧
    0 ≤ unmet ∧ G = F + unmet ∧
    0 ≤ Q - out ∧ Q - out = (Q - F) + fraction * F ∧
    (Q = 0 → F = 0 ∧ out = 0 ∧ unmet = G) := by
  intro Q A F out unmet
  obtain ⟨_, _, cap, hq, ha, _⟩ := plasma_bounds h
  obtain ⟨_, _, he, h0, hd, hc, hflow⟩ := BedUptake.minimum ha.1 hg rfl
  obtain ⟨_, _, _, _, _, _, hu, hu', _⟩ := h
  have hs := hflow u Q ⟨hu, hu'⟩ hq.1 cap
  rw [he] at h0 hd hc hs
  have hF : F ≤ Q := sub_nonneg.mp hs
  obtain ⟨_, hout, hrem, hret, _⟩ := RenalBalance.step
    (show RenalBalance.NSForgeExport.admissible F fraction from ⟨h0, hf.1, hf.2⟩) hF
  refine ⟨⟨h0, hc⟩, hF, hout, sub_nonneg.mpr hd, by unfold unmet; ring,
    hrem, hret, ?_⟩
  intro hz
  have zero : F = 0 := le_antisymm (hF.trans_eq hz) h0
  exact ⟨zero, le_antisymm (hout.2.trans_eq zero) hout.1, by unfold unmet; rw [zero, sub_zero]⟩

end RenalCapacity

/-! ## R7. Potassium replaces sodium in one urinary chloride budget.
All excreted amounts refer to the same interval and are in mmol. -/
namespace UrinaryPotassium

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((((x0 + x1) + ((3 : ℝ) * x2)) + x3) - x4)
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 ≤ x1) ∧ (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := ((((value x0 x1 x2 x3 x4) + x4) + ((2 : ℝ) * x3)) = ((x1 + x0) + ((3 : ℝ) * (x2 + x3))))
end NSForgeExport

open NSForgeExport

/-- The citrate part of the excreted parcel carries its own sodium
equivalents. The shared chloride remainder is paired only once. -/
theorem charge_balance {b L f p K : ℝ} (h : admissible b L f p K) :
    let N := value b L f p K
    satisfies b L f p K ∧
    (∀ x : ℝ, x + K + 2 * p = L + b + 3 * (f + p) → x = N) ∧
    N = L - K + b + (3 * f + p) ∧
    0 ≤ N ∧ 3 * f + p ∈ Set.Icc 0 N ∧
    (K = L → N = b + 3 * f + p) := by
  obtain ⟨_, _, hk, hb, hf, hp⟩ := h
  intro N
  have eq : N = L - K + b + (3 * f + p) := by unfold N value; ring
  have hna : 3 * f + p ≤ N := by linarith only [hk, hb, eq]
  have hu : f ∈ Set.Icc 0 (CitratePair.NSForgeExport.value p (f + p)) :=
    ⟨hf, by unfold CitratePair.NSForgeExport.value; linarith⟩
  have bound := (CitrateCharge.neutral_removal
    (show CitrateCharge.NSForgeExport.admissible p (f + p) 0
      from ⟨hp, le_rfl, add_nonneg hf hp⟩)
    le_rfl ⟨hp, le_add_of_nonneg_left hf⟩ hu ⟨hp, le_rfl⟩ hna).2.1
  exact ⟨by unfold satisfies value; ring, fun x hx => by linarith only [eq, hx], eq,
    bound.1.trans bound.2, bound, fun hz => by linarith only [eq, hz]⟩

/-- Convert the R6 volumes F and Q to litres for concentrations k and l
in mmol/L. Allocate filtered chloride to KCl first. The residual plasma
budget excludes filtered potassium even if some is later returned. -/
theorem filtered_split {F Q k l rk rs : ℝ} (hF : F ∈ Set.Icc 0 Q)
    (hk : k ∈ Set.Icc 0 l) (hK : rk ∈ Set.Icc (0 : ℝ) 1)
    (hS : rs ∈ Set.Icc (0 : ℝ) 1) :
    let U := RenalBalance.NSForgeExport.value (F * k) rk
    let S := RenalBalance.NSForgeExport.value (F * (l - k)) rs
    let supply := (Q - F) * k
    U ∈ Set.Icc 0 (F * k) ∧ S ∈ Set.Icc 0 (F * (l - k)) ∧
    U + S ≤ F * l ∧ U + S + rk * (F * k) + rs * (F * (l - k)) = F * l ∧
    0 ≤ supply ∧ U + supply ≤ Q * k := by
  intro U S supply
  obtain ⟨ek, uk, _⟩ := RenalBalance.step
    (show RenalBalance.NSForgeExport.admissible (F * k) rk from
      ⟨mul_nonneg hF.1 hk.1, hK.1, hK.2⟩) (mul_le_mul_of_nonneg_right hF.2 hk.1)
  obtain ⟨es, us, _⟩ := RenalBalance.step
    (show RenalBalance.NSForgeExport.admissible (F * (l - k)) rs from
      ⟨mul_nonneg hF.1 (sub_nonneg.mpr hk.2), hS.1, hS.2⟩)
    (mul_le_mul_of_nonneg_right hF.2 (sub_nonneg.mpr hk.2))
  unfold RenalBalance.NSForgeExport.satisfies at ek es
  refine ⟨uk, us, ?_, ?_, mul_nonneg (sub_nonneg.mpr hF.2) hk.1, ?_⟩
  · unfold U S
    linarith only [uk.2, us.2]
  · unfold U S
    linarith only [ek, es]
  · unfold U supply
    linarith only [uk.2]

/-- Reserve all filtered potassium T before allowing exchange. J consumes
one sodium slot per additional potassium without a second chloride debit. -/
theorem distal_exchange {T U S request supply stock b f p : ℝ}
    (hu : U ∈ Set.Icc 0 T) (ht : T ≤ stock) (hs : 0 ≤ S)
    (hr : 0 ≤ request) (hd : 0 ≤ supply)
    (hb : 0 ≤ b) (hf : 0 ≤ f) (hp : 0 ≤ p) :
    let J := min request (min S (min supply (stock - T)))
    let L := U + S
    let K := U + J
    let N := value b L f p K
    J ∈ Set.Icc 0 request ∧ J ≤ S ∧ J ≤ supply ∧ T + J ≤ stock ∧ K ≤ stock ∧
    (J = 0 ↔ request = 0 ∨ S = 0 ∨ supply = 0 ∨ stock = T) ∧
    K + (S - J) = L ∧ admissible b L f p K ∧ satisfies b L f p K ∧
    0 ≤ N ∧ N = S - J + b + 3 * f + p := by
  intro J L K N
  obtain ⟨_, _, eq, hj, hr', hc, _⟩ := BedUptake.minimum
    (le_min hs (le_min hd (sub_nonneg.mpr ht))) hr rfl
  rw [eq] at hj hr' hc
  obtain ⟨js, rest⟩ := le_min_iff.mp hc
  obtain ⟨jd, jp⟩ := le_min_iff.mp rest
  have ha : admissible b L f p K :=
    ⟨add_nonneg hu.1 hs, add_nonneg hu.1 hj, add_le_add_right js U, hb, hf, hp⟩
  obtain ⟨he, _, hn, hn', _⟩ := charge_balance ha
  refine ⟨⟨hj, hr'⟩, js, jd, ?_, ?_, ?_, ?_, ha, he, hn', ?_⟩
  · unfold J
    linarith only [jp]
  · unfold K J
    linarith only [jp, hu.2]
  · constructor
    · intro hz
      by_contra! hnz
      obtain ⟨hr0, hs0, hd0, hsU⟩ := hnz
      have pos : 0 < J := lt_min (lt_of_le_of_ne hr (Ne.symm hr0))
        (lt_min (lt_of_le_of_ne hs (Ne.symm hs0))
          (lt_min (lt_of_le_of_ne hd (Ne.symm hd0))
            (sub_pos.mpr (lt_of_le_of_ne ht (Ne.symm hsU)))))
      exact pos.ne' hz
    · intro hz
      apply le_antisymm _ hj
      rcases hz with rfl | rfl | rfl | rfl
      · exact hr'
      · exact js
      · exact jd
      · simpa using jp
  · unfold K L
    ring
  · unfold N
    unfold K L at hn ⊢
    linarith only [hn]

end UrinaryPotassium

/-! ## C9. Signed electroneutral KCl cotransport at fixed volumes.
The mathematical order a,b,c,d is cellular K, cellular Cl, interstitial K,
interstitial Cl. The export takes α,b,a,d,c,r. Positive J leaves cells. -/
namespace TissueKCl

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := ((x0 * ((((x1 * x2) * x5) + ((x3 * x4) * x5)) - (x3 * x4))) / (((x1 + x2) + x3) + x4))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ ((((x2 + x1) + x4) + x3) > (0 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ (x5 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 < (1 : ℝ)) ∧ ((((x1 + x2) + x3) + x4) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5) * (((x2 + x1) + x4) + x3)) = (x0 * (((x5 * x2) * x1) - ((((1 : ℝ) - x5) * x4) * x3))))
end NSForgeExport

open NSForgeExport

noncomputable def weight (vi ve : ℝ) : ℝ := ve ^ 2 / (vi ^ 2 + ve ^ 2)

noncomputable def drive (a b c d r : ℝ) : ℝ := r * a * b - (1 - r) * c * d

/-- Explicit all-empty branch outside the rational export domain. -/
noncomputable def transfer (α a b c d r : ℝ) : ℝ :=
  if a + b + c + d = 0 then 0 else value α b a d c r

variable {a b c d α r : ℝ}

/-- Positive fluid volumes and a positive time constant suffice. -/
theorem geometry {vi ve dt tau : ℝ} (hi : 0 < vi) (he : 0 < ve)
    (ht : 0 ≤ dt) (htau : 0 < tau) :
    weight vi ve ∈ Set.Ioo 0 1 ∧ weight ve vi = 1 - weight vi ve ∧
    TissueWater.Alpha.NSForgeExport.value dt tau ∈ Set.Ico 0 1 := by
  have hp := add_pos (pow_pos hi 2) (pow_pos he 2)
  have hr := (TissueWater.relaxation_fraction (sq_nonneg ve) (pow_pos hi 2)).2.2.1.2
  unfold TissueWater.Alpha.NSForgeExport.value at hr
  rw [add_comm] at hr
  refine ⟨⟨div_pos (pow_pos he 2) hp, hr⟩, ?_,
    (TissueWater.relaxation_fraction ht htau).2.2.1⟩
  unfold weight
  rw [add_comm (ve ^ 2)]
  field_simp
  <;> ring

/-- Swap both stocks and the volume weight. No division is needed
when all four stocks are empty. -/
theorem exchange (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : α ∈ Set.Ico (0 : ℝ) 1) :
    let N := a + b + c + d
    let J := transfer α a b c d r
    (N = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ J = 0) ∧
    (0 < N → admissible α b a d c r ∧ satisfies α b a d c r ∧
      J = value α b a d c r ∧ J = α * drive a b c d r / N) ∧
    transfer α c d a b (1 - r) = -J := by
  intro N J
  have hn : b + a + d + c = N := by unfold N; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hj : J = 0 := if_pos hz
    unfold N at hz
    exact ⟨by linarith, by linarith, by linarith, by linarith, hj⟩
  · intro hp
    have hj : J = value α b a d c r := if_neg hp.ne'
    have eq : value α b a d c r = α * drive a b c d r / N := by
      unfold value drive
      rw [hn]
      ring
    refine ⟨⟨ha, hb, hc, hd, hp, hr.1, hr.2, ht.1, ht.2, hn.trans_ne hp.ne'⟩,
      ?_, hj, hj.trans eq⟩
    change value α b a d c r * N = α * drive a b c d r
    rw [eq, div_mul_cancel₀ _ hp.ne']
  · unfold J transfer value
    rw [show c + d + a + b = a + b + c + d by ring,
      show d + c + b + a = b + a + d + c by ring]
    split <;> ring

/-- Reuse the two-way phase bound with scaled exposures, once per ion.
The common transfer preserves the local charge differences. -/
theorem balances (h : admissible α b a d c r) :
    let J := value α b a d c r
    J ∈ Set.Icc (-c) a ∧ J ∈ Set.Icc (-d) b ∧
    0 ≤ a - J ∧ 0 ≤ b - J ∧ 0 ≤ c + J ∧ 0 ≤ d + J ∧
    (a - J) + (c + J) = a + c ∧ (b - J) + (d + J) = b + d ∧
    (a - J) - (b - J) = a - b ∧ (c + J) - (d + J) = c - d ∧
    (a - J) + (b - J) = a + b - 2 * J ∧ (c + J) + (d + J) = c + d + 2 * J := by
  intro J
  obtain ⟨ha, hb, hc, hd, hn, hr, hr', ht, ht', _⟩ := h
  let N := a + b + c + d
  have he := ((exchange ha hb hc hd ⟨hr, hr'⟩ ⟨ht, ht'⟩).2.1 hn).2.1
  change J * N = α * (r * a * b - (1 - r) * c * d) at he
  have pair {x y l m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l) (hm : 0 ≤ m)
      (hlm : l + m ≤ N) (eq : J * N = α * r * l * x - α * (1 - r) * m * y) :
      J ∈ Set.Icc (-y) x ∧ 0 ≤ x - J ∧ 0 ≤ y + J ∧ (x - J) + (y + J) = x + y := by
    let f := α * r * l
    let g := α * (1 - r) * m
    let B := N - (f + g)
    have hq := sub_nonneg.mpr hr'
    have hupper := (add_le_add (mul_le_of_le_one_left hl hr')
      (mul_le_of_le_one_left hm (sub_le_self 1 hr))).trans hlm
    have hB : 0 < B := by
      apply sub_pos.mpr
      calc
        f + g = α * (r * l + (1 - r) * m) := by unfold f g; ring
        _ ≤ α * N := mul_le_mul_of_nonneg_left hupper ht
        _ < N := mul_lt_of_lt_one_left hn ht'
    have hf : 0 ≤ f / B := div_nonneg (mul_nonneg (mul_nonneg ht hr) hl) hB.le
    have hg : 0 ≤ g / B := div_nonneg (mul_nonneg (mul_nonneg ht hq) hm) hB.le
    obtain ⟨hs, bounds⟩ := PhaseTransfer.donor_bounds (show
      PhaseTransfer.NSForgeExport.admissible x (f / B) y (g / B)
      from ⟨hx, hy, hf, hg, by positivity⟩)
    have same : PhaseTransfer.NSForgeExport.value x (f / B) y (g / B) = J := by
      unfold PhaseTransfer.NSForgeExport.satisfies at hs
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hB.ne'] at hs
      apply (mul_left_inj' (show N ≠ 0 from hn.ne')).mp
      change J * N = f * x - g * y at eq
      unfold B at hs ⊢
      linear_combination hs - eq
    rw [same] at bounds
    exact bounds
  obtain ⟨hk, h1, h2, ek⟩ := pair ha hc hb hd (by unfold N; linarith)
    (by linear_combination he)
  obtain ⟨hl, h3, h4, el⟩ := pair hb hd ha hc (by unfold N; linarith)
    (by linear_combination he)
  exact ⟨hk, hl, h1, h3, h2, h4, ek, el, by ring, by ring, by ring, by ring⟩

/-- Compare drives before any subsequent water shift. The same weight
must be used at both ends of this step. -/
theorem no_overshoot (h : admissible α b a d c r) :
    let J := value α b a d c r
    let D := drive a b c d r
    let next := drive (a - J) (b - J) (c + J) (d + J) r
    (0 < next ↔ 0 < D) ∧ (next < 0 ↔ D < 0) ∧ (next = 0 ↔ D = 0) ∧ |next| ≤ |D| := by
  intro J D next
  obtain ⟨hk, hl, _⟩ := balances h
  obtain ⟨ha, hb, hc, hd, hn, hr, hr', ht, ht', _⟩ := h
  let N := a + b + c + d
  let X := a + b - J
  let Y := c + d + J
  let W := r * X + (1 - r) * Y
  have hx : 0 ≤ X := by unfold X J; linarith only [hk.2, hb]
  have hy : 0 ≤ Y := by unfold Y J; linarith only [hk.1, hd]
  have hw : 0 ≤ W := add_nonneg (mul_nonneg hr hx) (mul_nonneg (sub_nonneg.mpr hr') hy)
  have hu : W ≤ N := (add_le_add (mul_le_of_le_one_left hx hr')
    (mul_le_of_le_one_left hy (sub_le_self 1 hr))).trans_eq (by unfold X Y N; ring)
  have hlower : 0 < 1 - α * W / N := sub_pos.mpr ((div_lt_one hn).mpr
    ((mul_le_mul_of_nonneg_left hu ht).trans_lt (mul_lt_of_lt_one_left hn ht')))
  have hupper := sub_le_self (1 : ℝ) (div_nonneg (mul_nonneg ht hw) hn.le)
  have eq := ((exchange ha hb hc hd ⟨hr, hr'⟩ ⟨ht, ht'⟩).2.1 hn).2.1
  change J * N = α * D at eq
  have factor : next = D * (1 - α * W / N) := by
    calc
      next = D - J * W := by unfold next D W X Y drive; ring
      _ = _ := by
        have hd' : N ≠ 0 := hn.ne'
        field_simp
        linear_combination -W * eq
  rw [factor]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← zero_mul (1 - α * W / N), mul_lt_mul_iff_left₀ hlower, zero_mul]
  · rw [← zero_mul (1 - α * W / N), mul_lt_mul_iff_left₀ hlower, zero_mul]
  · rw [mul_eq_zero, or_iff_left hlower.ne']
  · rw [abs_mul, abs_of_pos hlower]
    exact mul_le_of_le_one_right (abs_nonneg _) hupper

end TissueKCl

/-! ## R8. Renal filtration of unchanged parent drug without secretion.
The free fraction f is fixed at the start of this substep. F and W are
integrated water volumes, not rates. The measured level is total parent. -/
namespace RenalParent

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := ((x0 * (((((0 : ℝ) - x1) * x2) * (x3 - (1 : ℝ))) - x4)) / (x5 * (x4 - x5)))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x5 > (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 < x5) ∧ (x1 ≥ x4) ∧ (x1 ≤ x5) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ)) ∧ ((x5 * (x4 - x5)) ≠ (0 : ℝ)) ∧ (x5 ≠ (0 : ℝ)) ∧ ((x5 - x4) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := ((value x0 x1 x2 x3 x4 x5) = (((x0 - ((((x0 * x2) * x1) * ((1 : ℝ) - x3)) / x5)) / (x5 - x4)) - (x0 / x5)))
end NSForgeExport

open NSForgeExport

variable {M F f r W V : ℝ}

/-- Withdraw from free parent in the same plasma parcel. Recovered
parent returns to the original compartment exactly once. -/
theorem mass_balance (h : admissible M F f r W V) :
    let H := M * f * F / V
    let U := RenalBalance.NSForgeExport.value H r
    H ∈ Set.Icc 0 (M * f) ∧ M * f ≤ M ∧ U ∈ Set.Icc 0 H ∧
    U + r * H = H ∧ 0 ≤ M - U ∧ M - U = (M - H) + r * H ∧
    (M - U) + U = M ∧ (U = 0 ↔ M = 0 ∨ f = 0 ∨ F = 0 ∨ r = 1) := by
  obtain ⟨hm, hv, hw, _, hwf, hfv, hf, hf', hr, hr', _, hn, _⟩ := h
  intro H U
  have hs := mul_le_of_le_one_right hm hf'
  obtain ⟨_, eq, hb, _⟩ := CarrierShare.withdrawal
    (show CarrierShare.NSForgeExport.admissible F 1 (M * f) V
      from ⟨mul_nonneg hm hf, zero_lt_one, le_rfl, hv, hw.trans hwf, hfv, hn⟩)
  simp only [one_mul] at eq
  have hH : H ∈ Set.Icc 0 (M * f) := by unfold H; rw [eq]; exact hb
  obtain ⟨he, hu, hleft, hret, hsum⟩ := RenalBalance.step
    (show RenalBalance.NSForgeExport.admissible H r from ⟨hH.1, hr, hr'⟩)
    (hH.2.trans hs)
  refine ⟨hH, hs, hu, he, hleft, hret, hsum, ?_⟩
  unfold U RenalBalance.NSForgeExport.value H
  simp only [mul_eq_zero, div_eq_zero_iff, hn, or_false, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    or_assoc]

/-- The concentration denominator uses the water loss W. The
filtrate F only enters the parent removal. W can be zero. -/
theorem concentration_change (h : admissible M F f r W V) :
    let H := M * f * F / V
    let U := RenalBalance.NSForgeExport.value H r
    let delta := value M F f r W V
    satisfies M F f r W V ∧ 0 < V - W ∧ 0 ≤ (M - U) / (V - W) ∧
    delta = (M - U) / (V - W) - M / V ∧
    delta = M * (W - f * (1 - r) * F) / (V * (V - W)) := by
  intro H U delta
  obtain ⟨_, _, _, _, hleft, _⟩ := mass_balance h
  obtain ⟨_, hv, _, hw, _, _, _, _, _, _, hn, hv', hw'⟩ := h
  have fact : delta = M * (W - f * (1 - r) * F) / (V * (V - W)) := by
    unfold delta value
    rw [div_eq_div_iff hn (mul_ne_zero hv' hw')]
    ring
  have eq : delta = (M - M * f * F * (1 - r) / V) / (V - W) - M / V := by
    rw [fact]
    field_simp
    <;> ring
  refine ⟨eq, sub_pos.mpr hw, div_nonneg hleft (sub_nonneg.mpr hw.le), ?_, fact⟩
  unfold U RenalBalance.NSForgeExport.value H
  rw [div_mul_eq_mul_div]
  exact eq

/-- At positive mass, water loss compared to the effective parent
clearance volume determines the sign. Empty parent stays at zero. -/
theorem direction (h : admissible M F f r W V) :
    let delta := value M F f r W V
    let effective := f * (1 - r) * F
    (M = 0 → delta = 0) ∧
    (0 < M → (0 < delta ↔ effective < W) ∧ (delta = 0 ↔ W = effective) ∧
      (delta < 0 ↔ W < effective)) := by
  intro delta effective
  obtain ⟨_, hw, _, _, eq⟩ := concentration_change h
  have hd := mul_pos h.2.1 hw
  change delta = M * (W - effective) / (V * (V - W)) at eq
  rw [eq]
  refine ⟨fun hm => by rw [hm, zero_mul, zero_div], ?_⟩
  intro hm
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd, zero_mul, ← mul_zero M, mul_lt_mul_iff_right₀ hm, sub_pos]
  · rw [div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero, or_iff_right hm.ne', sub_eq_zero]
  · rw [div_lt_iff₀ hd, zero_mul, ← mul_zero M, mul_lt_mul_iff_right₀ hm, sub_neg]

end RenalParent

/-! ## C10. Calcium and magnesium compete for the same finite sites.
The two pools have individual site totals and conditional dissociation
constants. All concentrations refer to the same volume. -/
namespace DivalentSites

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((x1 * x2) * x4) / (((x0 * x2) + (x1 * x2)) + (x1 * x3)))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x4 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ ((((x0 * x2) + (x1 * x2)) + (x1 * x3)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) * (((x1 * x2) + (x0 * x2)) + (x3 * x1))) = ((x4 * x1) * x2))
end NSForgeExport

open NSForgeExport

structure Pool where
  total : ℝ
  kc : ℝ
  km : ℝ
  supply : 0 ≤ total
  ca_pos : 0 < kc
  mg_pos : 0 < km

noncomputable def den (P : Pool) (c m : ℝ) := 1 + (c / P.kc + m / P.km)
noncomputable def vacant (P : Pool) (c m : ℝ) := value c P.kc P.km m P.total
noncomputable def ca (P : Pool) (c m : ℝ) := vacant P c m * c / P.kc
noncomputable def mg (P : Pool) (c m : ℝ) := vacant P c m * m / P.km

variable {c m x y u v : ℝ}

/-- Both bound amounts use the very same vacant amount. No site is
allocated twice. The two mass-action equations also hold at zero supply. -/
theorem sites (P : Pool) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    let f := vacant P c m
    let C := ca P c m
    let M := mg P c m
    admissible c P.kc P.km m P.total ∧ satisfies c P.kc P.km m P.total ∧
    0 < den P c m ∧ f = P.total / den P c m ∧
    f ∈ Set.Icc 0 P.total ∧ 0 ≤ C ∧ 0 ≤ M ∧ C + M ∈ Set.Icc 0 P.total ∧
    f + C + M = P.total ∧ C * P.kc = f * c ∧ M * P.km = f * m ∧
    (P.total = 0 → f = 0 ∧ C = 0 ∧ M = 0) ∧
    (c = 0 → C = 0) ∧ (m = 0 → M = 0) ∧ (c = 0 → m = 0 → f = P.total) := by
  intro f C M
  have hk := P.ca_pos
  have hl := P.mg_pos
  have ht := P.supply
  have h0 : 0 < c * P.km + P.kc * P.km + P.kc * m := by positivity
  have he : satisfies c P.kc P.km m P.total := by
    unfold satisfies value
    rw [show P.kc * P.km + c * P.km + m * P.kc =
      c * P.km + P.kc * P.km + P.kc * m by ring, div_mul_cancel₀ _ h0.ne']
    ring
  let load := c / P.kc + m / P.km
  have hw : 0 ≤ load := by unfold load; positivity
  have hd : 0 < den P c m := add_pos_of_pos_of_nonneg zero_lt_one hw
  have eq : f = P.total / den P c m := by
    unfold f vacant value
    rw [div_eq_div_iff h0.ne' hd.ne']
    unfold den
    field_simp
    <;> ring
  have hu := (UnboundFraction.as_level (show UnboundFraction.NSForgeExport.admissible load 1
    from ⟨zero_lt_one, hw, by positivity⟩)).2.2.2.1
  have hscale : f = P.total * UnboundFraction.NSForgeExport.value load 1 := by
    rw [eq]
    change P.total / (1 + load) = P.total * (1 / (load + 1))
    rw [add_comm load 1, ← mul_div_assoc, mul_one]
  have hf : f ∈ Set.Icc 0 P.total := by
    rw [hscale]
    exact ⟨mul_nonneg ht hu.1.le, mul_le_of_le_one_right ht hu.2⟩
  have sum : f + C + M = P.total := by
    have hs : f * den P c m = P.total := by rw [eq, div_mul_cancel₀ _ hd.ne']
    change f + f * c / P.kc + f * m / P.km = P.total
    unfold den at hs
    linear_combination hs
  have both := (CitratePair.unpaired_bounds (show CitratePair.NSForgeExport.admissible f P.total
    from ⟨ht, hf⟩)).2.2.1
  have split : C + M = CitratePair.NSForgeExport.value f P.total := by
    unfold CitratePair.NSForgeExport.value
    linarith only [sum]
  have hC : C = f * c / P.kc := rfl
  have hM : M = f * m / P.km := rfl
  refine ⟨⟨ht, hc, hm, hk, hl, h0.ne'⟩, he, hd, eq, hf,
    div_nonneg (mul_nonneg hf.1 hc) hk.le, div_nonneg (mul_nonneg hf.1 hm) hl.le,
    ?_, sum, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hl.ne', ?_, ?_, ?_, ?_⟩
  · rw [split]
    exact both
  · intro hz
    simp [hC, hM, eq, hz]
  · intro hz
    simp [hC, hz]
  · intro hz
    simp [hM, hz]
  · intro hz hz'
    simp [eq, den, hz, hz']

noncomputable def weight (P : Pool) (x y u v : ℝ) :=
  P.total / (den P x y * den P u v)

/-- x,y are the trial free Ca,Mg. u,v form a second trial. The identity
uses no division by a concentration difference. -/
theorem one_pool_secant (P : Pool) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let W := weight P x y u v
    let t := W / P.kc / P.km
    0 ≤ W / P.kc ∧ 0 ≤ W / P.km ∧ 0 ≤ t ∧
    ca P x y - ca P u v = (W / P.kc + v * t) * (x - u) - u * t * (y - v) ∧
    mg P x y - mg P u v = (W / P.km + u * t) * (y - v) - v * t * (x - u) := by
  intro W t
  obtain ⟨_, _, dx, ex, _⟩ := sites P hx hy
  obtain ⟨_, _, dy, ey, _⟩ := sites P hu hv
  have hw : 0 ≤ W := div_nonneg P.supply (mul_pos dx dy).le
  have hp := div_nonneg hw P.ca_pos.le
  have e1 : vacant P x y = W * den P u v := by
    rw [ex]
    unfold W weight
    field_simp
  have e2 : vacant P u v = W * den P x y := by
    rw [ey]
    unfold W weight
    field_simp
  refine ⟨hp, div_nonneg hw P.mg_pos.le, div_nonneg hp P.mg_pos.le, ?_, ?_⟩
  · unfold ca
    rw [e1, e2]
    unfold den t
    ring
  · unfold mg
    rw [e1, e2]
    unfold den t
    ring

noncomputable def residualCa (P Q : Pool) (total c m : ℝ) :=
  c + ca P c m + ca Q c m - total
noncomputable def residualMg (P Q : Pool) (total c m : ℝ) :=
  m + mg P c m + mg Q c m - total

/-- Sum both site pools and include the free amount once per metal. -/
theorem two_pool_secant (P Q : Pool) (C M : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let A := weight P x y u v
    let B := weight Q x y u v
    let p := A / P.kc + B / Q.kc
    let q := A / P.km + B / Q.km
    let t := A / P.kc / P.km + B / Q.kc / Q.km
    let a := u * t
    let b := v * t
    0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ a ∧ 0 ≤ b ∧
    residualCa P Q C x y - residualCa P Q C u v =
      (1 + p + b) * (x - u) - a * (y - v) ∧
    residualMg P Q M x y - residualMg P Q M u v =
      (1 + q + a) * (y - v) - b * (x - u) := by
  intro A B p q t a b
  obtain ⟨hp, hq, ht, ec, em⟩ := one_pool_secant P hx hy hu hv
  obtain ⟨hp', hq', ht', ec', em'⟩ := one_pool_secant Q hx hy hu hv
  have hn : 0 ≤ t := add_nonneg ht ht'
  refine ⟨add_nonneg hp hp', add_nonneg hq hq', mul_nonneg hu hn, mul_nonneg hv hn, ?_, ?_⟩
  · unfold residualCa p b a t A B
    linear_combination ec + ec'
  · unfold residualMg q a b t A B
    linear_combination em + em'

/-- Each column's diagonal exceeds the other entry's magnitude by
at least one. Sum two reverse triangle inequalities to bound L¹ error. -/
theorem residual_bound (P Q : Pool) (C M : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |x - u| + |y - v| ≤
      |residualCa P Q C x y - residualCa P Q C u v| +
      |residualMg P Q M x y - residualMg P Q M u v| := by
  obtain ⟨hp, hq, ha, hb, ec, em⟩ := two_pool_secant P Q C M hx hy hu hv
  rw [ec, em]
  suffices ∀ p q a b X Y : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ a → 0 ≤ b →
      |X| + |Y| ≤ |(1 + p + b) * X - a * Y| + |(1 + q + a) * Y - b * X| from
    this _ _ _ _ _ _ hp hq ha hb
  intro p q a b X Y hp' hq' ha' hb'
  have h1 := abs_sub_abs_le_abs_sub ((1 + p + b) * X) (a * Y)
  have h2 := abs_sub_abs_le_abs_sub ((1 + q + a) * Y) (b * X)
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + p + b by positivity),
    abs_of_nonneg ha'] at h1
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + q + a by positivity),
    abs_of_nonneg hb'] at h2
  linarith only [h1, h2, mul_nonneg hp' (abs_nonneg X), mul_nonneg hq' (abs_nonneg Y)]

/-- Conditional on an exact nonnegative solution u,v. This gives no
existence result and assumes no particular iterative algorithm. -/
theorem unique_solution (P Q : Pool) (C M : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : residualCa P Q C u v = 0) (hm : residualMg P Q M u v = 0) :
    |x - u| + |y - v| ≤ |residualCa P Q C x y| + |residualMg P Q M x y| ∧
    (residualCa P Q C x y = 0 → residualMg P Q M x y = 0 → x = u ∧ y = v) := by
  have he := residual_bound P Q C M hx hy hu hv
  rw [hc, hm, sub_zero, sub_zero] at he
  refine ⟨he, ?_⟩
  intro ex ey
  rw [ex, ey, abs_zero, add_zero] at he
  have h0 := abs_nonneg (x - u)
  have h1 := abs_nonneg (y - v)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [he, h0, h1] : |x - u| = 0)),
    sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [he, h0, h1] : |y - v| = 0))⟩

end DivalentSites

/-! ## R9. Urinary citrate speciation without secretion or interconversion.
S is sodium specifically allocated to the citrate parcel. It cannot be
replaced by whole-urine sodium. Amounts refer to one interval in mmol. -/
namespace CitrateSpeciation

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := ((((3 : ℝ) * x0) / (2 : ℝ)) - (x1 / (2 : ℝ)))
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ x0) ∧ (x1 ≤ ((3 : ℝ) * x0)) ∧ ((2 : ℝ) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((((3 : ℝ) * (x0 - (value x0 x1))) + (value x0 x1)) = x1)
end NSForgeExport

open NSForgeExport

variable {T S U A B b : ℝ}

/-- Total citrate and the parcel's own sodium determine the combined
paired amount. Either endpoint can occur even for the empty parcel. -/
theorem paired_total (h : admissible T S) :
    let P := value T S
    satisfies T S ∧ P ∈ Set.Icc 0 T ∧
    (∀ z : ℝ, 3 * (T - z) + z = S → z = P) ∧
    (P = T ↔ S = T) ∧ (P = 0 ↔ S = 3 * T) := by
  obtain ⟨ht, hs, hu, _⟩ := h
  intro P
  have he : 3 * (T - P) + P = S := by unfold P value; ring
  refine ⟨he, ⟨by linarith, by linarith⟩, fun z hz => by linarith, ?_, ?_⟩
  · constructor <;> intro eq <;> linarith
  · constructor <;> intro eq <;> linarith

/-- Three separately filtered species use independent recovery fractions.
Only the charge accounting combines CaCit and MgCit. -/
theorem filtration_balance {ru ra rb : ℝ}
    (hu : RenalBalance.NSForgeExport.admissible U ru)
    (ha : RenalBalance.NSForgeExport.admissible A ra)
    (hb : RenalBalance.NSForgeExport.admissible B rb) :
    let u := RenalBalance.NSForgeExport.value U ru
    let a := RenalBalance.NSForgeExport.value A ra
    let m := RenalBalance.NSForgeExport.value B rb
    let total := u + a + m
    let sodium := 3 * u + a + m
    admissible total sodium ∧ value total sodium = a + m ∧
    UrinaryPotassium.NSForgeExport.value 0 0 u (a + m) 0 = sodium ∧
    u ∈ Set.Icc 0 U ∧ a ∈ Set.Icc 0 A ∧ m ∈ Set.Icc 0 B ∧
    (A - a) + a = A ∧ (B - m) + m = B ∧
    total + ru * U + ra * A + rb * B = U + A + B := by
  intro u a m total sodium
  obtain ⟨eu, bu, _⟩ := RenalBalance.step hu le_rfl
  obtain ⟨ea, ba, _, _, sa⟩ := RenalBalance.step ha le_rfl
  obtain ⟨em, bm, _, _, sm⟩ := RenalBalance.step hb le_rfl
  have hn := add_nonneg ba.1 bm.1
  have hc := show UrinaryPotassium.NSForgeExport.admissible 0 0 u (a + m) 0
    from ⟨le_rfl, le_rfl, le_rfl, le_rfl, bu.1, hn⟩
  have charge := (UrinaryPotassium.charge_balance hc).2.2.1
  have h : admissible total sodium := by
    have h1 : 0 ≤ u := bu.1
    have h2 : 0 ≤ a + m := hn
    unfold admissible total sodium
    exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
  refine ⟨h, (paired_total h).2.2.1 (a + m) (by unfold total sodium; ring) |>.symm,
    ?_, bu, ba, bm, sa, sm, ?_⟩
  · rw [charge]
    unfold sodium
    ring
  · unfold RenalBalance.NSForgeExport.satisfies at eu ea em
    unfold total u a m
    linarith only [eu, ea, em]

/-- An admissible recovery fraction must actually realize each amount. -/
def realizable (filtered out : ℝ) : Prop :=
  ∃ r, RenalBalance.NSForgeExport.admissible filtered r ∧
    RenalBalance.NSForgeExport.value filtered r = out

def feasible (U A B T S b : ℝ) : Prop :=
  ∃ u a, realizable U u ∧ realizable A a ∧ realizable B b ∧
    u + a + b = T ∧ 3 * u + a + b = S

/-- Characterize the image of the three recovery steps. In the reverse
direction the zero-filtered branch needs no division. -/
theorem split_iff (h : admissible T S) (U A B b : ℝ) :
    let P := value T S
    feasible U A B T S b ↔
      T - P ∈ Set.Icc 0 U ∧ b ∈ Set.Icc (max 0 (P - A)) (min P B) := by
  intro P
  have recover (D z : ℝ) : realizable D z ↔ z ∈ Set.Icc 0 D := by
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (RenalBalance.step hr le_rfl).2.1
    · rintro ⟨hz, hd⟩
      rcases (hz.trans hd).eq_or_lt with he | he
      · exact ⟨1, ⟨he.le, zero_le_one, le_rfl⟩,
          (RenalBalance.endpoints D).2.trans (le_antisymm hz (hd.trans he.ge))⟩
      · refine ⟨1 - z / D, ⟨he.le, sub_nonneg.mpr ((div_le_one he).mpr hd),
          sub_le_self _ (div_nonneg hz he.le)⟩, ?_⟩
        rw [RenalBalance.NSForgeExport.value, sub_sub_cancel, mul_div_cancel₀ _ he.ne']
  unfold feasible
  simp only [recover, Set.mem_Icc, max_le_iff, le_min_iff]
  obtain ⟨he, _, unique, _⟩ := paired_total h
  change 3 * (T - P) + P = S at he
  constructor
  · rintro ⟨u, a, ⟨hu, hu'⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ht, hs⟩
    have hp : a + b = P := unique (a + b) (by linarith only [ht, hs])
    exact ⟨⟨by linarith, by linarith⟩, ⟨hb, by linarith⟩, by linarith, hb'⟩
  · rintro ⟨hu, ⟨hb, hlo⟩, hhi, hb'⟩
    exact ⟨T - P, P - b, hu, ⟨sub_nonneg.mpr hhi, by linarith⟩,
      ⟨hb, hb'⟩, by ring, by linarith only [he]⟩

/-- If unpaired citrate is feasible, a nonempty closed interval gives
attainable endpoints. A singleton is necessary and sufficient for a
unique magnesium amount. A strict gap gives two distinct realizations. -/
theorem identifiable (h : admissible T S) (hu : T - value T S ∈ Set.Icc 0 U) (A B : ℝ) :
    let lo := max 0 (value T S - A)
    let hi := min (value T S) B
    ((∃ z, feasible U A B T S z) ↔ lo ≤ hi) ∧
    (lo ≤ hi → feasible U A B T S lo ∧ feasible U A B T S hi) ∧
    ((∃! z, feasible U A B T S z) ↔ lo = hi) ∧
    (lo < hi → ∃ z w, feasible U A B T S z ∧ feasible U A B T S w ∧ z ≠ w) := by
  intro lo hi
  have eq (z : ℝ) : feasible U A B T S z ↔ z ∈ Set.Icc lo hi :=
    (split_iff h U A B z).trans (and_iff_right hu)
  have ends (hle : lo ≤ hi) : feasible U A B T S lo ∧ feasible U A B T S hi :=
    ⟨(eq lo).mpr ⟨le_rfl, hle⟩, (eq hi).mpr ⟨hle, le_rfl⟩⟩
  refine ⟨?_, ends, ?_, fun hlt => ⟨lo, hi, (ends hlt.le).1, (ends hlt.le).2, hlt.ne⟩⟩
  · simp only [eq]
    exact Set.nonempty_Icc
  constructor
  · rintro ⟨z, hz, uniq⟩
    obtain ⟨hl, hh⟩ := (eq z).mp hz
    obtain ⟨el, eh⟩ := ends (hl.trans hh)
    exact (uniq lo el).trans (uniq hi eh).symm
  · intro he
    have hs := Set.subsingleton_Icc_of_ge he.ge
    exact ⟨lo, (ends he.le).1, fun z hz =>
      hs ((eq z).mp hz) ((eq lo).mp (ends he.le).1)⟩

end CitrateSpeciation

/-! ## C11. Metal transport through two carrier paths.
The mobile pool includes free metal and citrate complexes. Protein-bound
metal follows its protein. All fractions refer to one opening donor. -/
namespace DivalentTransfer

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) - (x0 * x2)) + (x2 * x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ x3) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) - (x1 * x0)) = (x2 * (x3 - x0)))
end NSForgeExport

open NSForgeExport

variable {X bound g i p : ℝ}

/-- Both fractions have the same regional ceiling. They apply to
disjoint portions of X, so the cap is applied only once. -/
theorem edge_bounds (hx : bound ∈ Set.Icc 0 X) (hg : g ≤ 1)
    (hi : i ∈ Set.Icc 0 g) (hp : p ∈ Set.Icc 0 g) :
    let J := value bound p i X
    admissible bound p i X ∧ satisfies bound p i X ∧
    J ∈ Set.Icc 0 (g * X) ∧ J - i * X = (p - i) * bound ∧
    (bound = 0 → J = i * X) ∧ (bound = X → J = p * X) ∧
    (p = i → J = i * X) ∧ (g = 0 → J = 0) := by
  intro J
  have hg0 := hi.1.trans hi.2
  have part {stock rate : ℝ} (hs : 0 ≤ stock) (hr : rate ∈ Set.Icc 0 g) :
      rate * stock ∈ Set.Icc 0 (g * stock) := by
    rcases hg0.eq_or_lt with hz | hpos
    · have he := le_antisymm (hr.2.trans hz.ge) hr.1
      simp [he, hz.symm]
    have hb := (CarrierShare.withdrawal (show
      CarrierShare.NSForgeExport.admissible rate 1 (g * stock) g
      from ⟨mul_nonneg hg0 hs, zero_lt_one, le_rfl, hpos, hr.1, hr.2, hpos.ne'⟩)).2.2.1
    have eq : CarrierShare.NSForgeExport.value rate 1 (g * stock) g = rate * stock := by
      unfold CarrierShare.NSForgeExport.value
      field_simp
    rw [eq] at hb
    exact hb
  have hb := part hx.1 hp
  have hf := part (sub_nonneg.mpr hx.2) hi
  have he : J = i * (X - bound) + p * bound := by unfold J value; ring
  have cap : J ∈ Set.Icc 0 (g * X) := by
    rw [he]
    exact ⟨add_nonneg hf.1 hb.1, (add_le_add hf.2 hb.2).trans_eq (by ring)⟩
  refine ⟨⟨hx.1.trans hx.2, hx.1, hx.2, hi.1, hi.2.trans hg, hp.1, hp.2.trans hg⟩,
    ?_, cap, ?_, ?_, ?_, ?_, ?_⟩
  · change J - p * bound = i * (X - bound)
    rw [he, add_sub_cancel_right]
  · rw [he]; ring
  · intro hz; rw [he, hz]; ring
  · intro hz; rw [he, hz]; ring
  · intro hz; rw [he, hz]; ring
  · intro hz
    exact le_antisymm (cap.2.trans_eq (by rw [hz, zero_mul])) cap.1

/-- Convert the C10 concentrations to amounts with a common volume V.
The final line counts metal and citrate charge only. -/
theorem shared_sites (P L : DivalentSites.Pool) {c m V : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hv : 0 < V)
    (hg : g ≤ 1) (hi : i ∈ Set.Icc 0 g) (hp : p ∈ Set.Icc 0 g) :
    let CP := V * DivalentSites.ca P c m
    let MP := V * DivalentSites.mg P c m
    let CL := V * DivalentSites.ca L c m
    let ML := V * DivalentSites.mg L c m
    let C := V * c + CL + CP
    let M := V * m + ML + MP
    let JC := value CP p i C
    let JM := value MP p i M
    JC ∈ Set.Icc 0 (g * C) ∧ JM ∈ Set.Icc 0 (g * M) ∧
    p * CP + p * MP ≤ p * (V * P.total) ∧ i * CL + i * ML ≤ i * (V * L.total) ∧
    2 * (JC + JM) - 3 * (i * (V * L.total)) =
      i * (2 * (C + M) - 3 * (V * L.total)) + 2 * (p - i) * (CP + MP) := by
  intro CP MP CL ML C M JC JM
  have pair (R : DivalentSites.Pool) {f : ℝ} (hf : 0 ≤ f) :
      let ca := V * DivalentSites.ca R c m
      let mg := V * DivalentSites.mg R c m
      0 ≤ ca ∧ 0 ≤ mg ∧ f * ca + f * mg ≤ f * (V * R.total) := by
    obtain ⟨_, _, _, _, _, ha, hb, both, _⟩ := DivalentSites.sites R hc hm
    refine ⟨mul_nonneg hv.le ha, mul_nonneg hv.le hb, ?_⟩
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left both.2 hv.le) hf
  obtain ⟨hcp, hmp, hP⟩ := pair P hp.1
  obtain ⟨hcl, hml, hL⟩ := pair L hi.1
  have ec : CP ∈ Set.Icc 0 C :=
    ⟨hcp, le_add_of_nonneg_left (add_nonneg (mul_nonneg hv.le hc) hcl)⟩
  have em : MP ∈ Set.Icc 0 M :=
    ⟨hmp, le_add_of_nonneg_left (add_nonneg (mul_nonneg hv.le hm) hml)⟩
  obtain ⟨_, _, bc, dc, _⟩ := edge_bounds ec hg hi hp
  obtain ⟨_, _, bm, dm, _⟩ := edge_bounds em hg hi hp
  refine ⟨bc, bm, hP, hL, ?_⟩
  unfold JC JM
  linear_combination 2 * dc + 2 * dm

/-- Outward paths share a common bank. In each region, reabsorption
and lymph return draw on the same regional inventory before any inflow. -/
theorem regional_balance {n : ℕ}
    {share small protein stock held s₁ s₂ p₁ p₂ : Fin n → ℝ}
    (hx : bound ∈ Set.Icc 0 X) (hs : ∀ j, 0 ≤ share j) (ht : ∑ j, share j ≤ 1)
    (hf : ∀ j, small j ∈ Set.Icc 0 (share j) ∧ protein j ∈ Set.Icc 0 (share j))
    (hr : ∀ j, held j ∈ Set.Icc 0 (stock j) ∧
      0 ≤ s₁ j ∧ 0 ≤ s₂ j ∧ s₁ j + s₂ j ≤ 1 ∧
      0 ≤ p₁ j ∧ 0 ≤ p₂ j ∧ p₁ j + p₂ j ≤ 1) :
    let sent := fun j => value bound (protein j) (small j) X
    let back := fun j => value (held j) (p₁ j) (s₁ j) (stock j) +
      value (held j) (p₂ j) (s₂ j) (stock j)
    let bank := X - (∑ j, sent j) + ∑ j, back j
    let region := fun j => stock j - back j + sent j
    (∑ j, sent j) ∈ Set.Icc 0 X ∧ (∀ j, back j ∈ Set.Icc 0 (stock j)) ∧
    0 ≤ bank ∧ (∀ j, 0 ≤ region j) ∧ bank + (∑ j, region j) = X + ∑ j, stock j := by
  intro sent back bank region
  have hX := hx.1.trans hx.2
  have out (j : Fin n) : sent j ∈ Set.Icc 0 (BedGrant.NSForgeExport.value X (share j)) := by
    have hj := (BedGrant.regional_cap hX hs ht j).1.2.2
    rw [BedGrant.NSForgeExport.value, mul_comm]
    exact (edge_bounds hx hj (hf j).1 (hf j).2).2.2.1
  have ret (j : Fin n) : back j ∈ Set.Icc 0 (stock j) := by
    obtain ⟨hb, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr j
    have cap := (edge_bounds hb (le_refl (1 : ℝ))
      ⟨add_nonneg h₁ h₂, h₃⟩ ⟨add_nonneg h₄ h₅, h₆⟩).2.2.1
    have eq : back j = value (held j) (p₁ j + p₂ j) (s₁ j + s₂ j) (stock j) := by
      unfold back value
      ring
    rw [one_mul] at cap
    rw [eq]
    exact cap
  exact ⟨(BedGrant.total_budget hX hs ht out).1, ret,
    BedGrant.bank_balance hX le_rfl hs ht out ret⟩

end DivalentTransfer

/-! ## M6. Heme-site interpolation for non-oxygen binding.
Only the available fraction may carry oxygen. The two abnormal fractions
share a denominator with oxygenated and deoxygenated available sites. -/
namespace HemeWeight

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((((x0 * x1) - (x0 * x4)) + (x2 * x3)) - (x2 * x4)) + x4)
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ ((x0 + x2) ≤ (1 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 ≤ (1 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) - ((((1 : ℝ) - x0) - x2) * x4)) = ((x0 * x1) + (x2 * x3)))
end NSForgeExport

open NSForgeExport

variable {c m u v S : ℝ}

/-- Mix the abnormal subpopulation first, then mix it with the
available population. The zero abnormal case needs no division. -/
theorem mix_bounds (h : admissible c u m v S) :
    satisfies c u m v S ∧ value c u m v S ∈ Set.Icc 0 1 ∧
    (c + m = 0 → value c u m v S = S) := by
  obtain ⟨hc, hm, hp, hs, hs', hu, hu', hv, hv'⟩ := h
  have zero (hz : c + m = 0) : value c u m v S = S := by
    have h1 : c = 0 := by linarith
    have h2 : m = 0 := by linarith
    simp [value, h1, h2]
  refine ⟨by unfold satisfies value; ring, ?_, zero⟩
  rcases (add_nonneg hc hm).eq_or_lt with hz | ht
  · rw [zero hz.symm]
    exact ⟨hs, hs'⟩
  let y := FetalSaturation.NSForgeExport.value u v (m / (c + m))
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := (FetalSaturation.mix_bounds
    (show FetalSaturation.NSForgeExport.admissible u v (m / (c + m))
      from ⟨hu, hu', hv, hv', div_nonneg hm ht.le,
        (div_le_one ht).mpr (le_add_of_nonneg_left hc)⟩)).2.2.1
  have eq : value c u m v S = FetalSaturation.NSForgeExport.value S y (c + m) := by
    unfold y value FetalSaturation.NSForgeExport.value
    field_simp
    <;> ring
  rw [eq]
  exact (FetalSaturation.mix_bounds
    (show FetalSaturation.NSForgeExport.admissible S y (c + m)
      from ⟨hs, hs', hy.1, hy.2, ht.le, hp⟩)).2.2.1

/-- Equal increments do not imply equal absolute occupancies. -/
theorem saturation_change (c m u v S R : ℝ) :
    let r := 1 - c - m
    value c u m v S - value c u m v R = r * (S - R) ∧
    r * S - r * R = r * (S - R) ∧
    (c + m = 1 → value c u m v S = value c u m v R ∧ r * S = r * R) := by
  intro r
  have he : value c u m v S - value c u m v R = r * (S - R) := by
    unfold value r
    ring
  refine ⟨he, (mul_sub r S R).symm, ?_⟩
  intro hz
  have h0 : r = 0 := by unfold r; linarith
  rw [h0, zero_mul] at he
  exact ⟨sub_eq_zero.mp he, by rw [h0, zero_mul, zero_mul]⟩

/-- Site counts for bound oxygen exclude dissolved oxygen. A functional
saturation ratio requires a strictly positive available site count. -/
theorem site_balance (h : admissible c u m v S) {N : ℝ} (hn : 0 ≤ N) :
    let r := 1 - c - m
    let oxy := N * r * S
    let deoxy := N * r * (1 - S)
    0 ≤ oxy ∧ 0 ≤ deoxy ∧ 0 ≤ N * c ∧ 0 ≤ N * m ∧
    oxy + deoxy + N * c + N * m = N ∧
    (oxy + deoxy = 0 ↔ N = 0 ∨ r = 0) ∧
    (0 < N → 0 < r → oxy / (oxy + deoxy) = S) ∧
    N * value c u m v S - oxy = N * (c * u + m * v) ∧
    oxy ≤ N * value c u m v S := by
  intro r oxy deoxy
  have he := (mix_bounds h).1
  obtain ⟨hc, hm, hp, hs, hs', hu, _, hv, _⟩ := h
  have hr : 0 ≤ r := by unfold r; linarith only [hp]
  have sum : oxy + deoxy = N * r := by unfold oxy deoxy; ring
  have bias : N * value c u m v S - oxy = N * (c * u + m * v) := by
    unfold satisfies at he
    unfold oxy r
    linear_combination N * he
  refine ⟨mul_nonneg (mul_nonneg hn hr) hs,
    mul_nonneg (mul_nonneg hn hr) (sub_nonneg.mpr hs'),
    mul_nonneg hn hc, mul_nonneg hn hm, ?_, ?_, ?_, bias, ?_⟩
  · rw [sum]; unfold r; ring
  · rw [sum, mul_eq_zero]
  · intro hn' hr'
    rw [sum]
    unfold oxy
    exact mul_div_cancel_left₀ _ (mul_pos hn' hr').ne'
  · exact sub_nonneg.mp ((mul_nonneg hn
      (add_nonneg (mul_nonneg hc hu) (mul_nonneg hm hv))).trans_eq bias.symm)

/-- Cramer's rule after subtracting the sample-specific available-site
contributions. The identity is over reals. Recovered endpoint weights
must additionally belong to the unit interval for physical use. -/
theorem identify_weights {c₁ m₁ c₂ m₂ : ℝ}
    (hd : c₁ * m₂ - m₁ * c₂ ≠ 0) (S₁ S₂ Y₁ Y₂ u v : ℝ) :
    let d := c₁ * m₂ - m₁ * c₂
    let b₁ := Y₁ - (1 - c₁ - m₁) * S₁
    let b₂ := Y₂ - (1 - c₂ - m₂) * S₂
    (value c₁ u m₁ v S₁ = Y₁ ∧ value c₂ u m₂ v S₂ = Y₂) ↔
      u = (b₁ * m₂ - m₁ * b₂) / d ∧ v = (c₁ * b₂ - b₁ * c₂) / d := by
  intro d b₁ b₂
  unfold b₁ b₂ d value
  rw [eq_div_iff hd, eq_div_iff hd]
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨hu, hv⟩
    constructor
    · apply (mul_left_inj' hd).mp
      linear_combination c₁ * hu + m₁ * hv
    · apply (mul_left_inj' hd).mp
      linear_combination c₂ * hu + m₂ * hv

/-- A singular pair of fraction vectors cannot identify both endpoint
weights globally, even on the physical square. Particular observations
on the boundary may still determine a single point. -/
theorem singular_ambiguity {c₁ m₁ c₂ m₂ : ℝ}
    (h₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : m₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₃ : c₂ ∈ Set.Icc (0 : ℝ) 1) (h₄ : m₂ ∈ Set.Icc (0 : ℝ) 1)
    (hd : c₁ * m₂ - m₁ * c₂ = 0) (S₁ S₂ : ℝ) :
    ∃ x y, x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 ∧ (x, (0 : ℝ)) ≠ (0, y) ∧
      value c₁ x m₁ 0 S₁ = value c₁ 0 m₁ y S₁ ∧
      value c₂ x m₂ 0 S₂ = value c₂ 0 m₂ y S₂ := by
  unfold value
  by_cases ha : m₁ = 0 ∧ c₁ = 0
  · obtain ⟨rfl, rfl⟩ := ha
    by_cases hb : m₂ = 0 ∧ c₂ = 0
    · obtain ⟨rfl, rfl⟩ := hb
      exact ⟨1, 0, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, by simp, by ring, by ring⟩
    · exact ⟨m₂, c₂, h₄, h₃, by simpa [eq_comm (a := (0 : ℝ))] using hb, by ring, by ring⟩
  · exact ⟨m₁, c₁, h₂, h₁, by simpa [eq_comm (a := (0 : ℝ))] using ha, by ring,
      by linarith only [hd]⟩

end HemeWeight

/-! ## M8. Competition in one specimen with fixed oxygen tension.
CO amounts and non-methemoglobin sites use a common whole-blood volume.
The oxygen saturation S on unoccupied sites is supplied independently. -/
namespace HemeCompetition

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((((2 : ℝ) * x1) * x2) * x3) / (((x0 + (x1 * x2)) + (x1 * x3)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (1 : ℝ)) ∧ ((((x0 + (x1 * x2)) + (x1 * x3)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * (((1 : ℝ) + (x1 * (x3 + x2))) + x0)) = ((((2 : ℝ) * x1) * x3) * x2))
end NSForgeExport

open NSForgeExport

def physical (T A g x : ℝ) : Prop :=
  x ∈ Set.Icc 0 (min T A) ∧ x = g * (T - x) * (A - x)

noncomputable def root (T A g : ℝ) :=
  Real.sqrt (1 + 2 * g * (T + A) + g ^ 2 * (T - A) ^ 2)

variable {T A g : ℝ}

/-- Algebraic change of variables into the checked four-stock problem.
The artificial stocks have no physiological interpretation here. -/
theorem exchange_map (ht : 0 ≤ T) (ha : 0 ≤ A) (hg : 0 ≤ g) :
    let a := 1 / (2 * (1 + g * A))
    let R := (1 - a) * T
    0 < a ∧ a < 1 ∧ 0 ≤ R ∧
    ∀ x, physical T A g x ↔ AnionExchange.feasible a 1 0 R A 0 (2 * g) x := by
  intro a R
  have hp : 0 < 2 * (1 + g * A) := by positivity
  have h0 : 0 < a := div_pos zero_lt_one hp
  have h1 : a < 1 := (div_lt_one hp).mpr (by linarith [mul_nonneg hg ha])
  have hn : a * (2 * (1 + g * A)) = 1 := one_div_mul_cancel hp.ne'
  have hr : R ≤ T := mul_le_of_le_one_left ht (sub_le_self _ h0.le)
  refine ⟨h0, h1, mul_nonneg (sub_nonneg.mpr h1.le) ht, ?_⟩
  intro x
  have eq : x - 2 * g * ((R - 1 * x) * (A - x) - (0 + a * x) * (0 + x)) =
      2 * (1 - a) * (x - g * (T - x) * (A - x)) := by
    unfold R
    linear_combination x * hn
  constructor
  · rintro ⟨⟨hx, hmax⟩, he⟩
    obtain ⟨hxt, hxa⟩ := le_min_iff.mp hmax
    have hlim : x ≤ g * (T - x) * A :=
      he.le.trans (mul_le_mul_of_nonneg_left (sub_le_self A hx)
        (mul_nonneg hg (sub_nonneg.mpr hxt)))
    have hb : x ≤ (1 - 2 * a) * T := by
      linear_combination 2 * a * hlim + (T - x) * hn
    have hc : x ≤ R := hb.trans (mul_le_mul_of_nonneg_right (by linarith only [h0]) ht)
    refine ⟨by positivity, by rw [one_mul]; exact sub_nonneg.mpr hc, sub_nonneg.mpr hxa,
      by simpa using hx, sub_eq_zero.mp ?_⟩
    rw [eq, sub_eq_zero.mpr he, mul_zero]
  · rintro ⟨_, hxr, hxa, hx, he⟩
    rw [one_mul] at hxr
    rw [zero_add] at hx
    refine ⟨⟨hx, le_min ((sub_nonneg.mp hxr).trans hr) (sub_nonneg.mp hxa)⟩, ?_⟩
    have hden := mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr h1)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (eq.symm.trans (sub_eq_zero.mpr he))).resolve_left
      hden.ne')

/-- The discriminant radical is also the residual slope at any feasible root. -/
theorem root_factor {x : ℝ} (hg : 0 ≤ g) (hx : physical T A g x) :
    1 ≤ root T A g ∧ root T A g = 1 + g * ((T - x) + (A - x)) := by
  obtain ⟨ht, ha⟩ := le_min_iff.mp hx.1.2
  have hs : 1 ≤ 1 + g * ((T - x) + (A - x)) :=
    le_add_of_nonneg_right (mul_nonneg hg (add_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)))
  have sq : (1 + g * ((T - x) + (A - x))) ^ 2 =
      1 + 2 * g * (T + A) + g ^ 2 * (T - A) ^ 2 := by
    linear_combination -4 * g * hx.2
  unfold root
  rw [← sq, Real.sqrt_sq (zero_le_one.trans hs)]
  exact ⟨hs, rfl⟩

/-- Certify the auxiliary square root from the feasible solution, then
identify the exported value. No division by g, T or A is needed. -/
theorem unique_solution (ht : 0 ≤ T) (ha : 0 ≤ A) (hg : 0 ≤ g) :
    let D := root T A g
    let x := value D g A T
    1 ≤ D ∧ 0 < 1 + g * (T + A) + D ∧ admissible D g A T ∧ satisfies D g A T ∧
    physical T A g x ∧ (∀ y, physical T A g y → y = x) := by
  intro D x
  obtain ⟨h0, h1, hr, map⟩ := exchange_map ht ha hg
  obtain ⟨_, _, hf, uniq⟩ := AnionExchange.unique_solution h0 h1.le zero_lt_one le_rfl
    (le_refl 0) hr ha (le_refl 0) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg)
  have existsRoot : ∃ z, physical T A g z ∧ ∀ y, physical T A g y → y = z :=
    ⟨_, (map _).mpr hf, fun y hy => uniq y ((map y).mp hy)⟩
  obtain ⟨z, hz, hu⟩ := existsRoot
  have he := hz.2
  obtain ⟨hd, hdEq⟩ := root_factor hg hz
  change 1 ≤ D at hd
  have d : D = 1 + g * (T + A) - 2 * g * z := by
    unfold D
    rw [hdEq]
    ring
  have hd' : 0 < D := zero_lt_one.trans_le hd
  have hn : D + g * A + g * T + 1 ≠ 0 := by positivity
  have rat : z * (1 + g * (T + A) + D) = 2 * g * T * A := by
    rw [d]
    linear_combination 2 * he
  have eq : z = x := by
    unfold x value
    rw [eq_div_iff hn]
    linear_combination rat
  rw [eq] at rat hz hu
  exact ⟨hd, by positivity, ⟨ha, ht, hg, hd, hn⟩, rat, hz, hu⟩

/-- Strictly positive inventories leave both factors available for
recovering the composite affinity g, including at g = 0. -/
theorem inverse (ht : 0 ≤ T) (ha : 0 ≤ A) (hg : 0 ≤ g) :
    let x := value (root T A g) g A T
    (x = 0 ↔ g = 0 ∨ T = 0 ∨ A = 0) ∧
    (0 < T → 0 < A → x < T ∧ x < A ∧ g = x / ((T - x) * (A - x))) := by
  intro x
  obtain ⟨_, _, adm, _, phys, _⟩ := unique_solution ht ha hg
  have he : x = g * (T - x) * (A - x) := phys.2
  constructor
  · unfold x value
    simp [div_eq_zero_iff, adm.2.2.2.2, mul_eq_zero, or_assoc, or_left_comm, or_comm]
  intro ht' ha'
  obtain ⟨htu, hau⟩ := le_min_iff.mp phys.1.2
  have hxt : x < T := lt_of_le_of_ne htu (by
    intro hz
    rw [hz, sub_self, mul_zero, zero_mul] at he
    exact ht'.ne' he)
  have hxa : x < A := lt_of_le_of_ne hau (by
    intro hz
    rw [hz, sub_self, mul_zero] at he
    exact ha'.ne' he)
  refine ⟨hxt, hxa, (eq_div_iff (mul_pos (sub_pos.mpr hxt) (sub_pos.mpr hxa)).ne').mpr ?_⟩
  rw [← mul_assoc]
  exact he.symm

/-- Split the unbound CO between liquid and fixed headspace. Use the
M6 site ledger with zero interpolation endpoints for the oxygen count. -/
theorem specimen_balance (ht : 0 ≤ T) (ha : 0 ≤ A)
    {met liquid gas oxygen M S : ℝ} (hm : 0 ≤ met) (hh : 0 < A + met)
    (hl : 0 ≤ liquid) (hg : 0 ≤ gas) (hk : 0 < liquid + gas)
    (ho : 0 < oxygen) (hM : 0 ≤ M) (hs : S ∈ Set.Icc (0 : ℝ) 1) :
    let κ := liquid + gas
    let k := M * S / (κ * oxygen)
    let x := value (root T A k) k A T
    let pressure := (T - x) / κ
    0 ≤ pressure ∧ 0 ≤ A - x ∧
    liquid * pressure + gas * pressure + x = T ∧
    x * oxygen = M * pressure * (A - x) * S ∧
    (A - x) * S + (A - x) * (1 - S) + x + met = A + met ∧
    (0 < T → 0 < A → 0 < S → M = x * oxygen / (pressure * (A - x) * S)) := by
  intro κ k x pressure
  have h0 : 0 ≤ k := div_nonneg (mul_nonneg hM hs.1) (mul_pos hk ho).le
  obtain ⟨_, _, _, _, hx, _⟩ := unique_solution ht ha h0
  have htx : x ≤ T := (le_min_iff.mp hx.1.2).1
  have hax : x ≤ A := (le_min_iff.mp hx.1.2).2
  have bal : x * oxygen = M * pressure * (A - x) * S := by
    calc
      _ = (M * S / (κ * oxygen) * (T - x) * (A - x)) * oxygen := congrArg (· * oxygen) hx.2
      _ = _ := by
        have hk' : 0 < κ := hk
        unfold pressure
        field_simp
        <;> ring
  refine ⟨div_nonneg (sub_nonneg.mpr htx) hk.le, sub_nonneg.mpr hax, ?_, bal, ?_, ?_⟩
  · unfold pressure κ
    rw [← add_mul, mul_div_cancel₀ _ hk.ne', sub_add_cancel]
  · have upper : x / (A + met) + met / (A + met) ≤ 1 := by
      rw [← add_div, div_le_one hh]
      exact add_le_add_left hax met
    have h : HemeWeight.NSForgeExport.admissible (x / (A + met)) 0 (met / (A + met)) 0 S :=
      ⟨div_nonneg hx.1.1 hh.le, div_nonneg hm hh.le, upper, hs.1, hs.2, le_rfl, zero_le_one,
        le_rfl, zero_le_one⟩
    obtain ⟨_, _, _, _, sum, _⟩ := HemeWeight.site_balance h hh.le
    have free : (A + met) * (1 - x / (A + met) - met / (A + met)) = A - x := by
      field_simp
      <;> ring
    rw [free, mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne'] at sum
    exact sum
  · intro ht' ha' hs'
    obtain ⟨hxt, hxa, _⟩ := (inverse ht ha h0).2 ht' ha'
    have hp : 0 < pressure := div_pos (sub_pos.mpr hxt) hk
    apply (eq_div_iff (mul_pos (mul_pos hp (sub_pos.mpr hxa)) hs').ne').mpr
    rw [bal]
    ring

end HemeCompetition

/-! A4. Two series conductances with the same fraction of both sides recruited. -/
namespace SeriesCapacity

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (((x0 * x1) * x2) / (x0 + x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ ((x2 + x0) > (0 : ℝ)) ∧ ((x0 + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * (x2 + x0)) = ((x1 * x2) * x0))
end NSForgeExport

open NSForgeExport

/-- A closed pair has zero capacity by convention, outside the export's domain. -/
noncomputable def extended (B f D : ℝ) : ℝ :=
  if B + D = 0 then 0 else value B f D

theorem bounds {B f D : ℝ} (h : admissible B f D) :
    satisfies B f D ∧ extended B f D = value B f D ∧
    value B f D ∈ Set.Icc 0 (f * min D B) ∧
    (value B f D = 0 ↔ B = 0 ∨ f = 0 ∨ D = 0) := by
  obtain ⟨hd, hb, hf, _, hp, hn⟩ := h
  refine ⟨?_, if_neg hn, ?_, ?_⟩
  · unfold satisfies value
    rw [add_comm D B, div_mul_cancel₀ _ hn]
    ring
  · have oneSide (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≠ 0) :
        x * y / (x + y) ≤ y := by
      rcases hy.eq_or_lt with rfl | hyp
      · simp
      have hbound := (SaturablePass.removal_bounds
        (available := y) (drive := x) (load := y) ⟨hy, hyp, hx, hs⟩).2.1.2
      rwa [SaturablePass.NSForgeExport.value, mul_comm y x] at hbound
    have hD := oneSide B D hb hd hn
    have hB := oneSide D B hd hb hp.ne'
    rw [mul_comm D B, add_comm D B] at hB
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg hb hf) hd) (add_nonneg hb hd), ?_⟩
    rw [value, mul_comm B f, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_min hD hB) hf
  · simp [value, div_eq_zero_iff, hn, mul_eq_zero, or_assoc]

theorem common_scale {B f D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    extended (f * B) 1 (f * D) = extended B f D ∧
    extended B f D = f * extended B 1 D ∧
    (B + D = 0 ∨ f = 0 → extended B f D = 0) := by
  by_cases hs : B + D = 0
  · simp [extended, ← mul_add, hs]
  by_cases hz : f = 0
  · simp [hz, extended, value]
  have hpos := lt_of_le_of_ne (add_nonneg hb hd) (Ne.symm hs)
  have eq := (bounds (B := B) (D := D) (f := f)
    ⟨hd, hb, hf.1, hf.2, by rwa [add_comm], hs⟩).2.1
  rw [eq]
  refine ⟨?_, ?_, by simp [hs, hz]⟩
  · rw [extended, ← mul_add, if_neg (mul_ne_zero hz hs), value,
        ← mul_add, mul_one, mul_assoc f B (f * D), ← mul_assoc B f D, mul_div_mul_left _ _ hz]
    rfl
  · rw [extended, if_neg hs]
    unfold value
    rw [mul_one, mul_comm B f, mul_assoc, mul_div_assoc]

theorem resistance {B f D : ℝ} (hb : 0 < B) (hd : 0 < D) (hf : 0 < f) :
    0 < value B f D ∧ 1 / value B f D = 1 / (f * D) + 1 / (f * B) := by
  unfold value
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_div]
  field_simp <;> ring

/-- Clipping a small positive sum changes even the exact real-valued model. -/
theorem floor_bias {B f D ε : ℝ} (hb : 0 < B) (hd : 0 < D) (hf : 0 < f)
    (hε : B + D < ε) :
    let clipped := B * f * D / max (B + D) ε
    clipped = value B f D * ((B + D) / ε) ∧ clipped < value B f D := by
  dsimp only
  rw [max_eq_right hε.le, value]
  refine ⟨?_, div_lt_div_of_pos_left (by positivity) (add_pos hb hd) hε⟩
  rw [← mul_div_assoc, div_mul_cancel₀ _ (add_pos hb hd).ne']

end SeriesCapacity

/-! E.8. Supply and delivery in an offline fixed-volume, well-mixed line. -/
namespace DeliveryOffset

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) - (x2 * x3)) / (x0 + x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ ((x0 + x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((((value x0 x1 x2 x3) + x2) * (x3 + x0)) = (x0 * (x1 + x2)))
end NSForgeExport

open NSForgeExport

/-- The sign is determined by the old inventory as well as the new supply. -/
theorem exact_step {D A I V : ℝ} (h : admissible D A I V) :
    let out := D * ((A + I) / (V + D))
    let δ := value D A I V
    satisfies D A I V ∧ δ = out - I ∧ δ = A - (A + I - out) ∧
    δ ∈ Set.Icc (-I) A ∧
    (δ < 0 ↔ D * A < I * V) ∧ (δ = 0 ↔ D * A = I * V) ∧
    (0 < δ ↔ I * V < D * A) ∧ (I = 0 → 0 < D → 0 < A → 0 < out) := by
  obtain ⟨ha, hi, hv, hd, hn⟩ := h
  intro out δ
  have hp := add_pos_of_nonneg_of_pos hd hv
  have ho : out ∈ Set.Icc 0 (A + I) := MixingReservoir.output_bounds (add_nonneg ha hi) hv hd
  have eq : δ = out - I := by
    unfold δ value out
    rw [add_comm V D]
    field_simp <;> ring
  refine ⟨?_, eq, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (δ + I) * (V + D) = D * (A + I)
    rw [eq, sub_add_cancel]
    unfold out
    rw [← mul_div_assoc, div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg hv hd).ne']
  · rw [eq]
    ring
  · linarith [ho.1]
  · linarith [ho.2]
  · unfold δ value
    rw [div_lt_iff₀ hp, zero_mul, sub_neg]
  · simp [δ, value, div_eq_zero_iff, hn, sub_eq_zero]
  · unfold δ value
    rw [div_pos_iff_of_pos_right hp, sub_pos]
  · intro hzero hflow hstock
    unfold out
    rw [hzero, add_zero]
    exact mul_pos hflow (div_pos hstock (add_pos hv hflow))

/-- A capped nonnegative estimate need not match the exact mixing formula. -/
theorem capped_balance {A I estimate : ℝ} (ha : 0 ≤ A) (hi : 0 ≤ I) (he : 0 ≤ estimate) :
    let out := min (A + I) estimate
    let closing := A + I - out
    0 ≤ closing ∧ out ∈ Set.Icc 0 (A + I) ∧
    out - I = A - closing ∧ out - I ∈ Set.Icc (-I) A := by
  intro out closing
  obtain ⟨hc, eq⟩ := MixingReservoir.capped_step A 0 0 I estimate
  change 0 ≤ closing at hc
  change closing + (0 + out) - (0 + I) = A + 0 - 0 at eq
  have ho : 0 ≤ out := le_min (add_nonneg ha hi) he
  exact ⟨hc, ⟨ho, min_le_left _ _⟩, by linarith, by constructor <;> linarith⟩

/-- The finite-window comparison only requires the inventory update.
The common direct stream bypasses the line on both sides. -/
theorem window (n : ℕ) (stock supplied delivered direct : ℕ → ℝ)
    (step : ∀ i < n, stock (i+1) = stock i + supplied i - delivered i) :
    (∑ i ∈ Finset.range n, (delivered i + direct i)) -
    (∑ i ∈ Finset.range n, (supplied i + direct i)) = stock 0 - stock n := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub' stock n]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [step i (Finset.mem_range.mp hi)]
  ring

end DeliveryOffset

/-! E.11. One ideal aqueous probe. The retained solid does not leave the line. -/
namespace LinePrecipitate

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x1 * x2) / ((x0 + x2) + (1 : ℝ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (((x0 + x2) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * (((1 : ℝ) + x0) + x2)) = (x2 * x1))
end NSForgeExport

open NSForgeExport

noncomputable def excess (A H d : ℝ) : ℝ := max (A - (1 + d) * H) 0

/-- The removable pool is the excess in the pre-outflow volume. -/
theorem bounds {d E h : ℝ} (ha : admissible d E h) :
    let P := value d E h
    satisfies d E h ∧ P ∈ Set.Icc 0 E ∧ (P = 0 ↔ E = 0 ∨ h = 0) ∧
    (0 < E → P < E) := by
  obtain ⟨he, hd, hh, hn⟩ := ha
  intro P
  have hp : 0 < 1 + d := by positivity
  obtain ⟨hs, hb, hz⟩ := SaturablePass.removal_bounds
    (available := E) (drive := h) (load := 1 + d) ⟨he, hp, hh, by positivity⟩
  unfold SaturablePass.NSForgeExport.satisfies at hs
  have eq : SaturablePass.NSForgeExport.value E h (1 + d) = P := by
    unfold P value SaturablePass.NSForgeExport.value
    rw [show h + (1 + d) = d + h + 1 by ring]
  rw [eq] at hs hb hz
  refine ⟨?_, hb, hz, ?_⟩
  · change P * (1 + d + h) = h * E
    linarith only [hs]
  · intro he'
    rcases hb.2.eq_or_lt with hpeq | hlt
    · rw [hpeq, sub_self, mul_zero] at hs
      exact False.elim ((mul_pos hp he').ne' hs)
    · exact hlt

/-- The mixed pool after solid retention discharges only once.
Both branches solve the same strictly increasing inventory equation. -/
theorem unique_step {A H d h : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ H)
    (hd : 0 ≤ d) (hh : 0 ≤ h) :
    let E := excess A H d
    let P := value d E h
    let X := (A - P) / (1 + d)
    let O := d * X
    admissible d E h ∧ P ∈ Set.Icc 0 A ∧ 0 ≤ X ∧ O ∈ Set.Icc 0 (A - P) ∧
    X + O + P = A ∧ P = h * max (X - H) 0 ∧
    (A ≤ (1 + d) * H → X ≤ H ∧ P = 0) ∧
    ((1 + d) * H < A → H < X ∧ P = h * (X - H)) ∧
    ∀ x o p : ℝ, x + o + p = A → o = d * x → p = h * max (x - H) 0 →
      x = X ∧ o = O ∧ p = P := by
  intro E P X O
  have hp : 0 < 1 + d := by positivity
  have hv : admissible d E h := ⟨le_max_right _ _, hd, hh, by positivity⟩
  obtain ⟨hs, hb, hz, hlt⟩ := bounds hv
  change P * (1 + d + h) = h * E at hs
  have he : E ≤ A := max_le (sub_le_self _ (mul_nonneg hp.le hc)) ha
  have hpa : P ≤ A := hb.2.trans he
  have hn := sub_nonneg.mpr hpa
  have hx : X * (1 + d) = A - P := div_mul_cancel₀ _ hp.ne'
  have ho : O ∈ Set.Icc 0 (A - P) := MixingReservoir.output_bounds hn zero_lt_one hd
  have hbal : X + O + P = A := by unfold O; linarith only [hx]
  have left (hle : A ≤ (1 + d) * H) : X ≤ H ∧ P = 0 := by
    have heq : E = 0 := max_eq_right (sub_nonpos.mpr hle)
    have hz' := hz.mpr (Or.inl heq)
    refine ⟨?_, hz'⟩
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hx, hle, show P = 0 from hz']
  have right (hgt : (1 + d) * H < A) : H < X ∧ P = h * (X - H) := by
    have heq : E = A - (1 + d) * H := max_eq_left (sub_nonneg.mpr hgt.le)
    have hpe : P < E := hlt (by rw [heq]; exact sub_pos.mpr hgt)
    have hgap : (X - H) * (1 + d) = E - P := by linarith only [hx, heq]
    refine ⟨?_, ?_⟩
    · apply (mul_lt_mul_iff_left₀ hp).mp
      linarith only [hgap, hpe]
    · apply mul_right_cancel₀ hp.ne'
      rw [mul_assoc h (X - H), hgap]
      linarith only [hs]
  have hsolid : P = h * max (X - H) 0 := by
    rcases le_or_gt A ((1 + d) * H) with hle | hgt
    · obtain ⟨hx', hz'⟩ := left hle
      rw [max_eq_right (sub_nonpos.mpr hx'), mul_zero, hz']
    · obtain ⟨hx', heq⟩ := right hgt
      rw [max_eq_left (sub_nonneg.mpr hx'.le), heq]
  refine ⟨hv, ⟨hb.1, hpa⟩, div_nonneg hn hp.le, ho, hbal, hsolid, left, right, ?_⟩
  intro x o p hsum hout hprec
  have mono : StrictMono (fun y : ℝ => y + d * y + h * max (y - H) 0) := by
    intro y z hyz
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hyz
      (mul_le_mul_of_nonneg_left hyz.le hd)) (mul_le_mul_of_nonneg_left
        (max_le_max_right 0 (sub_le_sub_right hyz.le H)) hh)
  rw [hout, hprec] at hsum
  rw [hsolid] at hbal
  have eq : x = X := mono.injective (hsum.trans hbal.symm)
  exact ⟨eq, by rw [hout, eq] <;> rfl, by rw [hprec, eq, ← hsolid]⟩

/-- The inlet amount, solubility and contact exposure are held fixed. -/
theorem displacement_antitone {A H h d₁ d₂ : ℝ} (hc : 0 ≤ H) (hh : 0 ≤ h)
    (hd : 0 ≤ d₁) (h₁₂ : d₁ ≤ d₂) :
    value d₂ (excess A H d₂) h ≤ value d₁ (excess A H d₁) h := by
  have he : excess A H d₂ ≤ excess A H d₁ :=
    max_le_max_right 0 (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (add_le_add_right h₁₂ 1) hc) A)
  exact div_le_div₀ (mul_nonneg (le_max_right _ _) hh) (mul_le_mul_of_nonneg_right he hh)
    (by positivity) (by linarith)

/-- Zero excess makes distinct exposures observationally identical. -/
theorem inverse {d E h : ℝ} (ha : admissible d E h) :
    let P := value d E h
    (0 < E → 0 < E - P ∧ h = P * (1 + d) / (E - P)) ∧
    (E = 0 → ∀ k : ℝ, 0 ≤ k → admissible d E k ∧ value d E k = P) ∧
    (E = 0 → value d E 0 = value d E 1) := by
  intro P
  obtain ⟨hs, _, _, hlt⟩ := bounds ha
  change P * (1 + d + h) = h * E at hs
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hp : 0 < E - P := sub_pos.mpr (hlt he)
    exact ⟨hp, (eq_div_iff hp.ne').mpr (by linarith only [hs])⟩
  · intro he k hk
    have hd := ha.2.1
    exact ⟨⟨ha.1, hd, hk, by positivity⟩, by simp [he, P, value]⟩
  · intro he
    simp [he, value]

end LinePrecipitate

/-! E4. Counterfactual reduction in removal for a single saturable pass. -/
namespace InhibitionLoss

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) * x2) / ((x1 + x3) * ((x1 + x2) + x3)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (((x1 + x3) * ((x1 + x2) + x3)) ≠ (0 : ℝ)) ∧ ((x3 + x1) ≠ (0 : ℝ)) ∧ (((x3 + x1) + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((value x0 x1 x2 x3) = (((x0 * x1) / (x3 + x1)) - ((x0 * x1) / ((x3 + x1) + x2))))
end NSForgeExport

open NSForgeExport

/-- Both product ledgers use the existing pass theorem with their own load.
The reduction is a difference between ledgers, never a third withdrawal. -/
theorem comparison {A G J L : ℝ} (h : admissible A G J L) :
    let base := SaturablePass.NSForgeExport.value A G L
    let inhibited := SaturablePass.NSForgeExport.value A G (L + J)
    let Δ := value A G J L
    satisfies A G J L ∧
    SaturablePass.NSForgeExport.admissible A G L ∧
    SaturablePass.NSForgeExport.admissible A G (L + J) ∧
    base ∈ Set.Icc 0 A ∧ inhibited ∈ Set.Icc 0 A ∧
    Δ = base - inhibited ∧ Δ ∈ Set.Icc 0 base ∧
    (Δ = 0 ↔ A = 0 ∨ G = 0 ∨ J = 0) := by
  obtain ⟨ha, hg, hl, hj, hn, _, _⟩ := h
  intro base inhibited Δ
  have hb : SaturablePass.NSForgeExport.admissible A G L :=
    ⟨ha, hl, hg, by positivity⟩
  have hi : SaturablePass.NSForgeExport.admissible A G (L + J) :=
    ⟨ha, by positivity, hg, by positivity⟩
  have hbase := (SaturablePass.removal_bounds hb).2.1
  have hin := (SaturablePass.removal_bounds hi).2.1
  have eq : Δ = base - inhibited := by
    unfold Δ base inhibited value SaturablePass.NSForgeExport.value
    rw [show G + (L + J) = G + J + L by ring]
    field_simp <;> ring
  refine ⟨?_, hb, hi, hbase, hin, eq, ⟨?_, ?_⟩, ?_⟩
  · unfold satisfies
    rw [add_comm L G, show G + L + J = G + (L + J) by ring]
    exact eq
  · unfold Δ value
    positivity
  · rw [eq]
    exact sub_le_self _ hin.1
  · simp [Δ, value, div_eq_zero_iff, hn, mul_eq_zero, or_assoc]

/-- Only the extra load changes between the two inhibited passes. -/
theorem extra_monotone {A G L J₁ J₂ : ℝ} (ha : 0 ≤ A) (hg : 0 ≤ G)
    (hl : 0 < L) (hj : 0 ≤ J₁) (h : J₁ ≤ J₂) :
    value A G J₁ L ≤ value A G J₂ L := by
  have eq (J : ℝ) (he : 0 ≤ J) : satisfies A G J L :=
    (comparison (A := A) (G := G) (J := J) (L := L)
      ⟨ha, hg, hl, he, by positivity, by positivity, by positivity⟩).1
  have e₁ := eq J₁ hj
  have e₂ := eq J₂ (hj.trans h)
  unfold satisfies at e₁ e₂
  rw [e₁, e₂]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg ha hg)
    (by positivity) (by linarith)) _

/-- The comparison observes the inhibitor ratio. Doubling the apparent Km
need not halve the removal, even at equal unbound concentration and Ki. -/
theorem ratio_scale {A G Km C f I K s : ℝ}
    (ha : 0 ≤ A) (hg : 0 ≤ G) (hm : 0 < Km) (hc : 0 < C)
    (hf : 0 ≤ f) (hi : 0 ≤ I) (hk : 0 < K) (hs : 0 < s) :
    let L := Km * C + f * A
    let J := Km * C * (I / K)
    admissible A G J L ∧
    L + J = Km * (1 + I / K) * C + f * A ∧
    (s * I) / (s * K) = I / K ∧
    value A G (Km * C * ((s * I) / (s * K))) L = value A G J L ∧
    (I = K → L + J = 2 * Km * C + f * A) ∧
    SaturablePass.NSForgeExport.value 1 1 2 = 1 / 3 ∧
    SaturablePass.NSForgeExport.value 1 1 (2 + 1) = 1 / 4 ∧
    value 1 1 1 2 = 1 / 12 := by
  intro L J
  have hl : 0 < L := by unfold L; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  have eq := mul_div_mul_left I K hs.ne'
  refine ⟨⟨ha, hg, hl, hj, by positivity, by positivity, by positivity⟩,
    ?_, eq, ?_, ?_, ?_, ?_, ?_⟩
  · unfold L J
    ring
  · rw [eq] <;> rfl
  · intro he
    unfold L J
    rw [he, div_self hk.ne']
    ring
  · norm_num [SaturablePass.NSForgeExport.value]
  · norm_num [SaturablePass.NSForgeExport.value]
  · norm_num [value]

end InhibitionLoss

/-! E5. A finite branching step with two counted units per parent.
The secondary exposure acts only on the first intermediate pool. -/
namespace IntermediateHydrolysis

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := ((x1 * ((((x0 * x2) + (x0 * x3)) + x0) + (x2 * x4))) / (((((((((x1 * x2) + (x1 * x3)) + x1) + (x2 * x5)) + x2) + (x3 * x5)) + x3) + x5) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x4 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ ((((((((((x1 * x2) + (x1 * x3)) + x1) + (x2 * x5)) + x2) + (x3 * x5)) + x3) + x5) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := ((((value x0 x1 x2 x3 x4 x5) * (((1 : ℝ) + x1) + x5)) * (((1 : ℝ) + x2) + x3)) = (x1 * ((x0 * (((1 : ℝ) + x2) + x3)) + (x2 * x4))))
end NSForgeExport

open NSForgeExport

/-- Parent retention has no argument for downstream exposure. -/
noncomputable def parentPool (P h n : ℝ) : ℝ := P / (1 + (h + n))

theorem transfer {A e h n P x : ℝ} (ha : admissible A e h n P x) :
    satisfies A e h n P x ∧
    value A e h n P x = e * ((A + h * parentPool P h n) / (1 + (e + x))) := by
  obtain ⟨hp, ha, hh, hn, he, hx, hd⟩ := ha
  have eq : satisfies A e h n P x := by
    unfold satisfies value
    rw [mul_assoc _ (1 + e + x) (1 + h + n),
      show (1 + e + x) * (1 + h + n) =
        e * h + e * n + e + h * x + h + n * x + n + x + 1 by ring,
      div_mul_cancel₀ _ hd]
    ring
  refine ⟨eq, ?_⟩
  unfold satisfies at eq
  apply mul_right_cancel₀ (show (1 + e + x) * (1 + h + n) ≠ 0 by positivity)
  rw [← mul_assoc, eq, parentPool, ← add_assoc 1 h n, ← add_assoc 1 e x]
  field_simp <;> ring

/-- Three existing implicit two-exit steps suffice. The second outlet of
the final intermediate is closed. Only the designated units are counted. -/
theorem unit_balance {A e h n P x B L y : ℝ} (ha : admissible A e h n P x)
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hy : 0 ≤ y) :
    let p := parentPool P h n
    let H := h * p
    let N := n * p
    let a := (A + H) / (1 + (e + x))
    let J := value A e h n P x
    let X := x * a
    let b := (B + J) / (1 + y)
    let Y := y * b
    let l := L + H + X + Y
    p ∈ Set.Icc 0 P ∧ H ∈ Set.Icc 0 P ∧ N ∈ Set.Icc 0 P ∧
    a ∈ Set.Icc 0 (A + H) ∧ J ∈ Set.Icc 0 (A + H) ∧ X ∈ Set.Icc 0 (A + H) ∧
    b ∈ Set.Icc 0 (B + J) ∧ Y ∈ Set.Icc 0 (B + J) ∧ L ≤ l ∧ 0 ≤ l ∧
    p + H + N = P ∧ a + J + X = A + H ∧ b + Y = B + J ∧
    2 * P + A + B + L = 2 * (p + N) + a + b + l := by
  intro p H N a J X b Y l
  have hj : J = e * a := (transfer ha).2
  obtain ⟨hp, ha, hh, hn, he, hx, _⟩ := ha
  obtain ⟨_, h₁, hH, hN, eq₁, _⟩ := MixedLevel.competing_exits hp hh hn
  change p + H + N = P at eq₁
  have hv : 0 ≤ A + H := add_nonneg ha hH.1
  obtain ⟨_, h₂, hJ, hX, eq₂, _⟩ := MixedLevel.competing_exits hv he hx
  change e * a ∈ Set.Icc 0 (A + H) at hJ
  change a + e * a + X = A + H at eq₂
  rw [← hj] at hJ eq₂
  obtain ⟨_, h₃, hY, _, eq₃, _⟩ := MixedLevel.competing_exits (add_nonneg hb hJ.1) hy
    (le_refl (0 : ℝ))
  simp only [add_zero, zero_mul] at h₃ hY eq₃
  change b + Y = B + J at eq₃
  have hinc : L ≤ l := by
    unfold l
    exact le_trans (le_trans (le_add_of_nonneg_right hH.1) (le_add_of_nonneg_right hX.1))
      (le_add_of_nonneg_right hY.1)
  refine ⟨h₁, hH, hN, h₂, hJ, hX, h₃, hY, hinc, hl.trans hinc, eq₁, eq₂, eq₃, ?_⟩
  unfold l
  linarith only [eq₁, eq₂, eq₃]

/-- The same parent step is compatible with either zero or positive
hydrolysis of previously stored intermediate when no new material enters it. -/
theorem stored_only {A e n P x : ℝ} (hp : 0 ≤ P) (ha : 0 < A)
    (hn : 0 ≤ n) (he : 0 < e) (hx : 0 ≤ x) :
    admissible A e 0 n P x ∧ admissible A 0 0 n P x ∧
    0 < value A e 0 n P x ∧
    (∀ a h m p r : ℝ, value a 0 h m p r = 0) := by
  have hv : admissible A e 0 n P x := ⟨hp, ha.le, le_rfl, hn, he.le, hx, by positivity⟩
  refine ⟨hv, ⟨hp, ha.le, le_rfl, hn, le_rfl, hx, by positivity⟩, ?_, ?_⟩
  · rw [(transfer hv).2, zero_mul, add_zero]
    positivity
  · intro a h m p r
    simp [value]

end IntermediateHydrolysis

/-! R10. One positive-volume pulse with a finite post-filtration donor.
Only the final urinary amount leaves the two-pool system. -/
namespace TubularExchange

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := ((x6 * ((((x0 * x3) + (x2 * x3)) + (x2 * x4)) + (x4 * x5))) / (((x1 * x4) + (x3 * x6)) + (x4 * x6)))
def admissible (x0 x1 x2 x3 x4 x5 x6 : ℝ) : Prop := (x4 > (0 : ℝ)) ∧ (x6 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ (x5 ≤ x0) ∧ ((((x1 * x4) + (x3 * x6)) + (x4 * x6)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5 x6) * (((x4 * x6) + (x4 * x1)) + (x6 * x3))) = (x6 * ((x4 * (x2 + x5)) + (x3 * (x2 + x0)))))
end NSForgeExport

open NSForgeExport

/-- The secreted amount is debited before computing a signed two-way transfer. -/
theorem balance {B u H p P J W : ℝ} (h : admissible B u H p P J W) :
    let a := u / W
    let b := p / P
    let U := value B u H p P J W
    let δ := PhaseTransfer.NSForgeExport.value (B - J) b (H + J) a
    satisfies B u H p P J W ∧
    U = (H + J + b * (H + B)) / (1 + a + b) ∧
    PhaseTransfer.NSForgeExport.admissible (B - J) b (H + J) a ∧
    δ ∈ Set.Icc (-(H + J)) (B - J) ∧
    U = H + J + δ ∧ U ∈ Set.Icc 0 (H + B) ∧
    0 ≤ B - J - δ ∧ B - J - δ + U = H + B := by
  obtain ⟨hp, hw, hu, hf, hh, hb, hj, hcap, hn⟩ := h
  intro a b U δ
  have ha : 0 ≤ a := div_nonneg hu hw.le
  have hfor : 0 ≤ b := div_nonneg hf hp.le
  have hden : 0 < 1 + a + b := by positivity
  have phase : PhaseTransfer.NSForgeExport.admissible (B - J) b (H + J) a :=
    ⟨sub_nonneg.mpr hcap, add_nonneg hh hj, hfor, ha, by positivity⟩
  obtain ⟨_, hd, hleft, hout, _⟩ := PhaseTransfer.donor_bounds phase
  change 0 ≤ B - J - δ at hleft
  change 0 ≤ H + J + δ at hout
  have scaled : U = (H + J + b * (H + B)) / (1 + a + b) := by
    unfold U value
    rw [div_eq_div_iff hn hden.ne']
    unfold a b
    field_simp <;> ring
  have joined : U = H + J + δ := by
    rw [scaled]
    unfold δ PhaseTransfer.NSForgeExport.value
    rw [show b + a + 1 = 1 + a + b by ring]
    field_simp <;> ring
  have total : B - J - δ + U = H + B := by
    rw [joined]
    ring
  refine ⟨?_, scaled, phase, hd, joined, ⟨by rw [joined]; exact hout, ?_⟩, hleft, total⟩
  · unfold satisfies value
    rw [show P * W + P * u + W * p = u * P + p * W + P * W by ring,
      div_mul_cancel₀ _ hn]
    ring
  · linarith only [hleft, total]

/-- Compare the same two pulses with and without secretion. -/
theorem secretion_gain {B u H p P J W : ℝ} (h : admissible B u H p P J W) :
    let Δ := value B u H p P J W - value B u H p P 0 W
    admissible B u H p P 0 W ∧
    Δ = J / (1 + u / W + p / P) ∧ Δ ∈ Set.Icc 0 J ∧ (Δ = 0 ↔ J = 0) := by
  intro Δ
  have eq := (balance h).2.1
  obtain ⟨hp, hw, hu, hf, hh, hb, hj, _, hn⟩ := h
  have hz : admissible B u H p P 0 W := ⟨hp, hw, hu, hf, hh, hb, le_rfl, hb, hn⟩
  have he : Δ = J / (1 + u / W + p / P) := by
    unfold Δ
    rw [eq, (balance hz).2.1, ← sub_div]
    ring
  have hd : 1 ≤ 1 + u / W + p / P := by
    linarith [div_nonneg hu hw.le, div_nonneg hf hp.le]
  have hd' := lt_of_lt_of_le zero_lt_one hd
  refine ⟨hz, he, ?_, ?_⟩
  · rw [he]
    exact ⟨div_nonneg hj hd'.le, div_le_self hj hd⟩
  · simp [he, div_eq_zero_iff, hd'.ne']

theorem reverse_antitone {B u v H p P J W : ℝ} (h : admissible B u H p P J W)
    (huv : u ≤ v) : value B v H p P J W ≤ value B u H p P J W := by
  have eq := (balance h).2.1
  obtain ⟨hp, hw, hu, hf, hh, hb, hj, hcap, _⟩ := h
  have hv := hu.trans huv
  have hv' : admissible B v H p P J W :=
    ⟨hp, hw, hv, hf, hh, hb, hj, hcap, by positivity⟩
  rw [eq, (balance hv').2.1]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [div_le_div_of_nonneg_right huv hw.le])

/-- Positive secretion can be exactly offset by reverse transfer. -/
theorem masked_secretion :
    admissible 1 (1/2) 1 (1/2) 1 (1/2) (1/2) ∧
    value 1 (1/2) 1 (1/2) 1 (1/2) (1/2) = 1 ∧
    PhaseTransfer.NSForgeExport.value (1 - 1/2) ((1/2)/1) (1 + 1/2) ((1/2)/(1/2)) =
      -(1/2) ∧
    value 1 (1/2) 1 (1/2) 1 0 (1/2) = 4/5 := by
  norm_num [admissible, value, PhaseTransfer.NSForgeExport.value]

end TubularExchange

/-! D4. Synthetic source capacity under a linear plus quadratic pressure drop. -/
namespace SourceCapacity

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (((2 : ℝ) * x1) / (x0 + x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ ((x0 + x2) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * (x0 + x2)) = ((2 : ℝ) * x1))
end NSForgeExport

open NSForgeExport

noncomputable def radical (r k H : ℝ) : ℝ := Real.sqrt (r ^ 2 + 4 * k * H)

/-- Instantiate the auxiliary radical before interpreting the rational export.
No division by k is needed, including at the linear endpoint. -/
theorem unique_solution {r k H : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hh : 0 ≤ H) :
    let D := radical r k H
    let q := value r H D
    admissible r H D ∧ satisfies r H D ∧ D ^ 2 = r ^ 2 + 4 * k * H ∧
    0 ≤ q ∧ r * q + k * q ^ 2 = H ∧
    (∀ x : ℝ, 0 ≤ x → r * x + k * x ^ 2 = H → x = q) ∧
    StrictMonoOn (fun x : ℝ => r * x + k * x ^ 2) (Set.Ici 0) := by
  intro D q
  have hd : 0 < D := by unfold D radical; positivity
  have hd2 : D ^ 2 = r ^ 2 + 4 * k * H := Real.sq_sqrt (by positivity)
  have hn := (add_pos hr hd).ne'
  have he : q * (r + D) = 2 * H := div_mul_cancel₀ _ hn
  have hdiff : D - r = 2 * k * q := by
    apply mul_right_cancel₀ hn
    linear_combination hd2 - 2 * k * he
  have drop : r * q + k * q ^ 2 = H := by
    linear_combination he / 2 - q * hdiff / 2
  have hq : 0 ≤ q := by unfold q value; positivity
  have strict : StrictMonoOn (fun x : ℝ => r * x + k * x ^ 2) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy hr)
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx hy).mpr hxy.le) hk)
  exact ⟨⟨hh, hr, hd, hn⟩, he, hd2, hq, drop,
    fun _ hx eq => strict.injOn hx hq (eq.trans drop.symm), strict⟩

/-- At a fixed head a demand or stock cap can reduce the realized drop. -/
theorem delivered {r k H : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hh : 0 ≤ H) :
    let D := radical r k H
    let q := value r H D
    (∀ x ∈ Set.Icc 0 q, r * x + k * x ^ 2 ∈ Set.Icc 0 H) ∧
    (∀ cap : ℝ, 0 ≤ cap → min cap q ∈ Set.Icc 0 cap ∧
      r * min cap q + k * (min cap q) ^ 2 ≤ H) := by
  intro D q
  obtain ⟨ha, _, _, hq, he, _, strict⟩ := unique_solution hr hk hh
  have safe (x : ℝ) (hx : x ∈ Set.Icc 0 q) :
      r * x + k * x ^ 2 ∈ Set.Icc 0 H := by
    refine ⟨add_nonneg (mul_nonneg hr.le hx.1) (mul_nonneg hk (sq_nonneg _)), ?_⟩
    exact (strict.monotoneOn hx.1 hq hx.2).trans he.le
  refine ⟨safe, ?_⟩
  intro cap hc
  have hv : ValveFlow.NSForgeExport.admissible (2 / (r + D)) H :=
    ⟨div_nonneg (by norm_num) (add_nonneg hr.le ha.2.2.1.le), hh⟩
  obtain ⟨_, _, hb, hl, _⟩ := ValveFlow.capped hv hc
  have eq : ValveFlow.NSForgeExport.value (2 / (r + D)) H = q :=
    div_mul_eq_mul_div 2 (r + D) H
  rw [eq] at hb hl
  exact ⟨hb, (safe _ ⟨hb.1, hl⟩).2⟩

/-- The conductance depends on head, so compare the inverse pressure law. -/
theorem head_strict {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    StrictMonoOn (fun H => value r H (radical r k H)) (Set.Ici 0) := by
  intro A ha B hb hab
  obtain ⟨_, _, _, h₁, e₁, _, strict⟩ := unique_solution hr hk ha
  obtain ⟨_, _, _, h₂, e₂, _⟩ := unique_solution hr hk hb
  by_contra! h
  exact hab.not_ge (e₂.ge.trans ((strict.monotoneOn h₂ h₁ h).trans e₁.le))

theorem endpoints {r k H : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hh : 0 ≤ H) :
    let q := value r H (radical r k H)
    (q = 0 ↔ H = 0) ∧ (k = 0 → q = H / r) := by
  intro q
  obtain ⟨_, _, _, _, he, uniq, _⟩ := unique_solution hr hk hh
  change r * q + k * q ^ 2 = H at he
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hz
    simpa [hz] using he.symm
  · intro hz
    exact (uniq 0 le_rfl (by simp [hz])).symm
  · intro hz
    rw [eq_div_iff hr.ne', mul_comm q r]
    simpa [hz] using he

end SourceCapacity

/-! D5. A signed composition margin for abstract synthetic streams. -/
namespace SourceMargin

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ := ((((((((((x0 * x3) - (x0 * x6)) - (x1 * x6)) + x1) - (x2 * x5)) - (x2 * x6)) + x2) + (x4 * x5)) - (x4 * x6)) - (x6 * x7))
def admissible (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x7 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ (x5 ≤ (1 : ℝ)) ∧ (x6 > (0 : ℝ)) ∧ (x6 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5 x6 x7) + (x6 * ((((x2 + x4) + x0) + x1) + x7))) = (((x2 + (x5 * (x4 - x2))) + x1) + (x3 * x0)))
end NSForgeExport

open NSForgeExport

/-- The largest admissible second stream under a constraint on the two labels. -/
theorem label_max {x y₀ θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y₀) (ht : 0 < θ) (hu : θ ≤ 1) :
    IsGreatest {y : ℝ | y ∈ Set.Icc 0 y₀ ∧ θ * (x + y) ≤ x}
      (min y₀ (x * (1 - θ) / θ)) := by
  have hv : ValveFlow.NSForgeExport.admissible ((1 - θ) / θ) x :=
    ⟨div_nonneg (sub_nonneg.mpr hu) ht.le, hx⟩
  obtain ⟨_, _, hb, hl, _⟩ := ValveFlow.capped hv hy
  have eq : ValveFlow.NSForgeExport.value ((1 - θ) / θ) x = x * (1 - θ) / θ := by
    rw [ValveFlow.NSForgeExport.value, mul_comm, mul_div_assoc]
  rw [eq] at hb hl
  have threshold (y : ℝ) : θ * (x + y) ≤ x ↔ y ≤ x * (1 - θ) / θ := by
    rw [le_div_iff₀ ht]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨⟨hb, (threshold _).mpr hl⟩, ?_⟩
  intro z hz
  exact le_min hz.1.2 ((threshold z).mp hz.2)

/-- Nonnegative conservation holds over the entire interpolation interval.
Only the endpoints have the two discrete interpretations. -/
theorem routing {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let O := x + s * (y - x)
    let N := y + s * (x - y)
    0 ≤ O ∧ 0 ≤ N ∧ O + N = x + y ∧
    (s = 0 → O = x ∧ N = y) ∧ (s = 1 → O = y ∧ N = x) := by
  intro O N
  have mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + s * (b - a) := by
    rw [show a + s * (b - a) = (1 - s) * a + s * b by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha) (mul_nonneg hs.1 hb)
  refine ⟨mix _ _ hx hy, mix _ _ hy hx, ?_, ?_, ?_⟩
  · unfold O N
    ring
  · intro hz
    simp [O, N, hz]
  · intro ho
    unfold O N
    rw [ho]
    constructor <;> ring

/-- At zero volume every putative fraction fits the same volume equation.
Only a strictly positive volume licenses the fraction comparison. -/
theorem margin {A F x f y s θ E : ℝ} (h : admissible A F x f y s θ E) :
    let T := x + y + A + F + E
    let oxygen := x + s * (y - x) + F + f * A
    let G := value A F x f y s θ E
    satisfies A F x f y s θ E ∧
    G = x - θ * (x + y) + s * (y - x) + (f - θ) * A + (1 - θ) * F - θ * E ∧
    oxygen ∈ Set.Icc 0 T ∧
    (0 < T → oxygen / T ∈ Set.Icc 0 1 ∧ (0 ≤ G ↔ θ ≤ oxygen / T)) ∧
    (T = 0 → oxygen = 0 ∧ G = 0 ∧ ∀ z : ℝ, z * T = oxygen) := by
  intro T oxygen G
  obtain ⟨hx, hy, ha, hF, he, hf, hfu, hs, hsu, _, _⟩ := h
  obtain ⟨ho, hn, hsum, _⟩ := routing hx hy (s := s) ⟨hs, hsu⟩
  have eq : G + θ * T = oxygen := by
    unfold G T oxygen value
    ring
  have hb : oxygen ∈ Set.Icc 0 T := by
    refine ⟨add_nonneg (add_nonneg ho hF) (mul_nonneg hf ha), ?_⟩
    unfold T oxygen
    linarith only [hn, hsum, he, mul_le_of_le_one_left ha hfu]
  refine ⟨eq, ?_, hb, ?_, ?_⟩
  · unfold G value
    ring
  · intro hp
    refine ⟨⟨div_nonneg hb.1 hp.le, (div_le_one hp).mpr hb.2⟩, ?_⟩
    rw [le_div_iff₀ hp, ← eq]
    constructor <;> intro h <;> linarith only [h]
  · intro hz
    have hoz := le_antisymm (hb.2.trans hz.le) hb.1
    rw [hz, mul_zero, add_zero, hoz] at eq
    exact ⟨hoz, eq, fun z => by rw [hz, mul_zero, hoz]⟩

/-- Two synthetic witnesses at a tight label constraint, with no air or direct stream. -/
theorem counterexample :
    (2 : ℝ) - (2/3) * (2 + 1) = 0 ∧
    admissible 0 0 2 0 1 0 (2/3) 0 ∧ value 0 0 2 0 1 0 (2/3) 0 = 0 ∧
    admissible 0 0 2 0 1 1 (2/3) 0 ∧ value 0 0 2 0 1 1 (2/3) 0 < 0 ∧
    admissible 0 0 2 0 1 0 (2/3) 1 ∧ value 0 0 2 0 1 0 (2/3) 1 < 0 := by
  norm_num [admissible, value]

end SourceMargin

/-! M9. One implicit finite-contact interval in a synthetic closed CO specimen.
Oxygen tension and saturation on available sites are given throughout the step. -/
namespace HemeContact

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x1 * ((((0 : ℝ) - x0) * x3) + x2)) / (x0 + x1))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ ((x0 + x1) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * (x0 + x1)) = (x1 * (x2 - (x0 * x3))))
end NSForgeExport

open NSForgeExport

/-- Eliminate the gas pressure using the existing relaxation fraction. The
effective gas capacity is a coefficient in the equilibrium problem only. -/
theorem effective_binding {T G B K c A Po M S : ℝ}
    (ht : 0 ≤ T) (hg : 0 ≤ G) (hb : 0 < B) (hk : 0 < K) (hc : 0 ≤ c)
    (ha : 0 ≤ A) (ho : 0 < Po) (hm : 0 ≤ M) (hs : S ∈ Set.Icc (0 : ℝ) 1) :
    let α := TissueWater.Alpha.NSForgeExport.value c K
    let total := T + α * G
    let κ := B + α * K
    let g := M * S / (κ * Po)
    let x := HemeCompetition.NSForgeExport.value (HemeCompetition.root total A g) g A total
    let p := (total - x) / κ
    α ∈ Set.Ico 0 1 ∧ (α = 0 ↔ c = 0) ∧ 0 < κ ∧
    HemeCompetition.physical total A g x ∧
    (∀ z, HemeCompetition.physical total A g z → z = x) ∧
    0 ≤ p ∧ 0 ≤ A - x ∧ B * p + α * K * p + x = total ∧
    x * Po = M * p * (A - x) * S ∧ (A = 0 → x = 0) := by
  intro α total κ g x p
  obtain ⟨_, _, hα, hz⟩ := TissueWater.relaxation_fraction hc hk
  have hgas : 0 ≤ α * K := mul_nonneg hα.1 hk.le
  have hκ : 0 < κ := add_pos_of_pos_of_nonneg hb hgas
  have ht' : 0 ≤ total := add_nonneg ht (mul_nonneg hα.1 hg)
  have hrate : 0 ≤ g := div_nonneg (mul_nonneg hm hs.1) (mul_pos hκ ho).le
  obtain ⟨_, _, _, _, hx, unique⟩ := HemeCompetition.unique_solution ht' ha hrate
  have hx0 (hz' : A = 0) : x = 0 :=
    le_antisymm ((le_min_iff.mp hx.1.2).2.trans hz'.le) hx.1.1
  refine ⟨hα, hz, hκ, hx, unique, ?_⟩
  rcases ha.eq_or_lt with hzero | hpos
  · have h0 := hx0 hzero.symm
    refine ⟨div_nonneg (sub_nonneg.mpr (le_min_iff.mp hx.1.2).1) hκ.le,
      sub_nonneg.mpr (le_min_iff.mp hx.1.2).2, ?_, ?_, hx0⟩
    · rw [← add_mul]
      exact (congrArg (· + x) (mul_div_cancel₀ (total - x) hκ.ne')).trans (sub_add_cancel _ _)
    · rw [h0, ← hzero]
      ring
  · obtain ⟨hp, hax, heq, hbind, _⟩ := HemeCompetition.specimen_balance ht' ha
      (le_refl (0 : ℝ)) (by simpa using hpos) hb.le hgas hκ ho hm hs
    exact ⟨hp, hax, heq, hbind, hx0⟩

/-- Recover the actual pools from the effective balance. The opening blood
amount need not bound the terminal bound amount when the gas supplies CO. -/
theorem physical_balance {T G B K c x p : ℝ} (ht : 0 ≤ T) (hg : 0 ≤ G)
    (hb : 0 < B) (hk : 0 < K) (hc : 0 ≤ c) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (he : let α := TissueWater.Alpha.NSForgeExport.value c K
          B * p + α * K * p + x = T + α * G) :
    let α := TissueWater.Alpha.NSForgeExport.value c K
    let J := value K c G p
    let gas := G - J
    let blood := B * p + x
    let pg := gas / K
    admissible K c G p ∧ satisfies K c G p ∧ J = α * (G - K * p) ∧
    gas = (1 - α) * G + α * K * p ∧ blood = T + J ∧
    0 ≤ gas ∧ 0 ≤ blood ∧ 0 ≤ pg ∧ gas + blood = G + T ∧
    J ∈ Set.Icc (-T) G ∧ J = c * (pg - p) := by
  intro α J gas blood pg
  have hd := (add_pos_of_pos_of_nonneg hk hc).ne'
  have hs : J * (K + c) = c * (G - K * p) := by
    unfold J value
    rw [div_mul_cancel₀ _ hd]
    ring
  have hJ : J = α * (G - K * p) := by
    unfold α TissueWater.Alpha.NSForgeExport.value
    rw [div_mul_eq_mul_div, add_comm c K, eq_div_iff hd]
    exact hs
  have hG : gas = (1 - α) * G + α * K * p := by
    unfold gas
    rw [hJ]
    ring
  have hT : blood = T + J := by
    change B * p + α * K * p + x = T + α * G at he
    unfold blood
    rw [hJ]
    linarith only [he]
  have hα : α ∈ Set.Ico (0 : ℝ) 1 := (TissueWater.relaxation_fraction hc hk).2.2.1
  have hgn : 0 ≤ gas := by
    rw [hG]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) hg)
      (mul_nonneg (mul_nonneg hα.1 hk.le) hp)
  have hbn : 0 ≤ blood := add_nonneg (mul_nonneg hb.le hp) hx
  refine ⟨⟨hg, hk, hc, hp, hd⟩, hs, hJ, hG, hT, hgn, hbn, div_nonneg hgn hk.le,
    ?_, ⟨?_, sub_nonneg.mp hgn⟩, ?_⟩
  · unfold gas
    rw [hT]
    ring
  · linarith only [hbn, hT]
  · unfold pg gas
    rw [mul_sub, ← mul_div_assoc, eq_sub_iff_add_eq, eq_div_iff hk.ne']
    linarith only [hs]

/-- The terminal gradient determines direction at positive contact.
A vanishing gradient leaves the contact coefficient unidentified. -/
theorem direction {c J pg p : ℝ} (hc : 0 ≤ c) (eq : J = c * (pg - p)) :
    (J = 0 ↔ c = 0 ∨ pg = p) ∧
    (0 < c → (0 < J ↔ p < pg) ∧ (J < 0 ↔ pg < p)) ∧
    (pg ≠ p → c = J / (pg - p)) ∧
    (pg = p → ∀ z : ℝ, J = z * (pg - p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq, mul_eq_zero, sub_eq_zero]
  · intro h
    rw [eq, mul_pos_iff_of_pos_left h, sub_pos]
    exact ⟨Iff.rfl, by rw [← mul_zero c, mul_lt_mul_iff_right₀ h, sub_neg]⟩
  · intro h
    exact (eq_div_iff (sub_ne_zero.mpr h)).mpr eq.symm
  · intro h z
    simp [eq, h]

/-- Equal effective totals and the same equilibrium can mask opposite transfers. -/
theorem counterexample :
    let α := TissueWater.Alpha.NSForgeExport.value 1 1
    let total := (5 / 2 : ℝ)
    let κ := 1 + α * 1
    let g := 1 / κ
    let x := HemeCompetition.NSForgeExport.value (HemeCompetition.root total 2 g) g 2 total
    let p := (total - x) / κ
    0 + α * 5 = total ∧ 5/2 + α * 0 = total ∧
    κ = 3/2 ∧ x = 1 ∧ p = 1 ∧
    value 1 1 5 p = 2 ∧ value 1 1 0 p = -(1/2) := by
  intro α total κ g x p
  have hκ : κ = 3 / 2 := by norm_num [κ, α, TissueWater.Alpha.NSForgeExport.value]
  have ht : 0 ≤ total := by norm_num [total]
  have hg : 0 ≤ g := by unfold g; rw [hκ]; norm_num
  obtain ⟨_, _, _, _, _, uniq⟩ :=
    HemeCompetition.unique_solution ht (show (0 : ℝ) ≤ 2 by norm_num) hg
  have hx : x = 1 := by
    apply Eq.symm
    apply uniq
    norm_num [HemeCompetition.physical, Set.mem_Icc, g, hκ, total]
  have hp : p = 1 := by norm_num [p, hx, hκ, total]
  norm_num [hx, hp, hκ, total, α, TissueWater.Alpha.NSForgeExport.value, value]

end HemeContact

/-! M10. Inner CO response at fixed effective total and available sites. -/
namespace HemeSensitivity

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (x0 / (((x1 * x2) + (x2 * x3)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ ((((x1 * x2) + (x2 * x3)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (((value x0 x1 x2 x3) * ((1 : ℝ) + (x2 * (x1 + x3)))) = x0)
end NSForgeExport

open NSForgeExport
open Filter Topology

noncomputable def bound (Q A g : ℝ) : ℝ :=
  HemeCompetition.NSForgeExport.value (HemeCompetition.root Q A g) g A Q

variable {Q A g x : ℝ}

/-- A feasible root is essential for the free-amount and vacant-site bounds. -/
theorem response_bounds (hg : 0 ≤ g) (hx : HemeCompetition.physical Q A g x) :
    let F := Q - x
    let U := A - x
    let D := 1 + g * (F + U)
    let L := value x F g U
    admissible x F g U ∧ satisfies x F g U ∧ D = HemeCompetition.root Q A g ∧
    1 ≤ D ∧ L ∈ Set.Icc 0 (min x (min F U)) ∧
    (g = 0 ∨ Q = 0 ∨ A = 0 → x = 0 ∧ L = 0) := by
  intro F U D L
  obtain ⟨hq, ha⟩ := le_min_iff.mp hx.1.2
  have hf : 0 ≤ F := sub_nonneg.mpr hq
  have hu : 0 ≤ U := sub_nonneg.mpr ha
  have hb : 0 ≤ x := hx.1.1
  have he : x = g * F * U := hx.2
  obtain ⟨hr, hr'⟩ := HemeCompetition.root_factor hg hx
  have hd : 1 ≤ D := hr.trans_eq hr'
  have hp : 0 < D := zero_lt_one.trans_le hd
  have eq : L = x / D := by
    unfold L value D
    rw [show F * g + g * U + 1 = 1 + g * (F + U) by ring]
  refine ⟨⟨hb, hf, hu, hg, by positivity⟩, ?_, hr'.symm, hd, ?_, ?_⟩
  · change L * D = x
    rw [eq, div_mul_cancel₀ _ hp.ne']
  · rw [eq]
    refine ⟨div_nonneg hb hp.le, le_min (div_le_self hb hd) (le_min ?_ ?_)⟩
    · apply (div_le_iff₀ hp).mpr
      unfold D
      linarith only [he, hf, mul_nonneg hg (sq_nonneg F)]
    · apply (div_le_iff₀ hp).mpr
      unfold D
      linarith only [he, hu, mul_nonneg hg (sq_nonneg U)]
  · intro hz
    have h0 : x = 0 := by
      rcases hz with h | h | h
      · simpa [h] using he
      · exact le_antisymm (hq.trans h.le) hb
      · exact le_antisymm (ha.trans h.le) hb
    exact ⟨h0, by rw [eq, h0, zero_div]⟩

/-- Exact real arithmetic certification for a feasible trial at fixed affinity. -/
theorem residual_bound {y : ℝ} (hg : 0 ≤ g) (hx : HemeCompetition.physical Q A g x)
    (hy : y ∈ Set.Icc 0 (min Q A)) :
    let R := y - g * (Q - y) * (A - y)
    R = (y - x) * (1 + g * ((Q - y) + (A - x))) ∧ |y - x| ≤ |R| := by
  intro R
  have eq : R = (y - x) * (1 + g * ((Q - y) + (A - x))) := by
    unfold R
    linear_combination hx.2
  have hd : 1 ≤ 1 + g * ((Q - y) + (A - x)) := le_add_of_nonneg_right
    (mul_nonneg hg (add_nonneg (sub_nonneg.mpr (le_min_iff.mp hy.2).1)
      (sub_nonneg.mpr (le_min_iff.mp hx.1.2).2)))
  refine ⟨eq, ?_⟩
  rw [eq, abs_mul, abs_of_nonneg (zero_le_one.trans hd)]
  exact le_mul_of_one_le_right (abs_nonneg _) hd

theorem secant {k y : ℝ} (hx : HemeCompetition.physical Q A g x)
    (hy : HemeCompetition.physical Q A k y) :
    (y - x) * (1 + k * ((Q - y) + (A - x))) = (k - g) * (Q - x) * (A - x) := by
  linear_combination hy.2 - hx.2

/-- Only continuity of the radical is needed for the secant limit. -/
theorem bound_continuous (hq : 0 ≤ Q) (ha : 0 ≤ A) (hg : 0 ≤ g) :
    ContinuousAt (bound Q A) g := by
  obtain ⟨_, _, had, _⟩ := HemeCompetition.unique_solution hq ha hg
  have cc (b : ℝ) : ContinuousAt (fun _ : ℝ => b) g := continuousAt_const
  have ci : ContinuousAt (fun z : ℝ => z) g := continuousAt_id
  have hr : ContinuousAt (HemeCompetition.root Q A) g :=
    (((cc 1).add (((cc 2).mul ci).mul (cc (Q + A)))).add
      ((ci.pow 2).mul (cc ((Q - A) ^ 2)))).sqrt
  exact ((((cc 2).mul ci).mul (cc A)).mul (cc Q)).div
    (((hr.add (ci.mul (cc A))).add (ci.mul (cc Q))).add (cc 1)) had.2.2.2.2

/-- Differentiate along a nonnegative affinity path using the exact secant.
This avoids both a division by affinity and a derivative of a square root. -/
theorem path_derivative (hq : 0 ≤ Q) (ha : 0 ≤ A) {G : ℝ → ℝ} {v : ℝ}
    (dh : HasDerivAt G v 0) (hn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ G t) :
    let F := Q - bound Q A (G 0)
    let U := A - bound Q A (G 0)
    HasDerivAt (fun t => bound Q A (G t)) (v * F * U / (1 + G 0 * (F + U))) 0 := by
  intro F U
  have hg : 0 ≤ G 0 := hn.self_of_nhds
  have hG := dh.continuousAt
  obtain ⟨_, _, had, _, hx, _⟩ := HemeCompetition.unique_solution hq ha hg
  have hf : 0 ≤ F := sub_nonneg.mpr (le_min_iff.mp hx.1.2).1
  have hu : 0 ≤ U := sub_nonneg.mpr (le_min_iff.mp hx.1.2).2
  have hbound : ContinuousAt (fun t => bound Q A (G t)) 0 :=
    (bound_continuous hq ha hg).comp hG
  let factor := fun t => 1 + G t * ((Q - bound Q A (G t)) + U)
  have cc (b : ℝ) : ContinuousAt (fun _ : ℝ => b) 0 := continuousAt_const
  have hfac : ContinuousAt factor 0 :=
    (cc 1).add (hG.mul (((cc Q).sub hbound).add (cc U)))
  have hpos : 0 < factor 0 := by
    change 0 < 1 + G 0 * (F + U)
    positivity
  have lim := ((dh.tendsto_slope_zero.mul_const F).mul_const U).div
    (hfac.continuousWithinAt (s := {0}ᶜ)).tendsto hpos.ne'
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply lim.congr'
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
    (hfac.eventually_ne hpos.ne').filter_mono nhdsWithin_le_nhds] with t ht hd
  obtain ⟨_, _, _, _, hy, _⟩ := HemeCompetition.unique_solution hq ha ht
  have he : (bound Q A (G t) - bound Q A (G 0)) * factor t = (G t - G 0) * F * U :=
    secant hx hy
  simp only [zero_add, smul_eq_mul]
  apply (div_eq_iff hd).mpr
  linear_combination -t⁻¹ * he

/-- Parameter t shifts log(g/g₀) by t whenever g is positive. At zero this
is the constant path. Continuity of the coefficient is certified separately. -/
theorem log_response (hq : 0 ≤ Q) (ha : 0 ≤ A) (hg : 0 ≤ g) :
    let L := fun z => value (bound Q A z) (Q - bound Q A z) z (A - bound Q A z)
    HasDerivAt (fun t => bound Q A (g * Real.exp t)) (L g) 0 ∧ ContinuousAt L g := by
  intro L
  obtain ⟨_, _, had, _, hx, _⟩ := HemeCompetition.unique_solution hq ha hg
  have dh : HasDerivAt (fun t => g * Real.exp t) g 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul g
  have deriv := path_derivative hq ha dh (Eventually.of_forall fun t =>
    mul_nonneg hg (Real.exp_pos t).le)
  have hb : HemeCompetition.physical Q A g (bound Q A g) := hx
  obtain ⟨hv, hs, _, hd, _⟩ := response_bounds hg hb
  constructor
  · have eq : bound Q A g = g * (Q - bound Q A g) * (A - bound Q A g) := hb.2
    have he : L g * (1 + g * ((Q - bound Q A g) + (A - bound Q A g))) = bound Q A g := hs
    have hl := (eq_div_iff (zero_lt_one.trans_le hd).ne').mpr (he.trans eq)
    rw [hl]
    simpa only [Real.exp_zero, mul_one] using deriv
  · have hc := bound_continuous hq ha hg
    have cc (b : ℝ) : ContinuousAt (fun _ : ℝ => b) g := continuousAt_const
    have ci : ContinuousAt (fun z : ℝ => z) g := continuousAt_id
    exact hc.div (((((cc Q).sub hc).mul ci).add (ci.mul ((cc A).sub hc))).add (cc 1))
      hv.2.2.2.2

/-- With P(t)=P₀ exp(t), let φ=M/(κ P₀). The conditional saturation curve S
is supplied independently. Its nonnegative slope is a hypothesis. -/
theorem oxygen_slope (hq : 0 ≤ Q) (ha : 0 ≤ A) {φ s : ℝ} {S : ℝ → ℝ}
    (hφ : 0 ≤ φ) (hs : 0 ≤ s) (dh : HasDerivAt S s 0)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ S t) :
    let G := fun t => φ * (S t * Real.exp (-t))
    let x := bound Q A (φ * S 0)
    let U := A - x
    let L := value x (Q - x) (φ * S 0) U
    HasDerivAt (fun t => (A - bound Q A (G t)) * S t) ((U - L) * s + S 0 * L) 0 ∧
    0 ≤ (U - L) * s + S 0 * L := by
  intro G x U L
  have hs0 := hn.self_of_nhds
  have hg := mul_nonneg hφ hs0
  have hx : HemeCompetition.physical Q A (φ * S 0) x :=
    (HemeCompetition.unique_solution hq ha hg).2.2.2.2.1
  obtain ⟨_, he, _, hd, hl, _⟩ := response_bounds hg hx
  have hL : L ∈ Set.Icc 0 (min x (min (Q - x) U)) := hl
  refine ⟨?_, add_nonneg (mul_nonneg (sub_nonneg.mpr
    (le_min_iff.mp (le_min_iff.mp hL.2).2).2) hs) (mul_nonneg hs0 hL.1)⟩
  have dg : HasDerivAt G (φ * (s - S 0)) 0 := by
    have de : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp)
    simpa [G, Pi.mul_def, sub_eq_add_neg] using ((dh.mul de).const_mul φ)
  have hnG : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ G t := hn.mono fun t ht =>
    mul_nonneg hφ (mul_nonneg ht (Real.exp_pos _).le)
  have der := ((path_derivative hq ha dg hnG).const_sub A).mul dh
  have eq0 : G 0 = φ * S 0 := by simp [G]
  simp only [eq0, Pi.mul_apply] at der
  let D := 1 + φ * S 0 * ((Q - x) + U)
  have hp : 0 < D := zero_lt_one.trans_le hd
  have heq : L * D = φ * S 0 * (Q - x) * U :=
    (show L * D = x from he).trans hx.2
  have eq : -(φ * (s - S 0) * (Q - x) * U / D) * S 0 + U * s =
      (U - L) * s + S 0 * L := by
    field_simp
    linear_combination (s - S 0) * heq
  rw [← eq]
  exact der

end HemeSensitivity

/-! M11. Internal redistribution in one post-transport pool.
All three opening concentrations refer to the same terminal blood volume. -/
namespace HemeRedistribution

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((((x1 * x3) * x4) - x2) / (((x0 * x4) + (x3 * x4)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ ((((x0 * x4) + (x3 * x4)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (((value x0 x1 x2 x3 x4) * ((1 : ℝ) + (x4 * (x3 + x0)))) = (((x4 * x3) * x1) - x2))
end NSForgeExport

open NSForgeExport

/-- The after-site input must come from the feasible equilibrium at this
pool's own total concentration and usable sites. -/
theorem rebalance {B F U g x : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F) (hu : 0 ≤ U) (hg : 0 ≤ g)
    (hx : HemeCompetition.physical (B + F) (B + U) g x) :
    let after := B + U - x
    let δ := value after U B F g
    admissible after U B F g ∧ satisfies after U B F g ∧
    δ = x - B ∧ δ ∈ Set.Icc (-B) (min F U) ∧
    B + δ = x ∧ F - δ = B + F - x ∧ U - δ = after := by
  intro after δ
  obtain ⟨hQ, hA⟩ := le_min_iff.mp hx.1.2
  have ha : 0 ≤ after := sub_nonneg.mpr hA
  have he := (HemeSensitivity.residual_bound hg hx
    (show B ∈ Set.Icc 0 (min (B + F) (B + U)) from
      ⟨hb, le_min (le_add_of_nonneg_right hf) (le_add_of_nonneg_right hu)⟩)).1
  simp only [add_sub_cancel_left] at he
  have hn : 0 < after * g + F * g + 1 := by positivity
  have hs : δ * (1 + g * (F + after)) = g * F * U - B := by
    unfold δ value
    rw [show 1 + g * (F + after) = after * g + F * g + 1 by ring,
      div_mul_cancel₀ _ hn.ne']
    ring
  have eq : δ = x - B := by
    apply mul_right_cancel₀ (show 1 + g * (F + after) ≠ 0 by positivity)
    rw [hs]
    unfold after
    linear_combination -he
  refine ⟨⟨hb, hf, hu, ha, hg, hn.ne'⟩, hs, eq, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact ⟨by linarith only [hx.1.1], le_min (by linarith only [hQ]) (by linarith only [hA])⟩
  · rw [eq]
    ring
  · rw [eq]
    ring
  · unfold after
    rw [eq]
    ring

/-- The positive and negative parts are mutually exclusive signed-step
postings. They do not estimate microscopic bidirectional reaction rates. -/
theorem direction {after U B F g : ℝ} (h : admissible after U B F g) :
    let δ := value after U B F g
    let uptake := max δ 0
    let release := max (-δ) 0
    (0 < δ ↔ B < g * F * U) ∧ (δ = 0 ↔ g * F * U = B) ∧
    (δ < 0 ↔ g * F * U < B) ∧ (g = 0 → δ = -B) ∧
    0 ≤ uptake ∧ 0 ≤ release ∧ uptake - release = δ ∧ uptake * release = 0 := by
  intro δ uptake release
  obtain ⟨_, hf, _, ha, hg, _⟩ := h
  have hd : 0 < after * g + F * g + 1 := by positivity
  have eq : δ = (g * F * U - B) / (after * g + F * g + 1) := by
    unfold δ value
    ring
  refine ⟨?_, ?_, ?_, ?_, le_max_right _ _, le_max_right _ _,
    max_zero_sub_max_neg_zero_eq_self δ, ?_⟩
  · rw [eq, div_pos_iff_of_pos_right hd, sub_pos]
  · simp [eq, div_eq_zero_iff, hd.ne', sub_eq_zero]
  · rw [eq, div_lt_iff₀ hd, zero_mul, sub_neg]
  · intro hz
    rw [eq, hz]
    ring
  · unfold uptake release
    rcases le_total δ 0 with hneg | hpos
    · rw [max_eq_right hneg, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr hpos), mul_zero]

/-- V is in litres, a is mmol of sites per gram of Hb equivalent.
The other Hb-equivalent pool is held fixed during this internal exchange. -/
theorem amount_balance {B F U δ V a : ℝ} (other : ℝ)
    (hd : δ ∈ Set.Icc (-B) (min F U)) (hv : 0 < V) (ha : 0 < a) :
    let change := V * δ / a
    let bound := V * B / a
    let usable := V * U / a
    0 ≤ V * (F - δ) ∧ 0 ≤ bound + change ∧ 0 ≤ usable - change ∧
    a * change = V * δ ∧
    bound + change = V * (B + δ) / a ∧ usable - change = V * (U - δ) / a ∧
    a * (bound + change) + V * (F - δ) = a * bound + V * F ∧
    (bound + change) + (usable - change) + other = bound + usable + other := by
  intro change bound usable
  obtain ⟨hf, hu⟩ := le_min_iff.mp hd.2
  have hb : 0 ≤ B + δ := by linarith only [hd.1]
  have eb : bound + change = V * (B + δ) / a := by unfold bound change; ring
  have eu : usable - change = V * (U - δ) / a := by unfold usable change; ring
  have ec : a * change = V * δ := mul_div_cancel₀ _ ha.ne'
  refine ⟨mul_nonneg hv.le (sub_nonneg.mpr hf), ?_, ?_, ec, eb, eu, ?_, ?_⟩
  · rw [eb]
    exact div_nonneg (mul_nonneg hv.le hb) ha.le
  · rw [eu]
    exact div_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hu)) ha.le
  · linarith only [ec]
  · ring

/-- The same final root masks opposite redistribution. A separately supplied
wrong final vacancy can also violate the donor bound despite admissibility. -/
theorem counterexample :
    let x := HemeSensitivity.bound 2 2 1
    let δ₁ := value (2 - x) 2 0 2 1
    let δ₂ := value (2 - x) 0 2 0 1
    x = 1 ∧ δ₁ = 1 ∧ δ₂ = -1 ∧
    (∀ V W : ℝ, V * δ₁ + W * δ₂ = 0 ↔ V = W) ∧
    admissible 0 3 0 1 1 ∧ 1 < value 0 3 0 1 1 := by
  intro x δ₁ δ₂
  obtain ⟨_, _, _, _, _, uniq⟩ := HemeCompetition.unique_solution
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num) zero_le_one
  have hx : x = 1 := (uniq 1 (by norm_num [HemeCompetition.physical, Set.mem_Icc])).symm
  have h₁ : δ₁ = 1 := by norm_num [δ₁, hx, value]
  have h₂ : δ₂ = -1 := by norm_num [δ₂, hx, value]
  refine ⟨hx, h₁, h₂, ?_, by norm_num [admissible], by norm_num [value]⟩
  intro V W
  rw [h₁, h₂]
  constructor <;> intro h <;> linarith only [h]

end HemeRedistribution

/-! M12. One perfused parcel, one bypass and one finite chamber.
All concentrations use a common whole-blood volume convention. -/
namespace HemePerfusion

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 : ℝ) : ℝ := (x5 * ((((((((x0 * x4) - x0) - (x1 * x4)) + x1) + (x2 * x4)) - x2) - (x3 * x4)) + x3))
def admissible (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (x5 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5) + (x5 * (x0 + x2))) = (x5 * ((x4 * (x0 + x2)) + (((1 : ℝ) - x4) * (x3 + x1)))))
end NSForgeExport

open NSForgeExport

/-- Only the exposed volume contributes to either form of the net change.
The zero-volume branch is independent of both hypothetical outlet values. -/
theorem parcel {B d F x s V : ℝ} (h : admissible B d F x s V) :
    let v := V * (1 - s)
    let J := value B d F x s V
    satisfies B d F x s V ∧ v ∈ Set.Icc 0 V ∧ V * s + v = V ∧
    V * B + v * (x - B) = V * s * B + v * x ∧
    V * F + v * (d - F) = V * s * F + v * d ∧
    J = v * ((x - B) + (d - F)) ∧
    J = v * (x - B) + v * (d - F) ∧
    -v * (B + F) ≤ J ∧
    (V = 0 ∨ s = 1 → ∀ X Y : ℝ, value B Y F X s V = 0) := by
  intro v J
  obtain ⟨hv, hs, hsu, _, _, hx, hd⟩ := h
  have hvol : v ∈ Set.Icc 0 V :=
    ⟨mul_nonneg hv (sub_nonneg.mpr hsu), mul_le_of_le_one_right hv (by linarith)⟩
  have eq : J = v * ((x - B) + (d - F)) := by unfold J v value; ring
  refine ⟨?_, hvol, ?_, ?_, ?_, eq, ?_, ?_, ?_⟩
  · unfold satisfies value
    ring
  · unfold v
    ring
  · unfold v
    ring
  · unfold v
    ring
  · rw [eq, mul_add]
  · rw [eq]
    linarith only [mul_nonneg hvol.1 (add_nonneg hx hd)]
  · intro hz X Y
    rcases hz with hz | hz <;> unfold value <;> rw [hz] <;> ring

/-- Normalize G, K and D by the same positive exposed volume. The liquid
capacity β is already per litre. The final gas pressure is shared. -/
theorem finite_contact {B d F x s V v G K D β p : ℝ} (h : admissible B d F x s V)
    (hv : 0 < v) (he : v = V * (1 - s)) (hg : 0 ≤ G) (hk : 0 < K)
    (hd : 0 ≤ D) (hb : 0 < β) (hp : 0 ≤ p) (hliquid : d = β * p)
    (hbalance : let α := TissueWater.Alpha.NSForgeExport.value (D / v) (K / v)
                β * p + α * (K / v) * p + x = B + F + α * (G / v)) :
    let J := value B d F x s V
    let P := (G - J) / K
    J = v * HemeContact.NSForgeExport.value (K / v) (D / v) (G / v) p ∧
    J ∈ Set.Icc (-v * (B + F)) G ∧ 0 ≤ P ∧ K * P = G - J ∧
    J = D * (P - p) ∧ (J = 0 ↔ D = 0 ∨ P = p) ∧
    (0 < D → (0 < J ↔ p < P) ∧ (J < 0 ↔ P < p)) ∧
    K * P + V * (s * (B + F) + (1 - s) * (x + d)) = G + V * (B + F) := by
  intro J P
  obtain ⟨hs, _, _, _, _, hj, _, hl, _⟩ := parcel h
  change J + V * (B + F) = V * (s * (B + F) + (1 - s) * (x + d)) at hs
  rw [← he] at hj hl
  let m := HemeContact.NSForgeExport.value (K / v) (D / v) (G / v) p
  have ht := add_nonneg h.2.2.2.1 h.2.2.2.2.1
  obtain ⟨_, _, _, _, heq, _, _, _, _, hlim, hflux⟩ :=
    HemeContact.physical_balance ht (div_nonneg hg hv.le) hb (div_pos hk hv)
      (div_nonneg hd hv.le) h.2.2.2.2.2.1 hp hbalance
  change β * p + x = B + F + m at heq
  have hm : J = v * m := by
    rw [show J = _ from hj, hliquid]
    exact congrArg (v * ·) (by linarith only [heq])
  have hu : J ≤ G := by
    rw [hm]
    exact (mul_le_mul_of_nonneg_left hlim.2 hv.le).trans_eq (mul_div_cancel₀ G hv.ne')
  have hP : (G / v - m) / (K / v) = P := by
    unfold P
    rw [hm]
    field_simp <;> ring
  have hJ : J = D * (P - p) := by
    change m = D / v * ((G / v - m) / (K / v) - p) at hflux
    rw [hP] at hflux
    rw [hm, hflux, ← mul_assoc, mul_div_cancel₀ _ hv.ne']
  have hgas : K * P = G - J := mul_div_cancel₀ _ hk.ne'
  obtain ⟨hz, hdir, _⟩ := HemeContact.direction hd hJ
  refine ⟨hm, ⟨hl, hu⟩, div_nonneg (sub_nonneg.mpr hu) hk.le, hgas, hJ, hz, hdir, ?_⟩
  rw [hgas, ← hs]
  ring

/-- Use matching units for the inventory, the chamber capacity and the
time-integrated transfer coefficient of each gas separately. -/
theorem membrane {G K D p : ℝ} (hg : 0 ≤ G) (hk : 0 < K) (hd : 0 ≤ D) (hp : 0 ≤ p) :
    let H := SeriesCapacity.NSForgeExport.value K 1 D
    let P := (G + D * p) / (K + D)
    let J := G - K * P
    H ∈ Set.Icc 0 (min D K) ∧ 0 ≤ P ∧ 0 ≤ G - J ∧
    J = D * (P - p) ∧ J = H * (G / K - p) ∧ (D = 0 → H = 0 ∧ J = 0) := by
  intro H P J
  have hn := add_pos_of_pos_of_nonneg hk hd
  obtain ⟨_, _, hb, hz⟩ := SeriesCapacity.bounds
    (show SeriesCapacity.NSForgeExport.admissible K 1 D from
      ⟨hd, hk.le, zero_le_one, le_rfl, add_pos_of_nonneg_of_pos hd hk, hn.ne'⟩)
  rw [one_mul] at hb
  have hP : 0 ≤ P := div_nonneg (add_nonneg hg (mul_nonneg hd hp)) hn.le
  have eq : J = D * (P - p) := by
    have he : P * (K + D) = G + D * p := div_mul_cancel₀ _ hn.ne'
    unfold J
    linarith only [he]
  refine ⟨hb, hP, ?_, eq, ?_, ?_⟩
  · unfold J
    rw [sub_sub_cancel]
    exact mul_nonneg hk.le hP
  · unfold J P H SeriesCapacity.NSForgeExport.value
    field_simp <;> ring
  · intro h0
    exact ⟨hz.mpr (Or.inr (Or.inr h0)), by rw [eq, h0, zero_mul]⟩

/-- A one-litre exposed portion of a two-litre synthetic parcel.
The final example instead has internal conversion without net gas exchange. -/
theorem counterexample :
    admissible 0 1 0 1 (1/2) 2 ∧
    value 0 1 0 1 (1/2) 2 = HemeContact.NSForgeExport.value 1 1 5 1 ∧
    value 0 1 0 1 (1/2) 2 = 2 ∧ value 0 1 0 1 0 2 = 4 ∧
    admissible 0 0 1 1 (1/2) 2 ∧ value 0 0 1 1 (1/2) 2 = 0 := by
  obtain ⟨_, _, _, _, hp, hj, _⟩ := HemeContact.counterexample
  rw [hp] at hj
  rw [hj]
  norm_num [admissible, value]

end HemePerfusion

namespace HemeSettlement

open AtpRecovery.NSForgeExport

/-- Replace a parcel already counted in T. M5 gives the signed candidate,
    before taking a positive part. A negative result must remain detectable. -/
theorem feasibility {M P T Q L : ℝ} (h : admissible M P T) (hT : T = Q + P - L) :
    let R := value M P T
    satisfies M P T ∧ R = T + (M - P) ∧ R = Q + M - L ∧
    (0 ≤ R ↔ P ≤ T + M) ∧ (0 ≤ R ↔ L ≤ Q + M) ∧
    (R = 0 ↔ L = Q + M) ∧ (M = P → R = T) := by
  intro R
  obtain ⟨hs, he, _⟩ := AtpRecovery.storage (prior := T + M) h
    (add_nonneg h.1 h.2.1) (le_add_of_nonneg_left h.2.2)
  have er : R = Q + M - L := by unfold R; linarith only [he, hT]
  refine ⟨hs, ?_, er, ?_, ?_, ?_, ?_⟩
  · unfold R
    linarith only [he]
  · unfold R
    rw [he, sub_nonneg]
  · rw [er, sub_nonneg]
  · rw [er, sub_eq_zero, eq_comm]
  · intro hmp
    unfold R
    linarith only [he, hmp]

/-- The upper donor bound on J comes from finite contact. Its lower bound
    for the receiving stock is determined by T, not the entire pumped parcel. -/
theorem single_post {B d F x s V G T Q L : ℝ}
    (h : HemePerfusion.NSForgeExport.admissible B d F x s V)
    (ht : 0 ≤ T) (hT : T = Q + V * (B + F) - L)
    (hgas : HemePerfusion.NSForgeExport.value B d F x s V ≤ G) :
    let P := V * (B + F)
    let M := V * (s * (B + F) + (1 - s) * (x + d))
    let J := HemePerfusion.NSForgeExport.value B d F x s V
    let R := value M P T
    admissible M P T ∧ R = T + J ∧ 0 ≤ G - J ∧ (G - J) + R = G + T ∧
    (0 ≤ R ↔ -T ≤ J) ∧ (0 ≤ R ↔ L ≤ Q + M) := by
  intro P M J R
  have part : J + P = M := (HemePerfusion.parcel h).1
  obtain ⟨hv, hs, hsu, hb, hf, hx, hd⟩ := h
  have hgap := sub_nonneg.mpr hsu
  have hm : 0 ≤ M := by unfold M; positivity
  have ha : admissible M P T := ⟨ht, hm, mul_nonneg hv (add_nonneg hb hf)⟩
  obtain ⟨_, he, _, _, hl, _⟩ := feasibility ha hT
  have er : R = T + J := by unfold R; linarith only [he, part]
  refine ⟨ha, er, sub_nonneg.mpr hgas, ?_, ?_, hl⟩
  · linarith only [er]
  · rw [er, neg_le_iff_add_nonneg']

/-- With no binding and no bypass, the chamber and outgoing parcel are
    feasible. Prior drainage can still overdraw the receiving stock. -/
theorem counterexample :
    let J := HemePerfusion.NSForgeExport.value 0 (1/6) (19/24) 0 0 (1/10)
    let P : ℝ := 152/1920
    let M : ℝ := 32/1920
    let T : ℝ := 117/1920
    let R := value M P T
    J ∈ Set.Icc (-(1/10) * (0 + 19/24)) 0 ∧
    J = (3/4) * ((0 - J)/(3/4) - 1/6) ∧ J = -1/16 ∧
    M = P + J ∧ T = P - 35/1920 ∧ admissible M P T ∧
    R = -3/1920 ∧ R < 0 ∧
    (0 - J) + R + (35/1920 - 5/1920) + (1/5 + 5/1920 - P) = 1/5 := by
  intro J P M T R
  have ha : HemePerfusion.NSForgeExport.admissible 0 (1/6) (19/24) 0 0 (1/10) := by
    norm_num [HemePerfusion.NSForgeExport.admissible]
  obtain ⟨_, hlim, _, _, hflow, _⟩ := HemePerfusion.finite_contact ha
    (show (0 : ℝ) < 1/10 by norm_num) (by norm_num) (le_refl 0)
    (show (0 : ℝ) < 3/4 by norm_num) (show (0 : ℝ) ≤ 3/4 by norm_num)
    zero_lt_one (show (0 : ℝ) ≤ 1/6 by norm_num) (by norm_num)
    (by norm_num [TissueWater.Alpha.NSForgeExport.value])
  refine ⟨hlim, hflow, ?_⟩
  norm_num [J, R, M, P, T, admissible, value, HemePerfusion.NSForgeExport.value]

end HemeSettlement

/-! ## M14. One dry gas chamber, prior to any blood contact.
    Only the nitrogen inverse assumes no transfers through another port. -/
namespace NitrogenBalance

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 + x1) - x3) / x2)
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ ((x0 + x1) ≥ x3) ∧ (x2 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((x3 + ((value x0 x1 x2 x3) * x2)) = (x1 + x0))
end NSForgeExport

open NSForgeExport

theorem washout_bounds {D V : ℝ} (hd : 0 < D) (hv : 0 ≤ V) :
    let x := D * (1 - Real.exp (-(V / D)))
    x ∈ Set.Icc 0 (min D V) ∧ x < D ∧ (V = 0 → x = 0) := by
  intro x
  have hu : Real.exp (-(V / D)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hv hd.le))
  have hx : x < D := by
    have ht := mul_pos hd (Real.exp_pos (-(V / D)))
    unfold x
    linarith only [ht]
  refine ⟨⟨mul_nonneg hd.le (sub_nonneg.mpr hu), le_min hx.le ?_⟩, hx, ?_⟩
  · have h : 1 - Real.exp (-(V / D)) ≤ V / D := by
      linarith only [Real.add_one_le_exp (-(V / D))]
    exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  · intro hz
    simp [x, hz]

/-- Old gas and fresh gas contribute separately to the exhaust and to the chamber. -/
theorem species {D V x g q : ℝ} (hd : 0 < D) (hx : x ∈ Set.Icc 0 (min D V))
    (hg : 0 ≤ g) (hq : 0 ≤ q) :
    let E := x * g / D + (V - x) * q
    let A := (D - x) * g / D + x * q
    0 ≤ E ∧ 0 ≤ A ∧ E + A = g + V * q ∧ (V = 0 → E = 0 ∧ A = g) := by
  intro E A
  obtain ⟨hdx, hvx⟩ := le_min_iff.mp hx.2
  have hold : CarrierShare.NSForgeExport.admissible x 1 g D :=
    ⟨hg, zero_lt_one, le_rfl, hd, hx.1, hdx, hd.ne'⟩
  have ho : x * g / D ∈ Set.Icc 0 g := (CarrierShare.withdrawal hold).2.2.1
  have left : (D - x) * g / D = g - x * g / D := by
    rw [sub_mul, sub_div, mul_comm D g, mul_div_cancel_right₀ _ hd.ne']
  refine ⟨add_nonneg ho.1 (mul_nonneg (sub_nonneg.mpr hvx) hq), ?_, ?_, ?_⟩
  · unfold A
    rw [left]
    exact add_nonneg (sub_nonneg.mpr ho.2) (mul_nonneg hx.1 hq)
  · unfold E A
    rw [left]
    ring
  · intro hz
    have h0 := le_antisymm (hvx.trans_eq hz) hx.1
    unfold A E
    rw [left]
    simp [hz, h0]

theorem four_gases {D V : ℝ} (g q : Fin 4 → ℝ) (hd : 0 < D) (hv : 0 ≤ V)
    (hg : ∀ i, 0 ≤ g i) (hq : ∀ i, 0 ≤ q i)
    (hD : ∑ i, g i = D) (h1 : ∑ i, q i = 1) :
    let x := D * (1 - Real.exp (-(V / D)))
    let E := fun i => x * g i / D + (V - x) * q i
    let A := fun i => (D - x) * g i / D + x * q i
    (∀ i, 0 ≤ E i ∧ 0 ≤ A i ∧ E i + A i = g i + V * q i) ∧
    (∑ i, E i) = V ∧ (∑ i, A i) = D ∧
    ∀ p r s t w : ℝ, WetVolume.NSForgeExport.admissible D p r s t w →
      let wet := WetVolume.NSForgeExport.value D p r s t w
      (∑ i, A i * s * t / (wet * r)) + w = p := by
  intro x E A
  have each (i : Fin 4) := species hd (washout_bounds hd hv).1 (hg i) (hq i)
  have ha : ∑ i, A i = D := by
    unfold A
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
      hD, h1, mul_div_cancel_right₀ _ hd.ne', mul_one, sub_add_cancel]
  refine ⟨fun i => ⟨(each i).1, (each i).2.1, (each i).2.2.1⟩, ?_, ha, ?_⟩
  · unfold E
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
      hD, h1, mul_div_cancel_right₀ _ hd.ne', mul_one]
    ring
  · intro p r s t w h
    exact (WetVolume.partial_pressures A h hd (fun i => (each i).2.1) ha).2

/-- For zero inlet nitrogen the equation either holds for every admitted
    volume or fails for every volume. No inverse is evaluated in that case. -/
theorem recovery {A E f B : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) (hb : 0 ≤ B) (hu : f ≤ 1) :
    (0 < f →
      satisfies A E f B ∧ (∀ V : ℝ, B + V * f = E + A ↔ V = value A E f B) ∧
      (0 ≤ value A E f B ↔ B ≤ A + E) ∧ (admissible A E f B ↔ B ≤ A + E) ∧
      (A = B → value A E f B = E / f)) ∧
    (f = 0 → ∀ V : ℝ, B + V * f = E + A ↔ B = E + A) := by
  refine ⟨fun hf => ?_, by intro hz V; simp [hz]⟩
  have eq (V : ℝ) : B + V * f = E + A ↔ V = value A E f B := by
    rw [value, eq_div_iff hf.ne']
    constructor <;> intro h <;> linarith only [h]
  refine ⟨(eq _).mpr rfl, eq, ?_, ?_, ?_⟩
  · rw [value, le_div_iff₀ hf, zero_mul, sub_nonneg]
  · exact ⟨fun h => h.2.2.2.2.2.1, fun h => ⟨hb, ha, he, hf, hu, h, hf.ne'⟩⟩
  · intro h
    rw [value, h, add_comm B E, add_sub_cancel_right]

theorem counterexample :
    let V := 4 * Real.log 2
    let x := 4 * (1 - Real.exp (-(V / 4)))
    let E := x * 2 / 4 + (V - x) * (1/4)
    let A := (4 - x) * 2 / 4 + x * (1/4)
    0 < V ∧ x = 2 ∧ E = 1/2 + Real.log 2 ∧ A = 3/2 ∧
    admissible A E (1/4) 2 ∧ value A E (1/4) 2 = V ∧ E / (1/4) = V + 2 ∧
    (∀ U : ℝ, (2 : ℝ) + U * 0 = 1/2 + 3/2) := by
  intro V x E A
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : x = 2 := by
    have h : V / 4 = Real.log 2 := by unfold V; ring
    unfold x
    rw [h, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have he : E = 1/2 + Real.log 2 := by unfold E V; rw [hx]; ring
  have ha : A = 3/2 := by unfold A; rw [hx]; norm_num
  have hz := (recovery (A := 3/2) (E := 1/2) (B := 2) (f := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 rfl
  refine ⟨mul_pos (by norm_num) hl, hx, he, ha, ?_, ?_, ?_, fun U => (hz U).mpr (by norm_num)⟩
  · rw [admissible, he, ha]
    refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_, by norm_num⟩ <;>
      linarith only [hl]
  · rw [value, he, ha]
    unfold V
    ring
  · rw [he]
    unfold V
    ring

end NitrogenBalance

/-! ## M15. Three soluble preparations at one oxygen tension.
    Each fixed positive pressure scale is absorbed into its coefficients.
    Capacities and total oxygen are amounts, not concentrations. -/
namespace VariantOxygen

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : ℝ := ((((x0 * x3) + (x1 * x4)) + ((x2 * x6) * x8)) + (x5 * x7))
def admissible (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : Prop := (x8 > (0 : ℝ)) ∧ (x6 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x7 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x3 ≤ (1 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ (x4 ≤ (1 : ℝ)) ∧ (x5 ≥ (0 : ℝ)) ∧ (x5 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ) : Prop := (((value x0 x1 x2 x3 x4 x5 x6 x7 x8) - ((x8 * x6) * x2)) = (((x0 * x3) + (x1 * x4)) + (x7 * x5)))
end NSForgeExport

open NSForgeExport

noncomputable def curve (a b c d p : ℝ) : ℝ :=
  (a*p + 2*b*p^2 + 3*c*p^3 + 4*d*p^4) / (4*(1 + a*p + b*p^2 + c*p^3 + d*p^4))

/-- Pair the unequal powers in the two cross products. The (1,0) pair
    is strictly positive even when the lower pressure is zero. -/
theorem adair {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let s := curve a b c d
    s 0 = 0 ∧ (∀ p, 0 ≤ p → s p ∈ Set.Ico 0 1) ∧
    ContinuousOn s (Set.Ici 0) ∧ StrictMonoOn s (Set.Ici 0) := by
  intro s
  let n := fun p : ℝ => a*p + 2*b*p^2 + 3*c*p^3 + 4*d*p^4
  let z := fun p : ℝ => 4*(1 + a*p + b*p^2 + c*p^3 + d*p^4)
  have hz (p : ℝ) (hp : 0 ≤ p) : 0 < z p := by unfold z; positivity
  refine ⟨by simp [s, curve], ?_, ?_, ?_⟩
  · intro p hp
    change n p / z p ∈ Set.Ico (0 : ℝ) 1
    refine ⟨div_nonneg (by unfold n; positivity) (hz p hp).le, ?_⟩
    rw [div_lt_one (hz p hp), ← sub_pos]
    have gap : z p - n p = 4 + 3*a*p + 2*b*p^2 + c*p^3 := by unfold n z; ring
    rw [gap]
    positivity
  · have hn : Continuous n := by unfold n; fun_prop
    have hzc : Continuous z := by unfold z; fun_prop
    exact hn.continuousOn.div hzc.continuousOn (fun p hp => (hz p hp).ne')
  · intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    apply (div_lt_div_iff₀ (hz x hx) (hz y hy)).mpr
    change n x * z y < n y * z x
    rw [← sub_pos]
    have diff : n y * z x - n x * z y =
        4 * (y - x) * (a + 2*b*(x+y) + 3*c*(x^2+x*y+y^2) + 4*d*(x+y)*(x^2+y^2) +
          a*b*x*y + 2*a*c*x*y*(x+y) + 3*a*d*x*y*(x^2+x*y+y^2) +
          b*c*x^2*y^2 + 2*b*d*x^2*y^2*(x+y) + c*d*x^3*y^3) := by
      unfold n z
      ring
    rw [diff]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hxy)) (by positivity)

theorem capacity {A F P a f s α S V : ℝ} (h : admissible A F P a f s α S V) :
    let Q := value A F P a f s α S V
    satisfies A F P a f s α S V ∧ Q ∈ Set.Icc (α*V*P) (α*V*P + (A+F+S)) ∧
    (A+F+S = 0 → Q = α*V*P) ∧ (S = 0 → Q = α*V*P + A*a + F*f) := by
  intro Q
  obtain ⟨_, _, _, hA, hF, hS, ha, ha1, hf, hf1, hs, hs1⟩ := h
  have eq : Q = α*V*P + (A*a + F*f + S*s) := by unfold Q value; ring
  have lower := add_nonneg (add_nonneg (mul_nonneg hA ha) (mul_nonneg hF hf)) (mul_nonneg hS hs)
  have upper := add_le_add (add_le_add (mul_le_of_le_one_right hA ha1)
    (mul_le_of_le_one_right hF hf1)) (mul_le_of_le_one_right hS hs1)
  refine ⟨by unfold satisfies value; ring, ?_, ?_, ?_⟩
  · rw [eq]
    exact ⟨le_add_of_nonneg_right lower, add_le_add le_rfl upper⟩
  · intro hz
    linarith only [hz, upper, lower, eq]
  · intro hz
    rw [eq, hz]
    ring

/-- Use capacity fractions. Evaluate the first mix only for positive
    combined adult and fetal capacity. No overall fraction at zero capacity. -/
theorem weighted {A F P a f s α S V : ℝ} (h : admissible A F P a f s α S V)
    (ht : 0 < A + F + S) :
    let mean := (value A F P a f s α S V - V*α*P) / (A+F+S)
    mean ∈ Set.Icc 0 1 ∧
    (0 < A+F →
      let af := FetalSaturation.NSForgeExport.value a f (F/(A+F))
      mean = FetalSaturation.NSForgeExport.value af s (S/(A+F+S)) ∧ (S = 0 → mean = af)) ∧
    (A+F = 0 → mean = s) := by
  intro mean
  have eq : mean = (A*a + F*f + S*s) / (A+F+S) :=
    congrArg (fun b => b / (A+F+S)) (show value A F P a f s α S V - V*α*P =
      A*a + F*f + S*s from (capacity h).1)
  obtain ⟨_, _, _, hA, hF, hS, ha, ha1, hf, hf1, hs, hs1⟩ := h
  have hab := add_nonneg hA hF
  have sole (hz : A+F = 0) : mean = s := by
    rw [eq, div_eq_iff ht.ne', show A = 0 by linarith only [hz, hA, hF],
      show F = 0 by linarith only [hz, hA, hF]]
    ring
  rcases hab.eq_or_lt with hz | hp
  · exact ⟨(sole hz.symm).symm ▸ (show s ∈ Set.Icc (0 : ℝ) 1 from ⟨hs, hs1⟩),
      fun hpos => False.elim (hpos.ne hz), sole⟩
  let af := FetalSaturation.NSForgeExport.value a f (F/(A+F))
  have h1 : FetalSaturation.NSForgeExport.admissible a f (F/(A+F)) :=
    ⟨ha, ha1, hf, hf1, div_nonneg hF hp.le, (div_le_one hp).mpr (le_add_of_nonneg_left hA)⟩
  obtain ⟨e1, _, b1, _⟩ := FetalSaturation.mix_bounds h1
  have h2 : FetalSaturation.NSForgeExport.admissible af s (S/(A+F+S)) :=
    ⟨b1.1, b1.2, hs, hs1, div_nonneg hS ht.le, (div_le_one ht).mpr (le_add_of_nonneg_left hab)⟩
  obtain ⟨e2, _, b2, hz, _⟩ := FetalSaturation.mix_bounds h2
  have em : mean = FetalSaturation.NSForgeExport.value af s (S/(A+F+S)) := by
    unfold FetalSaturation.NSForgeExport.satisfies at e1 e2
    rw [eq, e2]
    unfold af
    rw [e1]
    field_simp
    <;> ring
  exact ⟨em.symm ▸ b2, fun _ => ⟨em, fun h0 => em.trans (hz (by simp [h0]))⟩, sole⟩

/-- No positive hemoglobin floor is needed. The dissolved amount gives
    a lower bound on every secant, even for non-strict binding curves. -/
theorem pressure_bound {A F S α V : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hα : 0 < α) (hv : 0 < V) {a f s : ℝ → ℝ} {I : Set ℝ}
    (ha : MonotoneOn a I) (hf : MonotoneOn f I) (hs : MonotoneOn s I) :
    let Q := fun p => value A F p (a p) (f p) (s p) α S V
    StrictMonoOn Q I ∧ ∀ p ∈ I, ∀ q ∈ I, |p-q| ≤ |Q p - Q q| / (α*V) := by
  intro Q
  have ht := mul_pos hα hv
  have gap (p : ℝ) (hp : p ∈ I) (q : ℝ) (hq : q ∈ I) (hle : p ≤ q) :
      (q-p)*(α*V) ≤ Q q - Q p := by
    have hb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha hp hq hle) hA)
      (mul_le_mul_of_nonneg_left (hf hp hq hle) hF)) (mul_le_mul_of_nonneg_right (hs hp hq hle) hS)
    unfold Q value
    linarith only [hb]
  constructor
  · intro p hp q hq hlt
    exact sub_pos.mp ((mul_pos (sub_pos.mpr hlt) ht).trans_le (gap p hp q hq hlt.le))
  · intro p hp q hq
    rw [le_div_iff₀ ht]
    rcases le_total q p with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (gap q hq p hp h).trans (le_abs_self _)
    · rw [abs_sub_comm p q, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (Q p) (Q q)]
      exact (gap p hp q hq h).trans (le_abs_self _)

theorem inverse {A F S α V u : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hα : 0 < α) (hv : 0 < V) (hu : 0 ≤ u) {a f s : ℝ → ℝ}
    (ha : MonotoneOn a (Set.Icc 0 u)) (hf : MonotoneOn f (Set.Icc 0 u))
    (hs : MonotoneOn s (Set.Icc 0 u)) (ca : ContinuousOn a (Set.Icc 0 u))
    (cf : ContinuousOn f (Set.Icc 0 u)) (cs : ContinuousOn s (Set.Icc 0 u)) :
    let Q := fun p => value A F p (a p) (f p) (s p) α S V
    ∀ t ∈ Set.Icc (Q 0) (Q u), ∃! p, p ∈ Set.Icc 0 u ∧ Q p = t := by
  intro Q t ht
  have hc : ContinuousOn Q (Set.Icc 0 u) := by
    unfold Q value
    fun_prop
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc hu hc ht
  have h := (pressure_bound hA hF hS hα hv ha hf hs).1
  exact ⟨p, ⟨hp, he⟩, fun q hq => h.injOn hq.1 hp (hq.2.trans he.symm)⟩

/-- Three synthetic fourth-power binding polynomials at a common pressure.
    Equal masses do not imply equal capacities. A single pressure point
    cannot distinguish two preparations with the same total capacity. -/
theorem counterexample (α V : ℝ) :
    let sat := fun r : ℝ => curve (4/r) (6/r^2) (4/r^3) (1/r^4) 40
    let bound := fun A F S : ℝ => value A F 40 (1/4) (1/2) (3/4) α S V - V*α*40
    sat 120 = 1/4 ∧ sat 40 = 1/2 ∧ sat (40/3) = 3/4 ∧
    bound 1 (5/4) (3/2) = 2 ∧
    bound 1 (5/4) (3/2) / (1 + 5/4 + 3/2) = 8/15 ∧
    ((1/4 + 1/2 + 3/4) / 3 : ℝ) = 1/2 ∧
    (1+2+1 : ℝ) = 2+0+2 ∧ bound 1 2 1 = bound 2 0 2 := by
  intro sat bound
  have eq (A F S : ℝ) : bound A F S = A*(1/4) + F*(1/2) + S*(3/4) := by
    unfold bound value
    ring
  rw [eq, eq 1 2 1, eq 2 0 2]
  norm_num [sat, curve]

end VariantOxygen

/-! ## T3. Calibration from independently observed pure end members.
    H and D are cell-water concentrations of hydrogen ions and dissolved
    carbon dioxide. The independent proton site is outside the amine sum. -/
namespace ThermalCarbamate

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ := ((((x1 * x2) * x5) * x6) / (((x0 * x3) * x4) * x7))
def admissible (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := (x4 > (0 : ℝ)) ∧ (x5 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x0 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x6 > (0 : ℝ)) ∧ (x7 > (0 : ℝ)) ∧ ((x0 + x6) ≤ (1 : ℝ)) ∧ ((x1 + x7) ≤ (1 : ℝ)) ∧ ((((x0 * x3) * x4) * x7) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : Prop := ((((((value x0 x1 x2 x3 x4 x5 x6 x7) * x4) * x0) * x3) * x7) = (((x5 * x1) * x2) * x6))
end NSForgeExport

open NSForgeExport

theorem site_constants {H D z a c u : ℝ} (hh : 0 < H) (hd : 0 < D)
    (hz : 0 < z) (ha : 0 < a) (hc : 0 < c) (hs : z + a + c = 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let Ka := H*z/a
    let Kc := H*c/(D*z)
    let Kb := H*(1-u)/u
    0 < Ka ∧ 0 < Kc ∧ 0 < Kb ∧
    (∀ A C B : ℝ, A*a = H*z ∧ C*(D*z) = H*c ∧ B*u = H*(1-u) ↔
      A = Ka ∧ C = Kc ∧ B = Kb) ∧
    z = 1 / (1 + H/Ka + Kc*D/H) ∧
    1-u = UnboundFraction.NSForgeExport.value H Kb := by
  intro Ka Kc Kb
  have hka := div_pos (mul_pos hh hz) ha
  have hkc := div_pos (mul_pos hh hc) (mul_pos hd hz)
  have hkb : 0 < Kb := div_pos (mul_pos hh (sub_pos.mpr hu.2)) hu.1
  refine ⟨hka, hkc, hkb, ?_, ?_, ?_⟩
  · intro A C B
    unfold Ka Kc Kb
    rw [eq_div_iff ha.ne', eq_div_iff (mul_pos hd hz).ne', eq_div_iff hu.1.ne']
  · have e1 : H/Ka = a/z := by unfold Ka; field_simp
    have e2 : Kc*D/H = c/z := by unfold Kc; field_simp
    rw [e1, e2, eq_div_iff (by positivity : 1 + a/z + c/z ≠ 0),
      mul_add, mul_add, mul_one, mul_div_cancel₀ _ hz.ne', mul_div_cancel₀ _ hz.ne', hs]
  · have e := (UnboundFraction.as_level (free := H) (kd := Kb)
      ⟨hkb, hh.le, (add_pos hh hkb).ne'⟩).2.2.1
    unfold UnboundFraction.NSForgeExport.satisfies at e
    have ek : Kb*u = H*(1-u) := div_mul_cancel₀ _ hu.1.ne'
    apply mul_right_cancel₀ (add_pos hkb hh).ne'
    rw [e]
    linarith only [ek]

/-- Unit changes act on both observations. Hydrogen and dissolved gas may
    use different positive scale factors. -/
theorem ratio {a b D E H J z w : ℝ} (h : admissible a b D E H J z w) :
    let r := value a b D E H J z w
    satisfies a b D E H J z w ∧ 0 < r ∧ r = (J*b/(E*w))/(H*a/(D*z)) ∧
    value b a E D J H w z = r⁻¹ ∧
    ∀ m n : ℝ, 0 < m → 0 < n →
      admissible a b (n*D) (n*E) (m*H) (m*J) z w ∧
      value a b (n*D) (n*E) (m*H) (m*J) z w = r := by
  intro r
  obtain ⟨hh, hj, hd, he, ha, hb, hz, hw, h1, h2, hn⟩ := h
  refine ⟨?_, by unfold r value; positivity, ?_, ?_, ?_⟩
  · unfold satisfies value
    field_simp
    <;> ring
  · unfold r value
    field_simp
    <;> ring
  · unfold r value
    rw [inv_div]
  · intro m n hm hnp
    refine ⟨⟨mul_pos hm hh, mul_pos hm hj, mul_pos hnp hd, mul_pos hnp he,
      ha, hb, hz, hw, h1, h2, by positivity⟩, ?_⟩
    unfold r value
    field_simp
    <;> ring

noncomputable def adjusted (K b T : ℝ) : ℝ :=
  K * Real.exp (Real.log 10 * b * (T - 37))

/-- The slope uses log base ten per degree. Swapping the temperatures
    reverses the log ratio and the interval together. -/
theorem slope {K T U r : ℝ} (hk : 0 < K) (ht : U ≠ T) (hr : 0 < r) :
    let m := Real.log r / (Real.log 10 * (U-T))
    (∀ b : ℝ, adjusted K b U / adjusted K b T = r ↔ b = m) ∧
    Real.log r⁻¹ / (Real.log 10 * (T-U)) = m ∧
    ∀ b : ℝ, 0 < adjusted K b ((T+U)/2) ∧
      adjusted K b ((T+U)/2)^2 = adjusted K b T * adjusted K b U := by
  intro m
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hn := mul_ne_zero hl.ne' (sub_ne_zero.mpr ht)
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold adjusted m
    rw [mul_div_mul_left _ _ hk.ne', ← Real.exp_sub, eq_div_iff hn]
    have eq : Real.log 10 * b * (U-37) - Real.log 10 * b * (T-37) =
        b * (Real.log 10 * (U-T)) := by ring
    rw [eq]
    constructor
    · intro h
      rw [← h, Real.log_exp]
    · intro h
      rw [h, Real.exp_log hr]
  · unfold m
    rw [Real.log_inv, ← neg_sub U T, mul_neg, neg_div_neg_eq]
  · intro b
    refine ⟨mul_pos hk (Real.exp_pos _), ?_⟩
    unfold adjusted
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_mul_mul_comm K _ K,
      ← Real.exp_add, pow_two K]
    have eq : Real.log 10 * b * ((T+U)/2 - 37) + Real.log 10 * b * ((T+U)/2 - 37) =
        Real.log 10 * b * (T-37) + Real.log 10 * b * (U-37) := by ring
    rw [eq]

theorem degenerate {H z K : ℝ} (hh : 0 < H) (hz : 0 < z) (hk : 0 < K) :
    (∀ c C : ℝ, C*(0*z) = H*c ↔ c = 0) ∧
    (∀ D C : ℝ, 0 < D → (C*(D*z) = H*0 ↔ C = 0)) ∧
    (∀ T b r : ℝ, adjusted K b T / adjusted K b T = r ↔ r = 1) := by
  refine ⟨fun c C => ?_, fun D C hd => ?_, fun T b r => ?_⟩
  · rw [zero_mul, mul_zero, eq_comm, mul_eq_zero, or_iff_right hh.ne']
  · rw [mul_zero, mul_eq_zero, or_iff_left (mul_pos hd hz).ne']
  · have hp : 0 < adjusted K b T := mul_pos hk (Real.exp_pos _)
    rw [div_self hp.ne', eq_comm]

/-- Identical carbamate fractions can conceal a change in Kc. Each
    component of a half-weight observation is unchanged by label exchange. -/
theorem counterexample :
    let m := Real.log 2 / (Real.log 10 * (37-27))
    let mix := FetalSaturation.NSForgeExport.value
    value (1/4) (1/4) 1 2 40 80 (1/2) (1/4) = 2 ∧
    value (1/2) (1/3) 1 2 40 80 (1/4) (1/3) = 1/2 ∧
    adjusted 40 m 27 = 20 ∧ adjusted 40 m 37 = 40 ∧
    0 < adjusted 40 m 32 ∧ adjusted 40 m 32 ^ 2 = 20*40 ∧
    (∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      mix x y (1/2) = mix y x (1/2)) := by
  intro m mix
  obtain ⟨inv, _, mid⟩ := slope (K := 40) (T := 27) (U := 37) (r := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have high : adjusted 40 m 37 = 40 := by simp [adjusted]
  have low : adjusted 40 m 27 = 20 := by
    have hp : 0 < adjusted 40 m 27 := mul_pos (by norm_num) (Real.exp_pos _)
    have eq := (div_eq_iff hp.ne').mp ((inv m).mpr rfl)
    rw [high] at eq
    linarith only [eq]
  have hm := mid m
  rw [show ((27+37)/2 : ℝ) = 32 by norm_num, low, high] at hm
  refine ⟨by norm_num [value], by norm_num [value], low, high, hm.1, hm.2, ?_⟩
  intro x y hx hy
  have he (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      mix u v (1/2) = (1-1/2)*u + (1/2)*v :=
    (FetalSaturation.mix_bounds (a := u) (b := v) (f := 1/2)
      ⟨hu.1, hu.2, hv.1, hv.2, by norm_num, by norm_num⟩).1
  rw [he x y hx hy, he y x hy hx]
  ring

end ThermalCarbamate

/-! ## F.1. One class of mutually exclusive sites. Each free ligand
concentration is held fixed throughout a step. The amounts below are
fractions of the site population, not quantities of free ligand. -/
namespace BindingVacancy

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((x0 + x1) / (x2 + (1 : ℝ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ ((x0 + x1) ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ ((x2 + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := (((value x0 x1 x2) * ((1 : ℝ) + x2)) = (x0 + x1))
end NSForgeExport

open NSForgeExport

/-- The scalar export takes opening and released separately. -/
theorem scalar {F R W : ℝ} (h : admissible F R W) :
    satisfies F R W ∧ value F R W ∈ Set.Icc 0 (F + R) ∧
    (W = 0 → value F R W = F + R) ∧
    ∀ p : ℝ, p * (1 + W) = F + R ↔ p = value F R W := by
  obtain ⟨hf, hr, _, hw, _⟩ := h
  have hpos := add_pos_of_pos_of_nonneg zero_lt_one hw
  have eq : value F R W = MixedLevel.NSForgeExport.value (F + R) 1 W := by
    unfold value MixedLevel.NSForgeExport.value
    rw [add_comm W]
  obtain ⟨hs, hb, hz⟩ := MixedLevel.balance (amount := F + R) (base := 1) (extra := W)
    ⟨add_nonneg hf hr, zero_lt_one, hw, hpos.ne'⟩
  unfold satisfies
  rw [eq]
  rw [div_one] at hb hz
  refine ⟨hs, hb, hz, fun p => ?_⟩
  exact (eq_div_iff hpos.ne').symm

variable {n : ℕ} (B z r : Fin n → ℝ)

noncomputable def released : ℝ := ∑ i, z i * B i / (1 + z i)
noncomputable def weight : ℝ := ∑ i, z i * r i / (1 + z i)
noncomputable def occupied (p : ℝ) (i : Fin n) : ℝ :=
  (B i + z i * r i * p) / (1 + z i)

/-- z is step duration times dissociation rate and r is free concentration
divided by Kd. Every site uses the same updated vacancy p. -/
theorem competition_step {F : ℝ} (hf : 0 ≤ F) (hb : ∀ i, 0 ≤ B i)
    (hz : ∀ i, 0 ≤ z i) (hr : ∀ i, 0 ≤ r i) (hs : F + ∑ i, B i = 1) :
    let R := released B z
    let W := weight z r
    let p := value F R W
    let d := occupied B z r p
    admissible F R W ∧ p ∈ Set.Icc 0 (F + R) ∧
    (∀ i, 0 ≤ d i ∧ d i - B i = z i * (r i * p - d i)) ∧
    p + ∑ i, d i = 1 ∧
    (∀ i, z i = 0 → d i = B i) ∧ (∀ i, r i = 0 → d i = B i / (1 + z i)) := by
  intro R W p d
  obtain ⟨ha, _, hd, ht⟩ := MixedLevel.shared_plasma B z (fun i => z i * r i)
    hf hb hz (fun i => mul_nonneg (hz i) (hr i))
  have hpos (i) := add_pos_of_pos_of_nonneg zero_lt_one (hz i)
  have hu : R ≤ ∑ i, B i := by
    apply Finset.sum_le_sum
    intro i _
    exact (div_le_iff₀ (hpos i)).mpr (by nlinarith only [hb i])
  have hw : 0 ≤ W := ha.2.2.1
  have had : admissible F R W := ⟨hf, Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hz i) (hb i)) (hpos i).le,
    (add_le_add_right hu F).trans_eq hs, hw, (add_pos_of_nonneg_of_pos hw zero_lt_one).ne'⟩
  have he : MixedLevel.NSForgeExport.value (F + R) 1 W = p := by
    change (F + R) / (1 + W) = (F + R) / (W + 1)
    rw [add_comm W]
  change F + ∑ i, B i = 1 at hs
  change MixedLevel.NSForgeExport.value (F + R) 1 W +
    ∑ i, occupied B z r (MixedLevel.NSForgeExport.value (F + R) 1 W) i = _ at ht
  rw [he, hs] at ht
  refine ⟨had, (scalar had).2.1, fun i => ?_, ht, ?_, ?_⟩
  · have hi := hd i
    change 0 ≤ occupied B z r (MixedLevel.NSForgeExport.value (F + R) 1 W) i ∧
      occupied B z r (MixedLevel.NSForgeExport.value (F + R) 1 W) i - B i =
        z i * r i * MixedLevel.NSForgeExport.value (F + R) 1 W -
        z i * occupied B z r (MixedLevel.NSForgeExport.value (F + R) 1 W) i at hi
    rw [he] at hi
    exact ⟨hi.1, hi.2.trans (by ring)⟩
  · intro i hi
    simp [d, occupied, hi]
  · intro i hi
    simp [d, occupied, hi]

/-- Positive exposures are essential for recovering the static isotherm
from a fixed state. At zero duration every initial state is fixed. -/
theorem fixed_iff {F : ℝ} (hf : 0 ≤ F) (hb : ∀ i, 0 ≤ B i)
    (hz : ∀ i, 0 < z i) (hr : ∀ i, 0 ≤ r i) (hs : F + ∑ i, B i = 1) :
    let p := value F (released B z) (weight z r)
    (p = F ∧ ∀ i, occupied B z r p i = B i) ↔
      F = 1 / (1 + ∑ i, r i) ∧ ∀ i, B i = r i * F := by
  intro p
  obtain ⟨had, _, hd, _⟩ := competition_step B z r hf hb (fun i => (hz i).le) hr hs
  constructor
  · rintro ⟨hp, he⟩
    have eq (i) : B i = r i * F := by
      have hi := (hd i).2
      change occupied B z r p i - B i = z i * (r i * p - occupied B z r p i) at hi
      rw [he i, hp, sub_self] at hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left (hz i).ne')).symm
    refine ⟨(eq_div_iff (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => hr i)).ne').mpr ?_, eq⟩
    rw [Finset.sum_congr rfl (fun i _ => eq i), ← Finset.sum_mul] at hs
    linarith
  · rintro ⟨_, he⟩
    have hR : released B z = weight z r * F := by
      unfold released weight
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
    have hp : p = F := by
      apply Eq.symm
      apply ((scalar had).2.2.2 F).mp
      rw [hR]
      ring
    refine ⟨hp, fun i => ?_⟩
    unfold occupied
    rw [hp, he i]
    exact (div_eq_iff (add_pos zero_lt_one (hz i)).ne').mpr (by ring)

end BindingVacancy

namespace ClosedLoop

/-- A counts all arterial, transit and terminal volumes exactly once,
V is the venous store and H is an effective ventricular volume.
The three transfers are internal amounts over a step. Only loss leaves.
Per-step bounds are assumptions, including any conversion or rounding error. -/
theorem volume_bound (n : ℕ) (A V H e q f loss εA εV εH : ℕ → ℝ)
    (ha : ∀ i < n, |A (i+1) - (A i + e i - q i)| ≤ εA i)
    (hv : ∀ i < n, |V (i+1) - (V i - loss i + q i - f i)| ≤ εV i)
    (hh : ∀ i < n, |H (i+1) - (H i + f i - e i)| ≤ εH i) :
    |A n + V n + H n + (∑ i ∈ Finset.range n, loss i) - (A 0 + V 0 + H 0)| ≤
      ∑ i ∈ Finset.range n, (εA i + εV i + εH i) := by
  let a i := A (i+1) - (A i + e i - q i)
  let v i := V (i+1) - (V i - loss i + q i - f i)
  let h i := H (i+1) - (H i + f i - e i)
  have balance := DeliveryOffset.window n (fun i => A i + V i + H i)
    (fun i => a i + v i + h i) loss (fun _ => 0) (by
      intro i _
      dsimp only [a, v, h]
      ring)
  simp only [add_zero] at balance
  rw [show A n + V n + H n + (∑ i ∈ Finset.range n, loss i) - (A 0 + V 0 + H 0) =
    ∑ i ∈ Finset.range n, (a i + v i + h i) by linarith only [balance]]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i hi
  have lt := Finset.mem_range.mp hi
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (ha i lt) (hv i lt))) (hh i lt))

end ClosedLoop

namespace InfusionLedger

variable {ι : Type*}

-- Each key identifies an actual delivery, after rejecting conflicts.
-- A zero total is a zero amount, with no measurable concentration.
noncomputable def level (s : Finset ι) (v c : ι → ℝ) : ℝ :=
  (∑ i ∈ s, v i * c i) / ∑ i ∈ s, v i

/-- Recover a delivered amount from its carrier-weighted mean, including
an empty receipt set and the case of a carrier absent from every receipt. -/
theorem carrier_amount (s : Finset ι) (v c : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, v i) * level s v c = ∑ i ∈ s, v i * c i := by
  by_cases h : (∑ i ∈ s, v i) = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero fun i hi => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hv).mp h i hi, zero_mul]).symm
  · exact mul_div_cancel₀ _ h

/-- With a common positive cell concentration M, subtracting the cell volume
after mixing gives the sum of individual supernatant volumes. Use this second
carrier for solutes confined to that phase and the full volume for bulk inputs. -/
theorem phase_mix (s : Finset ι) (v hb bulk solute : ι → ℝ) {M : ℝ}
    (hm : 0 < M) (hv : ∀ i ∈ s, 0 ≤ v i) (hbounds : ∀ i ∈ s, hb i ∈ Set.Icc 0 M) :
    let p i := v i * (1 - hb i / M)
    let V := ∑ i ∈ s, v i
    let P := V * (1 - level s v hb / M)
    (∀ i ∈ s, p i ∈ Set.Icc 0 (v i)) ∧ P = ∑ i ∈ s, p i ∧
    V * level s v bulk = ∑ i ∈ s, v i * bulk i ∧
    P * level s p solute = ∑ i ∈ s, p i * solute i := by
  intro p V P
  have hp (i) (hi : i ∈ s) : p i ∈ Set.Icc 0 (v i) := by
    obtain ⟨h₀, h₁⟩ := hbounds i hi
    exact ⟨mul_nonneg (hv i hi) (sub_nonneg.mpr ((div_le_one hm).mpr h₁)),
      mul_le_of_le_one_right (hv i hi) (sub_le_self _ (div_nonneg h₀ hm.le))⟩
  have heq : P = ∑ i ∈ s, p i := by
    dsimp only [P, V, p]
    simp_rw [mul_sub, mul_one, ← mul_div_assoc]
    rw [carrier_amount s v hb hv, Finset.sum_sub_distrib, ← Finset.sum_div]
  refine ⟨hp, heq, carrier_amount s v bulk hv, ?_⟩
  rw [heq]
  exact carrier_amount s p solute fun i hi => (hp i hi).1

end InfusionLedger


/-! Single-species lung contact. A and B are dry gas equivalents in the
alveolus and passing blood parcel. K and L are positive capacities per mmHg.
D is conductance integrated over this one contact, in the same units. -/
namespace LungContact

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((x4 * ((x0 * x3) - (x1 * x2))) / (((x2 * x3) + (x2 * x4)) + (x3 * x4)))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ ((((x2 * x3) + (x2 * x4)) + (x3 * x4)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := ((((value x0 x1 x2 x3 x4) * x2) * x3) = (x4 * (((x0 - (value x0 x1 x2 x3 x4)) * x3) - ((x1 + (value x0 x1 x2 x3 x4)) * x2))))
end NSForgeExport

open NSForgeExport

/-- The implicit transfer is a strict fraction of the signed equilibrium
transfer for finite D. The amount may be zero in either store. -/
theorem circuit {a b k l d : ℝ} (h : admissible a b k l d) :
    let j := value a b k l d
    let u := k * l / (k + l)
    let t := TissueWater.Alpha.NSForgeExport.value d u
    satisfies a b k l d ∧
    t ∈ Set.Ico 0 1 ∧ j = (a * l - b * k) / (k + l) * t ∧
    (a - j) * l - (b + j) * k = (1 - t) * (a * l - b * k) ∧
    (j = 0 ↔ d = 0 ∨ a * l = b * k) := by
  obtain ⟨_, _, hk, hl, hd, hn⟩ := h
  intro j u t
  have hs := add_pos hk hl
  have hu : 0 < u := div_pos (mul_pos hk hl) hs
  obtain ⟨_, _, ht, hz⟩ := TissueWater.relaxation_fraction hd hu
  have key : j * (k * l + k * d + l * d) = d * (a * l - b * k) :=
    div_mul_cancel₀ _ hn
  have factor : j = (a * l - b * k) / (k + l) * t := by
    change j = _ * (d / (d + u))
    rw [← mul_div_assoc, eq_div_iff (add_pos_of_nonneg_of_pos hd hu).ne']
    unfold u
    field_simp
    linarith only [key]
  refine ⟨?_, ht, factor, ?_, ?_⟩
  · unfold satisfies
    change j * k * l = d * ((a - j) * l - (b + j) * k)
    linarith only [key]
  · have cross : j * (k + l) = (a * l - b * k) * t := by
      rw [factor, mul_right_comm, div_mul_cancel₀ _ hs.ne']
    linarith only [cross]
  · rw [factor, mul_eq_zero, div_eq_zero_iff, or_iff_left hs.ne', sub_eq_zero, or_comm]
    exact or_congr hz Iff.rfl

/-- Reuse the finite-parcel donor bounds by rewriting the contact
parameter. The pressure capacities are positive even for empty stocks. -/
theorem safe_exchange {a b k l d : ℝ} (h : admissible a b k l d) :
    let j := value a b k l d
    j ∈ Set.Icc (-b) a ∧ (b + j) + (a - j) = b + a ∧
    (0 < d → (0 < j ↔ b / l < a / k) ∧ (j < 0 ↔ a / k < b / l)) := by
  obtain ⟨ha, hb, hk, hl, hd, hn⟩ := h
  let c := d / (d + k)
  have hs := add_pos_of_nonneg_of_pos hd hk
  obtain ⟨_, _, hc, _⟩ := TissueWater.relaxation_fraction hd hk
  have hc0 : 0 ≤ c := hc.1
  have den := add_pos_of_pos_of_nonneg hl (mul_nonneg hc0 hk.le)
  obtain ⟨_, bounds, _, he, _⟩ := PerfusedExchange.donor_bounds
    (show PerfusedExchange.NSForgeExport.admissible a l c k b from
      ⟨ha, hb, hk.le, hl, hc0, hc.2.le, den.ne'⟩)
  have map : value a b k l d = PerfusedExchange.NSForgeExport.value a l c k b := by
    unfold PerfusedExchange.NSForgeExport.value
    rw [eq_div_iff den.ne']
    unfold value c
    field_simp
    ring
  intro j
  refine ⟨by rw [show j = _ from map]; exact bounds, ?_, ?_⟩
  · rw [show j = _ from map, he]
    exact TissueWater.water_conserved _ _ _ _ _
  · intro hd'
    have hpos : 0 < k * l + k * d + l * d := by positivity
    unfold j value
    rw [div_lt_div_iff₀ hl hk, div_lt_div_iff₀ hk hl, lt_div_iff₀ hpos,
        div_lt_iff₀ hpos, zero_mul, ← mul_zero d, mul_lt_mul_iff_right₀ hd',
        mul_lt_mul_iff_right₀ hd', sub_pos, sub_neg]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- A closed bed carries no gas and no capacity. This branch must be
tested before dividing by the blood capacity. -/
noncomputable def posted (a b k l d : ℝ) : ℝ :=
  if l = 0 then 0 else value a b k l d

/-- With no volume there must be no incoming stock. With positive volume
an empty incoming stock can still take up gas. -/
theorem zero_transfer {a b k l d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (hempty : l = 0 → b = 0) :
    (posted a b k l d = 0 ↔ d = 0 ∨ a * l = b * k) ∧
    (l = 0 → posted a b k l d = 0) ∧
    (0 < l → 0 < d → 0 < a → b = 0 → 0 < posted a b k l d) := by
  rcases hl.eq_or_lt with hz | hp
  · simp [← hz, hempty hz.symm, posted]
  · have h : admissible a b k l d := ⟨ha, hb, hk, hp, hd, by positivity⟩
    rw [posted, ite_eq_right hp.ne']
    refine ⟨(circuit h).2.2.2.2, fun hzero => (hp.ne' hzero).elim, ?_⟩
    intro _ hd' ha' hb'
    apply ((safe_exchange h).2.2 hd').1.mpr
    rw [hb', zero_div]
    exact div_pos ha' hk

end LungContact

/-! ## Fixed regional oxygen histories

Each entry is an amount in one time window. For rates, multiply both
demand and delivery by the same nonnegative duration before summing.
Each region has one ceiling shared over all windows. -/
namespace RegionalShortfall

variable {m n : ℕ} (d s : Fin m → Fin n → ℝ)

noncomputable def total (e : Fin n → ℝ) : ℝ :=
  ∑ t, ∑ i, max (d t i - e i * s t i) 0

/-- The exact image of the full closed box, including every intermediate
value. A trajectory that changes with the ceiling is outside this statement. -/
theorem box (hs : ∀ t i, 0 ≤ s t i) {l u : Fin n → ℝ} (hlu : l ≤ u) :
    total d s '' Set.Icc l u = Set.Icc (total d s u) (total d s l) := by
  have mono : Antitone (total d s) := by
    intro a b hab
    exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
      max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right (hab i) (hs t i)) _) le_rfl
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mono hx.2, mono hx.1⟩
  · have hc : Continuous (total d s) := by unfold total; fun_prop
    exact (convex_Icc (𝕜 := ℝ) l u).isPreconnected.intermediate_value
      (Set.right_mem_Icc.mpr hlu) (Set.left_mem_Icc.mpr hlu) hc.continuousOn

/-- Pool capacity across regions *within* each window. The sum of
pooled shortages is strictly smaller precisely when shortage and
unused capacity coexist in at least one window. -/
theorem pooled (hd : ∀ t i, 0 ≤ d t i) (hs : ∀ t i, 0 ≤ s t i)
    (e : Fin n → ℝ) (he : ∀ i, 0 ≤ e i) :
    let p := ∑ t, max ((∑ i, d t i) - (∑ i, e i * s t i)) 0
    p ≤ total d s e ∧ (p < total d s e ↔
      ∃ t, (∃ i, e i * s t i < d t i) ∧ (∃ j, d t j < e j * s t j)) := by
  intro p
  let c (t : Fin m) (i : Fin n) := e i * s t i
  let bias (t : Fin m) := PoolingBias.NSForgeExport.value
    (∑ i, min (d t i) (c t i)) (min (∑ i, d t i) (∑ i, c t i))
  have step (t : Fin m) := PoolingBias.identity (d t) (c t) (hd t)
    (fun i => mul_nonneg (he i) (hs t i))
  have hn (t : Fin m) : 0 ≤ bias t := (step t).2.2.1
  have gap (a b : ℝ) : max (a - b) 0 = a - min a b := by
    simpa only [sub_self, max_comm] using max_sub_sub_left a a b
  have diff : total d s e - p = ∑ t, bias t := by
    unfold total p
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [gap]
    rw [Finset.sum_sub_distrib]
    change _ = PoolingBias.NSForgeExport.value _ _
    unfold PoolingBias.NSForgeExport.value c
    ring
  rw [← sub_nonneg, ← sub_pos, diff]
  refine ⟨Finset.sum_nonneg (fun t _ => hn t), ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg (fun t _ => hn t)]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun t => (step t).2.2.2.2

/-- Unlike the exact image above, this inclusion also allows feedback,
correlation, and time-varying ceilings. The caller has to justify the
history envelopes over *all* allowed trajectories. -/
theorem envelope {d₀ d₁ s₀ s₁ : Fin m → Fin n → ℝ}
    {l u : Fin n → ℝ} (e : Fin m → Fin n → ℝ)
    (hd : d ∈ Set.Icc d₀ d₁) (hs : s ∈ Set.Icc s₀ s₁)
    (he : ∀ t, e t ∈ Set.Icc l u) (hs₀ : 0 ≤ s₀) (hl : 0 ≤ l) :
    (∑ t, ∑ i, max (d t i - e t i * s t i) 0) ∈ Set.Icc (total d₀ s₁ u) (total d₁ s₀ l) := by
  constructor
  · exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
      max_le_max (sub_le_sub (hd.1 t i) (mul_le_mul_of_nonneg
        ((he t).2 i) (hs.2 t i) ((hl.trans (he t).1) i) ((hs₀.trans (hs.1.trans hs.2)) t i))) le_rfl
  · exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
      max_le_max (sub_le_sub (hd.2 t i) (mul_le_mul_of_nonneg
        ((he t).1 i) (hs.1 t i) (hl i) ((hs₀.trans hs.1) t i))) le_rfl

end RegionalShortfall
