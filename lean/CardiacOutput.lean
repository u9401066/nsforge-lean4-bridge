import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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

/-! ## Cardiac output in finite windows

Flow is signed mL/s, times are seconds, and integrals and stroke volumes
are mL. No stationarity, rhythm classification or waveform shape is assumed.
A beat volume here is assigned to the same interval as its duration. -/
namespace BeatWindow
open MeasureTheory

noncomputable def rate (ml seconds : ℝ) : ℝ := 60 * ml / (1000 * seconds)

noncomputable def meanFlow (Q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  rate (∫ t in a..b, Q t) (b - a)

/-- Exact conversion from a continuous-time integral to a matched beat
ledger. Strictly positive intervals give a positive total duration. -/
theorem integral_partition {n : ℕ} (hn : 0 < n) (t SV : ℕ → ℝ) (Q : ℝ → ℝ)
    (ht : ∀ i < n, t i < t (i + 1))
    (hi : ∀ i < n, IntervalIntegrable Q volume (t i) (t (i + 1)))
    (hv : ∀ i < n, SV i = ∫ x in t i..t (i + 1), Q x) :
    0 < t n - t 0 ∧
    meanFlow Q (t 0) (t n) =
      rate (∑ i ∈ Finset.range n, SV i) (∑ i ∈ Finset.range n, (t (i + 1) - t i)) := by
  have hsum : (∑ i ∈ Finset.range n, SV i) = ∫ x in (t 0)..(t n), Q x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals hi]
    exact Finset.sum_congr rfl fun i him => hv i (Finset.mem_range.mp him)
  constructor
  · rw [← Finset.sum_range_sub t n]
    exact Finset.sum_pos (fun i him => sub_pos.mpr (ht i (Finset.mem_range.mp him)))
      ⟨0, Finset.mem_range.mpr hn⟩
  · rw [hsum, Finset.sum_range_sub]
    rfl

/-- With nonempty matched beats, CO is count-based heart rate times the
per-beat mean volume, and also the duration-weighted mean of beat rates.
Zero and negative net volumes are allowed. -/
theorem irregular {n : ℕ} (hn : 0 < n) (RR SV : ℕ → ℝ)
    (hr : ∀ i < n, 0 < RR i) :
    let T := ∑ i ∈ Finset.range n, RR i
    let S := ∑ i ∈ Finset.range n, SV i
    0 < T ∧ rate S T = (60 * n / T) * (S / n) / 1000 ∧
      rate S T = (∑ i ∈ Finset.range n, RR i * rate (SV i) (RR i)) / T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := Finset.sum_pos (s := Finset.range n) (f := RR)
    (fun i him => hr i (Finset.mem_range.mp him)) ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨ht, ?_, ?_⟩
  · unfold rate
    field_simp
  · have he : (∑ i ∈ Finset.range n, RR i * rate (SV i) (RR i)) =
        (60 / 1000 : ℝ) * ∑ i ∈ Finset.range n, SV i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i him
      have h := hr i (Finset.mem_range.mp him)
      unfold rate
      field_simp
    rw [he]
    unfold rate
    ring

/-- Two common shortcuts have different signed errors. Both formulas report
shortcut minus actual L/min, including when the two errors have opposite signs. -/
theorem two_beat_bias {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    let co := rate (u + v) (a + b)
    (60 / a + 60 / b) / 2 * ((u + v) / 2) / 1000 - co =
      60 * (u + v) * (a - b)^2 / (4000 * a * b * (a + b)) ∧
    (rate u a + rate v b) / 2 - co =
      60 * (b - a) * (u * b - v * a) / (2000 * a * b * (a + b)) := by
  have hab := add_pos ha hb
  dsimp [rate]
  constructor <;> field_simp <;> ring

/-- The constant-volume case isolates rate averaging bias. The second case
shows how equal beat weighting can err on the opposite side. -/
theorem numerical_counterexamples :
    60 * (2 : ℝ) / (1/2 + 3/2) = 60 ∧
    (60 / (1/2 : ℝ) + 60 / (3/2)) / 2 = 80 ∧
    rate (70 + 70) (1/2 + 3/2) = 4.2 ∧
    (rate 70 (1/2) + rate 70 (3/2)) / 2 = 5.6 ∧
    rate (30 + 90) (1/2 + 1) = 4.8 ∧
    (60 / (1/2 : ℝ) + 60 / 1) / 2 * ((30 + 90) / 2) / 1000 = 5.4 ∧
    (rate 30 (1/2) + rate 90 1) / 2 = 4.5 := by
  norm_num [rate]

/-- Partial windows. Split a finite pulse train into prior and newly assigned
pulses. The latter contribute their whole assigned volumes from a to horizon,
the former only their remaining tails at a. Subtract all tails after b.
The horizon must cover the pulse support to interpret these as full volumes. -/
theorem carry_balance (prior fresh : Finset ℕ) (hd : Disjoint prior fresh)
    (pulse : ℕ → ℝ → ℝ) (a b horizon : ℝ)
    (hw : ∀ i ∈ prior ∪ fresh, IntervalIntegrable (pulse i) volume a b)
    (ht : ∀ i ∈ prior ∪ fresh, IntervalIntegrable (pulse i) volume b horizon) :
    let assigned := ∑ i ∈ fresh, ∫ t in a..horizon, pulse i t
    let carryIn := ∑ i ∈ prior, ∫ t in a..horizon, pulse i t
    let carryOut := ∑ i ∈ prior ∪ fresh, ∫ t in b..horizon, pulse i t
    (∫ t in a..b, ∑ i ∈ prior ∪ fresh, pulse i t) = assigned + carryIn - carryOut := by
  dsimp only
  rw [intervalIntegral.integral_finsetSum hw, add_comm, ← Finset.sum_union hd,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i him
  exact eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals (hw i him) (ht i him))

/-- An arterial reservoir separates net input from total distal outflow.
The finite-window means agree exactly when the stored amount is unchanged.
The conservation law is an explicit premise about this control volume. -/
theorem storage_gap (Q P : ℝ → ℝ) (stored : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hQ : IntervalIntegrable Q volume a b) (hP : IntervalIntegrable P volume a b)
    (hstore : stored b - stored a = ∫ t in a..b, Q t - P t) :
    meanFlow Q a b - meanFlow P a b = rate (stored b - stored a) (b - a) ∧
    (meanFlow Q a b = meanFlow P a b ↔ stored b = stored a) := by
  have hgap : meanFlow Q a b - meanFlow P a b = rate (stored b - stored a) (b - a) := by
    rw [hstore, intervalIntegral.integral_sub hQ hP]
    unfold meanFlow rate
    ring
  refine ⟨hgap, ?_⟩
  rw [← sub_eq_zero, hgap]
  have hden : 1000 * (b - a) ≠ 0 := (mul_pos (by norm_num) (sub_pos.mpr hab)).ne'
  simp [rate, div_eq_zero_iff, hden, sub_eq_zero]

end BeatWindow

/-! One beat, an available volume H − V₀ and two affine pressure laws.
The slope E of the ventricular law and the load slope k have the same dimensions.
The pressure P is fixed for this solve. No claim about a controller or the subsequent beat. -/
namespace FillingLimit

noncomputable def stroke (E k P H V₀ : ℝ) : ℝ := max (E * (H - V₀) - P) 0 / (E + k)

/-- A closed valve permits a nonpositive opening head. Positive ejection
requires pressure equality. These conditions determine a unique target volume. -/
theorem solve_iff {E k P H V₀ x : ℝ} (hE : 0 < E) (hk : 0 ≤ k) :
    (0 ≤ x ∧ E * (H - V₀ - x) ≤ P + k * x ∧
      x * (P + k * x - E * (H - V₀ - x)) = 0) ↔ x = stroke E k P H V₀ := by
  have hd := add_pos_of_pos_of_nonneg hE hk
  rw [stroke, eq_div_iff hd.ne']
  constructor
  · rintro ⟨hx, hle, hz⟩
    rcases mul_eq_zero.mp hz with hz | hz
    · subst x
      rw [max_eq_right (by linarith only [hle]), zero_mul]
    · have h : x * (E + k) = E * (H - V₀) - P := by linarith only [hz]
      rw [h, max_eq_left (h ▸ mul_nonneg hx hd.le)]
  · intro h
    have hx : 0 ≤ x := nonneg_of_mul_nonneg_left (h.symm ▸ le_max_right _ _) hd
    have hm := le_max_left (E * (H - V₀) - P) (0 : ℝ)
    refine ⟨hx, by linarith only [h, hm], ?_⟩
    rcases le_total (E * (H - V₀) - P) 0 with h₀ | h₀
    · rw [max_eq_right h₀] at h
      rw [(mul_eq_zero.mp h).resolve_right hd.ne', zero_mul]
    · rw [max_eq_left h₀] at h
      exact mul_eq_zero.mpr (Or.inr (by linarith only [h]))

/-- A nonnegative load and an initially feasible volume bound the target.
The equality case in the opening threshold gives zero ejection. -/
theorem finite_source {E k P H V₀ : ℝ} (hE : 0 < E) (hk : 0 ≤ k)
    (hP : 0 ≤ P) (hH : V₀ ≤ H) :
    stroke E k P H V₀ ∈ Set.Icc 0 (H - V₀) ∧
    (0 < stroke E k P H V₀ ↔ P < E * (H - V₀)) := by
  have hd := add_pos_of_pos_of_nonneg hE hk
  have hv := sub_nonneg.mpr hH
  unfold stroke
  refine ⟨⟨div_nonneg (le_max_right _ _) hd.le, (div_le_iff₀ hd).mpr ?_⟩, ?_⟩
  · exact max_le (by linarith only [hP, mul_nonneg hv hk]) (mul_nonneg hv hd.le)
  · simp [div_pos_iff_of_pos_right hd, lt_max_iff, sub_pos]

/-- A positive observed target does not separate filling volume from elastance.
For every positive elastance exactly one feasible volume gives that target.
Larger elastance requires strictly less volume. -/
theorem preload_family {k P V₀ x : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hp : 0 < P + k * x) :
    let volume (E : ℝ) := V₀ + x + (P + k * x) / E
    StrictAntiOn volume (Set.Ioi 0) ∧
    ∀ E : ℝ, 0 < E → V₀ < volume E ∧ ∀ H, (stroke E k P H V₀ = x ↔ H = volume E) := by
  intro volume
  constructor
  · intro E₁ h₁ E₂ _ hlt
    exact add_lt_add_right (div_lt_div_of_pos_left hp h₁ hlt) _
  · intro E hE
    refine ⟨lt_trans (lt_add_of_pos_right V₀ hx) (lt_add_of_pos_right _ (div_pos hp hE)), ?_⟩
    intro H
    rw [eq_comm, ← solve_iff hE hk]
    constructor
    · rintro ⟨_, _, h⟩
      dsimp only [volume]
      rw [← sub_eq_iff_eq_add', eq_div_iff hE.ne']
      linarith only [(mul_eq_zero.mp h).resolve_left hx.ne']
    · intro h
      dsimp only [volume] at h
      rw [← sub_eq_iff_eq_add', eq_div_iff hE.ne'] at h
      refine ⟨hx.le, by linarith only [h], ?_⟩
      exact mul_eq_zero.mpr (Or.inr (by linarith only [h]))

end FillingLimit

namespace HydraulicArea

/-- Even fixing the positive flow rate Q and multiplier c, every positive
area admits a unique matching positive pressure drop. No coefficient is fitted. -/
theorem free_area {Q c : ℝ} (hQ : 0 < Q) (hc : 0 < c) (A : ℝ) :
    (∃! d : ℝ, 0 < d ∧ Q = A * c * Real.sqrt d) ↔ 0 < A := by
  constructor
  · rintro ⟨d, ⟨hd, h⟩, _⟩
    rw [h, mul_assoc] at hQ
    exact pos_of_mul_pos_left hQ (by positivity)
  · intro hA
    have hden := mul_pos hA hc
    have hv := div_pos hQ hden
    refine ⟨(Q / (A * c)) ^ 2, ⟨pow_pos hv 2, ?_⟩, ?_⟩
    · rw [Real.sqrt_sq hv.le, mul_div_cancel₀ _ hden.ne']
    · rintro d ⟨hd, h⟩
      rw [← Real.sqrt_eq_iff_eq_sq hd.le hv.le, eq_div_iff hden.ne', mul_comm, ← h]

end HydraulicArea
