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

/-! Finite windows through a pulmonary bed. Each sample i is a transfer over
a left-closed time step. The two ventricular outputs, bed transfer and filling
volume have different sections. No steady state is imposed at either end. -/
namespace PulmonaryWindow

/-- P, W and L are volumes at the PA, PV and left ventricular reservoirs.
u, b, f and y are transferred amounts, never instantaneous rates. -/
theorem serial_window (n : ℕ) (P W L u b f y : ℕ → ℝ)
    (hP : ∀ i < n, P (i + 1) - P i = u i - b i)
    (hW : ∀ i < n, W (i + 1) - W i = b i - f i)
    (hL : ∀ i < n, L (i + 1) - L i = f i - y i) :
    let total (z : ℕ → ℝ) := ∑ i ∈ Finset.range n, z i
    let change (z : ℕ → ℝ) := z n - z 0
    total b = total u - change P ∧
    total b = total y + change W + change L ∧
    total u - total f = change P + change W ∧
    total u - total y = change P + change W + change L := by
  intro total change
  have store (z incoming outgoing : ℕ → ℝ)
      (h : ∀ i < n, z (i + 1) - z i = incoming i - outgoing i) :
      change z = total incoming - total outgoing := by
    dsimp only [change, total]
    rw [← Finset.sum_range_sub z n, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)
  rw [store P u b hP, store W b f hW, store L f y hL]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Positive synchronised pressure drop in mmHg times seconds, scaled so
division by Wood units gives mL. Negative gradients contribute zero. -/
noncomputable def driver (n : ℕ) (h p q : ℕ → ℝ) : ℝ :=
  (1000 / 60) * ∑ i ∈ Finset.range n, h i * max (p i - q i) 0

/-- A common thoracic pressure X cancels at the same instant for the same
state. The transfer law assumes a constant positive resistance and no clipping
of the forward transfer by a finite donor or other downstream constraint. -/
theorem driver_eq (n : ℕ) (h p q X b : ℕ → ℝ) {R : ℝ} (hr : 0 < R)
    (law : ∀ i < n, b i =
      1000 / 60 * h i * max ((p i + X i) - (q i + X i)) 0 / R) :
    driver n h p q = R * ∑ i ∈ Finset.range n, b i := by
  unfold driver
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [law i (Finset.mem_range.mp hi), add_sub_add_right_eq_sub, mul_div_cancel₀ _ hr.ne',
    mul_assoc]

/-- Signed bias using a right (d = ΔP) or left (d = −ΔW − ΔL)
ventricular transfer V in place of bed transfer B. A zero driver and
positive V are allowed, but a zero V cannot serve as a denominator. -/
theorem proxy_bias {A R B V d : ℝ} (hr : 0 < R) (hv : 0 < V)
    (law : A = R * B) (storage : d = V - B) :
    A / V - R = -(R * d) / V ∧ (A / V = R ↔ d = 0) := by
  have bias : A / V - R = -(R * d) / V := by
    rw [law, storage]
    field_simp
    ring
  refine ⟨bias, ?_⟩
  rw [← sub_eq_zero, bias]
  simp [div_eq_zero_iff, hr.ne', hv.ne']

/-- A fixed clock allows a uniform error in each pressure channel. The
bound holds at a reversal of the measured gradient as well. -/
theorem driver_error (n : ℕ) (h p q a v : ℕ → ℝ) {ep eq : ℝ}
    (hh : ∀ i < n, 0 ≤ h i)
    (ha : ∀ i < n, |a i - p i| ≤ ep) (hv : ∀ i < n, |v i - q i| ≤ eq) :
    |driver n h a v - driver n h p q| ≤
      (1000 / 60) * (∑ i ∈ Finset.range n, h i) * (ep + eq) := by
  unfold driver
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 60),
    mul_assoc, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hlt := Finset.mem_range.mp hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (hh i hlt)]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) (hh i hlt)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (ha i hlt) (hv i hlt))

/-- At both endpoints, subtract PA storage from the cumulative right
ejection counter. The same nonnegative compliance C is used throughout.
The unknown constant unstressed volume drops out of the difference. -/
theorem volume_error (u p x a v z : Bool → ℝ) {C eu ep ex : ℝ} (hc : 0 ≤ C)
    (hu : ∀ t, |a t - u t| ≤ eu) (hp : ∀ t, |v t - p t| ≤ ep)
    (hx : ∀ t, |z t - x t| ≤ ex) :
    let bed (r s c : Bool → ℝ) :=
      (r true - r false) - C * ((s true - c true) - (s false - c false))
    |bed a v z - bed u p x| ≤ 2 * eu + 2 * C * (ep + ex) := by
  intro bed
  let err t := (a t - u t) - C * ((v t - p t) - (z t - x t))
  have bound (t : Bool) : |err t| ≤ eu + C * (ep + ex) := by
    refine (abs_sub _ _).trans (add_le_add (hu t) ?_)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hp t) (hx t))) hc
  rw [show bed a v z - bed u p x = err true - err false by dsimp [bed, err]; ring]
  exact (abs_sub _ _).trans ((add_le_add (bound true) (bound false)).trans_eq (by ring))

/-- The exact set of positive resistances represented by one independent
rectangular enclosure of driver and transferred volume. If the measurement
errors share a source, the rectangle can overstate what the data allow. -/
theorem ratio_band {a b ea eb R : ℝ} (ha : 0 ≤ ea) (hb : 0 ≤ eb)
    (pa : ea < a) (pb : eb < b) (hr : 0 < R) :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ |A - a| ≤ ea ∧ |B - b| ≤ eb ∧ A = R * B) ↔
      R ∈ Set.Icc ((a - ea) / (b + eb)) ((a + ea) / (b - eb)) := by
  have bl := sub_pos.mpr pb
  have bu : 0 < b + eb := by linarith only [pb, hb]
  rw [Set.mem_Icc, div_le_iff₀ bu, le_div_iff₀ bl]
  constructor
  · rintro ⟨A, B, _, _, hA, hB, rfl⟩
    rcases abs_le.mp hA with ⟨loA, hiA⟩
    rcases abs_le.mp hB with ⟨loB, hiB⟩
    exact ⟨le_trans (by linarith only [loA] : a - ea ≤ R * B)
              (mul_le_mul_of_nonneg_left (by linarith only [hiB]) hr.le),
           le_trans (mul_le_mul_of_nonneg_left (by linarith only [loB] : b - eb ≤ B) hr.le)
              (by linarith only [hiA])⟩
  · rintro ⟨lo, hi⟩
    let B := max (b - eb) ((a - ea) / R)
    have lowerB : b - eb ≤ B := le_max_left _ _
    have upperB : B ≤ b + eb := max_le (by linarith only [hb])
      ((div_le_iff₀ hr).mpr (by rw [mul_comm]; exact lo))
    have lowerA : a - ea ≤ R * B := by
      rw [mul_comm, ← div_le_iff₀ hr]
      exact le_max_right _ _
    have upperA : R * B ≤ a + ea := by
      rw [mul_comm, ← le_div_iff₀ hr]
      exact max_le ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hi))
        (div_le_div_of_nonneg_right (by linarith only [ha]) hr.le)
    exact ⟨R * B, B, (sub_pos.mpr pa).trans_le lowerA, bl.trans_le lowerB,
      abs_le.mpr ⟨by linarith only [lowerA], by linarith only [upperA]⟩,
      abs_le.mpr ⟨by linarith only [lowerB], by linarith only [upperB]⟩, rfl⟩

/-- Two simultaneous window summaries. u and v are right ventricular
volumes, x and y are the respective changes in PA transmural pressure.
At nonzero determinant, both R and C are fixed by the summaries. -/
theorem independent_windows {a b x y u v R C : ℝ}
    (first : a = R * (u - C * x)) (second : b = R * (v - C * y))
    (independent : a * y - b * x ≠ 0) :
    u * y - v * x ≠ 0 ∧
    R = (a * y - b * x) / (u * y - v * x) ∧
    C = (a * v - b * u) / (a * y - b * x) := by
  have det : a * y - b * x = R * (u * y - v * x) := by rw [first, second]; ring
  have den : u * y - v * x ≠ 0 :=
    fun h => independent (by rw [det, h, mul_zero])
  refine ⟨den, (eq_div_iff den).mpr det.symm, (eq_div_iff independent).mpr ?_⟩
  rw [first, second]
  ring

/-- At zero determinant, even restricting both unknowns to be positive
does not ensure uniqueness. Halving the compliance always works under
the stated premises. It changes resistance exactly when x ≠ 0. If x = 0
the first window alone already determines R, but not compliance. -/
theorem dependent_windows {a b x y u v R C : ℝ}
    (first : a = R * (u - C * x)) (second : b = R * (v - C * y))
    (hr : 0 < R) (hc : 0 < C) (ha : 0 < a) (hu : 0 ≤ u)
    (dependent : a * y = b * x) :
    let c := C / 2
    let r := a / (u - c * x)
    0 < c ∧ c < C ∧ 0 < r ∧
      a = r * (u - c * x) ∧ b = r * (v - c * y) ∧ (r = R ↔ x = 0) := by
  have old : 0 < u - C * x := pos_of_mul_pos_right (first ▸ ha) hr.le
  have pos : 0 < u - C / 2 * x := by linarith only [old, hu]
  have identity : a * v - b * u = C * (a * y - b * x) := by rw [first, second]; ring
  rw [dependent, sub_self, mul_zero] at identity
  dsimp only
  refine ⟨half_pos hc, half_lt_self hc, div_pos ha pos,
    (div_mul_cancel₀ _ pos.ne').symm, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']
    linear_combination -identity + C / 2 * dependent
  · rw [div_eq_iff pos.ne']
    constructor
    · intro other
      have h : R * C * x = 0 := by linear_combination 2 * first - 2 * other
      exact (mul_eq_zero.mp h).resolve_left (mul_pos hr hc).ne'
    · intro hx
      simpa only [hx, mul_zero] using first

/-- A strict margin suffices for nonzero rank determinant under uncertainty
in *both* columns. Unprimed entries are observed. Use a common upper bound
for each column across the two windows. No converse or stability claim. -/
theorem determinant_bound {a b x y a' b' x' y' ea ep : ℝ}
    (ha : |a' - a| ≤ ea) (hb : |b' - b| ≤ ea)
    (hx : |x' - x| ≤ ep) (hy : |y' - y| ≤ ep) :
    let budget := ea * (|x| + |y|) + ep * (|a| + |b|) + 2 * ea * ep
    |(a' * y' - b' * x') - (a * y - b * x)| ≤ budget ∧
      (budget < |a * y - b * x| → a' * y' - b' * x' ≠ 0) := by
  intro budget
  have prod (m n u v : ℝ) (hm : |u - m| ≤ ea) (hn : |v - n| ≤ ep) :
      |u * v - m * n| ≤ ea * |n| + ep * |m| + ea * ep := by
    rw [show u * v - m * n = (u - m) * n + (v - n) * m + (u - m) * (v - n) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
    · rw [abs_mul]
      exact mul_le_mul hm hn (abs_nonneg _) ((abs_nonneg _).trans hm)
  have h : |(a' * y' - b' * x') - (a * y - b * x)| ≤ budget := by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (prod _ _ _ _ ha hy) (prod _ _ _ _ hb hx)).trans_eq ?_)
    dsimp only [budget]
    ring
  refine ⟨h, fun gap hz => ?_⟩
  rw [hz, zero_sub, abs_neg] at h
  exact (not_le.mpr gap) h

end PulmonaryWindow

namespace ThermalWindow

/-- In uniform steps of length `dt` seconds, `u i` is transferred mL and
`θ i` is the simultaneous bulk temperature decrement (K). The balance uses
net heat crossing the section, with constant volumetric heat capacity `Cb`.
The indicator quotient is a weighted flow in L/min. Its difference from
time-mean flow uses population covariance over all steps, including zeros. -/
theorem weighted_flow_bias {n : ℕ} (u θ : ℕ → ℝ) {dt Cb H : ℝ}
    (hn : 0 < n) (hd : 0 < dt) (hc : 0 < Cb)
    (ht : ∀ i < n, 0 ≤ θ i) (hp : 0 < ∑ i ∈ Finset.range n, θ i)
    (balance : H = Cb * ∑ i ∈ Finset.range n, u i * θ i) :
    let s := Finset.range n
    let q (i : ℕ) := BeatWindow.rate (u i) dt
    let qbar := (∑ i ∈ s, q i) / n
    let tbar := (∑ i ∈ s, θ i) / n
    let cov := (∑ i ∈ s, (q i - qbar) * (θ i - tbar)) / n
    let est := 60 * H / (1000 * Cb * dt * ∑ i ∈ s, θ i)
    qbar = BeatWindow.rate (∑ i ∈ s, u i) (n * dt) ∧
      est = (∑ i ∈ s, q i * θ i) / (∑ i ∈ s, θ i) ∧
      est - qbar = cov / tbar ∧
      (est = qbar ↔ cov = 0) ∧
      ∀ lo hi : ℝ, (∀ i < n, q i ∈ Set.Icc lo hi) → est ∈ Set.Icc lo hi := by
  intro s q qbar tbar cov est
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have pos : 0 < ∑ i ∈ s, θ i := hp
  have pt : 0 < tbar := div_pos pos hn'
  have avg : qbar = BeatWindow.rate (∑ i ∈ s, u i) (n * dt) := by
    have eq := (BeatWindow.irregular hn (fun _ => dt) u (fun _ _ => hd)).2.2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at eq
    dsimp only [qbar, q, s]
    rw [eq]
    field_simp
  have hw : est = (∑ i ∈ s, q i * θ i) / (∑ i ∈ s, θ i) := by
    have mix : (∑ i ∈ s, q i * θ i) = 60 / (1000 * dt) * ∑ i ∈ s, u i * θ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [q, BeatWindow.rate]
      ring
    dsimp only [est]
    change H = Cb * ∑ i ∈ s, u i * θ i at balance
    rw [balance, mix]
    field_simp
  have center : (∑ i ∈ s, (q i - qbar)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : s.card = n := Finset.card_range n
    rw [hcard]
    dsimp only [qbar]
    rw [mul_div_cancel₀ _ hn'.ne', sub_self]
  have hcov : cov = (∑ i ∈ s, q i * θ i) / n - qbar * tbar := by
    dsimp only [cov, tbar]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, center, zero_mul, sub_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  have bias : est - qbar = cov / tbar := by
    rw [hw, hcov]
    dsimp only [tbar]
    field_simp
  refine ⟨avg, hw, bias, ?_, ?_⟩
  · rw [← sub_eq_zero, bias, div_eq_zero_iff]
    simp [pt.ne']
  · intro lo hi hq
    rw [hw, Set.mem_Icc, le_div_iff₀ pos, div_le_iff₀ pos, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_right
              (hq i (Finset.mem_range.mp h)).1 (ht i (Finset.mem_range.mp h)),
           Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_right
              (hq i (Finset.mem_range.mp h)).2 (ht i (Finset.mem_range.mp h))⟩

end ThermalWindow
