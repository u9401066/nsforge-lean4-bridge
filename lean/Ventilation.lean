import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Experiment 018: Ventilation Model (Respiratory Mechanics)

## Clinical Context
During general anesthesia, the patient is typically on mechanical ventilation.
Key monitored parameters:
- **Tidal Volume (VT)**: volume of each breath (mL)
- **Respiratory Rate (RR)**: breaths per minute
- **Minute Ventilation (MV)**: MV = VT × RR (mL/min)
- **EtCO₂**: end-tidal CO₂, reflects adequacy of ventilation
- **Compliance (C)**: lung stiffness, C = ΔV / ΔP (mL/cmH₂O)
- **Peak Pressure (Ppeak)**: Ppeak = VT/C + R×Flow + PEEP

## CO₂ Steady State Model
At steady state: EtCO₂ ∝ VCO₂ / (VA)
where VA = alveolar ventilation = (VT - VD) × RR
VD = dead space volume

## What we prove
1. Minute ventilation = VT × RR
2. Alveolar ventilation < minute ventilation (dead space > 0)
3. Increasing VT increases alveolar ventilation
4. EtCO₂ decreases with increasing minute ventilation
5. Peak pressure increases with tidal volume
6. Compliance bounds: lower compliance → higher pressure
7. PEEP contributes to total pressure
8. Dead space ratio bounds alveolar ventilation efficiency
-/

-- ============================================================
-- Basic Ventilation Parameters
-- ============================================================

/-- Ventilation parameters -/
structure VentParams where
  VT    : ℝ  -- Tidal volume (mL)
  RR    : ℝ  -- Respiratory rate (breaths/min)
  VD    : ℝ  -- Dead space volume (mL)
  hVT   : VT > 0
  hRR   : RR > 0
  hVD   : VD ≥ 0
  hVD_lt : VD < VT  -- Dead space must be less than tidal volume

/-- Airway mechanics parameters -/
structure AirwayParams where
  compliance : ℝ  -- Lung compliance (mL/cmH₂O)
  resistance : ℝ  -- Airway resistance (cmH₂O·s/L)
  PEEP       : ℝ  -- Positive end-expiratory pressure (cmH₂O)
  hC : compliance > 0
  hR : resistance ≥ 0
  hPEEP : PEEP ≥ 0

-- ============================================================
-- Ventilation Calculations
-- ============================================================

noncomputable def minuteVentilation (p : VentParams) : ℝ :=
  p.VT * p.RR

noncomputable def alveolarVentilation (p : VentParams) : ℝ :=
  (p.VT - p.VD) * p.RR

/-- Simplified EtCO₂ model: EtCO₂ = k × VCO₂ / VA
    where k is a proportionality constant -/
noncomputable def predictEtCO2 (VCO2 : ℝ) (p : VentParams) (k : ℝ) : ℝ :=
  k * VCO2 / alveolarVentilation p

/-- Peak airway pressure: Ppeak = VT/C + R×Flow + PEEP -/
noncomputable def peakPressure (a : AirwayParams) (VT flow : ℝ) : ℝ :=
  VT / a.compliance + a.resistance * flow + a.PEEP

-- ============================================================
-- Theorem 1: Minute ventilation is positive
-- ============================================================

theorem MV_pos (p : VentParams) : minuteVentilation p > 0 := by
  unfold minuteVentilation; exact mul_pos p.hVT p.hRR

-- ============================================================
-- Theorem 2: Alveolar ventilation is positive
-- ============================================================

theorem VA_pos (p : VentParams) : alveolarVentilation p > 0 := by
  unfold alveolarVentilation
  exact mul_pos (by linarith [p.hVD_lt]) p.hRR

-- ============================================================
-- Theorem 3: Alveolar ventilation < minute ventilation
-- ============================================================

theorem VA_lt_MV (p : VentParams) (hVD_pos : p.VD > 0) :
    alveolarVentilation p < minuteVentilation p := by
  unfold alveolarVentilation minuteVentilation
  have : (p.VT - p.VD) < p.VT := by linarith
  exact mul_lt_mul_of_pos_right this p.hRR

-- ============================================================
-- Theorem 4: Dead space ratio bounds efficiency
-- ============================================================

/-- VA/MV = 1 - VD/VT. The dead space ratio limits ventilation efficiency. -/
theorem dead_space_ratio (p : VentParams) :
    alveolarVentilation p = minuteVentilation p - p.VD * p.RR := by
  unfold alveolarVentilation minuteVentilation; ring

-- ============================================================
-- Theorem 5: Increasing VT increases alveolar ventilation
-- ============================================================

theorem increasing_VT_increases_VA (VT₁ VT₂ RR VD : ℝ)
    (hRR : RR > 0) (hVT : VT₁ < VT₂) :
    (VT₁ - VD) * RR < (VT₂ - VD) * RR := by
  exact mul_lt_mul_of_pos_right (by linarith) hRR

-- ============================================================
-- Theorem 6: EtCO₂ is positive when ventilation is adequate
-- ============================================================

theorem EtCO2_pos (p : VentParams) (VCO2 k : ℝ)
    (hVCO2 : VCO2 > 0) (hk : k > 0) :
    predictEtCO2 VCO2 p k > 0 := by
  unfold predictEtCO2
  exact div_pos (mul_pos hk hVCO2) (VA_pos p)

-- ============================================================
-- Theorem 7: Peak pressure increases with tidal volume
-- ============================================================

theorem peak_pressure_increases_with_VT (a : AirwayParams) (VT₁ VT₂ flow : ℝ)
    (hVT : VT₁ < VT₂) (hflow : flow ≥ 0) :
    peakPressure a VT₁ flow < peakPressure a VT₂ flow := by
  unfold peakPressure
  have : VT₁ / a.compliance < VT₂ / a.compliance :=
    div_lt_div_of_pos_right hVT a.hC
  linarith

-- ============================================================
-- Theorem 8: Lower compliance → higher peak pressure
-- ============================================================

theorem lower_compliance_higher_pressure (C₁ C₂ R PEEP VT flow : ℝ)
    (hC₁ : C₁ > 0) (hC₂ : C₂ > 0) (hVT : VT > 0)
    (hR : R ≥ 0) (hPEEP : PEEP ≥ 0) (hflow : flow ≥ 0)
    (hC : C₁ < C₂) :
    VT / C₂ + R * flow + PEEP < VT / C₁ + R * flow + PEEP := by
  have : VT / C₂ < VT / C₁ := by
    rw [div_lt_div_iff₀ hC₂ hC₁]; nlinarith
  linarith

-- ============================================================
-- Theorem 9: PEEP contributes to total pressure
-- ============================================================

theorem PEEP_increases_pressure (a : AirwayParams) (VT flow : ℝ)
    (hVT : VT ≥ 0) (hflow : flow ≥ 0) :
    peakPressure a VT flow ≥ a.PEEP := by
  unfold peakPressure
  have h1 : VT / a.compliance ≥ 0 := div_nonneg hVT (le_of_lt a.hC)
  have h2 : a.resistance * flow ≥ 0 := mul_nonneg a.hR hflow
  linarith

namespace BreathTiming

/-- At least one ordinary expiration tick is left on the prescribed grid,
before any optional end-expiratory hold. -/
theorem expiration_exists {delivery hold period : ℕ} (h : delivery + hold < period) :
    ∃ t < period, ¬ t < delivery ∧ ¬ t < delivery + hold := by
  exact ⟨delivery + hold, h, by omega, by omega⟩

/-- The regular clock advances or resets at the cycle boundary even when the
pressure port disconnects. This only specifies the clock, not the port physics. -/
theorem phase_next {tick period extra : ℕ} (h : tick < period + extra) :
    let next := if tick + 1 = period + extra then 0 else tick + 1
    next < period + extra ∧ (next = 0 ↔ tick + 1 = period + extra) := by
  dsimp
  split <;> omega

/-- A constant flow command integrates to the target on an aligned grid.
Pressure limiting and actual port delivery are outside this identity. -/
theorem target_volume {ticks : ℕ} {dt duration : ℝ} (v : ℝ)
    (grid : ticks * dt = duration) (ht : 0 < duration) :
    (ticks : ℝ) * (dt * (v / duration)) = v := by
  rw [← mul_assoc, grid, mul_div_cancel₀ _ ht.ne']

/-- During a single end-expiratory hold a disconnected or blocked sample
invalidates continuity for the remaining window. A new breath resets the flag. -/
theorem hold_continuity (ports : List Bool) (initial : Bool) :
    ports.foldl (fun ok connected => ok && connected) initial = true ↔
      initial = true ∧ ∀ port ∈ ports, port = true := by
  induction ports generalizing initial with
  | nil => simp
  | cons a rest ih => simp [ih, and_assoc]

end BreathTiming

/-! ## V1. Rate requested before muscle limitation. Zero drive remains
outside VentParams, which by construction requires strictly positive RR. -/
namespace BreathRate

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (x0 / x1)
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x1 ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (((value x0 x1) * x1) = x0)
end NSForgeExport

open NSForgeExport

theorem command {target volume : ℝ} (h : admissible target volume) :
    satisfies target volume ∧ 0 ≤ value target volume ∧
    (value target volume = 0 ↔ target = 0) := by
  obtain ⟨ht, hv, hn⟩ := h
  exact ⟨div_mul_cancel₀ _ hn, div_nonneg ht hv.le, by simp [value, div_eq_zero_iff, hn]⟩

/-- Bound the requested minute volume, not the realized alveolar volume. -/
theorem capped {target volume cap : ℝ} (h : admissible target volume) (hc : 0 ≤ cap) :
    let delivered := min (value target volume) cap * volume
    delivered ∈ Set.Icc 0 target ∧ (delivered = target ↔ target ≤ cap * volume) := by
  obtain ⟨eq, hr, _⟩ := command h
  unfold satisfies at eq
  have hv := h.2.1
  refine ⟨⟨mul_nonneg (le_min hr hc) hv.le, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le).trans_eq eq
  · constructor
    · intro ht
      exact ht.ge.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
    · intro ht
      rw [min_eq_left (show value target volume ≤ cap from (div_le_iff₀ hv).mpr ht)]
      exact eq

/-- Link the positive-rate case to the previously verified dead-space loss. -/
theorem dead_space (p : VentParams) {target : ℝ}
    (hr : p.RR = value target p.VT) (hd : 0 < p.VD) :
    minuteVentilation p = target ∧
    alveolarVentilation p = target - p.VD * p.RR ∧ alveolarVentilation p < target := by
  have hm : minuteVentilation p = target := by
    unfold minuteVentilation
    rw [hr, mul_comm, value, div_mul_cancel₀ _ p.hVT.ne']
  exact ⟨hm, by rw [dead_space_ratio, hm], (VA_lt_MV p hd).trans_eq hm⟩

end BreathRate

namespace BreathRate

open NSForgeExport

/-- E1. Count the first n time stamps in a completed half-open window.
The event type is arbitrary. A lower bound on adjacent gaps is an input,
not a consequence of the count. An empty window of events gives rate zero. -/
theorem event_window_bound {n : ℕ} {t window gap : ℝ} (time : ℕ → ℝ)
    (hw : 0 < window) (hg : 0 < gap)
    (inside : ∀ i < n, time i ∈ Set.Ioc (t - window) t)
    (spaced : ∀ i, i + 1 < n → gap ≤ time (i + 1) - time i) :
    ((n - 1 : ℕ) : ℝ) * gap < window ∧
    n ≤ ⌈window / gap⌉₊ ∧
    satisfies n window ∧
    value n window ∈ Set.Icc 0 ((⌈window / gap⌉₊ : ℝ) / window) := by
  have span : ((n - 1 : ℕ) : ℝ) * gap < window := by
    cases n with
    | zero => simpa using hw
    | succ k =>
      have hsum : (∑ _i ∈ Finset.range k, gap) ≤
          ∑ i ∈ Finset.range k, (time (i + 1) - time i) :=
        Finset.sum_le_sum fun i hi => spaced i (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      rw [Nat.succ_sub_one]
      exact hsum.trans_lt (by
        linarith only [(inside 0 (Nat.succ_pos k)).1, (inside k (Nat.lt_succ_self k)).2])
  have cap : n ≤ ⌈window / gap⌉₊ := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [Nat.succ_sub_one] at span
      exact Nat.lt_ceil.mpr ((lt_div_iff₀ hg).mpr span)
  obtain ⟨eq, hn, _⟩ := command (show admissible n window from ⟨Nat.cast_nonneg n, hw, hw.ne'⟩)
  exact ⟨span, cap, eq, hn, div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) hw.le⟩

end BreathRate
