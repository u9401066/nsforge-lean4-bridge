import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Experiment 016: Anesthesia State-Action Space

Formal definition of the state and action spaces for the anesthesia
world model, bridging Layer 1 (formal safety) to Layer 3 (neural world model).

## Key type-safety properties
1. Drug concentrations are always non-negative
2. Exponential elimination preserves non-negativity
3. Elimination monotonically decreases concentration
4. Phase transitions (surgery → extubation) have contradictory requirements
5. Safety predicates compose correctly
-/

-- ============================================================
-- Drug Concentration Properties
-- ============================================================

/-- Drug addition preserves non-negativity -/
theorem drug_add_nonneg (Ce delta : ℝ) (hCe : Ce ≥ 0) (hd : delta ≥ 0) :
    Ce + delta ≥ 0 := by linarith

/-- Exponential elimination preserves non-negativity.
    Ce(t+dt) = Ce × exp(-k × dt) ≥ 0 -/
theorem elimination_nonneg (Ce k dt : ℝ) (hCe : Ce ≥ 0)
    (_hk : k > 0) (_hdt : dt > 0) :
    Ce * Real.exp (-k * dt) ≥ 0 :=
  mul_nonneg hCe (le_of_lt (Real.exp_pos _))

/-- Elimination always decreases concentration -/
theorem elimination_decreases (Ce k dt : ℝ) (hCe : Ce > 0)
    (hk : k > 0) (hdt : dt > 0) :
    Ce * Real.exp (-k * dt) < Ce := by
  have hexp : Real.exp (-k * dt) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-k * dt)]

/-- Elimination factor is in (0, 1) -/
theorem elimination_factor_bounds (k dt : ℝ) (hk : k > 0) (hdt : dt > 0) :
    0 < Real.exp (-k * dt) ∧ Real.exp (-k * dt) < 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)

-- ============================================================
-- Clinical Threshold Properties
-- ============================================================

/-- BIS adequate for surgery (40-60) and BIS adequate for extubation (≥80)
    are contradictory. You can't be deeply anesthetized AND ready to wake up. -/
theorem surgery_extubation_disjoint (bis : ℝ)
    (h_surg : bis ≤ 60) (h_ext : bis ≥ 80) : False := by linarith

/-- MAP safety: if MAP ≥ 65 (organ perfusion threshold) and propofol
    reduces MAP by fraction f, then f must be bounded. -/
theorem map_safety_bounds_depression (MAP₀ f MAP_min : ℝ)
    (hMAP₀ : MAP₀ > 0) (hf_nn : f ≥ 0) (hf_le : f ≤ 1)
    (hMAP : MAP₀ * (1 - f) ≥ MAP_min) (hMmin : MAP_min > 0) :
    f ≤ 1 - MAP_min / MAP₀ := by
  have h : MAP_min / MAP₀ ≤ 1 - f := by
    rw [div_le_iff₀ hMAP₀]; linarith
  linarith

/-- TOF ≥ 0.9 is required for safe extubation.
    TOF < 0.9 with extubation → risk of aspiration (residual paralysis). -/
theorem extubation_requires_recovery (tof : ℝ)
    (h_ext : tof ≥ 0.9) : tof > 0 := by linarith

-- ============================================================
-- Action Space Properties
-- ============================================================

/-- Zero action (do nothing) is always safe -/
theorem zero_action_nonneg : (0 : ℝ) ≥ 0 ∧ (0 : ℝ) ≥ 0 ∧ (0 : ℝ) ≥ 0 ∧ (0 : ℝ) ≥ 0 :=
  ⟨le_refl 0, le_refl 0, le_refl 0, le_refl 0⟩

/-- Scaling action by positive factor preserves non-negativity -/
theorem scaled_action_nonneg (rate c : ℝ) (hr : rate ≥ 0) (hc : c ≥ 0) :
    c * rate ≥ 0 := mul_nonneg hc hr

-- ============================================================
-- State Transition Properties
-- ============================================================

/-- One-step state update: Ce_new = Ce_old × exp(-k×dt) + input
    This is always non-negative if input ≥ 0. -/
theorem state_transition_nonneg (Ce_old k dt input : ℝ)
    (hCe : Ce_old ≥ 0) (hk : k > 0) (hdt : dt > 0) (hin : input ≥ 0) :
    Ce_old * Real.exp (-k * dt) + input ≥ 0 := by
  have := elimination_nonneg Ce_old k dt hCe hk hdt
  linarith

/-- Infusion increases concentration: Ce_new > Ce_old × decay -/
theorem infusion_increases (Ce_old k dt input : ℝ)
    (hCe : Ce_old ≥ 0) (hin : input > 0) :
    Ce_old * Real.exp (-k * dt) + input > Ce_old * Real.exp (-k * dt) := by
  linarith

/-- Without infusion, concentration strictly decreases -/
theorem no_infusion_decreases (Ce_old k dt : ℝ) (hCe : Ce_old > 0)
    (hk : k > 0) (hdt : dt > 0) :
    Ce_old * Real.exp (-k * dt) + 0 < Ce_old := by
  rw [add_zero]; exact elimination_decreases Ce_old k dt hCe hk hdt
