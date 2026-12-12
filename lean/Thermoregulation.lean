import Mathlib.Tactic

/-!
# Experiment 045: Thermoregulation & Shivering Threshold

Formal verification of anesthesia-induced thermoregulatory impairment.

## Clinical Context
- Normal thermoregulatory thresholds: vasoconstriction ~36.5°C, shivering ~35.5°C
- Anesthesia widens the interthreshold range (no response zone)
- Propofol/volatiles lower vasoconstriction threshold by ~1°C per MAC/Ce
- Meperidine uniquely lowers shivering threshold (anti-shivering effect)
- Phase 1 redistribution: core temp drops 1-1.5°C in first hour
- Phase 2: linear decline from heat loss > production
- Phase 3: plateau when vasoconstriction kicks in
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Vasoconstriction threshold under anesthesia -/
noncomputable def vasoconstrictionThreshold (baseline anestheticEffect : ℝ) : ℝ :=
  baseline - anestheticEffect

/-- Shivering threshold under anesthesia -/
noncomputable def shiveringThreshold (baseline anestheticEffect meperidineEffect : ℝ) : ℝ :=
  baseline - anestheticEffect - meperidineEffect

/-- Interthreshold range: zone where no thermoregulatory response occurs -/
noncomputable def interthresholdRange (vasoThresh shivThresh : ℝ) : ℝ :=
  vasoThresh - shivThresh

/-- Redistribution heat loss in first hour -/
noncomputable def redistributionDrop (coreTemp peripheralTemp mixFraction : ℝ) : ℝ :=
  mixFraction * (coreTemp - peripheralTemp)

/-- Heat balance: positive = gaining heat -/
noncomputable def heatBalance (production loss : ℝ) : ℝ :=
  production - loss

-- ============================================================
-- Theorem 1: Anesthesia lowers vasoconstriction threshold
-- ============================================================

theorem anesthesia_lowers_vaso (baseline effect : ℝ) (hE : effect > 0) :
    vasoconstrictionThreshold baseline effect < baseline := by
  unfold vasoconstrictionThreshold; linarith

-- ============================================================
-- Theorem 2: Deeper anesthesia → lower threshold
-- ============================================================

theorem deeper_anesthesia_lower_vaso (baseline e₁ e₂ : ℝ) (h : e₁ < e₂) :
    vasoconstrictionThreshold baseline e₂ < vasoconstrictionThreshold baseline e₁ := by
  unfold vasoconstrictionThreshold; linarith

-- ============================================================
-- Theorem 3: Anesthesia widens interthreshold range
-- ============================================================

theorem anesthesia_widens_range (vasoBase shivBase anEffect mepEffect : ℝ)
    (hA : anEffect > 0) (hM : mepEffect ≥ 0) :
    interthresholdRange (vasoconstrictionThreshold vasoBase anEffect)
                        (shiveringThreshold shivBase anEffect mepEffect) ≥
    interthresholdRange vasoBase shivBase := by
  unfold interthresholdRange vasoconstrictionThreshold shiveringThreshold
  linarith

-- ============================================================
-- Theorem 4: Meperidine lowers shivering threshold further
-- ============================================================

theorem meperidine_antishiver (baseline anEffect mep₁ mep₂ : ℝ) (h : mep₁ < mep₂) :
    shiveringThreshold baseline anEffect mep₂ <
    shiveringThreshold baseline anEffect mep₁ := by
  unfold shiveringThreshold; linarith

-- ============================================================
-- Theorem 5: Redistribution drop proportional to gradient
-- ============================================================

theorem larger_gradient_larger_drop (core periph₁ periph₂ α : ℝ)
    (hα : α > 0) (h : periph₁ < periph₂) :
    redistributionDrop core periph₂ α < redistributionDrop core periph₁ α := by
  unfold redistributionDrop; nlinarith

-- ============================================================
-- Theorem 6: No gradient → no redistribution
-- ============================================================

theorem no_gradient_no_drop (T α : ℝ) :
    redistributionDrop T T α = 0 := by
  unfold redistributionDrop; ring

-- ============================================================
-- Theorem 7: Positive heat balance → warming
-- ============================================================

theorem positive_balance_warming (prod loss : ℝ) (h : prod > loss) :
    heatBalance prod loss > 0 := by
  unfold heatBalance; linarith

-- ============================================================
-- Theorem 8: Vasoconstriction threshold > shivering threshold
-- ============================================================

theorem vaso_above_shiver (vasoBase shivBase anEffect mepEffect : ℝ)
    (hBase : vasoBase > shivBase) (hMep : mepEffect ≥ 0) :
    vasoconstrictionThreshold vasoBase anEffect >
    shiveringThreshold shivBase anEffect mepEffect := by
  unfold vasoconstrictionThreshold shiveringThreshold; linarith

-- ============================================================
-- Theorem 9: Interthreshold range is nonneg when vaso > shiver
-- ============================================================

theorem range_nonneg (vT sT : ℝ) (h : vT ≥ sT) :
    interthresholdRange vT sT ≥ 0 := by
  unfold interthresholdRange; linarith

-- ============================================================
-- Theorem 10: Heat loss exceeding production causes cooling
-- ============================================================

theorem excess_loss_cooling (prod loss : ℝ) (h : loss > prod) :
    heatBalance prod loss < 0 := by
  unfold heatBalance; linarith

namespace HeatLedger

/-- Both internal transfers disappear from the two-store energy total. -/
theorem balance (core skin coreIn skinIn exchange muscle : ℝ) :
    (core + (coreIn - muscle - exchange)) + (skin + (skinIn + muscle + exchange)) =
    core + skin + (coreIn + skinIn) := by
  ring

/-- Total heat alone cannot recover the core-to-skin transfer. -/
theorem hidden_exchange (core skin : ℝ) {shift : ℝ} (h : shift ≠ 0) :
    (core - shift) + (skin + shift) = core + skin ∧ core - shift ≠ core := by
  constructor
  · ring
  · exact fun eq => h (by linarith)

/-- Clamped shivering cannot subtract from baseline demand or exceed its increment. -/
theorem shiver_bounds (base drive : ℝ) {extra : ℝ} (h : 0 ≤ extra) :
    base + extra * min 1 (max 0 drive) ∈ Set.Icc base (base + extra) := by
  have lo : 0 ≤ min 1 (max 0 drive) := le_min zero_le_one (le_max_left _ _)
  exact ⟨le_add_of_nonneg_right (mul_nonneg h lo),
    add_le_add_right (mul_le_of_le_one_right h (min_le_left _ _)) _⟩

end HeatLedger
