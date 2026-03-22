import Mathlib.Tactic

/-!
# Experiment 020: Fluid Kinetics (Volume Kinetics)

Formal verification of perioperative fluid management.
Based on Svensén & Hahn's volume kinetics model — the "pharmacokinetics of fluids."

## Clinical Context
- IV fluids expand plasma volume → dilute drug concentrations
- Crystalloid (Ringer's) distributes to interstitial space (t½ ~ 20-30 min)
- Colloid (albumin) stays intravascular longer (t½ ~ 3-5 hours)
- Goal: maintain adequate circulating volume without overload

## Key Model (2-volume fluid kinetics)
  dV₁/dt = R_inf - CL₀ - CL₁₀×(V₁ - V₁₀)/V₁₀ - k₁₂×(V₁ - V₁₀) + k₂₁×(V₂ - V₂₀)
  dV₂/dt = k₁₂×(V₁ - V₁₀) - k₂₁×(V₂ - V₂₀)

  where V₁₀, V₂₀ = baseline volumes; expansion = V - V₀

## Drug Interaction
  C_diluted = Drug_amount / V₁  (hemodilution)
  As V₁ ↑, drug concentration ↓ → reduced effect
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Parameters for 2-volume fluid kinetics -/
structure FluidParams where
  V₁₀ : ℝ      -- Baseline central volume (mL), ~ 3500
  V₂₀ : ℝ      -- Baseline peripheral volume (mL), ~ 6500
  CL₀ : ℝ      -- Basal fluid loss (mL/min), urine + insensible
  CL₁₀ : ℝ     -- Volume-dependent elimination rate
  k₁₂ : ℝ      -- Central → peripheral distribution
  k₂₁ : ℝ      -- Peripheral → central redistribution
  hV₁₀ : V₁₀ > 0
  hV₂₀ : V₂₀ > 0
  hCL₀ : CL₀ ≥ 0
  hCL₁₀ : CL₁₀ ≥ 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0

/-- Volume expansion of central compartment -/
noncomputable def centralExpansion (V₁ V₁₀ : ℝ) : ℝ := (V₁ - V₁₀) / V₁₀

/-- Hemodilution factor: how much drug concentration is reduced -/
noncomputable def dilutionFactor (V₁ V₁₀ : ℝ) : ℝ := V₁₀ / V₁

/-- Drug concentration after hemodilution -/
noncomputable def dilutedConc (amount V₁ : ℝ) : ℝ := amount / V₁

-- ============================================================
-- Theorem 1: No expansion at baseline
-- ============================================================

theorem no_expansion_at_baseline (V₁₀ : ℝ) (hV : V₁₀ > 0) :
    centralExpansion V₁₀ V₁₀ = 0 := by
  unfold centralExpansion
  simp [sub_self, zero_div]

-- ============================================================
-- Theorem 2: Expansion is positive when volume above baseline
-- ============================================================

theorem expansion_positive (V₁ V₁₀ : ℝ) (hV₁₀ : V₁₀ > 0) (hV₁ : V₁ > V₁₀) :
    centralExpansion V₁ V₁₀ > 0 := by
  unfold centralExpansion
  exact div_pos (by linarith) hV₁₀

-- ============================================================
-- Theorem 3: Dilution factor ≤ 1 when volume expanded
-- ============================================================

theorem dilution_factor_le_one (V₁ V₁₀ : ℝ) (hV₁₀ : V₁₀ > 0) (hV₁ : V₁ ≥ V₁₀) :
    dilutionFactor V₁ V₁₀ ≤ 1 := by
  unfold dilutionFactor
  rw [div_le_one (by linarith : V₁ > 0)]
  linarith

-- ============================================================
-- Theorem 4: Dilution factor = 1 at baseline
-- ============================================================

theorem dilution_at_baseline (V₁₀ : ℝ) (hV : V₁₀ > 0) :
    dilutionFactor V₁₀ V₁₀ = 1 := by
  unfold dilutionFactor
  exact div_self (ne_of_gt hV)

-- ============================================================
-- Theorem 5: Hemodilution reduces drug concentration
-- ============================================================

theorem hemodilution_reduces_conc (amount V₁_old V₁_new : ℝ)
    (hA : amount > 0) (hV_old : V₁_old > 0) (hV_new : V₁_new > V₁_old) :
    dilutedConc amount V₁_new < dilutedConc amount V₁_old := by
  unfold dilutedConc
  exact div_lt_div_of_pos_left hA (by linarith) hV_new

-- ============================================================
-- Theorem 6: Diluted concentration is always positive
-- ============================================================

theorem diluted_conc_pos (amount V₁ : ℝ) (hA : amount > 0) (hV : V₁ > 0) :
    dilutedConc amount V₁ > 0 := by
  unfold dilutedConc
  exact div_pos hA hV

-- ============================================================
-- Theorem 7: Conservation — dilution × expansion preserves mass
-- ============================================================

theorem dilution_expansion_identity (amount V₁ : ℝ) (hV : V₁ > 0) :
    dilutedConc amount V₁ * V₁ = amount := by
  unfold dilutedConc
  exact div_mul_cancel₀ amount (ne_of_gt hV)

-- ============================================================
-- Theorem 8: More fluid → more dilution (monotonicity)
-- ============================================================

theorem more_fluid_more_dilution (V₁ V₂ V₁₀ : ℝ)
    (hV₁₀ : V₁₀ > 0) (hV₁ : V₁ > V₁₀) (hV₂ : V₂ > V₁) :
    dilutionFactor V₂ V₁₀ < dilutionFactor V₁ V₁₀ := by
  unfold dilutionFactor
  exact div_lt_div_of_pos_left hV₁₀ (by linarith) hV₂

-- ============================================================
-- Theorem 9: Volume expansion is additive with sequential boluses
-- ============================================================

theorem expansion_additive (V₁₀ bolus₁ bolus₂ : ℝ) (hV : V₁₀ > 0)
    (hb₁ : bolus₁ ≥ 0) (hb₂ : bolus₂ ≥ 0) :
    centralExpansion (V₁₀ + bolus₁ + bolus₂) V₁₀ =
    centralExpansion (V₁₀ + bolus₁) V₁₀ + centralExpansion (V₁₀ + bolus₂) V₁₀ := by
  unfold centralExpansion
  field_simp
  ring

-- ============================================================
-- Theorem 10: Dilution factor is always positive (volume > 0)
-- ============================================================

theorem dilution_factor_pos (V₁ V₁₀ : ℝ) (hV₁₀ : V₁₀ > 0) (hV₁ : V₁ > 0) :
    dilutionFactor V₁ V₁₀ > 0 := by
  unfold dilutionFactor
  exact div_pos hV₁₀ hV₁
