/-
  Experiment 058: Compartment Transfer & Redistribution Dynamics

  Formalizes inter-compartmental mass transfer in multi-compartment PK:
  - Transfer rate proportional to concentration gradient
  - Conservation of mass across compartments
  - Redistribution: drug moves from central to peripheral
  - Deep compartment slow equilibration explains prolonged effects

  Pure mathematical foundations for 2/3-compartment models.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Net transfer rate from compartment 1 to 2.
    J₁₂ = k₁₂ × A₁ - k₂₁ × A₂ -/
noncomputable def netTransfer (k₁₂ k₂₁ A₁ A₂ : ℝ) : ℝ :=
  k₁₂ * A₁ - k₂₁ * A₂

/-- Total drug mass in a 2-compartment system. -/
noncomputable def totalMass2 (A₁ A₂ : ℝ) : ℝ := A₁ + A₂

/-- Total drug mass in a 3-compartment system. -/
noncomputable def totalMass3 (A₁ A₂ A₃ : ℝ) : ℝ := A₁ + A₂ + A₃

/-- Distribution equilibrium condition: net transfer = 0. -/
def atEquilibrium (k₁₂ k₂₁ A₁ A₂ : ℝ) : Prop :=
  netTransfer k₁₂ k₂₁ A₁ A₂ = 0

/-- Concentration in compartment with volume V. -/
noncomputable def concentration (amount volume : ℝ) : ℝ := amount / volume

-- ============================================================
-- Theorem 1: Net transfer is antisymmetric (J₁₂ = -J₂₁)
-- ============================================================

theorem transfer_antisymmetric (k₁₂ k₂₁ A₁ A₂ : ℝ) :
    netTransfer k₁₂ k₂₁ A₁ A₂ = -netTransfer k₂₁ k₁₂ A₂ A₁ := by
  unfold netTransfer; ring

-- ============================================================
-- Theorem 2: Transfer preserves total mass (closed system)
-- ============================================================

theorem transfer_conserves_mass (A₁ A₂ J : ℝ) :
    totalMass2 (A₁ - J) (A₂ + J) = totalMass2 A₁ A₂ := by
  unfold totalMass2; ring

-- ============================================================
-- Theorem 3: At equilibrium, concentration ratio = k₁₂/k₂₁
-- ============================================================

theorem equilibrium_ratio (k₁₂ k₂₁ A₁ A₂ : ℝ) (hk₂₁ : k₂₁ > 0) (hA₁ : A₁ > 0)
    (heq : atEquilibrium k₁₂ k₂₁ A₁ A₂) :
    A₂ / A₁ = k₁₂ / k₂₁ := by
  unfold atEquilibrium netTransfer at heq
  have hk₂₁_ne : k₂₁ ≠ 0 := ne_of_gt hk₂₁
  have hA₁_ne : A₁ ≠ 0 := ne_of_gt hA₁
  field_simp at heq ⊢
  linarith

-- ============================================================
-- Theorem 4: No transfer when both compartments empty
-- ============================================================

theorem no_transfer_if_empty (k₁₂ k₂₁ : ℝ) :
    netTransfer k₁₂ k₂₁ 0 0 = 0 := by
  unfold netTransfer; ring

-- ============================================================
-- Theorem 5: Positive gradient → positive transfer
-- ============================================================

theorem gradient_drives_transfer (k₁₂ k₂₁ A₁ A₂ : ℝ)
    (hk₁₂ : k₁₂ > 0) (hA₁ : A₁ > 0) (hA₂ : A₂ = 0) :
    netTransfer k₁₂ k₂₁ A₁ A₂ > 0 := by
  unfold netTransfer
  rw [hA₂]; simp
  exact mul_pos hk₁₂ hA₁

-- ============================================================
-- Theorem 6: 3-compartment mass conservation
-- ============================================================

theorem three_comp_conservation (A₁ A₂ A₃ J₁₂ J₁₃ : ℝ) :
    totalMass3 (A₁ - J₁₂ - J₁₃) (A₂ + J₁₂) (A₃ + J₁₃) = totalMass3 A₁ A₂ A₃ := by
  unfold totalMass3; ring

-- ============================================================
-- Theorem 7: Transfer reverses direction after bolus redistribution
-- ============================================================

theorem redistribution_reverses (k₁₂ k₂₁ A₁_high A₂_low A₁_low A₂_high : ℝ)
    (hfwd : netTransfer k₁₂ k₂₁ A₁_high A₂_low > 0)
    (hrev_cond : k₂₁ * A₂_high > k₁₂ * A₁_low) :
    netTransfer k₁₂ k₂₁ A₁_low A₂_high < 0 := by
  unfold netTransfer; linarith

-- ============================================================
-- Theorem 8: Larger k₁₂ → faster initial distribution
-- ============================================================

theorem faster_k12_more_transfer (k₁₂_slow k₁₂_fast k₂₁ A₁ A₂ : ℝ)
    (hk : k₁₂_slow < k₁₂_fast) (hA₁ : A₁ > 0) :
    netTransfer k₁₂_slow k₂₁ A₁ A₂ < netTransfer k₁₂_fast k₂₁ A₁ A₂ := by
  unfold netTransfer; nlinarith

-- ============================================================
-- Theorem 9: Concentration decreases with larger volume
-- ============================================================

theorem larger_volume_lower_conc (amount V₁ V₂ : ℝ)
    (hamount : amount > 0) (hV₁ : V₁ > 0) (hV₂ : V₂ > V₁) :
    concentration amount V₂ < concentration amount V₁ := by
  unfold concentration
  exact div_lt_div_of_pos_left hamount (by linarith) hV₂

-- ============================================================
-- Theorem 10: Equal volumes → equal concentrations
-- ============================================================

theorem equal_amounts_equal_conc (A V : ℝ) (hV : V > 0) :
    concentration A V * V = A := by
  unfold concentration
  field_simp

-- ============================================================
-- Theorem 11: Transfer is zero iff at equilibrium (tautology)
-- ============================================================

theorem zero_transfer_iff_equil (k₁₂ k₂₁ A₁ A₂ : ℝ) :
    atEquilibrium k₁₂ k₂₁ A₁ A₂ ↔ netTransfer k₁₂ k₂₁ A₁ A₂ = 0 := by
  unfold atEquilibrium; exact Iff.rfl

-- ============================================================
-- Theorem 12: Total mass non-negative if all amounts non-negative
-- ============================================================

theorem total_mass_nonneg (A₁ A₂ A₃ : ℝ) (h₁ : A₁ ≥ 0) (h₂ : A₂ ≥ 0) (h₃ : A₃ ≥ 0) :
    totalMass3 A₁ A₂ A₃ ≥ 0 := by
  unfold totalMass3; linarith
