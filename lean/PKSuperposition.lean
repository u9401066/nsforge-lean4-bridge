/-
  PKSuperposition.lean — Superposition Principle for Linear PK Systems

  The superposition principle states that in a linear pharmacokinetic system,
  the response to combined inputs equals the sum of individual responses.
  This is fundamental to multi-dose PK predictions, TCI algorithms,
  and the conceptualization of infusion as a limit of micro-boluses.

  Distinct from Convolution.lean (which covers bolus-level decay properties),
  this module focuses on system-level linearity with explicit Vd modeling,
  time-shifting, multi-route additivity, and infusion approximation.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions: Linear One-Compartment PK System
-- ============================================================

/-- Plasma concentration in a linear one-compartment model:
    C(D, t) = (D / Vd) · e^{-kt}
    where Vd = volume of distribution, k = elimination rate constant. -/
noncomputable def pkConc (Vd k D t : ℝ) : ℝ :=
  (D / Vd) * exp (-k * t)

/-- Time-shifted response: dose D administered at time τ, observed at time t.
    Models the contribution of a single dose in a multi-dose regimen. -/
noncomputable def pkShifted (Vd k D τ t : ℝ) : ℝ :=
  pkConc Vd k D (t - τ)

-- ============================================================
-- Theorem 1: Dose Proportionality (Homogeneity)
-- Scaling the dose by factor c scales the concentration by c.
-- This is THE defining property of a linear PK system.
-- ============================================================

theorem pk_dose_proportional (Vd k D t c : ℝ) :
    pkConc Vd k (c * D) t = c * pkConc Vd k D t := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 2: Dose Additivity (Superposition Principle)
-- The combined response to two simultaneous doses equals
-- the sum of individual responses.
-- ============================================================

theorem pk_dose_additive (Vd k D₁ D₂ t : ℝ) :
    pkConc Vd k (D₁ + D₂) t = pkConc Vd k D₁ t + pkConc Vd k D₂ t := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 3: Double Dose = Double Concentration
-- A direct clinical corollary: doubling the dose exactly
-- doubles the plasma concentration at every time point.
-- ============================================================

theorem pk_double_dose (Vd k D t : ℝ) :
    pkConc Vd k (2 * D) t = 2 * pkConc Vd k D t :=
  pk_dose_proportional Vd k D t 2

-- ============================================================
-- Theorem 4: Zero Dose = Zero Concentration
-- The trivial but necessary base case for induction arguments.
-- ============================================================

theorem pk_zero_dose (Vd k t : ℝ) :
    pkConc Vd k 0 t = 0 := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 5: Time-Shift Invariance
-- The shape of the response curve depends only on elapsed time
-- since dosing, not on the absolute clock time. This is the
-- time-invariance property of LTI (Linear Time-Invariant) systems.
-- ============================================================

theorem pk_time_shift_invariance (Vd k D τ₁ τ₂ t₁ t₂ : ℝ)
    (h : t₁ - τ₁ = t₂ - τ₂) :
    pkShifted Vd k D τ₁ t₁ = pkShifted Vd k D τ₂ t₂ := by
  unfold pkShifted pkConc; rw [h]

-- ============================================================
-- Theorem 6: Shifted Response Preserves Additivity
-- Dose additivity holds regardless of when the dose is given.
-- ============================================================

theorem pk_shifted_additive (Vd k D₁ D₂ τ t : ℝ) :
    pkShifted Vd k (D₁ + D₂) τ t =
    pkShifted Vd k D₁ τ t + pkShifted Vd k D₂ τ t := by
  unfold pkShifted; exact pk_dose_additive Vd k D₁ D₂ (t - τ)

-- ============================================================
-- Theorem 7: Multi-Route Additivity
-- IV dose plus bioavailable oral dose: the total concentration
-- is the sum from each route. Models combined IV + PO regimens.
-- ============================================================

theorem pk_multi_route (Vd k D_iv D_oral F t : ℝ) :
    pkConc Vd k D_iv t + pkConc Vd k (F * D_oral) t =
    pkConc Vd k (D_iv + F * D_oral) t := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 8: Concentration Ratio Equals Dose Ratio
-- At any time point, the ratio of concentrations from two
-- different doses equals the ratio of those doses.
-- Stated in cross-multiplied form to avoid division by zero.
-- ============================================================

theorem pk_conc_dose_ratio (Vd k D₁ D₂ t : ℝ) :
    pkConc Vd k D₁ t * D₂ = pkConc Vd k D₂ t * D₁ := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 9: Superposition Cancellation
-- A dose and its negative cancel perfectly — the algebraic
-- foundation for modeling drug removal or antagonism.
-- ============================================================

theorem pk_superposition_cancel (Vd k D t : ℝ) :
    pkConc Vd k D t + pkConc Vd k (-D) t = 0 := by
  unfold pkConc; ring

-- ============================================================
-- Theorem 10: Infusion as Micro-Bolus Pair
-- Two consecutive micro-boluses of size R·Δt at times τ and
-- τ+Δt sum to give a combined response. This is the building
-- block for the infusion = ∫ micro-boluses conceptualization.
-- ============================================================

theorem pk_micro_bolus_pair (Vd k R Δt τ t : ℝ) :
    pkShifted Vd k (R * Δt) τ t + pkShifted Vd k (R * Δt) (τ + Δt) t =
    (R * Δt / Vd) * (exp (-k * (t - τ)) + exp (-k * (t - (τ + Δt)))) := by
  unfold pkShifted pkConc; ring

-- ============================================================
-- Theorem 11: Shifted Proportionality
-- Dose proportionality is preserved under time-shifting.
-- ============================================================

theorem pk_shifted_proportional (Vd k D τ t c : ℝ) :
    pkShifted Vd k (c * D) τ t = c * pkShifted Vd k D τ t := by
  unfold pkShifted; exact pk_dose_proportional Vd k D (t - τ) c

-- ============================================================
-- Theorem 12: Triple Dose Decomposition
-- Three simultaneous doses decompose into three independent
-- concentration contributions — full superposition for N=3.
-- ============================================================

theorem pk_triple_superposition (Vd k D₁ D₂ D₃ t : ℝ) :
    pkConc Vd k (D₁ + D₂ + D₃) t =
    pkConc Vd k D₁ t + pkConc Vd k D₂ t + pkConc Vd k D₃ t := by
  unfold pkConc; ring
