/-
  Experiment 138: Transit Compartment Absorption — Matsuda-Hill Model

  Formalizes the Matsuda-Hill transit compartment model for oral drug absorption:
  - Mean Transit Time (MTT) and number of transit compartments (N)
  - Weibull transit time distribution
  - Zero-order and first-order oral input
  - Conservation of mass: cumulative absorption = Dose - transit amount

  Pure mathematical formalization — no clinical judgment.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Real Finset

-- ============================================================
-- §1. Core Transit Parameters
-- ============================================================

/-- Transit rate constant ktr = (N+1) / MTT. -/
noncomputable def transitRate (N : ℕ) (MTT : ℝ) : ℝ :=
  (N + 1 : ℝ) / MTT

/-- Mean Transit Time: MTT = (N+1) / ktr. -/
noncomputable def meanTransitTime (N : ℕ) (ktr : ℝ) : ℝ :=
  (N + 1 : ℝ) / ktr

/-- Zero-order oral input rate.
    Dose/Duration for t ≤ Duration, else 0. -/
noncomputable def zeroOrderInput (Dose Duration t : ℝ) : ℝ :=
  if t ≤ Duration then Dose / Duration else 0

/-- First-order oral input rate. ka = absorption rate constant. -/
noncomputable def firstOrderInput (A0 ka : ℝ) : ℝ := ka * A0

/-- Weibull CDF for transit time: CDF = 1 − exp(−(t/L)^beta). -/
noncomputable def weibullCDF (t beta L : ℝ) : ℝ :=
  1 - exp (- (t / L) ^ beta)

/-- Weibull hazard (instantaneous rate): h(t) = (beta/L)·(t/L)^(beta-1). -/
noncomputable def weibullHazard (t beta L : ℝ) : ℝ :=
  (beta / L) * (t / L) ^ (beta - 1)

/-- Amount in j-th compartment at time t.
    A_j(t) = D · (ktr·t)^j / j! · exp(-ktr·t) -/
noncomputable def compartmentAmount (D ktr t : ℝ) (j : ℕ) : ℝ :=
  D * (ktr * t) ^ j / (Nat.factorial j : ℝ) * exp (-ktr * t)

/-- Total amount in transit at time t (sum over all compartments j=0..N). -/
noncomputable def totalInTransit (D ktr t : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range (N + 1), compartmentAmount D ktr t j

/-- Cumulative systemic absorption = Dose - amount still in transit. -/
noncomputable def cumulativeAbsorption (D ktr t : ℝ) (N : ℕ) : ℝ :=
  D - totalInTransit D ktr t N

/-- Absorption fraction = 1 - exp(-ktr*t). -/
noncomputable def absorptionFraction (D ktr t : ℝ) : ℝ :=
  1 - exp (-ktr * t)

-- ============================================================
-- §2. Definitions — rfl theorems
-- ============================================================

theorem transit_rate_def (N : ℕ) (MTT : ℝ) :
    transitRate N MTT = (N + 1 : ℝ) / MTT := rfl

theorem mean_transit_time_def (N : ℕ) (ktr : ℝ) :
    meanTransitTime N ktr = (N + 1 : ℝ) / ktr := rfl

theorem mtt_ktr_reciprocal (N : ℕ) (ktr : ℝ) (hktr : ktr ≠ 0) :
    transitRate N (meanTransitTime N ktr) = ktr := by
  unfold transitRate meanTransitTime; field_simp

theorem ktr_mtt_reciprocal (N : ℕ) (MTT : ℝ) (hMTT : MTT ≠ 0) :
    meanTransitTime N (transitRate N MTT) = MTT := by
  unfold transitRate meanTransitTime; field_simp

theorem zero_order_input_def (Dose Duration t : ℝ) :
    zeroOrderInput Dose Duration t = if t ≤ Duration then Dose / Duration else 0 := rfl

theorem first_order_input_def (A0 ka : ℝ) :
    firstOrderInput A0 ka = ka * A0 := rfl

theorem weibull_cdf_def (t beta L : ℝ) :
    weibullCDF t beta L = 1 - exp (- (t / L) ^ beta) := rfl

theorem weibull_hazard_def (t beta L : ℝ) :
    weibullHazard t beta L = (beta / L) * (t / L) ^ (beta - 1) := rfl

theorem compartment_amount_def (D ktr t : ℝ) (j : ℕ) :
    compartmentAmount D ktr t j = D * (ktr * t) ^ j / (Nat.factorial j : ℝ) * exp (-ktr * t) := rfl

theorem total_in_transit_def (D ktr t : ℝ) (N : ℕ) :
    totalInTransit D ktr t N = ∑ j ∈ range (N + 1), compartmentAmount D ktr t j := rfl

theorem cumulative_absorption_def (D ktr t : ℝ) (N : ℕ) :
    cumulativeAbsorption D ktr t N = D - totalInTransit D ktr t N := rfl

theorem absorption_fraction_def (D ktr t : ℝ) :
    absorptionFraction D ktr t = 1 - exp (-ktr * t) := rfl

-- ============================================================
-- §3. Positivity
-- ============================================================

theorem mtt_pos (N : ℕ) (ktr : ℝ) (hktr : ktr > 0) :
    meanTransitTime N ktr > 0 := div_pos (by positivity) hktr

theorem transit_rate_pos (N : ℕ) (MTT : ℝ) (hMTT : MTT > 0) :
    transitRate N MTT > 0 := div_pos (by positivity) hMTT

-- ============================================================
-- §4. Input Rate Scaling
-- ============================================================

theorem first_order_input_scaling (A0 ka : ℝ) (c : ℝ) :
    firstOrderInput (c * A0) ka = c * firstOrderInput A0 ka := by
  unfold firstOrderInput; ring

-- ============================================================
-- §5. Absorption Fraction Properties
-- ============================================================

theorem absorption_fraction_at_t0 (D ktr : ℝ) :
    absorptionFraction D ktr 0 = 0 := by
  unfold absorptionFraction; simp
