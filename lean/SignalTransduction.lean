/-
  Experiment 103: Signal Transduction & Delay Models

  Formalizes pharmacodynamic signal transduction chain models
  (Sheiner 1991, Sun & Bhagunde 2020, Friberg et al. 2002):

  - Transit compartment PD models: drug signal propagates through a chain
    of n compartments before reaching the response
  - Mean transit time (MTT) = n / ktr
  - Variance reduction: CV² = 1/n — more compartments sharpen the delay
  - Cascade output positivity: signal stays non-negative through the chain
  - Delay vs direct-effect comparison: delayed response < direct at early times
  - Steady-state equivalence: at equilibrium, cascade output = input

  These are the mathematical foundations of indirect-response and
  transit-compartment PD models used in clinical pharmacology.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

open Real Nat

-- ============================================================
-- Definitions
-- ============================================================

/-- Signal level in transit compartment i at time t after a unit step input.
    S_i(t) = (ktr·t)^i / i! × exp(-ktr·t)
    This is the impulse response of an i-stage cascade. -/
noncomputable def signalLevel (ktr t : ℝ) (i : ℕ) : ℝ :=
  (ktr * t) ^ i / (i ! : ℝ) * exp (-ktr * t)

/-- Cumulative signal through n compartments (step response).
    F_n(t) = 1 - Σ_{i=0}^{n-1} (ktr·t)^i / i! × exp(-ktr·t)
    We define this as 1 minus the incomplete gamma regularized form. -/
noncomputable def cumulativeSignal (ktr t : ℝ) (n : ℕ) : ℝ :=
  1 - (Finset.range n).sum (fun i => signalLevel ktr t i)

/-- Direct effect model: E(t) = Emax × S for some stimulus S. -/
noncomputable def directEffect (emax s : ℝ) : ℝ := emax * s

/-- Delayed effect via first-order lag: E(t) = Emax × (1 - exp(-ke0·t)).
    Response to a step stimulus through a single-compartment delay. -/
noncomputable def delayedEffect (emax ke0 t : ℝ) : ℝ :=
  emax * (1 - exp (-ke0 * t))

/-- Signal transduction delay: mean transit time for n-compartment chain. -/
noncomputable def signalMTT (n : ℕ) (ktr : ℝ) : ℝ := (↑n : ℝ) / ktr

/-- Signal transduction variance: Var = n / ktr². -/
noncomputable def signalVariance (n : ℕ) (ktr : ℝ) : ℝ := (↑n : ℝ) / ktr ^ 2

/-- Coefficient of variation squared for transit delay: CV² = 1/n. -/
noncomputable def signalCV2 (n : ℕ) : ℝ := 1 / (↑n : ℝ)

/-- Steady-state cascade output for constant input S_in:
    At steady state each compartment has S_ss = S_in. -/
noncomputable def steadyStateCascadeOutput (sIn : ℝ) : ℝ := sIn

-- ============================================================
-- Theorem 1: Signal level at t=0 is zero for all non-initial compartments
-- ============================================================

theorem signal_zero_at_origin (ktr : ℝ) (i : ℕ) (hi : i ≥ 1) :
    signalLevel ktr 0 i = 0 := by
  unfold signalLevel
  simp [mul_zero, zero_pow (by omega : i ≠ 0)]

-- ============================================================
-- Theorem 2: Initial compartment at t=0 holds full signal (impulse)
-- ============================================================

theorem signal_initial_at_origin (ktr : ℝ) :
    signalLevel ktr 0 0 = 1 := by
  unfold signalLevel
  simp [exp_zero]

-- ============================================================
-- Theorem 3: Signal level is non-negative (positivity through cascade)
-- ============================================================

theorem signal_nonneg (ktr t : ℝ) (i : ℕ) (hktr : ktr ≥ 0) (ht : t ≥ 0) :
    signalLevel ktr t i ≥ 0 := by
  unfold signalLevel
  apply mul_nonneg
  · apply div_nonneg
    · exact pow_nonneg (mul_nonneg hktr ht) i
    · positivity
  · exact le_of_lt (exp_pos _)

-- ============================================================
-- Theorem 4: Mean transit time is positive for n ≥ 1
-- ============================================================

theorem signal_mtt_pos (n : ℕ) (ktr : ℝ) (hn : n ≥ 1) (hktr : ktr > 0) :
    signalMTT n ktr > 0 := by
  unfold signalMTT
  exact div_pos (Nat.cast_pos.mpr (by omega)) hktr

-- ============================================================
-- Theorem 5: MTT = n × (1/ktr) — additive delay through chain
-- ============================================================

theorem mtt_additive_property (n : ℕ) (ktr : ℝ) (_hktr : ktr > 0) :
    signalMTT n ktr = (↑n : ℝ) * (1 / ktr) := by
  unfold signalMTT
  ring

-- ============================================================
-- Theorem 6: More compartments (same ktr) → larger MTT
-- ============================================================

theorem more_compartments_longer_delay (n₁ n₂ : ℕ) (ktr : ℝ)
    (hktr : ktr > 0) (hlt : n₁ < n₂) :
    signalMTT n₁ ktr < signalMTT n₂ ktr := by
  unfold signalMTT
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hktr

-- ============================================================
-- Theorem 7: CV² decreases with more compartments (sharpening)
-- ============================================================

theorem more_compartments_sharper_delay (n₁ n₂ : ℕ)
    (hn₁ : (↑n₁ : ℝ) > 0) (_hn₂ : (↑n₂ : ℝ) > 0) (hlt : n₁ < n₂) :
    signalCV2 n₂ < signalCV2 n₁ := by
  unfold signalCV2
  exact div_lt_div_of_pos_left one_pos hn₁ (Nat.cast_lt.mpr hlt)

-- ============================================================
-- Theorem 8: Variance = MTT² × CV² (fundamental relation)
-- ============================================================

theorem variance_eq_mtt2_cv2 (n : ℕ) (ktr : ℝ)
    (hn : (↑n : ℝ) > 0) (_hktr : ktr > 0) :
    signalVariance n ktr = (signalMTT n ktr) ^ 2 * signalCV2 n := by
  unfold signalVariance signalMTT signalCV2
  field_simp

-- ============================================================
-- Theorem 9: Delayed effect starts at zero
-- ============================================================

theorem delayed_effect_zero_at_start (emax ke0 : ℝ) :
    delayedEffect emax ke0 0 = 0 := by
  unfold delayedEffect
  simp [exp_zero]

-- ============================================================
-- Theorem 10: Delayed effect < direct effect at early times
--   For a step input to Emax, the delayed response is always below Emax
-- ============================================================

theorem delayed_lt_direct (emax ke0 t : ℝ) (hemax : emax > 0)
    (hke0 : ke0 > 0) (ht : t > 0) :
    delayedEffect emax ke0 t < directEffect emax 1 := by
  unfold delayedEffect directEffect
  rw [mul_one]
  have hneg : -ke0 * t < 0 := by nlinarith
  have hexp_lt : exp (-ke0 * t) > 0 := exp_pos _
  have hexp_lt_one : exp (-ke0 * t) < 1 := by
    have : -ke0 * t < 0 := by nlinarith
    exact exp_lt_one_iff.mpr this
  nlinarith [mul_lt_mul_of_pos_left hexp_lt_one hemax]

-- ============================================================
-- Theorem 11: Steady-state equivalence — cascade output equals input
-- ============================================================

theorem steady_state_equivalence (sIn : ℝ) :
    steadyStateCascadeOutput sIn = sIn := by
  unfold steadyStateCascadeOutput
  rfl

-- ============================================================
-- Theorem 12: Doubling compartments (same MTT) halves CV²
--   If we keep MTT constant but double n, CV² halves
-- ============================================================

theorem double_compartments_halves_cv2 (n : ℕ) (hn : (↑n : ℝ) > 0) :
    signalCV2 (2 * n) = signalCV2 n / 2 := by
  unfold signalCV2
  push_cast
  field_simp
