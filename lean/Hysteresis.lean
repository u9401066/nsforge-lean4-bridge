/-
  Experiment 062: Biophase & Hysteresis Loop Mathematics

  Formalizes the concentration-effect hysteresis:
  - Counter-clockwise hysteresis: effect lags behind plasma concentration
  - Collapsing hysteresis by plotting effect vs Ce instead of Cp
  - Effect compartment as first-order filter (ke0 link model)
  - Proteresis (clockwise) vs hysteresis (counter-clockwise)

  Mathematical basis for understanding PK-PD temporal disconnect.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- First-order filter: output follows input with lag.
    y(t) = x_ss × (1 - exp(-k×t)) when input is step to x_ss. -/
noncomputable def firstOrderFilter (xss k t : ℝ) : ℝ :=
  xss * (1 - exp (-k * t))

/-- Emax model: E = Emax × C^γ / (EC50^γ + C^γ).
    Using natural number exponent γ for simplicity. -/
noncomputable def emaxEffect (emax ec50 : ℝ) (γ : ℕ) (c : ℝ) : ℝ :=
  emax * c ^ γ / (ec50 ^ γ + c ^ γ)

/-- Hysteresis magnitude: difference between effect at same Cp
    during rising vs falling phase. Measured as |E_rise - E_fall|. -/
noncomputable def hysteresisMagnitude (e_rise e_fall : ℝ) : ℝ :=
  |e_rise - e_fall|

/-- Link model lag: Ce tracks Cp with rate ke0. -/
noncomputable def ceFromCpStep (cpss ke0 t : ℝ) : ℝ :=
  cpss * (1 - exp (-ke0 * t))

-- ============================================================
-- Theorem 1: Filter output starts at zero
-- ============================================================

theorem filter_zero_at_start (xss k : ℝ) :
    firstOrderFilter xss k 0 = 0 := by
  unfold firstOrderFilter; simp [exp_zero]

-- ============================================================
-- Theorem 2: Filter output approaches steady state
-- ============================================================

theorem filter_lt_ss (xss k t : ℝ) (hxss : xss > 0) (hk : k > 0) (ht : t > 0) :
    firstOrderFilter xss k t < xss := by
  unfold firstOrderFilter
  have : exp (-k * t) > 0 := exp_pos _
  nlinarith

-- ============================================================
-- Theorem 3: Filter is monotonically increasing
-- ============================================================

theorem filter_monotone (xss k t₁ t₂ : ℝ) (hxss : xss > 0) (hk : k > 0)
    (ht : t₁ < t₂) :
    firstOrderFilter xss k t₁ < firstOrderFilter xss k t₂ := by
  unfold firstOrderFilter
  apply mul_lt_mul_of_pos_left _ hxss
  have : exp (-k * t₂) < exp (-k * t₁) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 4: Hysteresis is zero when effects are equal
-- ============================================================

theorem no_hysteresis_at_equilibrium (e : ℝ) :
    hysteresisMagnitude e e = 0 := by
  unfold hysteresisMagnitude; simp

-- ============================================================
-- Theorem 5: Hysteresis is symmetric
-- ============================================================

theorem hysteresis_symmetric (e₁ e₂ : ℝ) :
    hysteresisMagnitude e₁ e₂ = hysteresisMagnitude e₂ e₁ := by
  unfold hysteresisMagnitude; exact abs_sub_comm e₁ e₂

-- ============================================================
-- Theorem 6: Hysteresis non-negative
-- ============================================================

theorem hysteresis_nonneg (e₁ e₂ : ℝ) :
    hysteresisMagnitude e₁ e₂ ≥ 0 := by
  unfold hysteresisMagnitude; exact abs_nonneg _

-- ============================================================
-- Theorem 7: Emax effect is zero at zero concentration
-- ============================================================

theorem emax_zero_at_zero (emax ec50 : ℝ) (γ : ℕ) (hγ : γ ≥ 1) :
    emaxEffect emax ec50 γ 0 = 0 := by
  unfold emaxEffect; simp [zero_pow (by omega : γ ≠ 0)]

-- ============================================================
-- Theorem 8: Ce from step tracks Cp step (same as filter)
-- ============================================================

theorem ce_is_filter (cpss ke0 t : ℝ) :
    ceFromCpStep cpss ke0 t = firstOrderFilter cpss ke0 t := rfl

-- ============================================================
-- Theorem 9: Higher ke0 collapses hysteresis faster
-- ============================================================

theorem higher_ke0_less_lag (cpss ke0₁ ke0₂ t : ℝ) (hcpss : cpss > 0)
    (hke0₁ : ke0₁ > 0) (hke0₂ : ke0₂ > ke0₁) (ht : t > 0) :
    ceFromCpStep cpss ke0₁ t < ceFromCpStep cpss ke0₂ t := by
  unfold ceFromCpStep
  apply mul_lt_mul_of_pos_left _ hcpss
  have : exp (-ke0₂ * t) < exp (-ke0₁ * t) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 10: Filter output non-negative
-- ============================================================

theorem filter_nonneg (xss k t : ℝ) (hxss : xss ≥ 0) (hk : k > 0) (ht : t ≥ 0) :
    firstOrderFilter xss k t ≥ 0 := by
  unfold firstOrderFilter
  apply mul_nonneg hxss
  have : exp (-k * t) ≤ 1 := by
    calc exp (-k * t) ≤ exp 0 := exp_le_exp_of_le (by nlinarith)
      _ = 1 := exp_zero
  linarith

-- ============================================================
-- Theorem 11: Triangle inequality for hysteresis
-- ============================================================

theorem hysteresis_triangle (e₁ e₂ e₃ : ℝ) :
    hysteresisMagnitude e₁ e₃ ≤ hysteresisMagnitude e₁ e₂ + hysteresisMagnitude e₂ e₃ := by
  unfold hysteresisMagnitude
  calc |e₁ - e₃| = |(e₁ - e₂) + (e₂ - e₃)| := by ring_nf
    _ ≤ |e₁ - e₂| + |e₂ - e₃| := abs_add_le _ _

-- ============================================================
-- Theorem 12: Zero step → zero Ce
-- ============================================================

theorem zero_step_zero_ce (ke0 t : ℝ) :
    ceFromCpStep 0 ke0 t = 0 := by
  unfold ceFromCpStep; ring
