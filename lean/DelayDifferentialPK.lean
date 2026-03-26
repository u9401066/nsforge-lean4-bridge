/-
  Experiment 123: Delay Differential Equations in Pharmacokinetics

  Delay differential equations (DDEs) arise naturally in PK when processes
  involve a maturation lag — for example, enzyme maturation in neonates,
  enterohepatic recycling with gut transit delay, or effect-site equilibration
  with a fixed transport lag τ.

  The canonical linear DDE for drug elimination with delay is:

      dC/dt = −k · C(t − τ)

  whose characteristic equation is:

      λ + k · exp(−λ · τ) = 0

  Stability requires all roots λ to have Re(λ) < 0, which for this
  equation is equivalent to the Hayes condition: k · τ < π/2.

  Topics covered:
  - Characteristic equation of linear DDEs: λ + k·exp(−λτ) = 0
  - Boundary analysis: characteristic LHS at λ = 0, τ = 0, k = 0
  - Maturation factor: F_mat(t) = 1 − exp(−k_mat · t)
  - Delayed exponential elimination: C(t) = C₀ · exp(−k·(t − τ))
  - Effective (maturation-modulated) elimination rate
  - Hayes stability boundary parameter: p = k · τ
  - Delay-free limit recovery (τ → 0 gives ODE)
  - Algebraic structure of DDE characteristic equations

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Left-hand side of the characteristic equation for the linear DDE
    dC/dt = −k · C(t − τ).  Setting this to zero gives the eigenvalue
    equation: λ + k · exp(−λ · τ) = 0. -/
noncomputable def characteristicLHS (lam k tau : ℝ) : ℝ :=
  lam + k * Real.exp (-lam * tau)

/-- Maturation factor: fraction of mature enzyme activity at time t
    with maturation rate constant k_mat.
    F_mat(t) = 1 − exp(−k_mat · t), monotonically increasing from 0 to 1. -/
noncomputable def maturationFactor (kmat t : ℝ) : ℝ :=
  1 - Real.exp (-kmat * t)

/-- Delayed exponential elimination: concentration after a fixed
    transport delay τ.  C(t) = C₀ · exp(−k · (t − τ)) for t ≥ τ. -/
noncomputable def delayedElimConc (C0 k t tau : ℝ) : ℝ :=
  C0 * Real.exp (-k * (t - tau))

/-- Effective elimination rate modulated by enzyme maturation:
    k_eff(t) = k · F_mat(t) = k · (1 − exp(−k_mat · t)). -/
noncomputable def effectiveElimRate (k kmat t : ℝ) : ℝ :=
  k * maturationFactor kmat t

/-- Hayes stability parameter for the linear DDE: p = k · τ.
    The system dC/dt = −k · C(t − τ) is stable iff p < π/2. -/
noncomputable def hayesParameter (k tau : ℝ) : ℝ := k * tau

/-- Delayed clearance: CL(t) = CL₀ · F_mat(t − τ) where τ is the
    onset delay for enzyme maturation. -/
noncomputable def delayedClearance (CL0 kmat t tau : ℝ) : ℝ :=
  CL0 * maturationFactor kmat (t - tau)

/-- Characteristic equation residual for a candidate eigenvalue:
    R(λ) = (λ + k · exp(−λτ))².  R = 0 iff λ is an eigenvalue. -/
noncomputable def characteristicResidual (lam k tau : ℝ) : ℝ :=
  (characteristicLHS lam k tau) ^ 2

/-- Ratio of delayed to undelayed concentration:
    C_delay(t) / C_nodelay(t) = exp(k · τ), quantifying the
    concentration overshoot due to elimination delay. -/
noncomputable def delayOvershootRatio (k tau : ℝ) : ℝ :=
  Real.exp (k * tau)

/-- Pure exponential elimination (no delay, ODE limit):
    C(t) = C₀ · exp(−k · t). -/
noncomputable def pureElimConc (C0 k t : ℝ) : ℝ :=
  C0 * Real.exp (-k * t)

-- ============================================================
-- Theorem 1: Characteristic LHS at λ = 0 equals k
--   characteristicLHS 0 k τ = k
-- ============================================================

theorem char_lhs_at_lambda_zero (k tau : ℝ) :
    characteristicLHS 0 k tau = k := by
  unfold characteristicLHS
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: Characteristic LHS with zero delay reduces to λ + k
--   (the ODE eigenvalue equation)
-- ============================================================

theorem char_lhs_zero_delay (lam k : ℝ) :
    characteristicLHS lam k 0 = lam + k := by
  unfold characteristicLHS
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 3: Characteristic LHS with k = 0 reduces to λ
--   (free decay, no elimination)
-- ============================================================

theorem char_lhs_zero_elim (lam tau : ℝ) :
    characteristicLHS lam 0 tau = lam := by
  unfold characteristicLHS
  ring

-- ============================================================
-- Theorem 4: Maturation factor at t = 0 is zero
--   (no mature enzyme initially)
-- ============================================================

theorem maturation_at_zero (kmat : ℝ) :
    maturationFactor kmat 0 = 0 := by
  unfold maturationFactor
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 5: Maturation factor with zero rate constant is zero
--   (no maturation if k_mat = 0)
-- ============================================================

theorem maturation_zero_rate (t : ℝ) :
    maturationFactor 0 t = 0 := by
  unfold maturationFactor
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 6: Delayed elimination at t = τ returns C₀
--   (concentration at the delay boundary)
-- ============================================================

theorem delayed_elim_at_tau (C0 k tau : ℝ) :
    delayedElimConc C0 k tau tau = C0 := by
  unfold delayedElimConc
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 7: Zero-delay elimination recovers pure exponential
--   delayedElimConc C0 k t 0 = pureElimConc C0 k t
-- ============================================================

theorem delayed_elim_zero_delay (C0 k t : ℝ) :
    delayedElimConc C0 k t 0 = pureElimConc C0 k t := by
  unfold delayedElimConc pureElimConc
  ring_nf

-- ============================================================
-- Theorem 8: Effective elimination rate at t = 0 is zero
--   (enzyme not yet mature)
-- ============================================================

theorem effective_elim_at_zero (k kmat : ℝ) :
    effectiveElimRate k kmat 0 = 0 := by
  unfold effectiveElimRate
  rw [maturation_at_zero]
  ring

-- ============================================================
-- Theorem 9: Hayes parameter is zero when delay is zero
-- ============================================================

theorem hayes_zero_delay (k : ℝ) :
    hayesParameter k 0 = 0 := by
  unfold hayesParameter
  ring

-- ============================================================
-- Theorem 10: Characteristic residual is non-negative
--   (squared quantity ≥ 0)
-- ============================================================

theorem char_residual_nonneg (lam k tau : ℝ) :
    characteristicResidual lam k tau ≥ 0 := by
  unfold characteristicResidual
  positivity

-- ============================================================
-- Theorem 11: Delay overshoot ratio at τ = 0 is 1
--   (no delay ⟹ no overshoot)
-- ============================================================

theorem overshoot_ratio_zero_delay (k : ℝ) :
    delayOvershootRatio k 0 = 1 := by
  unfold delayOvershootRatio
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 12: Delayed concentration equals overshoot ratio times
--   undelayed concentration
--   delayedElimConc C0 k t τ = delayOvershootRatio k τ * pureElimConc C0 k t
-- ============================================================

theorem delayed_eq_overshoot_times_pure (C0 k t tau : ℝ) :
    delayedElimConc C0 k t tau =
    delayOvershootRatio k tau * pureElimConc C0 k t := by
  unfold delayedElimConc delayOvershootRatio pureElimConc
  rw [mul_comm (Real.exp (k * tau)) (C0 * Real.exp (-k * t)),
      mul_assoc, ← Real.exp_add]
  ring_nf
