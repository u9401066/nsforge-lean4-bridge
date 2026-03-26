/-
  Experiment 127: Convex Optimization in TCI

  Formalizes mathematical foundations of convex optimization as applied
  to Target-Controlled Infusion (TCI) dosing:

  - **Convexity of infusion cost**: Quadratic cost functions (dose²)
    are convex, ensuring unique optimal infusion schedules
  - **KKT conditions**: First-order necessary/sufficient conditions
    for constrained dosing optimization (dose bounds, target constraints)
  - **Dual problem structure**: Lagrangian relaxation, weak duality,
    and complementary slackness in the dosing context
  - **Lagrange multipliers**: Shadow prices for dosing constraints

  All theorems are algebraic identities or inequalities provable by
  ring, nlinarith, linarith, simp, or field_simp. No sorry.

  Pure optimization math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Quadratic infusion cost: J(u) = a·u² + b·u.
    Models the cost of infusion rate u with quadratic penalty a > 0
    and linear term b (e.g., drug cost per unit rate). -/
noncomputable def quadraticInfusionCost (a b u : ℝ) : ℝ := a * u ^ 2 + b * u

/-- Tracking error cost: (C - Ctarget)² where C is achieved concentration. -/
noncomputable def trackingError (c cTarget : ℝ) : ℝ := (c - cTarget) ^ 2

/-- Combined TCI objective: weighted tracking error plus infusion cost.
    J(u) = w·(C(u) - Ctarget)² + a·u²
    where C(u) = u/k (steady-state one-compartment). -/
noncomputable def tciObjective (w a cTarget k u : ℝ) : ℝ :=
  w * (u / k - cTarget) ^ 2 + a * u ^ 2

/-- Lagrangian for constrained dosing: L(u, lam, mu) = J(u) + lam·(u_min - u) + mu·(u - u_max).
    lam >= 0 is the multiplier for lower bound, mu >= 0 for upper bound. -/
noncomputable def dosingLagrangian (cost lam mu uMin uMax u : ℝ) : ℝ :=
  cost + lam * (uMin - u) + mu * (u - uMax)

/-- Optimal unconstrained dose for quadratic cost: u* = -b/(2a). -/
noncomputable def unconstrainedOptimum (a b : ℝ) : ℝ := -b / (2 * a)

/-- Gradient of quadratic infusion cost: dJ/du = 2a·u + b. -/
noncomputable def costGradient (a b u : ℝ) : ℝ := 2 * a * u + b

/-- Steady-state concentration: C_ss = u / k. -/
noncomputable def steadyStateConcentration (u k : ℝ) : ℝ := u / k

-- ============================================================
-- Theorem 1: Quadratic cost is convex
--   J(t·u₁ + (1-t)·u₂) ≤ t·J(u₁) + (1-t)·J(u₂) for a ≥ 0, t ∈ [0,1]
-- ============================================================

theorem quadratic_cost_convex (a b u₁ u₂ t : ℝ)
    (ha : a ≥ 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    quadraticInfusionCost a b (t * u₁ + (1 - t) * u₂) ≤
    t * quadraticInfusionCost a b u₁ + (1 - t) * quadraticInfusionCost a b u₂ := by
  unfold quadraticInfusionCost
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht0 h1
  have h3 : 0 ≤ (u₁ - u₂) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ a * (t * (1 - t)) * (u₁ - u₂) ^ 2 := by positivity
  nlinarith [h4]

-- ============================================================
-- Theorem 2: Tracking error is nonneg
-- ============================================================

theorem tracking_error_nonneg (c cTarget : ℝ) :
    trackingError c cTarget ≥ 0 := by
  unfold trackingError
  positivity

-- ============================================================
-- Theorem 3: Tracking error is zero iff on target
-- ============================================================

theorem tracking_error_zero_iff (c cTarget : ℝ) :
    trackingError c cTarget = 0 ↔ c = cTarget := by
  unfold trackingError
  constructor
  · intro h
    nlinarith [sq_nonneg (c - cTarget)]
  · intro h
    rw [h]; ring

-- ============================================================
-- Theorem 4: Gradient vanishes at unconstrained optimum
--   dJ/du(u*) = 0 where u* = -b/(2a)
-- ============================================================

theorem gradient_zero_at_optimum (a b : ℝ) (ha : a ≠ 0) :
    costGradient a b (unconstrainedOptimum a b) = 0 := by
  unfold costGradient unconstrainedOptimum
  field_simp
  ring

-- ============================================================
-- Theorem 5: Unconstrained optimum minimizes quadratic cost
--   J(u) ≥ J(u*) for all u when a > 0
-- ============================================================

theorem unconstrained_optimum_is_min (a b u : ℝ) (ha : a > 0) :
    quadraticInfusionCost a b u ≥
    quadraticInfusionCost a b (unconstrainedOptimum a b) := by
  unfold quadraticInfusionCost unconstrainedOptimum
  have h2a : (2 * a) ≠ 0 := by linarith
  have h2apos : (0 : ℝ) < 2 * a := by linarith
  rw [ge_iff_le, ← sub_nonneg]
  have key : a * u ^ 2 + b * u - (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a))) =
    a * (u + b / (2 * a)) ^ 2 := by field_simp; ring
  rw [key]
  exact mul_nonneg (le_of_lt ha) (sq_nonneg _)

-- ============================================================
-- Theorem 6: KKT stationarity — at optimum, gradient equals
--   multiplier difference: 2a·u* + b = lam - mu
-- ============================================================

theorem kkt_stationarity (a b u lam mu : ℝ)
    (hstat : costGradient a b u + mu - lam = 0) :
    costGradient a b u = lam - mu := by
  linarith

-- ============================================================
-- Theorem 7: KKT complementary slackness for lower bound
--   lam ≥ 0 and lam·(u_min - u) = 0 implies lam = 0 ∨ u = u_min
-- ============================================================

theorem kkt_complementary_lower (lam u uMin : ℝ)
    (_hlam : lam ≥ 0) (hcomp : lam * (uMin - u) = 0) :
    lam = 0 ∨ u = uMin := by
  rcases mul_eq_zero.mp hcomp with h | h
  · left; exact h
  · right; linarith

-- ============================================================
-- Theorem 8: KKT complementary slackness for upper bound
--   mu ≥ 0 and mu·(u - u_max) = 0 implies mu = 0 ∨ u = u_max
-- ============================================================

theorem kkt_complementary_upper (mu u uMax : ℝ)
    (_hmu : mu ≥ 0) (hcomp : mu * (u - uMax) = 0) :
    mu = 0 ∨ u = uMax := by
  rcases mul_eq_zero.mp hcomp with h | h
  · left; exact h
  · right; linarith

-- ============================================================
-- Theorem 9: Weak duality — Lagrangian lower bounds primal
--   If u feasible (u_min ≤ u ≤ u_max) and lam, mu ≥ 0, then
--   L(u, lam, mu) ≤ J(u) (i.e., dual terms are nonpositive)
-- ============================================================

theorem weak_duality_dosing (cost lam mu uMin uMax u : ℝ)
    (hlam : lam ≥ 0) (hmu : mu ≥ 0)
    (hlo : uMin ≤ u) (hhi : u ≤ uMax) :
    dosingLagrangian cost lam mu uMin uMax u ≤ cost := by
  unfold dosingLagrangian
  nlinarith

-- ============================================================
-- Theorem 10: Lagrangian equals cost when multipliers are zero
-- ============================================================

theorem lagrangian_reduces_to_cost (cost uMin uMax u : ℝ) :
    dosingLagrangian cost 0 0 uMin uMax u = cost := by
  unfold dosingLagrangian
  ring

-- ============================================================
-- Theorem 11: TCI objective is nonneg when weights are nonneg
-- ============================================================

theorem tci_objective_nonneg (w a cTarget k u : ℝ)
    (hw : w ≥ 0) (ha : a ≥ 0) :
    tciObjective w a cTarget k u ≥ 0 := by
  unfold tciObjective
  have h1 : w * (u / k - cTarget) ^ 2 ≥ 0 := mul_nonneg hw (sq_nonneg _)
  have h2 : a * u ^ 2 ≥ 0 := mul_nonneg ha (sq_nonneg _)
  linarith

-- ============================================================
-- Theorem 12: Doubling penalty a increases cost for nonzero dose
-- ============================================================

theorem higher_penalty_higher_cost (a b u : ℝ)
    (ha : a > 0) (hu : u ≠ 0) :
    quadraticInfusionCost (2 * a) b u > quadraticInfusionCost a b u := by
  unfold quadraticInfusionCost
  have hu2 : u ^ 2 > 0 := by positivity
  nlinarith
