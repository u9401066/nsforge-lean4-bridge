/-
  Experiment 125: Optimal Control in Dosing

  Pontryagin's Maximum Principle applied to pharmacokinetic dosing
  optimization. This formalizes the core mathematical structures of
  optimal control theory as used in drug delivery:

  - **State equation**: ẋ = −k·x + u (one-compartment PK with infusion)
  - **Hamiltonian**: H(x, u, p) = L(x) + p·f(x, u), the central object
    of Pontryagin's principle combining running cost and dynamics
  - **Costate (adjoint)**: p(t) satisfying dp/dt = −∂H/∂x
  - **Switching function**: σ = ∂H/∂u, determines optimal control
  - **Bang-bang control**: When H is linear in u with bounded control
    0 ≤ u ≤ u_max, the optimal input switches between extremes
  - **Steady-state equilibrium**: At equilibrium x_ss = u/k

  All theorems are algebraic identities provable by ring, simp,
  field_simp, or basic real analysis lemmas. No sorry.

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- One-compartment PK state equation: ẋ = −k·x + u.
    k = elimination rate constant, x = concentration, u = infusion rate. -/
noncomputable def pkStateRate (k x u : ℝ) : ℝ := -k * x + u

/-- General Hamiltonian combining running cost L and dynamics:
    H(x, u, p) = L + p·(−k·x + u). -/
noncomputable def pkHamiltonian (L p k x u : ℝ) : ℝ :=
  L + p * (-k * x + u)

/-- Time-optimal (linear) Hamiltonian: H = p·(−k·x + u).
    Used when minimizing time to reach target concentration. -/
noncomputable def linearHamiltonian (p k x u : ℝ) : ℝ :=
  p * (-k * x + u)

/-- Switching function: σ = ∂H/∂u = p for the linear-in-u Hamiltonian.
    The sign of σ determines the optimal bang-bang control. -/
noncomputable def switchingFunction (p : ℝ) : ℝ := p

/-- Costate (adjoint) equation right-hand side: dp/dt = −∂H/∂x = k·p
    for the time-optimal Hamiltonian (where ∂L/∂x = 0). -/
noncomputable def costateRate (k p : ℝ) : ℝ := k * p

/-- Steady-state concentration: x_ss = u/k, from setting ẋ = 0. -/
noncomputable def steadyStateConc (u k : ℝ) : ℝ := u / k

/-- Tracking Hamiltonian: H = −(x − x_target)² + p·(−k·x + u).
    Running cost penalizes deviation from target concentration. -/
noncomputable def hamiltonianTracking (xTarget x p k u : ℝ) : ℝ :=
  -(x - xTarget) ^ 2 + p * (-k * x + u)

/-- Bang-bang control: u* = u_max if σ > 0, else u* = 0.
    Optimal when Hamiltonian is linear in the bounded control u ∈ [0, u_max]. -/
noncomputable def bangBangDose (sig uMax : ℝ) : ℝ :=
  if 0 < sig then uMax else 0

/-- Total drug delivered under constant infusion rate u over duration T. -/
noncomputable def totalDoseConstant (u T : ℝ) : ℝ := u * T

/-- Costate exponential solution: p(t) = p₀·exp(k·t).
    Solution to dp/dt = k·p with initial condition p(0) = p₀. -/
noncomputable def costateExponential (p0 k t : ℝ) : ℝ :=
  p0 * Real.exp (k * t)

/-- Concentration decay (free response): x(t) = x₀·exp(−k·t).
    Solution with u = 0 (no infusion). -/
noncomputable def concentrationDecay (x0 k t : ℝ) : ℝ :=
  x0 * Real.exp (-k * t)

-- ============================================================
-- Theorem 1: State rate vanishes at steady state
--   When x = u/k (steady state), the rate of change is zero.
-- ============================================================

theorem state_rate_at_steady_state (k u : ℝ) (hk : k ≠ 0) :
    pkStateRate k (steadyStateConc u k) u = 0 := by
  unfold pkStateRate steadyStateConc
  field_simp
  ring

-- ============================================================
-- Theorem 2: General Hamiltonian decomposes into cost + linear part
--   pkHamiltonian L p k x u = L + linearHamiltonian p k x u
-- ============================================================

theorem hamiltonian_decomposition (L p k x u : ℝ) :
    pkHamiltonian L p k x u = L + linearHamiltonian p k x u := by
  unfold pkHamiltonian linearHamiltonian
  rfl

-- ============================================================
-- Theorem 3: Bang-bang selects maximum dose when switching function
--   is positive: σ > 0 ⟹ u* = u_max
-- ============================================================

theorem bang_bang_max_dose (sig uMax : ℝ) (hsig : 0 < sig) :
    bangBangDose sig uMax = uMax := by
  unfold bangBangDose
  simp [hsig]

-- ============================================================
-- Theorem 4: Bang-bang selects zero dose when switching function
--   is non-positive: ¬(σ > 0) ⟹ u* = 0
-- ============================================================

theorem bang_bang_zero_dose (sig uMax : ℝ) (hsig : ¬(0 < sig)) :
    bangBangDose sig uMax = 0 := by
  unfold bangBangDose
  simp [hsig]

-- ============================================================
-- Theorem 5: Costate solution satisfies initial condition
--   costateExponential p₀ k 0 = p₀
-- ============================================================

theorem costate_initial_condition (p0 k : ℝ) :
    costateExponential p0 k 0 = p0 := by
  unfold costateExponential
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 6: Concentration decay satisfies initial condition
--   concentrationDecay x₀ k 0 = x₀
-- ============================================================

theorem concentration_initial_condition (x0 k : ℝ) :
    concentrationDecay x0 k 0 = x0 := by
  unfold concentrationDecay
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 7: Linear Hamiltonian at zero control
--   linearHamiltonian p k x 0 = −p·k·x
-- ============================================================

theorem linear_hamiltonian_zero_control (p k x : ℝ) :
    linearHamiltonian p k x 0 = -(p * k * x) := by
  unfold linearHamiltonian
  ring

-- ============================================================
-- Theorem 8: Tracking Hamiltonian simplifies at target
--   When x = x_target, the running cost vanishes:
--   hamiltonianTracking xT xT p k u = p·(−k·xT + u)
-- ============================================================

theorem tracking_hamiltonian_at_target (xT p k u : ℝ) :
    hamiltonianTracking xT xT p k u = p * (-k * xT + u) := by
  unfold hamiltonianTracking
  ring

-- ============================================================
-- Theorem 9: Bang-bang dose is non-negative when u_max ≥ 0
-- ============================================================

theorem bang_bang_nonneg (sig uMax : ℝ) (hU : 0 ≤ uMax) :
    0 ≤ bangBangDose sig uMax := by
  unfold bangBangDose
  split
  · exact hU
  · linarith

-- ============================================================
-- Theorem 10: Costate exponential is positive for positive p₀
--   Follows from exp(·) > 0 and p₀ > 0.
-- ============================================================

theorem costate_exponential_positive (p0 k t : ℝ) (hp : 0 < p0) :
    0 < costateExponential p0 k t := by
  unfold costateExponential
  exact mul_pos hp (Real.exp_pos _)

-- ============================================================
-- Theorem 11: Total dose scales linearly with infusion rate
--   totalDoseConstant (c · u) T = c · totalDoseConstant u T
-- ============================================================

theorem total_dose_linear_rate (c u T : ℝ) :
    totalDoseConstant (c * u) T = c * totalDoseConstant u T := by
  unfold totalDoseConstant
  ring

-- ============================================================
-- Theorem 12: State rate is affine in control
--   pkStateRate k x (u₁ + u₂) = pkStateRate k x u₁ + u₂
--   (adding extra infusion u₂ increases rate by u₂)
-- ============================================================

theorem state_rate_affine_control (k x u₁ u₂ : ℝ) :
    pkStateRate k x (u₁ + u₂) = pkStateRate k x u₁ + u₂ := by
  unfold pkStateRate
  ring
