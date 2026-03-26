/-
  Experiment 126: Operator Semigroup Theory for Compartmental PK Systems

  C₀-semigroup generators, Hille-Yosida conditions, and exponential stability
  applied to pharmacokinetic compartmental models.

  Core ideas:

  - **C₀-semigroup property**: The one-parameter family T(t) = exp(−k·t)
    satisfies the semigroup law T(t+s) = T(t)·T(s) and T(0) = 1.
    This is the fundamental algebraic structure underlying all linear
    compartmental PK models.

  - **Hille-Yosida growth bound**: For a compartmental system with
    elimination rate k, the semigroup satisfies |T(t)| ≤ M·exp(ω·t).
    When ω < 0 (positive elimination), the semigroup is exponentially
    stable.

  - **Exponential stability of compartmental systems**: When all
    elimination rate constants are positive, the system state decays
    exponentially to zero. Two-compartment systems preserve the semigroup
    structure with component-wise bounds.

  - **Contraction semigroup**: When k ≥ 0 the semigroup is contractive
    (|T(t)| ≤ 1 for all t ≥ 0), ensuring concentration boundedness.

  We work with explicit exponential solutions rather than abstract
  operator theory, keeping all proofs Mathlib-verifiable with zero sorry.

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- One-parameter semigroup operator for a single compartment:
    T(t) = exp(−k·t), modeling the evolution operator of ẋ = −k·x. -/
noncomputable def semigroupOp (k t : ℝ) : ℝ :=
  Real.exp (-k * t)

/-- Semigroup action on initial state: x(t) = T(t) · x₀. -/
noncomputable def semigroupAction (k x₀ t : ℝ) : ℝ :=
  semigroupOp k t * x₀

/-- Two-compartment semigroup components (diagonal/decoupled case). -/
noncomputable def semigroupComp₁ (k₁ x₁₀ t : ℝ) : ℝ :=
  x₁₀ * Real.exp (-k₁ * t)

noncomputable def semigroupComp₂ (k₂ x₂₀ t : ℝ) : ℝ :=
  x₂₀ * Real.exp (-k₂ * t)

/-- Hille-Yosida growth bound: M · exp(ω·t). -/
noncomputable def growthBound (M ω t : ℝ) : ℝ :=
  M * Real.exp (ω * t)

/-- Resolvent operator for the generator A = −k:
    R(s, A) = 1/(s + k) for s > −k. -/
noncomputable def pkResolvent (k s : ℝ) : ℝ :=
  1 / (s + k)

/-- Total mass in a two-compartment system. -/
noncomputable def totalMass (k₁ k₂ x₁₀ x₂₀ t : ℝ) : ℝ :=
  semigroupComp₁ k₁ x₁₀ t + semigroupComp₂ k₂ x₂₀ t

/-- Perturbed semigroup with rate k + δ. -/
noncomputable def semigroupPerturbed (k δ t : ℝ) : ℝ :=
  Real.exp (-(k + δ) * t)

-- ============================================================
-- Theorem 1: Semigroup law — T(t+s) = T(t) · T(s)
-- ============================================================

theorem semigroup_law (k t s : ℝ) :
    semigroupOp k (t + s) = semigroupOp k t * semigroupOp k s := by
  unfold semigroupOp
  rw [← Real.exp_add]
  congr 1
  ring

-- ============================================================
-- Theorem 2: Identity at zero — T(0) = 1
-- ============================================================

theorem semigroup_identity (k : ℝ) : semigroupOp k 0 = 1 := by
  unfold semigroupOp
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 3: Semigroup is always positive — T(t) > 0
-- ============================================================

theorem semigroup_pos (k t : ℝ) : semigroupOp k t > 0 := by
  unfold semigroupOp
  exact Real.exp_pos _

-- ============================================================
-- Theorem 4: Contraction property — k ≥ 0, t ≥ 0 ⟹ T(t) ≤ 1
-- ============================================================

theorem semigroup_contraction (k t : ℝ) (hk : k ≥ 0) (ht : t ≥ 0) :
    semigroupOp k t ≤ 1 := by
  unfold semigroupOp
  rw [← Real.exp_zero]
  exact Real.exp_le_exp_of_le (by nlinarith)

-- ============================================================
-- Theorem 5: Hille-Yosida growth bound — T(t) = 1 · exp(−k·t)
-- ============================================================

theorem hille_yosida_bound (k t : ℝ) :
    semigroupOp k t = growthBound 1 (-k) t := by
  unfold semigroupOp growthBound
  ring_nf

-- ============================================================
-- Theorem 6: Exponential stability — k > 0, t₁ < t₂ ⟹ T(t₂) < T(t₁)
-- ============================================================

theorem exponential_stability_strict (k t₁ t₂ : ℝ) (hk : k > 0) (ht : t₁ < t₂) :
    semigroupOp k t₂ < semigroupOp k t₁ := by
  unfold semigroupOp
  exact Real.exp_strictMono (by nlinarith)

-- ============================================================
-- Theorem 7: Semigroup action preserves sign — x₀ > 0 ⟹ x(t) > 0
-- ============================================================

theorem semigroup_action_pos (k x₀ t : ℝ) (hx : x₀ > 0) :
    semigroupAction k x₀ t > 0 := by
  unfold semigroupAction
  exact mul_pos (semigroup_pos k t) hx

-- ============================================================
-- Theorem 8: Resolvent identity — R(s,A) · (s+k) = 1
-- ============================================================

theorem resolvent_inverse (k s : ℝ) (h : s + k ≠ 0) :
    pkResolvent k s * (s + k) = 1 := by
  unfold pkResolvent
  rw [div_mul_cancel₀]
  exact h

-- ============================================================
-- Theorem 9: Resolvent positivity — s + k > 0 ⟹ R(s,A) > 0
-- ============================================================

theorem resolvent_pos_of_sum_pos (k s : ℝ) (h : s + k > 0) :
    pkResolvent k s > 0 := by
  unfold pkResolvent
  exact div_pos one_pos h

-- ============================================================
-- Theorem 10: Semigroup perturbation decomposition —
--   T_pert(t) = T(t) · exp(−δ·t)
-- ============================================================

theorem semigroup_perturbation_decomp (k δ t : ℝ) :
    semigroupPerturbed k δ t = semigroupOp k t * Real.exp (-δ * t) := by
  unfold semigroupPerturbed semigroupOp
  rw [← Real.exp_add]
  congr 1
  ring

-- ============================================================
-- Theorem 11: Two-compartment total mass bound —
--   m(t) ≤ m(0) when k₁, k₂ ≥ 0, t ≥ 0, x₁₀, x₂₀ ≥ 0
-- ============================================================

theorem total_mass_decay (k₁ k₂ x₁₀ x₂₀ t : ℝ)
    (hk₁ : k₁ ≥ 0) (hk₂ : k₂ ≥ 0) (hx₁ : x₁₀ ≥ 0) (hx₂ : x₂₀ ≥ 0) (ht : t ≥ 0) :
    totalMass k₁ k₂ x₁₀ x₂₀ t ≤ totalMass k₁ k₂ x₁₀ x₂₀ 0 := by
  unfold totalMass semigroupComp₁ semigroupComp₂
  have he₁ : Real.exp (-k₁ * t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp_of_le (by nlinarith)
  have he₂ : Real.exp (-k₂ * t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp_of_le (by nlinarith)
  have he₁z : Real.exp (-k₁ * (0 : ℝ)) = 1 := by simp [Real.exp_zero]
  have he₂z : Real.exp (-k₂ * (0 : ℝ)) = 1 := by simp [Real.exp_zero]
  rw [he₁z, he₂z]
  have h1 : x₁₀ * Real.exp (-k₁ * t) ≤ x₁₀ * 1 :=
    mul_le_mul_of_nonneg_left he₁ hx₁
  have h2 : x₂₀ * Real.exp (-k₂ * t) ≤ x₂₀ * 1 :=
    mul_le_mul_of_nonneg_left he₂ hx₂
  linarith

-- ============================================================
-- Theorem 12: Semigroup action at t=0 is identity — T(0)·x₀ = x₀
-- ============================================================

theorem semigroup_action_identity (k x₀ : ℝ) :
    semigroupAction k x₀ 0 = x₀ := by
  unfold semigroupAction
  rw [semigroup_identity]
  ring
