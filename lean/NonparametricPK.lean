/-
  Experiment 102: Nonparametric PK Methods

  Formalizes mathematical foundations of nonparametric pharmacokinetic
  methods (NPAG / NPEM / optimal design):

  - Support point distributions (discrete probability measures)
  - Weighted moments (mean, variance) for parameter estimation
  - Fisher information for optimal sampling design
  - D-optimality and design comparison properties

  Key concepts:
  - NPAG (NonParametric Adaptive Grid): estimates PK parameter
    distribution as discrete support points with weights
  - Optimal sampling: maximize Fisher information to get most
    informative concentration measurements
  - Empirical distribution properties for population PK

  Pure mathematical — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Real Finset BigOperators

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Weighted mean of support points: μ = Σ wᵢ xᵢ
    In NPAG, support points {θ₁,...,θₖ} with probabilities {w₁,...,wₖ}
    define a discrete distribution over PK parameter space.
    The weighted mean gives the expected parameter value. -/
noncomputable def supportMean {n : ℕ} (w x : Fin n → ℝ) : ℝ :=
  ∑ i, w i * x i

/-- Weighted variance around center μ: Var = Σ wᵢ (xᵢ - μ)²
    Quantifies spread of the nonparametric distribution.
    Used for confidence intervals on PK parameter estimates. -/
noncomputable def supportVariance {n : ℕ} (w x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, w i * (x i - μ) ^ 2

/-- Scalar Fisher information for optimal sampling design:
    I(θ) = Σ wᵢ sᵢ²
    where sᵢ = ∂f/∂θ evaluated at sample time tᵢ (sensitivity).
    Maximizing I(θ) yields the most informative sampling schedule. -/
noncomputable def scalarFisher {n : ℕ} (w s : Fin n → ℝ) : ℝ :=
  ∑ i, w i * s i ^ 2

/-- D-efficiency ratio comparing two sampling designs:
    Eff = I_design / I_reference.
    A design with Eff ≥ 1 is at least as informative as the reference. -/
noncomputable def dEfficiency (fi_design fi_ref : ℝ) : ℝ :=
  fi_design / fi_ref

-- ============================================================
-- Theorem 1: Weighted mean of constant = constant
-- If all support points collapse to a single value c,
-- the distribution mean equals c.
-- ============================================================

theorem supportMean_const {n : ℕ} (w : Fin n → ℝ) (c : ℝ)
    (hw : ∑ i, w i = 1) :
    supportMean w (fun _ => c) = c := by
  unfold supportMean
  have h : ∀ i : Fin n, w i * c = c * w i := fun i => mul_comm _ _
  simp_rw [h, ← Finset.mul_sum]
  rw [hw, mul_one]

-- ============================================================
-- Theorem 2: Shifting support points shifts the mean
-- E[X + c] = E[X] + c (location equivariance)
-- ============================================================

theorem supportMean_shift {n : ℕ} (w x : Fin n → ℝ) (c : ℝ)
    (hw : ∑ i, w i = 1) :
    supportMean w (fun i => x i + c) = supportMean w x + c := by
  unfold supportMean
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  have h : ∀ i : Fin n, w i * c = c * w i := fun i => mul_comm _ _
  simp_rw [h, ← Finset.mul_sum]
  rw [hw, mul_one]

-- ============================================================
-- Theorem 3: Scaling support points scales the mean
-- E[kX] = k · E[X] (scale equivariance)
-- ============================================================

theorem supportMean_scale {n : ℕ} (w x : Fin n → ℝ) (k : ℝ) :
    supportMean w (fun i => k * x i) = k * supportMean w x := by
  unfold supportMean
  have h : ∀ i : Fin n, w i * (k * x i) = k * (w i * x i) :=
    fun i => by ring
  simp_rw [h, Finset.mul_sum]

-- ============================================================
-- Theorem 4: Support variance is nonnegative
-- Fundamental property: variance ≥ 0 for valid distributions
-- ============================================================

theorem supportVariance_nonneg {n : ℕ} (w x : Fin n → ℝ) (μ : ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ supportVariance w x μ := by
  unfold supportVariance
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

-- ============================================================
-- Theorem 5: Variance of a point mass is zero
-- If all support points equal c, no spread exists.
-- ============================================================

theorem supportVariance_const {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    supportVariance w (fun _ => c) c = 0 := by
  unfold supportVariance
  simp [sub_self]

-- ============================================================
-- Theorem 6: Variance scales quadratically
-- Var[kX around kμ] = k² · Var[X around μ]
-- ============================================================

theorem supportVariance_scale {n : ℕ} (w x : Fin n → ℝ) (μ k : ℝ) :
    supportVariance w (fun i => k * x i) (k * μ) =
    k ^ 2 * supportVariance w x μ := by
  unfold supportVariance
  have h : ∀ i : Fin n, w i * (k * x i - k * μ) ^ 2 =
      k ^ 2 * (w i * (x i - μ) ^ 2) := fun i => by ring
  simp_rw [h, Finset.mul_sum]

-- ============================================================
-- Theorem 7: Fisher information is nonnegative
-- I(θ) ≥ 0 for any valid design (weights ≥ 0)
-- ============================================================

theorem scalarFisher_nonneg {n : ℕ} (w s : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ scalarFisher w s := by
  unfold scalarFisher
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

-- ============================================================
-- Theorem 8: Scaling sensitivities scales Fisher info by k²
-- I(θ; k·s) = k² · I(θ; s)
-- ============================================================

theorem scalarFisher_scale {n : ℕ} (w s : Fin n → ℝ) (k : ℝ) :
    scalarFisher w (fun i => k * s i) = k ^ 2 * scalarFisher w s := by
  unfold scalarFisher
  have h : ∀ i : Fin n, w i * (k * s i) ^ 2 = k ^ 2 * (w i * s i ^ 2) :=
    fun i => by ring
  simp_rw [h, Finset.mul_sum]

-- ============================================================
-- Theorem 9: Fisher info is monotone in weights
-- Allocating more weight to sample points → more information
-- (key for optimal sampling: redistribute weight to high-info times)
-- ============================================================

theorem scalarFisher_mono_weights {n : ℕ} (w₁ w₂ s : Fin n → ℝ)
    (hle : ∀ i, w₁ i ≤ w₂ i) :
    scalarFisher w₁ s ≤ scalarFisher w₂ s := by
  unfold scalarFisher
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

-- ============================================================
-- Theorem 10: Support mean is nonneg when values & weights are
-- (PK parameters like CL, V are always positive)
-- ============================================================

theorem supportMean_nonneg {n : ℕ} (w x : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ supportMean w x := by
  unfold supportMean
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)

-- ============================================================
-- Theorem 11: Support mean bounded by upper bound
-- If all support points ≤ B, then E[X] ≤ B
-- (ensures parameter estimates stay in physiological range)
-- ============================================================

theorem supportMean_le_bound {n : ℕ} (w x : Fin n → ℝ) (B : ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hx : ∀ i, x i ≤ B) :
    supportMean w x ≤ B := by
  unfold supportMean
  have h1 : ∑ i, w i * x i ≤ ∑ i, w i * B :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw_nn i)
  have h2 : ∑ i : Fin n, w i * B = B := by
    have : ∀ i : Fin n, w i * B = B * w i := fun i => mul_comm _ _
    simp_rw [this, ← Finset.mul_sum]
    rw [hw_sum, mul_one]
  linarith

-- ============================================================
-- Theorem 12: Variance is shift-invariant
-- Var[X+c around μ+c] = Var[X around μ]
-- (reparameterization does not change dispersion)
-- ============================================================

theorem supportVariance_shift {n : ℕ} (w x : Fin n → ℝ) (μ c : ℝ) :
    supportVariance w (fun i => x i + c) (μ + c) =
    supportVariance w x μ := by
  unfold supportVariance
  congr 1; ext i
  have : x i + c - (μ + c) = x i - μ := by ring
  rw [this]
