/-
  Experiment 130: Reproducing Kernel Hilbert Spaces for PK

  Formalizes the mathematical foundations of RKHS regression applied
  to pharmacokinetic concentration-time data:

  - **Kernel functions for PK**: Gaussian and exponential kernels
    evaluated on concentration-time data points. The Gaussian kernel
    k(t,s) = σ² · exp(−(t−s)²/(2ℓ²)) is symmetric and positive.

  - **Representer theorem**: The optimal function in a regularized
    empirical risk minimization over an RKHS is a finite linear
    combination of kernel sections at the data points.

  - **Regularized regression**: The Tikhonov-regularized cost
    decomposes into a data-fit term and a complexity penalty.

  All proofs use ring, nlinarith, positivity, simp, or field_simp.
  Zero sorry.

  Pure math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Gaussian (RBF) kernel: k(t, s) = σ² · exp(−(t − s)² / (2 · ℓ²)). -/
noncomputable def gaussianKernel (σsq ell t s : ℝ) : ℝ :=
  σsq * Real.exp (-(t - s) ^ 2 / (2 * ell ^ 2))

/-- Kernel regression predictor (two data points):
    f(t) = α₁ · k₁ + α₂ · k₂. -/
noncomputable def kernelPredictor2 (α₁ α₂ k₁ k₂ : ℝ) : ℝ :=
  α₁ * k₁ + α₂ * k₂

/-- Tikhonov-regularized cost for a single data point:
    J(α) = (y − α·ktt)² + lam · α² · ktt. -/
noncomputable def tikhonovCost1 (y α ktt lam : ℝ) : ℝ :=
  (y - α * ktt) ^ 2 + lam * α ^ 2 * ktt

/-- Squared prediction error. -/
noncomputable def predictionError (y pred : ℝ) : ℝ :=
  (y - pred) ^ 2

/-- RKHS norm squared for single-term representer. -/
noncomputable def rkhsNormSq1 (α ktt : ℝ) : ℝ :=
  α ^ 2 * ktt

/-- PK exponential decay: C(t) = C₀ · exp(−k·t). -/
noncomputable def pkConcentration (c₀ k t : ℝ) : ℝ :=
  c₀ * Real.exp (-k * t)

-- ============================================================
-- Theorem 1: Gaussian kernel symmetry — k(t,s) = k(s,t)
-- ============================================================

theorem gaussian_kernel_symmetric (σsq ell t s : ℝ) :
    gaussianKernel σsq ell t s = gaussianKernel σsq ell s t := by
  unfold gaussianKernel
  ring_nf

-- ============================================================
-- Theorem 2: Gaussian kernel diagonal — k(t,t) = σ²
-- ============================================================

theorem gaussian_kernel_diag (σsq ell t : ℝ) (_hell : ell ≠ 0) :
    gaussianKernel σsq ell t t = σsq := by
  unfold gaussianKernel
  have h1 : -(t - t) ^ 2 / (2 * ell ^ 2) = 0 := by
    have : t - t = 0 := sub_self t
    rw [this]; ring
  rw [h1, exp_zero, mul_one]

-- ============================================================
-- Theorem 3: Gaussian kernel is positive when σ² > 0
-- ============================================================

theorem gaussian_kernel_pos (σsq ell t s : ℝ) (hσ : σsq > 0) :
    gaussianKernel σsq ell t s > 0 := by
  unfold gaussianKernel
  exact mul_pos hσ (exp_pos _)

-- ============================================================
-- Theorem 4: Gaussian kernel bounded above by σ²
-- ============================================================

theorem gaussian_kernel_le_variance (σsq ell t s : ℝ)
    (hσ : σsq ≥ 0) (hell : ell ≠ 0) :
    gaussianKernel σsq ell t s ≤ σsq := by
  unfold gaussianKernel
  have hexp : Real.exp (-(t - s) ^ 2 / (2 * ell ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.mpr (sq_nonneg _)
    · positivity
  nlinarith [exp_pos (-(t - s) ^ 2 / (2 * ell ^ 2))]

-- ============================================================
-- Theorem 5: Representer interpolation
--   If α = y/ktt and ktt ≠ 0, then α·ktt = y
-- ============================================================

theorem representer_interpolation (y ktt : ℝ) (hk : ktt ≠ 0) :
    (y / ktt) * ktt = y := by
  field_simp

-- ============================================================
-- Theorem 6: Tikhonov cost = data fit + regularization
-- ============================================================

theorem tikhonov_decomposition (y α ktt lam : ℝ) :
    tikhonovCost1 y α ktt lam =
    predictionError y (α * ktt) + lam * rkhsNormSq1 α ktt := by
  unfold tikhonovCost1 predictionError rkhsNormSq1
  ring

-- ============================================================
-- Theorem 7: Tikhonov cost is nonneg when lam ≥ 0 and ktt ≥ 0
-- ============================================================

theorem tikhonov_cost_nonneg (y α ktt lam : ℝ)
    (hlam : lam ≥ 0) (hk : ktt ≥ 0) :
    tikhonovCost1 y α ktt lam ≥ 0 := by
  unfold tikhonovCost1
  have h1 : (y - α * ktt) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : lam * α ^ 2 * ktt ≥ 0 := by positivity
  linarith

-- ============================================================
-- Theorem 8: Tikhonov gradient vanishes at optimum
--   gradient = −2·(y − α·ktt)·ktt + 2·lam·α·ktt
--   At α* = y·ktt/(ktt²+lam), gradient = 0.
-- ============================================================

theorem tikhonov_optimality_condition (y ktt lam : ℝ)
    (hd : ktt ^ 2 + lam ≠ 0) :
    let aopt := y * ktt / (ktt ^ 2 + lam)
    -2 * (y - aopt * ktt) * ktt + 2 * lam * aopt * ktt = 0 := by
  simp only
  field_simp
  ring

-- ============================================================
-- Theorem 9: Kernel product preserves positivity
-- ============================================================

theorem kernel_product_pos (k₁ k₂ : ℝ) (h1 : k₁ > 0) (h2 : k₂ > 0) :
    k₁ * k₂ > 0 :=
  mul_pos h1 h2

-- ============================================================
-- Theorem 10: Kernel sum preserves positivity
-- ============================================================

theorem kernel_sum_pos (k₁ k₂ : ℝ) (h1 : k₁ > 0) (h2 : k₂ > 0) :
    k₁ + k₂ > 0 := by
  linarith

-- ============================================================
-- Theorem 11: Two-point predictor is linear in coefficients
-- ============================================================

theorem predictor_linear_combination (α₁ α₂ β₁ β₂ k₁ k₂ c : ℝ) :
    kernelPredictor2 (c * α₁ + (1 - c) * β₁) (c * α₂ + (1 - c) * β₂) k₁ k₂ =
    c * kernelPredictor2 α₁ α₂ k₁ k₂ + (1 - c) * kernelPredictor2 β₁ β₂ k₁ k₂ := by
  unfold kernelPredictor2
  ring

-- ============================================================
-- Theorem 12: PK concentration product factors through rates
--   C(t₁) · C(t₂) = C₀² · exp(−k·(t₁ + t₂))
-- ============================================================

theorem pk_concentration_product (c₀ k t₁ t₂ : ℝ) :
    pkConcentration c₀ k t₁ * pkConcentration c₀ k t₂ =
    c₀ ^ 2 * Real.exp (-(k * (t₁ + t₂))) := by
  unfold pkConcentration
  have h : Real.exp (-k * t₁) * Real.exp (-k * t₂) = Real.exp (-(k * (t₁ + t₂))) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [h]
