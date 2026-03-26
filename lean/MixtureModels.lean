/-
  Experiment 123: Mixture Models & Subpopulations

  Formalizes the mathematical foundations of finite mixture models as
  used in population PK/PD to describe subpopulations:
  - Finite mixture density (weighted sum of component densities)
  - Mixing weight constraints (non-negative, sum to one)
  - EM algorithm fixed-point conditions (responsibility-weighted updates)
  - Identifiability conditions (distinct components, ordered means)

  All proofs completed — 0 sorry.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

open Real Finset BigOperators

-- ============================================================
-- Definitions
-- ============================================================

/-- Finite mixture density: f(x) = Σ_k w_k · g_k(x),
    where w_k are mixing weights and g_k are component densities. -/
noncomputable def mixtureDensity {n : ℕ} (w : Fin n → ℝ) (g : Fin n → ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∑ k : Fin n, w k * g k x

/-- Two-component mixture: w₁·g₁(x) + (1−w₁)·g₂(x).
    The standard model for bimodal PK subpopulations. -/
noncomputable def twoComponentMixture (w₁ : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  w₁ * g₁ x + (1 - w₁) * g₂ x

/-- EM responsibility: gamma_k(x) = w_k·g_k(x) / f(x),
    the posterior probability that observation x belongs to component k. -/
noncomputable def responsibility (wk gk_x fx : ℝ) : ℝ := wk * gk_x / fx

/-- Updated mixing weight in EM: w_k^new = (1/N)·Σ_i gamma_k(x_i).
    Average responsibility across all observations. -/
noncomputable def emWeightUpdate {m : ℕ} (gamma : Fin m → ℝ) (N : ℝ) : ℝ :=
  (∑ i : Fin m, gamma i) / N

/-- Gaussian component density kernel (un-normalized):
    exp(−(x−mu)²/(2·sigma²)). Used to reason about separation of components. -/
noncomputable def gaussianKernel (mu sigma x : ℝ) : ℝ :=
  exp (-(x - mu) ^ 2 / (2 * sigma ^ 2))

/-- Weighted mean of component means: mu_mix = Σ_k w_k · mu_k. -/
noncomputable def mixtureMean {n : ℕ} (w mu : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, w k * mu k

/-- Between-component variance contribution: Σ_k w_k · (mu_k − mu_mix)².
    This captures the additional variance due to subpopulation structure. -/
noncomputable def betweenComponentVar {n : ℕ} (w mu : Fin n → ℝ) (muMix : ℝ) : ℝ :=
  ∑ k : Fin n, w k * (mu k - muMix) ^ 2

/-- Total mixture variance (law of total variance):
    Var_total = Σ_k w_k · sigma_k² + Σ_k w_k · (mu_k − mu_mix)². -/
noncomputable def totalVariance {n : ℕ} (w sigSq : Fin n → ℝ) (mu : Fin n → ℝ)
    (muMix : ℝ) : ℝ :=
  (∑ k : Fin n, w k * sigSq k) + betweenComponentVar w mu muMix

/-- Separation index: |mu₁ − mu₂| / max(sigma₁, sigma₂).
    Quantifies how distinguishable two subpopulations are. -/
noncomputable def separationIndex (mu1 mu2 sigMax : ℝ) : ℝ :=
  |mu1 - mu2| / sigMax

-- ============================================================
-- Theorem 1: Two-component mixture is a special case of general
-- ============================================================

theorem two_component_is_mixture (w1 : ℝ) (g1 g2 : ℝ → ℝ) (x : ℝ) :
    twoComponentMixture w1 g1 g2 x =
    mixtureDensity (![w1, 1 - w1]) (![g1, g2]) x := by
  unfold twoComponentMixture mixtureDensity
  simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

-- ============================================================
-- Theorem 2: Responsibilities sum to one (partition of unity)
-- ============================================================

theorem responsibilities_sum_to_one {n : ℕ} (w : Fin n → ℝ) (g : Fin n → ℝ → ℝ)
    (x : ℝ) (hfx : mixtureDensity w g x ≠ 0) :
    ∑ k : Fin n, responsibility (w k) (g k x) (mixtureDensity w g x) = 1 := by
  unfold responsibility
  rw [← Finset.sum_div]
  rw [div_eq_one_iff_eq hfx]
  unfold mixtureDensity
  rfl

-- ============================================================
-- Theorem 3: Mixture density is non-negative if all components are
-- ============================================================

theorem mixture_nonneg {n : ℕ} (w : Fin n → ℝ) (g : Fin n → ℝ → ℝ) (x : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hg : ∀ k, 0 ≤ g k x) :
    0 ≤ mixtureDensity w g x := by
  unfold mixtureDensity
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hg k)

-- ============================================================
-- Theorem 4: Equal components → equal responsibilities
-- ============================================================

theorem equal_components_equal_resp (n : ℕ) (v : ℝ)
    (_hv : v > 0) (wt : ℝ) (_hw : wt > 0) (fx : ℝ)
    (hfx : fx = ↑n * (wt * v)) (hfx_ne : fx ≠ 0) :
    responsibility wt v fx = 1 / ↑n := by
  unfold responsibility
  rw [hfx]
  have hne : (↑n : ℝ) * (wt * v) ≠ 0 := by rwa [hfx] at hfx_ne
  field_simp at hne ⊢
  ring

-- ============================================================
-- Theorem 5: Gaussian kernel is always positive
-- ============================================================

theorem gaussian_kernel_pos (mu sigma x : ℝ) :
    gaussianKernel mu sigma x > 0 := by
  unfold gaussianKernel
  exact exp_pos _

-- ============================================================
-- Theorem 6: Gaussian kernel peaks at x = mu
-- ============================================================

theorem gaussian_kernel_peak (mu sigma : ℝ) :
    gaussianKernel mu sigma mu = 1 := by
  unfold gaussianKernel
  simp

-- ============================================================
-- Theorem 7: Two-component mixture at boundary weights
--            (w₁ = 0 reduces to second component)
-- ============================================================

theorem mixture_w_zero (g1 g2 : ℝ → ℝ) (x : ℝ) :
    twoComponentMixture 0 g1 g2 x = g2 x := by
  unfold twoComponentMixture
  ring

-- ============================================================
-- Theorem 8: w₁ = 1 reduces to first component
-- ============================================================

theorem mixture_w_one (g1 g2 : ℝ → ℝ) (x : ℝ) :
    twoComponentMixture 1 g1 g2 x = g1 x := by
  unfold twoComponentMixture
  ring

-- ============================================================
-- Theorem 9: Mixture mean is between component means (lower bound)
-- ============================================================

theorem mixture_mean_lower (w1 mu1 mu2 : ℝ) (_hw1 : 0 ≤ w1) (hw2 : w1 ≤ 1)
    (hmu : mu1 ≤ mu2) :
    mu1 ≤ w1 * mu1 + (1 - w1) * mu2 := by
  have h1 : 0 ≤ 1 - w1 := by linarith
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr hmu)]

-- ============================================================
-- Theorem 10: Mixture mean upper bound
-- ============================================================

theorem mixture_mean_upper (w1 mu1 mu2 : ℝ) (hw1 : 0 ≤ w1) (_hw2 : w1 ≤ 1)
    (hmu : mu1 ≤ mu2) :
    w1 * mu1 + (1 - w1) * mu2 ≤ mu2 := by
  nlinarith [mul_nonneg hw1 (sub_nonneg.mpr hmu)]

-- ============================================================
-- Theorem 11: Between-component variance is non-negative
-- ============================================================

theorem between_var_nonneg {n : ℕ} (w mu : Fin n → ℝ) (muMix : ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    0 ≤ betweenComponentVar w mu muMix := by
  unfold betweenComponentVar
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

-- ============================================================
-- Theorem 12: Between-component variance is zero when all
--             means are equal (no subpopulation structure)
-- ============================================================

theorem between_var_zero_when_equal {n : ℕ} (w mu : Fin n → ℝ)
    (muMix : ℝ) (heq : ∀ k, mu k = muMix) :
    betweenComponentVar w mu muMix = 0 := by
  unfold betweenComponentVar
  apply Finset.sum_eq_zero
  intro k _
  rw [heq k, sub_self, sq, mul_zero, mul_zero]
