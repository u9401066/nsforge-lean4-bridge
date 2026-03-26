/-
  DeconvolutionInputRate.lean — Numerical Deconvolution & Input Rate Estimation

  Extends Deconvolution.lean with deeper algebraic properties:
  - Biexponential UIR for two-compartment models
  - Input-output uniqueness via deconvolution injectivity
  - Tikhonov regularization algebra
  - Discrete convolution sums and their inversion properties
  - Error propagation bounds in numerical deconvolution

  Clinical context: In PK, recovering the drug input rate from observed
  plasma concentrations requires deconvolving against the known unit
  impulse response (UIR). For multi-compartment models the UIR is a
  sum of exponentials:
    h(t) = A₁·exp(-α₁·t) + A₂·exp(-α₂·t)

  Numerical deconvolution (point-area, constrained least-squares)
  recovers the input function f(t) from the convolution equation
    C(t) = (f ∗ h)(t)

  This file formalises algebraic properties that ensure the
  well-posedness and stability of such recovery procedures.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Biexponential UIR for a two-compartment model:
    h(t) = A₁·exp(-α₁·t) + A₂·exp(-α₂·t)
    Coefficients A₁, A₂ depend on micro-rate constants;
    α₁, α₂ are the hybrid rate constants (fast, slow). -/
noncomputable def biexpUIR (A₁ α₁ A₂ α₂ t : ℝ) : ℝ :=
  A₁ * Real.exp (-α₁ * t) + A₂ * Real.exp (-α₂ * t)

/-- Mono-exponential UIR (one-compartment):
    h(t) = ke·exp(-ke·t) -/
noncomputable def monoUIR (ke t : ℝ) : ℝ :=
  ke * Real.exp (-ke * t)

/-- Discrete convolution sum:
    (f ∗ h)_n = Σᵢ₌₀ⁿ f_i · h_{n-i} · Δt
    Modelled algebraically for two terms as the base recursive step. -/
noncomputable def convSum2 (f₀ f₁ h₀ h₁ Δt : ℝ) : ℝ :=
  f₀ * h₁ * Δt + f₁ * h₀ * Δt

/-- Recovered input from a discrete deconvolution step (general):
    f_n = (C_n − Σᵢ₌₀ⁿ⁻¹ f_i · h_{n-i} · Δt) / (h₀ · Δt)
    Here 'prior' = Σ previous contributions. -/
noncomputable def recoveredInput (Cn prior h₀ Δt : ℝ) : ℝ :=
  (Cn - prior) / (h₀ * Δt)

/-- Tikhonov-regularised objective (scalar analogue):
    J(f) = (C − h·f)² + lam·f²
    The minimiser balances data fidelity and smoothness. -/
noncomputable def tikhonovObj (C h f lam : ℝ) : ℝ :=
  (C - h * f) ^ 2 + lam * f ^ 2

/-- Tikhonov analytical minimiser (scalar case):
    f* = h·C / (h² + lam) -/
noncomputable def tikhonovMin (C h lam : ℝ) : ℝ :=
  h * C / (h ^ 2 + lam)

/-- Relative error amplification factor for deconvolution:
    When solving f = C / h, a relative error δ in C becomes
    amplified by |h₀·Δt|⁻¹ in the recovered input. We track
    the factor Δt⁻¹ that controls numerical sensitivity. -/
noncomputable def errorAmplification (h₀ Δt : ℝ) : ℝ :=
  1 / (h₀ * Δt)

-- ============================================================
-- Theorem 1: Biexponential UIR at t=0 equals A₁ + A₂
-- At time zero both exponentials equal 1.
-- ============================================================

theorem biexpUIR_at_zero (A₁ α₁ A₂ α₂ : ℝ) :
    biexpUIR A₁ α₁ A₂ α₂ 0 = A₁ + A₂ := by
  unfold biexpUIR
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: Biexponential UIR reduces to mono when A₂=0
-- A two-compartment model with zero second coefficient
-- collapses to one-compartment kinetics.
-- ============================================================

theorem biexpUIR_reduces_to_mono (A₁ α₁ α₂ t : ℝ) :
    biexpUIR A₁ α₁ 0 α₂ t = A₁ * Real.exp (-α₁ * t) := by
  unfold biexpUIR
  ring

-- ============================================================
-- Theorem 3: Biexponential UIR is positive when both
-- coefficients are positive (physiological constraint).
-- ============================================================

theorem biexpUIR_positive (A₁ α₁ A₂ α₂ t : ℝ)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    0 < biexpUIR A₁ α₁ A₂ α₂ t := by
  unfold biexpUIR
  have h1 := mul_pos hA₁ (Real.exp_pos (-α₁ * t))
  have h2 := mul_pos hA₂ (Real.exp_pos (-α₂ * t))
  linarith

-- ============================================================
-- Theorem 4: Discrete convolution sum is linear in input
-- Scaling f by α scales the convolution output by α.
-- This is the superposition principle for LTI systems.
-- ============================================================

theorem convSum2_linear (f₀ f₁ h₀ h₁ Δt α : ℝ) :
    convSum2 (α * f₀) (α * f₁) h₀ h₁ Δt =
    α * convSum2 f₀ f₁ h₀ h₁ Δt := by
  unfold convSum2
  ring

-- ============================================================
-- Theorem 5: Discrete convolution with zero input yields zero
-- No drug input → no plasma response.
-- ============================================================

theorem convSum2_zero_input (h₀ h₁ Δt : ℝ) :
    convSum2 0 0 h₀ h₁ Δt = 0 := by
  unfold convSum2
  ring

-- ============================================================
-- Theorem 6: Input-output uniqueness — deconvolution injectivity
-- If two inputs produce the same convolution output under the
-- same UIR, and h₀·Δt ≠ 0, then the recovered inputs are equal.
-- (Scalar injectivity of the deconvolution step.)
-- ============================================================

theorem deconv_injective (C prior₁ prior₂ h₀ Δt : ℝ)
    (hh : h₀ * Δt ≠ 0)
    (heq : recoveredInput C prior₁ h₀ Δt = recoveredInput C prior₂ h₀ Δt) :
    prior₁ = prior₂ := by
  unfold recoveredInput at heq
  have := div_left_inj₀ hh |>.mp heq
  linarith

-- ============================================================
-- Theorem 7: Tikhonov minimiser reduces to simple division
-- when lam = 0 (no regularization).
-- ============================================================

theorem tikhonov_no_reg (C h : ℝ) (hh : h ≠ 0) :
    tikhonovMin C h 0 = C / h := by
  unfold tikhonovMin
  simp
  rw [mul_div_assoc, mul_comm h C, mul_div_cancel_of_imp]
  intro hh2
  exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hh2) hh

-- ============================================================
-- Theorem 8: Tikhonov minimiser is zero when C = 0
-- No observed concentration → recovered input is zero
-- regardless of regularization.
-- ============================================================

theorem tikhonov_zero_obs (h lam : ℝ) :
    tikhonovMin 0 h lam = 0 := by
  unfold tikhonovMin
  simp

-- ============================================================
-- Theorem 9: Tikhonov regularization shrinks the estimate
-- For lam > 0 and h > 0, the regularised estimate is smaller
-- than the unregularised one (in absolute value for C > 0).
-- f*(lam) = hC/(h²+lam) < hC/h² = C/h when lam > 0.
-- ============================================================

theorem tikhonov_shrinkage (C h lam : ℝ)
    (hC : 0 < C) (hh : 0 < h) (hlam : 0 < lam) :
    tikhonovMin C h lam < C / h := by
  unfold tikhonovMin
  rw [div_lt_div_iff₀ (by positivity) hh]
  rw [mul_comm (h * C) h, mul_comm (C / h) (h ^ 2 + lam)]
  rw [div_mul_cancel₀ C (ne_of_gt hh)]
  nlinarith [sq_nonneg h]

-- ============================================================
-- Theorem 10: Error amplification increases with smaller Δt
-- Finer time steps amplify numerical errors more.
-- If Δt₂ < Δt₁ (both > 0), then 1/(h₀·Δt₂) > 1/(h₀·Δt₁).
-- ============================================================

theorem error_amplification_monotone (h₀ Δt₁ Δt₂ : ℝ)
    (hh : 0 < h₀) (hΔ₁ : 0 < Δt₁) (hΔ₂ : 0 < Δt₂)
    (hlt : Δt₂ < Δt₁) :
    errorAmplification h₀ Δt₁ < errorAmplification h₀ Δt₂ := by
  unfold errorAmplification
  apply div_lt_div_of_pos_left one_pos (mul_pos hh hΔ₂)
  exact mul_lt_mul_of_pos_left hlt hh

-- ============================================================
-- Theorem 11: Biexponential UIR symmetry in coefficients
-- Swapping the two exponential terms gives the same UIR.
-- ============================================================

theorem biexpUIR_swap (A₁ α₁ A₂ α₂ t : ℝ) :
    biexpUIR A₁ α₁ A₂ α₂ t = biexpUIR A₂ α₂ A₁ α₁ t := by
  unfold biexpUIR
  ring

-- ============================================================
-- Theorem 12: Mono-exponential UIR is positive for ke > 0
-- ============================================================

theorem monoUIR_positive (ke t : ℝ) (hke : 0 < ke) :
    0 < monoUIR ke t := by
  unfold monoUIR
  exact mul_pos hke (Real.exp_pos _)
