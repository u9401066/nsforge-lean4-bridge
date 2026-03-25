/-
  Deconvolution.lean — Deconvolution & Input Rate Recovery

  Pure mathematics: numerical deconvolution principles for recovering
  drug input rate from plasma concentration data.

  In PK, the plasma response C(t) is the convolution of the input
  function f(t) with the unit impulse response (UIR) h(t):
    C(t) = ∫₀ᵗ f(τ) · h(t-τ) dτ

  Deconvolution recovers f(t) from observed C(t) and known h(t).

  The Loo-Riegelman method extends Wagner-Nelson to multi-compartment
  models, estimating fraction absorbed using:
    F_abs(t) = [C(t) + C_p(t) + ke × AUC(0,t)] / [ke × AUC(0,∞)]

  where C_p(t) represents the peripheral compartment contribution.

  We prove algebraic properties of:
  - Unit impulse response (UIR)
  - Discrete deconvolution steps
  - Loo-Riegelman absorption estimation
  - Input rate recovery from plasma data
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Unit impulse response for a one-compartment model:
    h(t) = ke × exp(-ke × t)
    Represents the plasma concentration response to a unit
    bolus input into the central compartment. -/
noncomputable def uir (ke t : ℝ) : ℝ :=
  ke * Real.exp (-ke * t)

/-- Discrete deconvolution step (point-area method):
    Given observed concentration C_n, UIR values h_i, and
    previously recovered input values f_i, the next input is:
      f_n = (C_n - Σ f_i × h_{n-i} × Δt) / (h_0 × Δt)
    We model the residual subtraction algebraically:
      f_n = (C_n - residual) / (h0 × Δt) -/
noncomputable def deconvStep (Cn residual h0 Δt : ℝ) : ℝ :=
  (Cn - residual) / (h0 * Δt)

/-- Loo-Riegelman absorbed amount (Vd-normalized):
    A_abs(t) = C(t) + Cp(t) + ke × AUC(0,t)
    where Cp(t) is the peripheral compartment amount (normalized).
    Extends Wagner-Nelson by adding the peripheral contribution. -/
noncomputable def lrAbsorbed (ke Ct Cpt AUCt : ℝ) : ℝ :=
  Ct + Cpt + ke * AUCt

/-- Total amount available (same as Wagner-Nelson):
    A_total = ke × AUC(0,∞) -/
noncomputable def lrTotal (ke AUCinf : ℝ) : ℝ :=
  ke * AUCinf

/-- Loo-Riegelman fraction absorbed:
    F_abs(t) = [C(t) + Cp(t) + ke × AUC(0,t)] / [ke × AUC(0,∞)] -/
noncomputable def lrFabs (ke Ct Cpt AUCt AUCinf : ℝ) : ℝ :=
  lrAbsorbed ke Ct Cpt AUCt / lrTotal ke AUCinf

/-- Input rate estimate between two time points:
    R_in(t) = Δ(absorbed) / Δt
    This is the incremental absorption divided by the time interval. -/
noncomputable def inputRate (abs1 abs2 Δt : ℝ) : ℝ :=
  (abs2 - abs1) / Δt

-- ============================================================
-- Theorem 1: UIR at t=0 equals ke
-- The unit impulse response at time zero is the elimination
-- rate constant itself: h(0) = ke × exp(0) = ke.
-- ============================================================

theorem uir_at_zero (ke : ℝ) : uir ke 0 = ke := by
  unfold uir
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: UIR is always positive for ke > 0
-- Since ke > 0 and exp is always positive, h(t) > 0.
-- ============================================================

theorem uir_positive (ke t : ℝ) (hke : 0 < ke) : 0 < uir ke t := by
  unfold uir
  exact mul_pos hke (Real.exp_pos _)

-- ============================================================
-- Theorem 3: UIR scales linearly with ke at t=0
-- h(0) for rate c×ke equals c × h(0) for rate ke.
-- This connects elimination rate to initial response magnitude.
-- ============================================================

theorem uir_zero_linear (ke c : ℝ) : uir (c * ke) 0 = c * uir ke 0 := by
  unfold uir
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 4: Deconvolution of a pure bolus (zero residual)
-- When there is no prior input (residual = 0), the recovered
-- input equals C_n / (h_0 × Δt). This is the base case.
-- ============================================================

theorem deconv_bolus (Cn h0 Δt : ℝ) :
    deconvStep Cn 0 h0 Δt = Cn / (h0 * Δt) := by
  unfold deconvStep
  ring

-- ============================================================
-- Theorem 5: Deconvolution with full residual gives zero input
-- If the residual accounts for all observed concentration,
-- no additional input is needed: f_n = 0.
-- ============================================================

theorem deconv_full_residual (Cn h0 Δt : ℝ) :
    deconvStep Cn Cn h0 Δt = 0 := by
  unfold deconvStep
  simp [sub_self, zero_div]

-- ============================================================
-- Theorem 6: Loo-Riegelman F_abs at t=0 is zero
-- At baseline: C(0)=0, Cp(0)=0, AUC(0,0)=0 → F_abs = 0.
-- ============================================================

theorem lr_fabs_zero (ke AUCinf : ℝ) :
    lrFabs ke 0 0 0 AUCinf = 0 := by
  unfold lrFabs lrAbsorbed lrTotal
  simp [zero_div]

-- ============================================================
-- Theorem 7: Loo-Riegelman F_abs at infinity equals 1
-- As t → ∞: C(∞)=0, Cp(∞)=0, AUC(0,∞) reached fully.
-- F_abs = (0 + 0 + ke×AUC∞) / (ke×AUC∞) = 1.
-- ============================================================

theorem lr_fabs_infinity (ke AUCinf : ℝ) (hke : ke ≠ 0) (hauc : AUCinf ≠ 0) :
    lrFabs ke 0 0 AUCinf AUCinf = 1 := by
  unfold lrFabs lrAbsorbed lrTotal
  simp
  exact ⟨hke, hauc⟩

-- ============================================================
-- Theorem 8: Loo-Riegelman reduces to Wagner-Nelson when Cp=0
-- In a one-compartment model, the peripheral amount Cp(t)=0,
-- and Loo-Riegelman simplifies to Wagner-Nelson.
-- ============================================================

theorem lr_reduces_to_wn (ke Ct AUCt AUCinf : ℝ) :
    lrFabs ke Ct 0 AUCt AUCinf = (Ct + ke * AUCt) / (ke * AUCinf) := by
  unfold lrFabs lrAbsorbed lrTotal
  ring

-- ============================================================
-- Theorem 9: Input rate is zero when absorption doesn't change
-- If A_abs(t₂) = A_abs(t₁), then R_in = 0.
-- ============================================================

theorem input_rate_zero_no_change (abs1 Δt : ℝ) :
    inputRate abs1 abs1 Δt = 0 := by
  unfold inputRate
  simp [sub_self, zero_div]

-- ============================================================
-- Theorem 10: Input rate sign reflects absorption direction
-- If A_abs(t₂) > A_abs(t₁) and Δt > 0, then R_in > 0.
-- Positive input rate means drug is being absorbed.
-- ============================================================

theorem input_rate_positive (abs1 abs2 Δt : ℝ)
    (h_inc : abs1 < abs2) (hΔt : 0 < Δt) :
    0 < inputRate abs1 abs2 Δt := by
  unfold inputRate
  exact div_pos (sub_pos.mpr h_inc) hΔt

-- ============================================================
-- Theorem 11: Deconvolution linearity — scaling input scales output
-- If we scale the observed concentration by α (same residual
-- scale), the recovered input scales by α.
-- ============================================================

theorem deconv_linearity (Cn residual h0 Δt α : ℝ) :
    deconvStep (α * Cn) (α * residual) h0 Δt =
    α * deconvStep Cn residual h0 Δt := by
  unfold deconvStep
  rw [show α * Cn - α * residual = α * (Cn - residual) from by ring]
  rw [mul_div_assoc]

-- ============================================================
-- Theorem 12: Loo-Riegelman F_abs is non-negative
-- With non-negative components, F_abs ≥ 0.
-- ============================================================

theorem lr_fabs_nonneg (ke Ct Cpt AUCt AUCinf : ℝ)
    (hke : 0 ≤ ke) (hCt : 0 ≤ Ct) (hCpt : 0 ≤ Cpt)
    (hAUCt : 0 ≤ AUCt) (hAUCinf : 0 ≤ AUCinf) :
    0 ≤ lrFabs ke Ct Cpt AUCt AUCinf := by
  unfold lrFabs lrAbsorbed lrTotal
  apply div_nonneg
  · linarith [mul_nonneg hke hAUCt]
  · exact mul_nonneg hke hAUCinf
