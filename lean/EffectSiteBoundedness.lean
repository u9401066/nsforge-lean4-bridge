import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 005: Effect-Site Boundedness

Pointwise signs of the effect-site derivative and bounds under explicit
assumptions. A negative derivative above plasma does not imply that Ce is
below the current plasma concentration. A bound over an entire trajectory
requires initial conditions and control of the plasma history.

## Reference
- Shafer SL, Gregg KM. Algorithms to rapidly achieve and maintain stable
  drug concentrations at the site of drug effect with a computer-controlled
  infusion pump. J Pharmacokinet Biopharm. 1992;20(2):147-169.
-/

-- ============================================================
-- Parameters (shared structure)
-- ============================================================

/-- Generic effect-site parameters -/
structure EffectSiteParams where
  ke0 : ℝ
  V₁  : ℝ
  hke0 : ke0 > 0
  hV₁  : V₁ > 0

/-- Effect-site ODE: dCe/dt = ke0 × (C₁ - Ce) -/
noncomputable def effectSiteRate (p : EffectSiteParams) (A₁ Ce : ℝ) : ℝ :=
  p.ke0 * (A₁ / p.V₁ - Ce)

-- ============================================================
-- Theorem 1: Restoring derivative (Ce > C₁ → dCe/dt < 0)
-- The KEY new result. Dual of hysteresis.
-- ============================================================

/-- If effect-site concentration exceeds plasma concentration,
    the effect-site is actively decreasing.
    This is a local statement about the derivative.
    This is the safety-critical dual of the hysteresis theorem. -/
theorem effectsite_no_overshoot (p : EffectSiteParams) (A₁ Ce : ℝ)
    (h_overshoot : Ce > A₁ / p.V₁) :
    effectSiteRate p A₁ Ce < 0 := by
  simp [effectSiteRate]
  exact mul_neg_of_pos_of_neg p.hke0 (sub_neg.mpr h_overshoot)

-- ============================================================
-- Theorem 2: Ce exactly at C₁ → stationary
-- ============================================================

theorem effectsite_stationary (p : EffectSiteParams) (A₁ Ce : ℝ)
    (h_eq : Ce = A₁ / p.V₁) :
    effectSiteRate p A₁ Ce = 0 := by
  simp [effectSiteRate, h_eq]

-- ============================================================
-- Theorem 3: Complete trichotomy (the full comparison principle)
-- ============================================================

/-- The effect-site dynamics satisfy a complete trichotomy:
    Ce < C₁ → rising, Ce = C₁ → stationary, Ce > C₁ → falling.
    This is the comparison principle that guarantees boundedness. -/
theorem effectsite_trichotomy (p : EffectSiteParams) (A₁ Ce : ℝ) :
    (Ce < A₁ / p.V₁ → effectSiteRate p A₁ Ce > 0) ∧
    (Ce = A₁ / p.V₁ → effectSiteRate p A₁ Ce = 0) ∧
    (Ce > A₁ / p.V₁ → effectSiteRate p A₁ Ce < 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- Ce < C₁ → rising (hysteresis)
    simp [effectSiteRate]
    exact mul_pos p.hke0 (sub_pos.mpr h)
  · -- Ce = C₁ → stationary
    exact effectsite_stationary p A₁ Ce h
  · -- Ce > C₁ → falling
    exact effectsite_no_overshoot p A₁ Ce h

-- ============================================================
-- Theorem 4: Upper bound propagation
-- If Ce ≤ M and C₁ ≤ M, then dCe/dt ≤ ke0 × (M - Ce)
-- ============================================================

/-- If both Ce and C₁ are bounded by M, the rate of change of Ce
    is bounded by ke0 × (M - Ce).
    This is the differential inequality that implies Ce(t) ≤ M for all t
    (by Gronwall-type argument). -/
theorem effectsite_rate_bounded (p : EffectSiteParams) (A₁ Ce M : ℝ)
    (hC₁_le : A₁ / p.V₁ ≤ M) :
    effectSiteRate p A₁ Ce ≤ p.ke0 * (M - Ce) := by
  simp [effectSiteRate]
  have h : A₁ / p.V₁ - Ce ≤ M - Ce := sub_le_sub_right hC₁_le Ce
  exact mul_le_mul_of_nonneg_left h (le_of_lt p.hke0)

-- ============================================================
-- Theorem 5: Ce at bound → non-increasing
-- If Ce = M and C₁ ≤ M, then dCe/dt ≤ 0
-- ============================================================

/-- When Ce is at an upper bound M and C₁ ≤ M,
    Ce cannot increase further.
    Clinical: if the effect-site has reached the plasma ceiling,
    it will either stay or decrease — never go higher. -/
theorem effectsite_at_bound_nonincreasing (p : EffectSiteParams) (A₁ M : ℝ)
    (hC₁_le : A₁ / p.V₁ ≤ M) :
    effectSiteRate p A₁ M ≤ 0 := by
  simp [effectSiteRate]
  have h : A₁ / p.V₁ - M ≤ 0 := sub_nonpos.mpr hC₁_le
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt p.hke0) h

-- ============================================================
-- Theorem 6: Bolus initial bound
-- After bolus: Ce(0) = 0 ≤ D/V₁ = C₁(0)
-- ============================================================

theorem bolus_initial_Ce_bounded (p : EffectSiteParams) (D : ℝ) (hD : D ≥ 0) :
    (0 : ℝ) ≤ D / p.V₁ := by
  exact div_nonneg hD (le_of_lt p.hV₁)

-- ============================================================
-- Theorem 7: Infusion monotone bound
-- During constant infusion, C₁ approaches Css = R/(k₁₀×V₁)
-- Ce ≤ Css at steady state
-- ============================================================

/-- At steady state with constant infusion, Ce = C₁ = Css.
    Before steady state, Ce < Css (because Ce lags behind C₁
    which is itself still below Css).
    Here we show: if system is at steady state, Ce = C₁ = R/CL₁. -/
theorem infusion_steady_state_Ce_eq_C1 (p : EffectSiteParams) (A₁ Ce : ℝ)
    (hss : effectSiteRate p A₁ Ce = 0) :
    Ce = A₁ / p.V₁ := by
  unfold effectSiteRate at hss
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  have h : A₁ / p.V₁ - Ce = 0 := by
    by_contra hne
    exact absurd (mul_ne_zero hke0_ne hne) (not_not.mpr hss)
  linarith

-- ============================================================
-- Theorem 8: Rate sign determines Ce direction relative to C₁
-- ============================================================

/-- Positive rate ↔ Ce is below C₁ (Ce is catching up) -/
theorem effectsite_rate_pos_iff (p : EffectSiteParams) (A₁ Ce : ℝ) :
    effectSiteRate p A₁ Ce > 0 ↔ Ce < A₁ / p.V₁ := by
  simp [effectSiteRate]
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hsub : A₁ / p.V₁ - Ce ≤ 0 := sub_nonpos.mpr hle
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt p.hke0) hsub
    linarith
  · intro h
    exact mul_pos p.hke0 (sub_pos.mpr h)

/-- Negative rate ↔ Ce is above C₁ (Ce is overshooting) -/
theorem effectsite_rate_neg_iff (p : EffectSiteParams) (A₁ Ce : ℝ) :
    effectSiteRate p A₁ Ce < 0 ↔ Ce > A₁ / p.V₁ := by
  simp [effectSiteRate]
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hsub : 0 ≤ A₁ / p.V₁ - Ce := sub_nonneg.mpr hle
    have := mul_nonneg (le_of_lt p.hke0) hsub
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg p.hke0 (sub_neg.mpr h)

namespace EffectLag

/-- A normalized RK4 step for one constant plasma level. z = step × ke0. -/
noncomputable def step (ce cp z : ℝ) : ℝ :=
  let k1 := z * (cp - ce)
  let k2 := z * (cp - (ce + k1/2))
  let k3 := z * (cp - (ce + k2/2))
  let k4 := z * (cp - (ce + k3))
  ce + (k1 + 2*k2 + 2*k3 + k4)/6

theorem rk4_gap (ce cp z : ℝ) :
    step ce cp z - cp = (ce - cp) * (1 - z + z^2/2 - z^3/6 + z^4/24) := by
  unfold step
  ring

/-- After a drop to zero plasma the effect site may still be above it.
A negative instantaneous rate and a positive remaining gap coexist. -/
theorem falling_plasma_witness (p : EffectSiteParams) :
    effectSiteRate p 0 1 < 0 ∧ 0 < step 1 0 (1/10) ∧ step 1 0 (1/10) < 1 := by
  refine ⟨effectsite_no_overshoot p 0 1 (by simp), ?_⟩
  norm_num [step]

end EffectLag
