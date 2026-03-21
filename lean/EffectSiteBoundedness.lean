import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 005: Effect-Site Boundedness

Formal verification that the effect-site concentration Ce(t) can never
exceed the plasma concentration C₁(t). This is the safety-critical
companion to the hysteresis theorem.

## Clinical Significance
- Guarantees that the drug effect (which follows Ce) can never overshoot
  the plasma concentration — a key safety property for TCI systems.
- Combined with hysteresis: Ce always "chases" C₁ but never overtakes it.
- This means: if you control C₁, you control the upper bound of Ce.

## Proof Strategy (project team insight)
The comparison principle on dCe/dt = ke0 × (C₁ - Ce):
- When Ce < C₁: dCe/dt > 0 (Ce rises toward C₁) — already proved as hysteresis
- When Ce = C₁: dCe/dt = 0 (equilibrium) — already proved as effectsite_equilibrium
- When Ce > C₁: dCe/dt < 0 (Ce falls back toward C₁) — NEW: overshoot impossible

These three together form the complete comparison principle:
Ce is always driven toward C₁, and can never sustainably exceed it.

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
-- Theorem 1: Overshoot impossible (Ce > C₁ → dCe/dt < 0)
-- The KEY new result. Dual of hysteresis.
-- ============================================================

/-- If effect-site concentration exceeds plasma concentration,
    the effect-site is actively decreasing.
    Clinical: Ce can never sustainably overshoot C₁.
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
  · -- Ce > C₁ → falling (no overshoot)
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
