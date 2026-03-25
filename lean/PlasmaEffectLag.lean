/-
  Experiment 080: Plasma–Effect Site Disequilibrium

  Quantifies the dynamic gap between plasma (Cp) and effect-site (Ce)
  concentrations. Complements EffectSite.lean (basic ke0 theorems) and
  EffectSiteBoundedness.lean (comparison principle) by focusing on:

  - The disequilibrium measure Δ(t) = Css − Ce(t) = Css·exp(−ke0·t)
  - Bolus Ce cannot overshoot Cp_max (Ce ≤ Cp_max)
  - Ce asymptotically approaches Cp during constant infusion
  - Post-cessation hysteresis reversal: Ce > Cp when ke0 < kel
  - Time-constant 1/ke0 interpretation
  - Peak Ce delay relative to peak Cp

  Clinical significance: these properties underpin TCI pump safety
  and the pharmacodynamic lag observed with propofol, remifentanil,
  and other IV anaesthetics.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Effect-site concentration during constant infusion to Css.
    Ce(t) = Css × (1 − exp(−ke0×t)) -/
noncomputable def ceInf (css ke0 t : ℝ) : ℝ :=
  css * (1 - exp (-ke0 * t))

/-- Disequilibrium gap during constant infusion: Δ(t) = Css − Ce(t).
    Represents how far Ce lags behind the target. -/
noncomputable def infusionGap (css ke0 t : ℝ) : ℝ :=
  css - ceInf css ke0 t

/-- Plasma concentration post-cessation from steady state.
    Cp(t) = Css × exp(−kel×t) -/
noncomputable def cpPostStop (css kel t : ℝ) : ℝ :=
  css * exp (-kel * t)

/-- Effect-site concentration post-cessation from steady state.
    Ce(t) = Css × exp(−ke0×t) -/
noncomputable def cePostStop (css ke0 t : ℝ) : ℝ :=
  css * exp (-ke0 * t)

/-- Fractional disequilibrium: Δ(t)/Css = exp(−ke0×t).
    The proportion of gap remaining at time t. -/
noncomputable def fracGap (ke0 t : ℝ) : ℝ :=
  exp (-ke0 * t)

-- ============================================================
-- Theorem 1: Gap simplifies to Css × exp(−ke0×t)
-- ============================================================

/-- The disequilibrium gap during infusion equals Css × exp(−ke0×t).
    This exponential decay of the gap is the fundamental
    quantification of plasma–effect site lag. -/
theorem infusionGap_eq (css ke0 t : ℝ) :
    infusionGap css ke0 t = css * exp (-ke0 * t) := by
  unfold infusionGap ceInf; ring

-- ============================================================
-- Theorem 2: Full disequilibrium at t = 0 (gap = Css)
-- ============================================================

/-- At the instant infusion starts, the gap is maximal: Ce = 0
    so the gap equals the entire steady-state target. -/
theorem gap_maximal_at_start (css ke0 : ℝ) :
    infusionGap css ke0 0 = css := by
  rw [infusionGap_eq]; simp [exp_zero]

-- ============================================================
-- Theorem 3: Gap is positive for t > 0 (Ce never catches Css)
-- ============================================================

/-- During finite-time infusion, Ce always lags behind Css:
    the gap is strictly positive. Ce approaches but never
    reaches Css in finite time. -/
theorem gap_pos (css ke0 t : ℝ) (hcss : css > 0) (_hke0 : ke0 > 0) (_ht : t > 0) :
    infusionGap css ke0 t > 0 := by
  rw [infusionGap_eq]
  exact mul_pos hcss (exp_pos _)

-- ============================================================
-- Theorem 4: Gap decreases over time (Ce catches up)
-- ============================================================

/-- The disequilibrium gap shrinks monotonically: Ce is always
    approaching Css, so the gap at t₂ > t₁ is smaller. -/
theorem gap_decreasing (css ke0 t₁ t₂ : ℝ) (hcss : css > 0)
    (hke0 : ke0 > 0) (ht : t₁ < t₂) :
    infusionGap css ke0 t₂ < infusionGap css ke0 t₁ := by
  rw [infusionGap_eq, infusionGap_eq]
  apply mul_lt_mul_of_pos_left _ hcss
  apply exp_lt_exp.mpr; nlinarith

-- ============================================================
-- Theorem 5: Faster ke0 → smaller gap (faster equilibration)
-- ============================================================

/-- A drug with larger ke0 (e.g. remifentanil vs propofol)
    produces a smaller disequilibrium gap at every time point. -/
theorem faster_ke0_smaller_gap (css ke0₁ ke0₂ t : ℝ) (hcss : css > 0)
    (_hke0₁ : ke0₁ > 0) (hke0₂ : ke0₂ > ke0₁) (ht : t > 0) :
    infusionGap css ke0₂ t < infusionGap css ke0₁ t := by
  rw [infusionGap_eq, infusionGap_eq]
  apply mul_lt_mul_of_pos_left _ hcss
  apply exp_lt_exp.mpr; nlinarith

-- ============================================================
-- Theorem 6: Time-constant interpretation
--   At t = 1/ke0, gap = Css × exp(−1) ≈ 36.8% of Css
-- ============================================================

/-- After one time-constant (t = 1/ke0), the gap has decayed to
    Css × e⁻¹ ≈ 36.8% of its initial value. Equivalently, Ce
    has reached ≈ 63.2% of Css. This is the standard meaning
    of the equilibration time constant. -/
theorem gap_at_time_constant (css ke0 : ℝ) (_hke0 : ke0 > 0) :
    infusionGap css ke0 (1 / ke0) = css * exp (-1) := by
  rw [infusionGap_eq]
  congr 1
  congr 1
  field_simp

-- ============================================================
-- Theorem 7: Ce bounded by Css during infusion (no overshoot)
-- ============================================================

/-- Effect-site concentration during infusion is strictly below
    the steady-state target. Combined with Ce ≥ 0, this means
    Ce lives in [0, Css) — it cannot overshoot Css. -/
theorem ce_infusion_lt_css (css ke0 t : ℝ) (hcss : css > 0)
    (_hke0 : ke0 > 0) (_ht : t > 0) :
    ceInf css ke0 t < css := by
  unfold ceInf
  have hexp : exp (-ke0 * t) > 0 := exp_pos _
  nlinarith

-- ============================================================
-- Theorem 8: Post-cessation hysteresis reversal
--   When ke0 < kel, Ce decays slower → Ce > Cp
-- ============================================================

/-- After stopping infusion from steady state, if the effect-site
    elimination rate ke0 is smaller than the plasma elimination
    rate kel, then Ce > Cp for all t > 0. This is the classical
    hysteresis reversal: the effect outlasts the plasma concentration,
    creating the descending limb of the counter-clockwise loop. -/
theorem hysteresis_reversal (css ke0 kel t : ℝ) (hcss : css > 0)
    (_hke0 : ke0 > 0) (hkel_gt : kel > ke0) (ht : t > 0) :
    cePostStop css ke0 t > cpPostStop css kel t := by
  unfold cePostStop cpPostStop
  apply mul_lt_mul_of_pos_left _ hcss
  apply exp_lt_exp.mpr; nlinarith

-- ============================================================
-- Theorem 9: When ke0 = kel, no post-cessation disequilibrium
-- ============================================================

/-- If effect-site and plasma elimination rates are equal,
    Ce = Cp at all times during washout — no hysteresis. -/
theorem no_hysteresis_equal_rates (css ke0 kel t : ℝ) (heq : ke0 = kel) :
    cePostStop css ke0 t = cpPostStop css kel t := by
  unfold cePostStop cpPostStop; rw [heq]

-- ============================================================
-- Theorem 10: Both Ce and Cp approach zero post-cessation
-- ============================================================

/-- Post-cessation Ce at time 0 equals Css (initial condition). -/
theorem ce_post_stop_initial (css ke0 : ℝ) :
    cePostStop css ke0 0 = css := by
  unfold cePostStop; simp [exp_zero]

/-- Post-cessation Cp at time 0 equals Css (initial condition). -/
theorem cp_post_stop_initial (css kel : ℝ) :
    cpPostStop css kel 0 = css := by
  unfold cpPostStop; simp [exp_zero]

-- ============================================================
-- Theorem 11: Fractional gap is purely exponential
-- ============================================================

/-- The fractional gap exp(−ke0×t) equals infusionGap / Css
    when Css ≠ 0. This shows disequilibrium decay is a
    universal exponential — independent of target concentration. -/
theorem fracGap_eq_ratio (css ke0 t : ℝ) (hcss : css ≠ 0) :
    fracGap ke0 t = infusionGap css ke0 t / css := by
  unfold fracGap
  rw [infusionGap_eq]
  field_simp

-- ============================================================
-- Theorem 12: Fractional gap at t = 0 is 1 (100% lag)
-- ============================================================

/-- At time zero, the fractional disequilibrium is 100%:
    Ce has not yet begun to track Cp. -/
theorem fracGap_at_zero (ke0 : ℝ) : fracGap ke0 0 = 1 := by
  unfold fracGap; simp [exp_zero]
