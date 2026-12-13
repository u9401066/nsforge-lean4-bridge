/-
SPDX-License-Identifier: MIT
Selected material by Takashi Ogawa (2026).
Source: https://github.com/takashi-ogawa-md/repeated-dosing-lean/tree/cd581c3457ff7bb27c7aa8c856f1b37a629e2f52
License: licenses/repeated-dosing-lean.txt
Modified for Bridge: combined excerpts, narrowed imports, isolated namespace
and adjusted sections/attributes. The local file is checked independently.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace ClinicalReuse.RepeatedDosing

noncomputable section

-- RepeatedDosing/Geometric.lean

/-- The formula `a / (1 - r)`. For `0 ≤ r < 1` it is the steady-state peak, the limit of the
peaks (`tendsto_peak`). For `r = 1` the value `0` comes from the division convention `x / 0 = 0`
and has no meaning. -/
def peakSS (a r : ℝ) : ℝ :=
  a / (1 - r)

/-- For `r ≠ 1`, `peakSS a r` is a fixed point of "decay over one interval, then give a dose". -/
theorem peakSS_fixed (a : ℝ) {r : ℝ} (hr : r ≠ 1) : r * peakSS a r + a = peakSS a r := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  unfold peakSS
  field_simp
  ring

open Real Filter Topology

-- RepeatedDosing/Infusion.lean

/-- Concentration during a constant-rate infusion started at time `0`:
`R₀ / (k V) · (1 - exp (-k t))` (meant for `k > 0`, `V > 0` and `t ≥ 0`; for `k = 0` or `V = 0`
the value is `0` by the division convention). -/
def infusionConc (R₀ V k t : ℝ) : ℝ :=
  R₀ / (k * V) * (1 - exp (-(k * t)))

/-- The formula `R₀ / (k V)`. For `k > 0` it is the limit of `infusionConc` as `t → ∞`
(`tendsto_infusionConc`, for any `R₀` and `V`); read as the steady-state concentration of a
constant-rate infusion, it is meant for `k > 0` and `V > 0`. For `k = 0` or `V = 0` the value
`0` comes from the division convention and has no meaning. -/
def infusionSS (R₀ V k : ℝ) : ℝ :=
  R₀ / (k * V)

/-- No drug at the start of the infusion. -/
theorem infusionConc_zero (R₀ V k : ℝ) : infusionConc R₀ V k 0 = 0 := by
  simp [infusionConc]

/-- For `k ≠ 0` and `V ≠ 0`, the infusion formula solves the model equation
`C' = R₀ / V - k C`. -/
theorem hasDerivAt_infusionConc {R₀ V k : ℝ} (hk : k ≠ 0) (hV : V ≠ 0) (t : ℝ) :
    HasDerivAt (infusionConc R₀ V k) (R₀ / V - k * infusionConc R₀ V k t) t := by
  have h1 : HasDerivAt (fun t => exp (-(k * t))) (exp (-(k * t)) * -(k * 1)) t :=
    ((hasDerivAt_id t).const_mul k).neg.exp
  have h2 := (h1.const_sub 1).const_mul (R₀ / (k * V))
  unfold infusionConc
  convert h2 using 1
  field_simp
  ring

/-- Uniqueness (for `k ≠ 0` and `V ≠ 0`): every solution of `C' = R₀ / V - k C` with `C 0 = 0`
is the infusion formula. The equation is assumed for every real `t` (also `t < 0`); uniqueness
among functions that satisfy it only for `t ≥ 0` is not proved here. (For `k = 0` the formula
returns `0` by the division convention, while the solution is `R₀ t / V`.) -/
theorem infusion_unique {R₀ V k : ℝ} (hk : k ≠ 0) (hV : V ≠ 0) {C : ℝ → ℝ}
    (hC : ∀ t, HasDerivAt C (R₀ / V - k * C t) t) (h0 : C 0 = 0) (t : ℝ) :
    C t = infusionConc R₀ V k t := by
  set g : ℝ → ℝ := fun t => (C t - infusionConc R₀ V k t) * exp (k * t) with hg
  have hderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have he : HasDerivAt (fun t => exp (k * t)) (exp (k * t) * (k * 1)) t :=
      ((hasDerivAt_id t).const_mul k).exp
    have := ((hC t).sub (hasDerivAt_infusionConc (R₀ := R₀) hk hV t)).mul he
    convert this using 1
    simp only [Pi.sub_apply]
    ring
  have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun t => (hderiv t).deriv) t 0
  simp only [hg, h0, infusionConc_zero, sub_zero, mul_zero, exp_zero, mul_one] at hconst
  have hpos : exp (k * t) ≠ 0 := (exp_pos _).ne'
  have : C t - infusionConc R₀ V k t = 0 := by
    rcases mul_eq_zero.mp hconst with h | h
    · exact h
    · exact absurd h hpos
  linarith

/-- For `k > 0` (any `R₀` and `V`), `infusionConc` tends to the formula
`infusionSS R₀ V k = R₀ / (k V)` as `t → ∞`; for `V > 0` this limit is the steady-state
concentration. -/
theorem tendsto_infusionConc (R₀ V : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (infusionConc R₀ V k) atTop (𝓝 (infusionSS R₀ V k)) := by
  have he : Tendsto (fun t => exp (-(k * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have h := (he.const_sub (1 : ℝ)).const_mul (R₀ / (k * V))
  rw [sub_zero, mul_one] at h
  exact h

end
end ClinicalReuse.RepeatedDosing
