import Mathlib.Tactic

/-! Relative clearance r, volume v and observed rate ratio q in a linear
one-compartment model with a common reference. No clinical ranges are assumed.
The normalized observation is r / v. Absolute concentration is not observed. -/

namespace ClearanceIdentifiability

/-- Simultaneous rescaling is invisible to the observed ratio. -/
theorem scale_invariance {r v s : ℝ} (hs : 0 < s) :
    s * r / (s * v) = r / v := by
  exact mul_div_mul_left r v hs.ne'

/-- A positive observed ratio permits both a decrease and an increase
when volume is unconstrained. The witnesses differ in clearance. -/
theorem opposite_directions {q : ℝ} (hq : 0 < q) :
    ∃ r₁ v₁ r₂ v₂ : ℝ, 0 < r₁ ∧ 0 < v₁ ∧ 0 < r₂ ∧ 0 < v₂ ∧
      r₁ / v₁ = q ∧ r₂ / v₂ = q ∧ r₁ < 1 ∧ 1 < r₂ := by
  refine ⟨1/2, (1/2)/q, 2, 2/q, by norm_num, by positivity, by norm_num,
    by positivity, ?_, ?_, by norm_num, by norm_num⟩
  · field_simp
  · field_simp

/-- The upper endpoint of a nonempty closed interval gives a necessary
and sufficient condition for strict decrease throughout that interval. -/
theorem decrease_iff {q lo hi : ℝ} (hq : 0 < q) (hl : 0 < lo) (hne : lo ≤ hi) :
    (∀ r v : ℝ, lo ≤ v → v ≤ hi → r / v = q → r < 1) ↔ q * hi < 1 := by
  constructor
  · intro h
    exact h (q * hi) hi hne le_rfl (mul_div_cancel_right₀ q (hl.trans_le hne).ne')
  · intro h r v hv hhi hobs
    rw [(div_eq_iff (hl.trans_le hv).ne').mp hobs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi hq.le) h

/-- Independent knowledge of positive volume removes the ambiguity. -/
theorem unique_given_volume {r₁ r₂ v : ℝ} (hv : 0 < v) (h : r₁ / v = r₂ / v) :
    r₁ = r₂ := by
  exact (div_left_inj' hv.ne').mp h

end ClearanceIdentifiability
