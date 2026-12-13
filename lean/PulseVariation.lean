import Mathlib.Tactic

namespace CRB

noncomputable def pulseVariation (hi lo : ℝ) : ℝ := 200 * (hi - lo) / (hi + lo)

/-- The respiratory metric is bounded throughout the admissible upstream parameter domain. -/
theorem pulseVariation_bounds {hi lo : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    0 ≤ pulseVariation hi lo ∧ pulseVariation hi lo < 200 := by
  have hp : 0 < hi + lo := by linarith
  unfold pulseVariation
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hp.le
  · apply (div_lt_iff₀ hp).2
    linarith

end CRB
