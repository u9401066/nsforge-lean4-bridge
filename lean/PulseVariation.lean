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

-- Reviewed NSForge export, x0 = hi and x1 = lo in the same units.
-- Model SHA-256 b4f94d1cf8600c52af59eb7eede90481389ca3021f77b9d699de01bf4e594fb6
namespace PulseExport
namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (((200 : ℝ) * (x0 - x1)) / (x0 + x1))
def admissible (x0 x1 : ℝ) : Prop := ((0 : ℝ) < x1) ∧ (x1 ≤ x0) ∧ ((x0 + x1) ≠ (0 : ℝ)) ∧ ((200 : ℝ) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (x0 = (x1 + (((value x0 x1) * (x0 + x1)) / (200 : ℝ))))
end NSForgeExport

open NSForgeExport

/-- The exported solution meets the original equation and inherits the existing bounds. -/
theorem solves_ppv {hi lo : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    admissible hi lo ∧ satisfies hi lo ∧
    value hi lo = CRB.pulseVariation hi lo ∧
    0 ≤ value hi lo ∧ value hi lo < 200 := by
  have hp : 0 < hi + lo := by linarith
  refine ⟨⟨hlo, hle, hp.ne', by norm_num⟩, ?_, rfl, CRB.pulseVariation_bounds hlo hle⟩
  unfold satisfies value
  field_simp [hp.ne']
  ring

end PulseExport

namespace PulseExport
open NSForgeExport

/-- Positive rescaling preserves the admissible solution. With a nonunit factor
the low pressure really changes, so PPV alone cannot recover both pressures. -/
theorem scale_ambiguity {hi lo k : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hk : 0 < k) (hne : k ≠ 1) :
    admissible (k * hi) (k * lo) ∧ satisfies (k * hi) (k * lo) ∧
    k * lo ≠ lo ∧ value (k * hi) (k * lo) = value hi lo := by
  obtain ⟨ha, hs, _⟩ := solves_ppv (mul_pos hk hlo) (mul_le_mul_of_nonneg_left hle hk.le)
  refine ⟨ha, hs, ?_, ?_⟩
  · intro he
    apply hne
    exact mul_right_cancel₀ hlo.ne' (he.trans (one_mul lo).symm)
  · unfold value
    rw [← mul_sub, ← mul_add, mul_left_comm (200 : ℝ) k]
    exact mul_div_mul_left _ _ hk.ne'

end PulseExport
