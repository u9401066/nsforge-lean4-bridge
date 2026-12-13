/-
SPDX-License-Identifier: MIT
Selected material by Takashi Ogawa (2026).
Source: https://github.com/takashi-ogawa-md/lq-model-lean/tree/a651f28076321d92d25067089924b00c0089ec1f
License: licenses/lq-model-lean.txt
Modified for Bridge: combined excerpts, narrowed imports, isolated namespace
and adjusted sections/attributes. The local file is checked independently.
-/
import Mathlib.Tactic

namespace ClinicalReuse.LQ

noncomputable section

-- LQ/Basic.lean

noncomputable def BED (x D d : ℝ) : ℝ := D * (1 + d / x)

/-- Equivalent dose in fractions of `r` Gy: `EQD_r = BED / (1 + r/x)`. -/
noncomputable def EQD (x r D d : ℝ) : ℝ := BED x D d / (1 + r / x)

/-- Equivalent dose in 2-Gy fractions: `EQD2 = BED / (1 + 2/x)`. -/
noncomputable def EQD2 (x D d : ℝ) : ℝ := EQD x 2 D d

/-- For `x > 0`: `BED = D (d + x) / x`. -/
theorem BED_eq_div {x : ℝ} (hx : 0 < x) (D d : ℝ) : BED x D d = D * (d + x) / x := by
  unfold BED; field_simp; ring

/-- For `x > 0` and `r ≥ 0`: `EQD_r = D (d + x) / (r + x)`. -/
theorem EQD_eq {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (D d : ℝ) :
    EQD x r D d = D * (d + x) / (r + x) := by
  have h1 : r + x ≠ 0 := by positivity
  unfold EQD BED
  field_simp
  ring

/-- For `x > 0`: `EQD2 = D (d + x) / (2 + x)`. -/
theorem EQD2_eq {x : ℝ} (hx : 0 < x) (D d : ℝ) : EQD2 x D d = D * (d + x) / (2 + x) :=
  EQD_eq hx (by norm_num) D d

-- LQ/Conversion.lean

noncomputable def convert (x d₁ d₂ D : ℝ) : ℝ := D * (d₁ + x) / (d₂ + x)

/-- The converted schedule has the same BED as the original one. -/
theorem BED_convert {x d₁ d₂ : ℝ} (hx : 0 < x) (hd₂ : 0 ≤ d₂) (D : ℝ) :
    BED x (convert x d₁ d₂ D) d₂ = BED x D d₁ := by
  have h : d₂ + x ≠ 0 := by positivity
  rw [BED_eq_div hx, BED_eq_div hx]
  unfold convert
  field_simp

/-- `EQD2` is the conversion to 2-Gy fractions. -/
theorem EQD2_eq_convert {x : ℝ} (hx : 0 < x) (D d : ℝ) : EQD2 x D d = convert x d 2 D := by
  rw [EQD2_eq hx]; rfl

end
end ClinicalReuse.LQ
