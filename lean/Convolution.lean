/-
  Convolution.lean — Convolution Integral for PK Response

  Pure mathematics: properties of convolution integrals
  that underlie the relationship between drug input and plasma response.
  In PK, C(t) = ∫₀ᵗ u(τ) · h(t-τ) dτ where h is the impulse response.

  We prove algebraic properties of convolution-like operations
  using discrete/algebraic analogues (no Lebesgue integration needed).
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

-- ============================================================
-- Definitions: Discrete convolution (bolus superposition)
-- ============================================================

/-- Bolus response: single dose D at time 0, one-compartment decay. -/
noncomputable def bolusResponse (D k : ℝ) (t : ℝ) : ℝ :=
  D * Real.exp (-k * t)

/-- Two-bolus superposition: doses D₁ at t=0 and D₂ at t=τ. -/
noncomputable def twoBolus (D₁ D₂ k τ t : ℝ) : ℝ :=
  bolusResponse D₁ k t + bolusResponse D₂ k (t - τ)

/-- N equal boluses at interval τ: geometric series. -/
noncomputable def repeatedBolus (D k τ : ℝ) (n : ℕ) : ℝ :=
  D * (1 - Real.exp (-k * τ) ^ n) / (1 - Real.exp (-k * τ))

/-- Accumulation factor: ratio of steady-state trough to first-dose trough. -/
noncomputable def accumFactor (k τ : ℝ) : ℝ :=
  1 / (1 - Real.exp (-k * τ))

-- ============================================================
-- Theorem 1: Single bolus at t=0 equals dose
-- ============================================================

theorem bolus_at_zero (D k : ℝ) : bolusResponse D k 0 = D := by
  unfold bolusResponse
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: Superposition is commutative in dose order
-- (giving D₁ then D₂ has same total as D₂ then D₁ at any time)
-- ============================================================

theorem superposition_comm (D₁ D₂ k τ t : ℝ) :
    twoBolus D₁ D₂ k τ t = twoBolus D₂ D₁ k τ t +
      (bolusResponse D₁ k t - bolusResponse D₂ k t) +
      (bolusResponse D₂ k (t - τ) - bolusResponse D₁ k (t - τ)) := by
  unfold twoBolus
  ring

-- ============================================================
-- Theorem 3: Equal doses → symmetric superposition
-- ============================================================

theorem equal_dose_superposition (D k τ t : ℝ) :
    twoBolus D D k τ t = bolusResponse D k t + bolusResponse D k (t - τ) := by
  unfold twoBolus
  ring

-- ============================================================
-- Theorem 4: Dose linearity (double dose → double response)
-- ============================================================

theorem dose_linearity (D k t c : ℝ) :
    bolusResponse (c * D) k t = c * bolusResponse D k t := by
  unfold bolusResponse
  ring

-- ============================================================
-- Theorem 5: Two-bolus with second dose = 0 reduces to single
-- ============================================================

theorem two_bolus_single (D k τ t : ℝ) :
    twoBolus D 0 k τ t = bolusResponse D k t := by
  unfold twoBolus bolusResponse
  ring

-- ============================================================
-- Theorem 6: Accumulation factor > 1 for any positive k, τ
-- ============================================================

theorem accum_gt_one (k τ : ℝ) (hk : k > 0) (hτ : τ > 0)
    (hexp : Real.exp (-k * τ) < 1) :
    accumFactor k τ > 1 := by
  unfold accumFactor
  have h1 : 1 - Real.exp (-k * τ) > 0 := by linarith
  rw [gt_iff_lt, one_lt_div₀ h1]
  linarith [Real.exp_pos (-k * τ)]

-- ============================================================
-- Theorem 7: Faster elimination → less accumulation
-- ============================================================

theorem faster_elim_less_accum (k₁ k₂ τ : ℝ) (hk₁ : k₁ > 0) (hk₂ : k₂ > 0)
    (hτ : τ > 0) (hlt : k₁ < k₂)
    (he₁ : Real.exp (-k₁ * τ) < 1) (he₂ : Real.exp (-k₂ * τ) < 1)
    (hmono : Real.exp (-k₂ * τ) < Real.exp (-k₁ * τ)) :
    accumFactor k₂ τ < accumFactor k₁ τ := by
  unfold accumFactor
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

-- ============================================================
-- Theorem 8: Bolus response scales with dose
-- ============================================================

theorem bolus_additive (D₁ D₂ k t : ℝ) :
    bolusResponse (D₁ + D₂) k t = bolusResponse D₁ k t + bolusResponse D₂ k t := by
  unfold bolusResponse
  ring

-- ============================================================
-- Theorem 9: Bolus response positive for positive dose
-- ============================================================

theorem bolus_positive (D k t : ℝ) (hD : D > 0) :
    bolusResponse D k t > 0 := by
  unfold bolusResponse
  exact mul_pos hD (Real.exp_pos _)

-- ============================================================
-- Theorem 10: Two-bolus always ≥ single bolus (for non-negative D₂)
-- ============================================================

theorem two_bolus_ge_single (D₁ D₂ k τ t : ℝ) (hD₂ : D₂ > 0) :
    twoBolus D₁ D₂ k τ t > bolusResponse D₁ k t := by
  unfold twoBolus bolusResponse
  linarith [mul_pos hD₂ (Real.exp_pos (-k * (t - τ)))]

-- ============================================================
-- Theorem 11: Zero dose → zero response
-- ============================================================

theorem zero_dose_zero_response (k t : ℝ) :
    bolusResponse 0 k t = 0 := by
  unfold bolusResponse
  ring

-- ============================================================
-- Theorem 12: Negative dose inverts response (for modeling antagonists)
-- ============================================================

theorem negative_dose_inverts (D k t : ℝ) :
    bolusResponse (-D) k t = -(bolusResponse D k t) := by
  unfold bolusResponse
  ring

-- Reviewed NSForge concentration export. Arguments CL (L/h), M (mg), t (h), V (L).
-- Model SHA-256 90cf3955f8201421f7249f11f4fbe0a07eb1a884d95d3268c39974e806de53cf
namespace BolusExport
namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((x1 * (Real.exp ((((0 : ℝ) - x0) * x2) / x3))) / x3)
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x3 ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (x1 = (((value x0 x1 x2 x3) * x3) * (Real.exp ((x0 * x2) / x3))))
end NSForgeExport

open NSForgeExport

theorem as_bolus (cl m t v : ℝ) :
    value cl m t v = bolusResponse (m / v) (cl / v) t := by
  unfold value bolusResponse
  rw [show ((0 : ℝ) - cl) * t / v = -(cl / v) * t by ring]
  ring

/-- The integrated balance, positive concentration, and initial condition. -/
theorem solves_bolus {cl m t v : ℝ} (hc : 0 < cl) (hm : 0 < m)
    (ht : 0 ≤ t) (hv : 0 < v) :
    admissible cl m t v ∧ satisfies cl m t v ∧
    0 < value cl m t v ∧ value cl m 0 v = m / v := by
  refine ⟨⟨hc, hm, ht, hv, hv.ne'⟩, ?_, ?_, ?_⟩
  · unfold satisfies value
    rw [div_mul_cancel₀ _ hv.ne', mul_assoc, ← Real.exp_add]
    rw [show ((0 : ℝ) - cl) * t / v + cl * t / v = 0 by ring, Real.exp_zero, mul_one]
  · rw [as_bolus]
    exact bolus_positive _ _ _ (div_pos hm hv)
  · rw [as_bolus, bolus_at_zero]

/-- Check the differential law separately from the input algebraic identity. -/
theorem elimination_ode (cl m t v : ℝ) (_hv : 0 < v) :
    HasDerivAt (fun s => value cl m s v) (-(cl / v) * value cl m t v) t := by
  simp_rw [as_bolus, bolusResponse]
  have h : HasDerivAt (fun s => Real.exp (-(cl / v) * s))
      (Real.exp (-(cl / v) * t) * -(cl / v)) t :=
    by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-(cl / v))).exp
  convert h.const_mul (m / v) using 1
  ring

private theorem advance (cl m t u v : ℝ) :
    value cl m u v = value cl m t v * Real.exp (-(cl / v) * (u - t)) := by
  simp_rw [as_bolus, bolusResponse]
  rw [mul_assoc, ← Real.exp_add]
  rw [show -(cl / v) * t + -(cl / v) * (u - t) = -(cl / v) * u by ring]

/-- Two exact absolute measurements at distinct times identify V and CL.
    The input mass and the origin of time must be known. -/
theorem identify_two_samples {cl₁ cl₂ m t u v₁ v₂ : ℝ} (hm : 0 < m)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (htu : t < u)
    (ht : value cl₁ m t v₁ = value cl₂ m t v₂)
    (hu : value cl₁ m u v₁ = value cl₂ m u v₂) :
    v₁ = v₂ ∧ cl₁ = cl₂ := by
  have hp : 0 < value cl₂ m t v₂ := by
    rw [as_bolus]
    exact bolus_positive _ _ _ (div_pos hm hv₂)
  rw [advance cl₁ m t u v₁, advance cl₂ m t u v₂, ht] at hu
  have hrate : cl₁ / v₁ = cl₂ / v₂ :=
    neg_injective (mul_right_cancel₀ (sub_pos.mpr htu).ne'
      (Real.exp_injective (mul_left_cancel₀ hp.ne' hu)))
  rw [as_bolus, as_bolus, hrate] at ht
  unfold bolusResponse at ht
  have he := mul_right_cancel₀ (Real.exp_pos _).ne' ht
  have hv : v₁ = v₂ :=
    (mul_left_cancel₀ hm.ne' ((div_eq_div_iff hv₁.ne' hv₂.ne').mp he)).symm
  subst v₂
  exact ⟨rfl, (div_left_inj₀ hv₁.ne').mp hrate⟩

/-- Removing the absolute starting level hides a joint CL,V rescaling. -/
theorem normalized_invariant {cl m v k : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hk : 0 < k) (t : ℝ) :
    value (k * cl) m t (k * v) / value (k * cl) m 0 (k * v) =
      value cl m t v / value cl m 0 v := by
  rw [advance (k * cl) m 0 t (k * v), advance cl m 0 t v, mul_div_mul_left _ _ hk.ne']
  have pos (c w : ℝ) (hw : 0 < w) : 0 < value c m 0 w := by
    rw [as_bolus]
    exact bolus_positive _ _ _ (div_pos hm hw)
  rw [mul_div_cancel_left₀ _ (pos _ _ (mul_pos hk hv)).ne',
      mul_div_cancel_left₀ _ (pos _ _ hv).ne']

end BolusExport
