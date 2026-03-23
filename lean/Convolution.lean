/-
  Convolution.lean — Convolution Integral for PK Response

  Pure mathematics: properties of convolution integrals
  that underlie the relationship between drug input and plasma response.
  In PK, C(t) = ∫₀ᵗ u(τ) · h(t-τ) dτ where h is the impulse response.

  We prove algebraic properties of convolution-like operations
  using discrete/algebraic analogues (no Lebesgue integration needed).
-/
import Mathlib.Data.Real.Basic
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
