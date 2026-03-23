/-
  FluidCompartment.lean — Starling Fluid Dynamics

  Pure mathematics: Starling equation for transcapillary fluid flux,
  edema formation conditions, and fluid resuscitation distribution.

  Key clinical relevance: determines how IV fluids distribute between
  intravascular and interstitial spaces during surgery.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- Starling equation: net transcapillary fluid flux.
    Jv = Kf × [(Pc - Pi) - σ(πc - πi)]
    Positive Jv = fluid leaving capillary (filtration).
    Kf = filtration coefficient, σ = reflection coefficient. -/
def starlingFlux (Kf Pc Pi σ πc πi : ℝ) : ℝ :=
  Kf * ((Pc - Pi) - σ * (πc - πi))

/-- Net filtration pressure (inside the brackets). -/
def netFiltrationPressure (Pc Pi σ πc πi : ℝ) : ℝ :=
  (Pc - Pi) - σ * (πc - πi)

/-- Intravascular volume after crystalloid bolus.
    Only a fraction stays intravascular (distribution factor α). -/
def volumeAfterBolus (V₀ bolus α : ℝ) : ℝ :=
  V₀ + α * bolus

/-- Colloid oncotic pressure from albumin (simplified linear model).
    π ≈ a × [Alb] where a is the oncotic coefficient. -/
def oncoticPressure (a albumin : ℝ) : ℝ :=
  a * albumin

-- ============================================================
-- Theorem 1: Zero Kf → zero flux regardless of pressures
-- ============================================================

theorem zero_Kf_zero_flux (Pc Pi σ πc πi : ℝ) :
    starlingFlux 0 Pc Pi σ πc πi = 0 := by
  unfold starlingFlux; ring

-- ============================================================
-- Theorem 2: Equal pressures → zero flux
-- ============================================================

theorem equal_pressures_zero_flux (Kf σ P π : ℝ) :
    starlingFlux Kf P P σ π π = 0 := by
  unfold starlingFlux; ring

-- ============================================================
-- Theorem 3: Higher capillary pressure → more filtration
-- ============================================================

theorem higher_Pc_more_filtration (Kf Pc₁ Pc₂ Pi σ πc πi : ℝ)
    (hKf : Kf > 0) (hlt : Pc₁ < Pc₂) :
    starlingFlux Kf Pc₁ Pi σ πc πi < starlingFlux Kf Pc₂ Pi σ πc πi := by
  unfold starlingFlux
  nlinarith

-- ============================================================
-- Theorem 4: Higher oncotic pressure → less filtration (reabsorption)
-- ============================================================

theorem higher_oncotic_less_filtration (Kf Pc Pi σ πc₁ πc₂ πi : ℝ)
    (hKf : Kf > 0) (hσ : σ > 0) (hlt : πc₁ < πc₂) :
    starlingFlux Kf Pc Pi σ πc₂ πi < starlingFlux Kf Pc Pi σ πc₁ πi := by
  unfold starlingFlux
  nlinarith [mul_pos hKf hσ, mul_pos (mul_pos hKf hσ) (sub_pos.mpr hlt)]

-- ============================================================
-- Theorem 5: σ = 0 → oncotic pressure irrelevant (leaky membrane)
-- ============================================================

theorem leaky_membrane_no_oncotic (Kf Pc Pi πc πi : ℝ) :
    starlingFlux Kf Pc Pi 0 πc πi = Kf * (Pc - Pi) := by
  unfold starlingFlux; ring

-- ============================================================
-- Theorem 6: σ = 1 → full oncotic opposition (perfect membrane)
-- ============================================================

theorem perfect_membrane_full_oncotic (Kf Pc Pi πc πi : ℝ) :
    starlingFlux Kf Pc Pi 1 πc πi = Kf * ((Pc - Pi) - (πc - πi)) := by
  unfold starlingFlux; ring

-- ============================================================
-- Theorem 7: Bolus always increases volume (for positive α, bolus)
-- ============================================================

theorem bolus_increases_volume (V₀ bolus α : ℝ) (hα : α > 0) (hB : bolus > 0) :
    volumeAfterBolus V₀ bolus α > V₀ := by
  unfold volumeAfterBolus
  linarith [mul_pos hα hB]

-- ============================================================
-- Theorem 8: Larger α → more intravascular retention
-- ============================================================

theorem larger_alpha_more_retention (V₀ bolus α₁ α₂ : ℝ)
    (hB : bolus > 0) (hlt : α₁ < α₂) :
    volumeAfterBolus V₀ bolus α₁ < volumeAfterBolus V₀ bolus α₂ := by
  unfold volumeAfterBolus
  nlinarith

-- ============================================================
-- Theorem 9: Oncotic pressure is linear in albumin
-- ============================================================

theorem oncotic_linear (a alb₁ alb₂ : ℝ) :
    oncoticPressure a (alb₁ + alb₂) = oncoticPressure a alb₁ + oncoticPressure a alb₂ := by
  unfold oncoticPressure; ring

-- ============================================================
-- Theorem 10: Low albumin → low oncotic → edema risk
-- (formally: lower albumin means higher net filtration pressure)
-- ============================================================

theorem low_albumin_more_filtration (Kf Pc Pi σ a alb₁ alb₂ πi : ℝ)
    (hKf : Kf > 0) (hσ : σ > 0) (ha : a > 0) (hlt : alb₁ < alb₂) :
    starlingFlux Kf Pc Pi σ (oncoticPressure a alb₁) πi >
    starlingFlux Kf Pc Pi σ (oncoticPressure a alb₂) πi := by
  unfold starlingFlux oncoticPressure
  nlinarith [mul_pos hKf hσ, mul_pos (mul_pos hKf hσ) (mul_pos ha (sub_pos.mpr hlt))]

-- ============================================================
-- Theorem 11: Flux additivity in Kf
-- ============================================================

theorem flux_linear_Kf (Kf₁ Kf₂ Pc Pi σ πc πi : ℝ) :
    starlingFlux (Kf₁ + Kf₂) Pc Pi σ πc πi =
    starlingFlux Kf₁ Pc Pi σ πc πi + starlingFlux Kf₂ Pc Pi σ πc πi := by
  unfold starlingFlux; ring

-- ============================================================
-- Theorem 12: Net filtration pressure decomposition
-- ============================================================

theorem nfp_decomposition (Kf Pc Pi σ πc πi : ℝ) :
    starlingFlux Kf Pc Pi σ πc πi = Kf * netFiltrationPressure Pc Pi σ πc πi := by
  unfold starlingFlux netFiltrationPressure; ring
