import Mathlib.Tactic

/-!
# Experiment 044: Blood Gas & Oxygen Transport

Formal verification of oxygen delivery, content, and the oxyhemoglobin relationship.

## Clinical Context
- CaO₂ = 1.34 × Hb × SaO₂ + 0.003 × PaO₂ (oxygen content)
- DO₂ = CO × CaO₂ (oxygen delivery)
- VO₂ = CO × (CaO₂ - CvO₂) (oxygen consumption, Fick)
- O₂ extraction ratio = VO₂/DO₂ = (CaO₂ - CvO₂)/CaO₂
- Critical DO₂: below this, VO₂ becomes supply-dependent
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Arterial oxygen content (mL O₂/dL blood) -/
noncomputable def oxygenContent (Hb SaO₂ PaO₂ : ℝ) : ℝ :=
  1.34 * Hb * SaO₂ + 0.003 * PaO₂

/-- Oxygen delivery (mL/min) = CO × CaO₂ × 10 -/
noncomputable def oxygenDelivery (CO CaO₂ : ℝ) : ℝ :=
  CO * CaO₂ * 10

/-- Oxygen consumption (Fick principle) -/
noncomputable def oxygenConsumption (CO CaO₂ CvO₂ : ℝ) : ℝ :=
  CO * (CaO₂ - CvO₂) * 10

/-- Oxygen extraction ratio -/
noncomputable def extractionRatio (CaO₂ CvO₂ : ℝ) : ℝ :=
  (CaO₂ - CvO₂) / CaO₂

/-- P/F ratio (PaO₂/FiO₂) for lung function assessment -/
noncomputable def pfRatio (PaO₂ FiO₂ : ℝ) : ℝ :=
  PaO₂ / FiO₂

-- ============================================================
-- Theorem 1: Higher Hb → higher oxygen content
-- ============================================================

theorem higher_Hb_higher_CaO₂ (Hb₁ Hb₂ SaO₂ PaO₂ : ℝ)
    (hSat : SaO₂ > 0) (h : Hb₁ < Hb₂) :
    oxygenContent Hb₁ SaO₂ PaO₂ < oxygenContent Hb₂ SaO₂ PaO₂ := by
  unfold oxygenContent; nlinarith

-- ============================================================
-- Theorem 2: Higher CO → higher oxygen delivery
-- ============================================================

theorem higher_CO_higher_DO₂ (CO₁ CO₂ CaO₂ : ℝ)
    (hCa : CaO₂ > 0) (h : CO₁ < CO₂) :
    oxygenDelivery CO₁ CaO₂ < oxygenDelivery CO₂ CaO₂ := by
  unfold oxygenDelivery; nlinarith

-- ============================================================
-- Theorem 3: Fick principle — VO₂ = DO₂ × extraction ratio
-- ============================================================

theorem fick_principle (CO CaO₂ CvO₂ : ℝ) (hCO : CO > 0) (hCa : CaO₂ > 0) :
    oxygenConsumption CO CaO₂ CvO₂ =
    oxygenDelivery CO CaO₂ * extractionRatio CaO₂ CvO₂ := by
  unfold oxygenConsumption oxygenDelivery extractionRatio
  have hne : CaO₂ ≠ 0 := ne_of_gt hCa
  field_simp

-- ============================================================
-- Theorem 4: Extraction ratio ≤ 1 when CvO₂ ≥ 0
-- ============================================================

theorem extraction_le_one (CaO₂ CvO₂ : ℝ) (hCa : CaO₂ > 0) (hCv : CvO₂ ≥ 0) :
    extractionRatio CaO₂ CvO₂ ≤ 1 := by
  unfold extractionRatio
  rw [div_le_one (by linarith)]
  linarith

-- ============================================================
-- Theorem 5: Extraction ratio ≥ 0 when CaO₂ ≥ CvO₂
-- ============================================================

theorem extraction_nonneg (CaO₂ CvO₂ : ℝ) (hCa : CaO₂ > 0) (hCv : CaO₂ ≥ CvO₂) :
    extractionRatio CaO₂ CvO₂ ≥ 0 := by
  unfold extractionRatio
  exact div_nonneg (by linarith) (le_of_lt hCa)

-- ============================================================
-- Theorem 6: Dissolved O₂ is small relative to Hb-bound
-- ============================================================

theorem dissolved_small (Hb SaO₂ PaO₂ : ℝ)
    (hHb : Hb ≥ 10) (hSat : SaO₂ ≥ 0.9) (hPaO₂ : PaO₂ ≤ 500) :
    0.003 * PaO₂ ≤ 1.34 * Hb * SaO₂ := by
  nlinarith

-- ============================================================
-- Theorem 7: Anemia reduces DO₂ proportionally
-- ============================================================

theorem anemia_reduces_DO₂ (CO Hb₁ Hb₂ SaO₂ PaO₂ : ℝ)
    (hCO : CO > 0) (hSat : SaO₂ > 0) (h : Hb₁ < Hb₂) :
    oxygenDelivery CO (oxygenContent Hb₁ SaO₂ PaO₂) <
    oxygenDelivery CO (oxygenContent Hb₂ SaO₂ PaO₂) := by
  unfold oxygenDelivery oxygenContent; nlinarith [mul_pos hCO hSat]

-- ============================================================
-- Theorem 8: P/F ratio decreases with lower PaO₂
-- ============================================================

theorem lower_PaO₂_lower_PF (PaO₂₁ PaO₂₂ FiO₂ : ℝ)
    (hF : FiO₂ > 0) (h : PaO₂₁ < PaO₂₂) :
    pfRatio PaO₂₁ FiO₂ < pfRatio PaO₂₂ FiO₂ := by
  unfold pfRatio
  exact div_lt_div_of_pos_right h hF

-- ============================================================
-- Theorem 9: Higher FiO₂ → lower P/F for same PaO₂
-- ============================================================

theorem higher_FiO₂_lower_PF (PaO₂ FiO₂₁ FiO₂₂ : ℝ)
    (hP : PaO₂ > 0) (hF1 : FiO₂₁ > 0) (hF2 : FiO₂₂ > 0) (h : FiO₂₁ < FiO₂₂) :
    pfRatio PaO₂ FiO₂₂ < pfRatio PaO₂ FiO₂₁ := by
  unfold pfRatio
  exact div_lt_div_of_pos_left hP hF1 (by linarith)

-- ============================================================
-- Theorem 10: Zero extraction → CaO₂ = CvO₂ (no consumption)
-- ============================================================

theorem zero_extraction_eq (CaO₂ CvO₂ : ℝ) (hCa : CaO₂ > 0)
    (h : extractionRatio CaO₂ CvO₂ = 0) :
    CaO₂ = CvO₂ := by
  unfold extractionRatio at h
  have hne : CaO₂ ≠ 0 := ne_of_gt hCa
  have := (div_eq_zero_iff.mp h).resolve_right hne
  linarith

namespace GasLedger

/-- One real-valued step. Internal edges must post the very same amount at both ends. -/
theorem oxygen_four_stores (lung arterial venous central inspired expired uptake
    pumped drained consumed returned lost : ℝ) :
    (lung + inspired - expired - uptake) + (arterial + uptake + pumped - drained) +
      (venous + drained - consumed - returned - lost) + (central + returned - pumped) =
    lung + arterial + venous + central + inspired - expired - consumed - lost := by
  ring

/-- External uptake stops exactly at a nonpositive gradient when gain and duration
are positive. A zero gain would invalidate the reverse implication. -/
theorem absorption_zero_iff {contact stored capacity gain seconds : ℝ}
    (hc : 0 < capacity) (hg : 0 < gain) (ht : 0 < seconds) :
    gain * max (contact - stored / capacity) 0 * (seconds / 60) = 0 ↔
      contact * capacity ≤ stored := by
  have hd : 0 < seconds / 60 := by positivity
  rw [mul_eq_zero, or_iff_left hd.ne', mul_eq_zero, or_iff_right hg.ne',
    max_eq_right_iff, sub_nonpos, le_div_iff₀ hc]

end GasLedger
