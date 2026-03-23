/-
  ReceptorBinding.lean — Receptor Occupancy Theory

  Pure mathematics: Clark's occupancy theory and competitive antagonism.
  Fractional occupancy = [D] / (Kd + [D]), identical in form to
  Michaelis-Menten but with different physical interpretation.

  This underlies all receptor-mediated drug effects in anesthesia.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- Fractional receptor occupancy: f = [D] / (Kd + [D]).
    Kd = dissociation constant (lower = higher affinity). -/
noncomputable def occupancy (D Kd : ℝ) : ℝ :=
  D / (Kd + D)

/-- Competitive antagonism: apparent Kd shifted by antagonist.
    Kd_app = Kd × (1 + [A]/Ki) where Ki is antagonist dissociation constant. -/
noncomputable def apparentKd (Kd A Ki : ℝ) : ℝ :=
  Kd * (1 + A / Ki)

/-- Dose ratio: how much more agonist needed in presence of antagonist. -/
noncomputable def doseRatio (A Ki : ℝ) : ℝ :=
  1 + A / Ki

/-- pA₂: negative log of antagonist concentration giving dose ratio = 2.
    At pA₂, [A] = Ki (by definition). -/
noncomputable def pA2_concentration (Ki : ℝ) : ℝ := Ki

-- ============================================================
-- Theorem 1: Occupancy at D = 0 is zero
-- ============================================================

theorem occupancy_zero (Kd : ℝ) (hKd : Kd > 0) :
    occupancy 0 Kd = 0 := by
  unfold occupancy
  simp [ne_of_gt hKd]

-- ============================================================
-- Theorem 2: Occupancy at D = Kd is 50% (definition of Kd)
-- ============================================================

theorem occupancy_half_at_Kd (Kd : ℝ) (hKd : Kd > 0) :
    occupancy Kd Kd = 1 / 2 := by
  unfold occupancy
  have hne : Kd + Kd ≠ 0 := by linarith
  field_simp
  linarith

-- ============================================================
-- Theorem 3: Occupancy is always < 1 (can't exceed 100%)
-- ============================================================

theorem occupancy_lt_one (D Kd : ℝ) (hD : D > 0) (hKd : Kd > 0) :
    occupancy D Kd < 1 := by
  unfold occupancy
  rw [div_lt_one (by linarith : Kd + D > 0)]
  linarith

-- ============================================================
-- Theorem 4: Occupancy is always ≥ 0 for non-negative D
-- ============================================================

theorem occupancy_nonneg (D Kd : ℝ) (hD : D ≥ 0) (hKd : Kd > 0) :
    occupancy D Kd ≥ 0 := by
  unfold occupancy
  exact div_nonneg hD (by linarith)

-- ============================================================
-- Theorem 5: Higher [D] → higher occupancy (monotone)
-- ============================================================

theorem occupancy_monotone (D₁ D₂ Kd : ℝ) (hD₁ : D₁ > 0) (hD₂ : D₂ > 0)
    (hKd : Kd > 0) (hlt : D₁ < D₂) :
    occupancy D₁ Kd < occupancy D₂ Kd := by
  unfold occupancy
  rw [div_lt_div_iff₀ (by linarith : Kd + D₁ > 0) (by linarith : Kd + D₂ > 0)]
  nlinarith

-- ============================================================
-- Theorem 6: Lower Kd → higher occupancy (higher affinity)
-- ============================================================

theorem lower_Kd_higher_occupancy (D Kd₁ Kd₂ : ℝ) (hD : D > 0)
    (hKd₁ : Kd₁ > 0) (hKd₂ : Kd₂ > 0) (hlt : Kd₁ < Kd₂) :
    occupancy D Kd₂ < occupancy D Kd₁ := by
  unfold occupancy
  rw [div_lt_div_iff₀ (by linarith : Kd₂ + D > 0) (by linarith : Kd₁ + D > 0)]
  nlinarith

-- ============================================================
-- Theorem 7: Competitive antagonist increases apparent Kd
-- ============================================================

theorem antagonist_increases_Kd (Kd A Ki : ℝ) (hKd : Kd > 0)
    (hA : A > 0) (hKi : Ki > 0) :
    apparentKd Kd A Ki > Kd := by
  unfold apparentKd
  have : A / Ki > 0 := div_pos hA hKi
  nlinarith

-- ============================================================
-- Theorem 8: No antagonist → no shift
-- ============================================================

theorem no_antagonist_no_shift (Kd Ki : ℝ) (hKi : Ki > 0) :
    apparentKd Kd 0 Ki = Kd := by
  unfold apparentKd
  simp [ne_of_gt hKi]

-- ============================================================
-- Theorem 9: Dose ratio at pA₂ concentration equals 2
-- ============================================================

theorem dose_ratio_at_pA2 (Ki : ℝ) (hKi : Ki > 0) :
    doseRatio (pA2_concentration Ki) Ki = 2 := by
  unfold doseRatio pA2_concentration
  rw [div_self (ne_of_gt hKi)]
  norm_num

-- ============================================================
-- Theorem 10: More antagonist → higher dose ratio (Schild relation)
-- ============================================================

theorem more_antagonist_higher_ratio (A₁ A₂ Ki : ℝ)
    (hA₁ : A₁ > 0) (hA₂ : A₂ > 0) (hKi : Ki > 0) (hlt : A₁ < A₂) :
    doseRatio A₁ Ki < doseRatio A₂ Ki := by
  unfold doseRatio
  have : A₁ / Ki < A₂ / Ki := by
    exact div_lt_div_of_pos_right hlt hKi
  linarith

-- ============================================================
-- Theorem 11: Occupancy with antagonist < without
-- ============================================================

theorem antagonist_reduces_occupancy (D Kd A Ki : ℝ) (hD : D > 0)
    (hKd : Kd > 0) (hA : A > 0) (hKi : Ki > 0) :
    occupancy D (apparentKd Kd A Ki) < occupancy D Kd := by
  have happ : apparentKd Kd A Ki > Kd := antagonist_increases_Kd Kd A Ki hKd hA hKi
  exact lower_Kd_higher_occupancy D Kd (apparentKd Kd A Ki) hD hKd (by linarith) happ

-- ============================================================
-- Theorem 12: Dose ratio is always ≥ 1
-- ============================================================

theorem dose_ratio_ge_one (A Ki : ℝ) (hA : A ≥ 0) (hKi : Ki > 0) :
    doseRatio A Ki ≥ 1 := by
  unfold doseRatio
  linarith [div_nonneg hA (le_of_lt hKi)]
