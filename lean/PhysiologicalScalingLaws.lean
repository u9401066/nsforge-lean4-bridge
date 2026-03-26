/-
  Experiment 120: Physiological Scaling Laws
  ============================================
  Cardiac output allometry, organ blood flow fractions,
  and species-invariant (physiological) time.

  Core relations:
  - CO = a_co · BW^0.75        (cardiac output allometry)
  - Q_organ = f · CO            (organ blood flow fraction, 0 < f < 1)
  - HR = a_hr · BW^(-0.25)     (heart rate scaling)
  - SV = CO / HR                (stroke volume)
  - τ = t / BW^0.25            (species-invariant time)
  - Drug delivery = Q_organ · C_art  (organ drug delivery rate)

  Key biological insight:
  Larger animals have lower heart rates but higher stroke volumes,
  and many physiological processes collapse onto universal curves
  when plotted against physiological time τ = t / BW^0.25.

  References:
  - West GB, Brown JH, Enquist BJ. Science 1997;276:122-126.
  - Calder WA. Size, Function, and Life History. Harvard UP, 1984.
  - Schmidt-Nielsen K. Scaling: Why is Animal Size so Important? Cambridge UP, 1984.

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Allometric power-law: Y = a · BW^b -/
def physScale (a BW b : ℝ) : ℝ := a * BW ^ b

/-- Cardiac output: CO = a · BW^0.75 -/
def cardiacOutput (a BW : ℝ) : ℝ := physScale a BW (3/4)

/-- Heart rate: HR = a · BW^(-0.25) -/
def heartRate (a BW : ℝ) : ℝ := physScale a BW (-(1/4))

/-- Organ blood flow: Q = f · CO, where f is the fractional share -/
def organFlow (f a_co BW : ℝ) : ℝ := f * cardiacOutput a_co BW

/-- Stroke volume: SV = CO / HR -/
def strokeVolume (a_co a_hr BW : ℝ) : ℝ :=
  cardiacOutput a_co BW / heartRate a_hr BW

/-- Species-invariant (physiological) time: τ = t / BW^0.25 -/
def physTime (t BW : ℝ) : ℝ := t / BW ^ (1/4 : ℝ)

/-- Organ drug delivery rate: J = Q_organ · C_arterial -/
def organDrugDelivery (f a_co BW C_art : ℝ) : ℝ :=
  organFlow f a_co BW * C_art

/-- Total blood flow from two organs as fraction of CO -/
def twoOrganFraction (f₁ f₂ : ℝ) : ℝ := f₁ + f₂

-- ============================================================
-- Theorem 1: Cardiac output is positive
-- ============================================================

theorem cardiacOutput_pos (a BW : ℝ) (ha : a > 0) (hBW : BW > 0) :
    cardiacOutput a BW > 0 := by
  unfold cardiacOutput physScale
  exact mul_pos ha (rpow_pos_of_pos hBW _)

-- ============================================================
-- Theorem 2: CO increases monotonically with body weight
-- ============================================================

theorem cardiacOutput_mono (a BW₁ BW₂ : ℝ) (ha : a > 0) (h₁ : BW₁ > 0)
    (_h₂ : BW₂ > 0) (hlt : BW₁ < BW₂) :
    cardiacOutput a BW₁ < cardiacOutput a BW₂ := by
  unfold cardiacOutput physScale
  apply mul_lt_mul_of_pos_left _ ha
  exact rpow_lt_rpow (le_of_lt h₁) hlt (by norm_num : (3:ℝ)/4 > 0)

-- ============================================================
-- Theorem 3: Organ blood flow is positive
-- ============================================================

theorem organFlow_pos (f a_co BW : ℝ) (hf : f > 0) (ha : a_co > 0)
    (hBW : BW > 0) :
    organFlow f a_co BW > 0 := by
  unfold organFlow
  exact mul_pos hf (cardiacOutput_pos a_co BW ha hBW)

-- ============================================================
-- Theorem 4: Organ flow is strictly less than CO (when f < 1)
-- ============================================================

theorem organFlow_lt_co (f a_co BW : ℝ) (_hf₀ : 0 < f) (hf₁ : f < 1)
    (ha : a_co > 0) (hBW : BW > 0) :
    organFlow f a_co BW < cardiacOutput a_co BW := by
  unfold organFlow
  have hco := cardiacOutput_pos a_co BW ha hBW
  calc f * cardiacOutput a_co BW
      < 1 * cardiacOutput a_co BW := by
        apply mul_lt_mul_of_pos_right hf₁ hco
    _ = cardiacOutput a_co BW := one_mul _

-- ============================================================
-- Theorem 5: Heart rate decreases with body weight
--   HR ∝ BW^(-0.25), so larger BW → lower HR
-- ============================================================

theorem heartRate_decreases (a BW₁ BW₂ : ℝ) (ha : a > 0) (h₁ : BW₁ > 0)
    (h₂ : BW₂ > 0) (hlt : BW₁ < BW₂) :
    heartRate a BW₂ < heartRate a BW₁ := by
  unfold heartRate physScale
  apply mul_lt_mul_of_pos_left _ ha
  rw [rpow_neg (le_of_lt h₁), rpow_neg (le_of_lt h₂)]
  have h_rpow₁ : BW₁ ^ ((1:ℝ)/4) > 0 := rpow_pos_of_pos h₁ _
  have h_rpow₂ : BW₂ ^ ((1:ℝ)/4) > 0 := rpow_pos_of_pos h₂ _
  have h_rpow_lt : BW₁ ^ ((1:ℝ)/4) < BW₂ ^ ((1:ℝ)/4) :=
    rpow_lt_rpow (le_of_lt h₁) hlt (by norm_num : (1:ℝ)/4 > 0)
  rwa [inv_lt_inv₀ h_rpow₂ h_rpow₁]

-- ============================================================
-- Theorem 6: Species-invariant time is positive
-- ============================================================

theorem physTime_pos (t BW : ℝ) (ht : t > 0) (hBW : BW > 0) :
    physTime t BW > 0 := by
  unfold physTime
  exact div_pos ht (rpow_pos_of_pos hBW _)

-- ============================================================
-- Theorem 7: Physiological time runs slower for larger animals
--   Same chronological time t, larger BW → smaller τ
-- ============================================================

theorem physTime_slower_larger (t BW₁ BW₂ : ℝ) (ht : t > 0)
    (h₁ : BW₁ > 0) (_h₂ : BW₂ > 0) (hlt : BW₁ < BW₂) :
    physTime t BW₂ < physTime t BW₁ := by
  unfold physTime
  apply div_lt_div_of_pos_left ht
  · exact rpow_pos_of_pos h₁ _
  · exact rpow_lt_rpow (le_of_lt h₁) hlt (by norm_num : (1:ℝ)/4 > 0)

-- ============================================================
-- Theorem 8: Stroke volume increases with body weight
--   SV = CO / HR = (a_co · BW^0.75) / (a_hr · BW^(-0.25))
--      = (a_co / a_hr) · BW^1
-- ============================================================

theorem strokeVolume_eq (a_co a_hr BW : ℝ) (ha_hr : a_hr > 0) (hBW : BW > 0) :
    strokeVolume a_co a_hr BW = (a_co / a_hr) * BW ^ (1 : ℝ) := by
  unfold strokeVolume cardiacOutput heartRate physScale
  rw [rpow_neg (le_of_lt hBW)]
  have h_rpow_pos : BW ^ ((1:ℝ)/4) > 0 := rpow_pos_of_pos hBW _
  field_simp
  rw [show a_co * BW ^ ((3:ℝ)/4) * BW ^ ((1:ℝ)/4) =
    a_co * (BW ^ ((3:ℝ)/4) * BW ^ ((1:ℝ)/4)) from by ring]
  rw [← rpow_add hBW]
  norm_num

-- ============================================================
-- Theorem 9: Two-organ fraction sum bounded by 1
--   implies each organ's flow sums to less than CO
-- ============================================================

theorem twoOrgan_flow_le_co (f₁ f₂ a_co BW : ℝ) (_hf₁ : 0 < f₁) (_hf₂ : 0 < f₂)
    (hsum : f₁ + f₂ ≤ 1) (ha : a_co > 0) (hBW : BW > 0) :
    organFlow f₁ a_co BW + organFlow f₂ a_co BW ≤ cardiacOutput a_co BW := by
  unfold organFlow
  rw [← add_mul]
  have hco := cardiacOutput_pos a_co BW ha hBW
  calc (f₁ + f₂) * cardiacOutput a_co BW
      ≤ 1 * cardiacOutput a_co BW := by
        apply mul_le_mul_of_nonneg_right hsum (le_of_lt hco)
    _ = cardiacOutput a_co BW := one_mul _

-- ============================================================
-- Theorem 10: Organ drug delivery rate is positive
-- ============================================================

theorem organDrugDelivery_pos (f a_co BW C_art : ℝ) (hf : f > 0)
    (ha : a_co > 0) (hBW : BW > 0) (hC : C_art > 0) :
    organDrugDelivery f a_co BW C_art > 0 := by
  unfold organDrugDelivery
  exact mul_pos (organFlow_pos f a_co BW hf ha hBW) hC

-- ============================================================
-- Theorem 11: Doubling body weight scales CO by 2^0.75
-- ============================================================

theorem cardiacOutput_double (a BW : ℝ) (_ha : a > 0) (hBW : BW > 0) :
    cardiacOutput a (2 * BW) = 2 ^ (3/4 : ℝ) * cardiacOutput a BW := by
  unfold cardiacOutput physScale
  rw [mul_rpow (by norm_num : (2:ℝ) ≥ 0) (le_of_lt hBW)]
  ring

-- ============================================================
-- Theorem 12: Log-linearity of cardiac output
--   log(CO) = log(a) + 0.75 · log(BW)
-- ============================================================

theorem log_cardiacOutput (a BW : ℝ) (ha : a > 0) (hBW : BW > 0) :
    Real.log (cardiacOutput a BW) =
    Real.log a + (3/4 : ℝ) * Real.log BW := by
  unfold cardiacOutput physScale
  have hrpow_pos : BW ^ ((3:ℝ)/4) > 0 := rpow_pos_of_pos hBW _
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hrpow_pos)]
  rw [Real.log_rpow hBW]

end
