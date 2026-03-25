/-
  Experiment 099: Pregnancy PK Changes
  =====================================
  Pharmacokinetic alterations during pregnancy:
  - Expanded Vd (increased total body water & plasma volume)
  - Increased CL (enhanced hepatic & renal blood flow)
  - Placental transfer (Fick diffusion model)
  - Dose adjustment principles

  Key relations:
    Vd_preg = Vd_base × (1 + α)        where α = fractional volume expansion
    CL_preg = CL_base × (1 + β)        where β = fractional CL increase
    J = P × A × (Cm − Cf)              Fick placental diffusion
    Dose_adj = Dose_base × (Vd_preg / Vd_base) × (CL_preg / CL_base)

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Pregnancy-expanded volume of distribution:
    Vd_preg = Vd_base × (1 + α), α = fractional expansion from increased TBW/plasma volume -/
def pregnancyVd (Vd_base α : ℝ) : ℝ := Vd_base * (1 + α)

/-- Pregnancy-increased clearance:
    CL_preg = CL_base × (1 + β), β = fractional increase from enhanced hepatic/renal flow -/
def pregnancyCL (CL_base β : ℝ) : ℝ := CL_base * (1 + β)

/-- Placental transfer by Fick diffusion:
    J = P × A × (Cm − Cf)
    P = permeability coefficient, A = placental surface area,
    Cm = maternal concentration, Cf = fetal concentration -/
def placentalFlux (P A Cm Cf : ℝ) : ℝ := P * A * (Cm - Cf)

/-- Plasma concentration: C = Dose / Vd -/
def plasmaConc (Dose Vd : ℝ) : ℝ := Dose / Vd

/-- Dose adjustment factor to maintain target concentration:
    factor = (Vd_preg / Vd_base) × (CL_preg / CL_base) -/
def doseAdjFactor (Vd_base α CL_base β : ℝ) : ℝ :=
  (pregnancyVd Vd_base α / Vd_base) * (pregnancyCL CL_base β / CL_base)

/-- Adjusted dose: Dose_base × adjustment factor -/
def adjustedDose (Dose_base Vd_base α CL_base β : ℝ) : ℝ :=
  Dose_base * doseAdjFactor Vd_base α CL_base β

-- ============================================================
-- Theorem 1: Pregnancy Vd ≥ baseline Vd when α ≥ 0
-- ============================================================

theorem pregnancyVd_ge_base (Vd_base α : ℝ) (hV : Vd_base > 0) (hα : α ≥ 0) :
    pregnancyVd Vd_base α ≥ Vd_base := by
  unfold pregnancyVd
  have : 1 + α ≥ 1 := by linarith
  nlinarith

-- ============================================================
-- Theorem 2: Pregnancy CL ≥ baseline CL when β ≥ 0
-- ============================================================

theorem pregnancyCL_ge_base (CL_base β : ℝ) (hCL : CL_base > 0) (hβ : β ≥ 0) :
    pregnancyCL CL_base β ≥ CL_base := by
  unfold pregnancyCL
  nlinarith

-- ============================================================
-- Theorem 3: Placental flux = 0 at equilibrium (Cm = Cf)
-- ============================================================

theorem placental_equilibrium (P A C : ℝ) :
    placentalFlux P A C C = 0 := by
  unfold placentalFlux
  ring

-- ============================================================
-- Theorem 4: Placental flux is positive when Cm > Cf (maternal→fetal)
-- ============================================================

theorem placental_flux_pos (P A Cm Cf : ℝ) (hP : P > 0) (hA : A > 0) (hG : Cm > Cf) :
    placentalFlux P A Cm Cf > 0 := by
  unfold placentalFlux
  have h1 : P * A > 0 := mul_pos hP hA
  have h2 : Cm - Cf > 0 := sub_pos.mpr hG
  exact mul_pos h1 h2

-- ============================================================
-- Theorem 5: Expanded Vd lowers plasma concentration
-- ============================================================

theorem expanded_vd_lowers_conc (Dose Vd_base α : ℝ)
    (hD : Dose > 0) (hV : Vd_base > 0) (hα : α > 0) :
    plasmaConc Dose (pregnancyVd Vd_base α) < plasmaConc Dose Vd_base := by
  unfold plasmaConc pregnancyVd
  have h1plus : 1 + α > 1 := by linarith
  have hVp : Vd_base * (1 + α) > Vd_base := by nlinarith
  exact div_lt_div_of_pos_left hD hV hVp

-- ============================================================
-- Theorem 6: Dose adjustment factor ≥ 1 when α, β ≥ 0
-- ============================================================

theorem doseAdjFactor_ge_one (Vd_base α CL_base β : ℝ)
    (hV : Vd_base > 0) (hCL : CL_base > 0)
    (hα : α ≥ 0) (hβ : β ≥ 0) :
    doseAdjFactor Vd_base α CL_base β ≥ 1 := by
  unfold doseAdjFactor pregnancyVd pregnancyCL
  rw [mul_div_cancel_left₀ _ (ne_of_gt hV), mul_div_cancel_left₀ _ (ne_of_gt hCL)]
  nlinarith

-- ============================================================
-- Theorem 7: Placental flux scales linearly with surface area
-- ============================================================

theorem placental_flux_linear_area (P A₁ A₂ Cm Cf k : ℝ) (hk : A₂ = k * A₁) :
    placentalFlux P A₂ Cm Cf = k * placentalFlux P A₁ Cm Cf := by
  unfold placentalFlux
  rw [hk]
  ring

-- ============================================================
-- Theorem 8: Pregnancy Vd is positive
-- ============================================================

theorem pregnancyVd_pos (Vd_base α : ℝ) (hV : Vd_base > 0) (hα : α > -1) :
    pregnancyVd Vd_base α > 0 := by
  unfold pregnancyVd
  apply mul_pos hV
  linarith

-- ============================================================
-- Theorem 9: Pregnancy CL is positive
-- ============================================================

theorem pregnancyCL_pos (CL_base β : ℝ) (hCL : CL_base > 0) (hβ : β > -1) :
    pregnancyCL CL_base β > 0 := by
  unfold pregnancyCL
  apply mul_pos hCL
  linarith

-- ============================================================
-- Theorem 10: Dose adjustment preserves target concentration
-- ============================================================

theorem dose_adj_preserves_conc (Dose Vd_base α CL_base β : ℝ)
    (hV : Vd_base > 0) (hCL : CL_base > 0)
    (hα : α > -1) (_hβ : β > -1) :
    plasmaConc (adjustedDose Dose Vd_base α CL_base β) (pregnancyVd Vd_base α) =
    plasmaConc Dose Vd_base * (pregnancyCL CL_base β / CL_base) := by
  unfold plasmaConc adjustedDose doseAdjFactor pregnancyVd pregnancyCL
  have hVne : Vd_base ≠ 0 := ne_of_gt hV
  have hCLne : CL_base ≠ 0 := ne_of_gt hCL
  have h1α : (1 + α) ≠ 0 := by linarith
  rw [mul_div_cancel_left₀ _ hVne, mul_div_cancel_left₀ _ hCLne]
  field_simp

-- ============================================================
-- Theorem 11: Flux reversal when fetal > maternal (Cf > Cm)
-- ============================================================

theorem placental_flux_reversal (P A Cm Cf : ℝ) (hP : P > 0) (hA : A > 0) (hR : Cf > Cm) :
    placentalFlux P A Cm Cf < 0 := by
  unfold placentalFlux
  have h1 : P * A > 0 := mul_pos hP hA
  have h2 : Cm - Cf < 0 := sub_neg.mpr hR
  exact mul_neg_of_pos_of_neg h1 h2

-- ============================================================
-- Theorem 12: Log relationship for concentration ratio
-- ============================================================

theorem log_conc_ratio (Dose Vd_base α : ℝ)
    (hD : Dose > 0) (hV : Vd_base > 0) (hα : α > 0) :
    Real.log (plasmaConc Dose (pregnancyVd Vd_base α)) =
    Real.log (plasmaConc Dose Vd_base) - Real.log (1 + α) := by
  unfold plasmaConc pregnancyVd
  have h1α : (1 + α) > 0 := by linarith
  have h1αne : (1 + α) ≠ 0 := ne_of_gt h1α
  have hVne : Vd_base ≠ 0 := ne_of_gt hV
  have hVα : Vd_base * (1 + α) > 0 := mul_pos hV h1α
  rw [Real.log_div (ne_of_gt hD) (ne_of_gt hVα),
      Real.log_mul hVne h1αne,
      Real.log_div (ne_of_gt hD) hVne]
  ring

end
