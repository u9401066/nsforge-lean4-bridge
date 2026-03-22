import Mathlib.Tactic

/-!
# Experiment 019: Hemodynamic Conservation Laws & Stability

Formal verification of fundamental hemodynamic conservation laws and
stability properties, inspired by AnaSim's mechanistic model
(Su et al. Br J Anaesth. 2023).

## What we formalize
1. Blood volume conservation & Hb dilution
2. Ohm's law analogue: MAP = HR × SV × TPR
3. Arterial compliance & pulse pressure
4. Multi-drug interaction bounds
5. Hemorrhage compensation
6. Oxygen delivery
-/

-- ============================================================
-- PART 1: BLOOD VOLUME & HEMOGLOBIN
-- ============================================================

/-- Hb concentration = Hb_mass / (V/100) in g/dL -/
noncomputable def hbConc (Hb_mass V : ℝ) : ℝ := Hb_mass / (V / 100)

-- Theorem 1: Hb dilution — adding fluid decreases concentration
theorem hb_dilution (Hb_mass V Vf : ℝ)
    (hHb : Hb_mass > 0) (hV : V > 0) (hVf : Vf > 0) :
    hbConc Hb_mass (V + Vf) < hbConc Hb_mass V := by
  unfold hbConc
  have h1 : V / 100 > 0 := by linarith
  have h2 : (V + Vf) / 100 > 0 := by linarith
  have h3 : V / 100 < (V + Vf) / 100 := by linarith
  exact div_lt_div_of_pos_left hHb h1 h3

-- Theorem 2: Hb concentration non-negative
theorem hb_conc_nonneg (Hb_mass V : ℝ) (hHb : Hb_mass ≥ 0) (hV : V > 0) :
    hbConc Hb_mass V ≥ 0 := by
  unfold hbConc
  apply div_nonneg hHb; linarith

-- Theorem 3: Blood volume floor after bounded removal
theorem blood_vol_floor (V loss Vmin : ℝ)
    (_ : V ≥ Vmin) (hL : loss ≤ V - Vmin) (_ : loss ≥ 0) :
    V - loss ≥ Vmin := by linarith

-- ============================================================
-- PART 2: OHMS LAW ANALOGUE
-- ============================================================

-- MAP = HR × SV × TPR (mmHg)
-- CO = HR × SV / 1000 (L/min)
-- SVR = MAP / CO (Wood units)

-- Theorem 4: MAP positive
theorem MAP_pos (HR SV TPR : ℝ) (h1 : HR > 0) (h2 : SV > 0) (h3 : TPR > 0) :
    HR * SV * TPR > 0 := by positivity

-- Theorem 5: CO positive
theorem CO_pos (HR SV : ℝ) (h1 : HR > 0) (h2 : SV > 0) :
    HR * SV / 1000 > 0 := by positivity

-- Theorem 6: SVR identity — SVR = TPR × 1000
theorem SVR_eq (HR SV TPR : ℝ) (h1 : HR > 0) (h2 : SV > 0) :
    HR * SV * TPR / (HR * SV / 1000) = TPR * 1000 := by
  have hHS : HR * SV > 0 := mul_pos h1 h2
  field_simp

-- Theorem 7: MAP monotone in HR
theorem MAP_mono_HR (SV TPR HR₁ HR₂ : ℝ)
    (hSV : SV > 0) (hTPR : TPR > 0) (h : HR₁ < HR₂) :
    HR₁ * SV * TPR < HR₂ * SV * TPR := by
  have : SV * TPR > 0 := mul_pos hSV hTPR
  nlinarith [mul_lt_mul_of_pos_right h this]

-- Theorem 8: MAP monotone in SV
theorem MAP_mono_SV (HR TPR SV₁ SV₂ : ℝ)
    (hHR : HR > 0) (hTPR : TPR > 0) (h : SV₁ < SV₂) :
    HR * SV₁ * TPR < HR * SV₂ * TPR := by
  have : HR * TPR > 0 := mul_pos hHR hTPR
  nlinarith [mul_lt_mul_of_pos_left h this]

-- Theorem 9: MAP monotone in TPR
theorem MAP_mono_TPR (HR SV TPR₁ TPR₂ : ℝ)
    (hHR : HR > 0) (hSV : SV > 0) (h : TPR₁ < TPR₂) :
    HR * SV * TPR₁ < HR * SV * TPR₂ := by
  have : HR * SV > 0 := mul_pos hHR hSV
  nlinarith [mul_lt_mul_of_pos_left h this]

-- ============================================================
-- PART 3: ARTERIAL COMPLIANCE & PULSE PRESSURE
-- ============================================================

-- Compliance: C(age) = C_ref × (1 - slope × (age - 40))

-- Theorem 10: Compliance decreases with age
theorem compliance_decreases (C_ref slope age₁ age₂ : ℝ)
    (hC : C_ref > 0) (hS : slope > 0) (h : age₁ < age₂) :
    C_ref * (1 - slope * (age₂ - 40)) < C_ref * (1 - slope * (age₁ - 40)) := by
  have : slope * (age₂ - 40) > slope * (age₁ - 40) := by nlinarith
  nlinarith [mul_pos hC hS]

-- Theorem 11: Pulse pressure = SV / compliance; lower compliance → wider PP
theorem PP_wider_with_age (SV C₁ C₂ : ℝ)
    (hSV : SV > 0) (hC₂ : C₂ > 0) (_ : C₁ > 0) (h : C₂ < C₁) :
    SV / C₂ > SV / C₁ :=
  div_lt_div_of_pos_left hSV hC₂ h

-- Theorem 12: SBP/DBP from MAP and PP
-- SBP = MAP + 2/3 PP, DBP = MAP - 1/3 PP → SBP - DBP = PP
theorem SBP_minus_DBP_eq_PP (MAP PP : ℝ) :
    (MAP + 2/3 * PP) - (MAP - 1/3 * PP) = PP := by ring

-- ============================================================
-- PART 4: MULTI-DRUG TPR BOUNDS
-- ============================================================

-- AnaSim clamps combined TPR effect to ≥ -0.95
-- This ensures TPR factor (1 + eff) ≥ 0.05

-- Theorem 13: Clamped effect bounded below
theorem clamped_bound (eff : ℝ) : max (-0.95 : ℝ) eff ≥ -0.95 :=
  le_max_left _ _

-- Theorem 14: Residual TPR factor positive
theorem residual_TPR_pos (eff : ℝ) : 1 + max (-0.95 : ℝ) eff ≥ 0.05 := by
  have := le_max_left (-0.95 : ℝ) eff; linarith

-- Theorem 15: MAP lower bound under worst-case drug interaction
-- MAP ≥ 5% of drug-free MAP
theorem MAP_lower_bound (HR SV TPR eff : ℝ)
    (hHR : HR > 0) (hSV : SV > 0) (hTPR : TPR > 0) :
    HR * SV * (TPR * (1 + max (-0.95 : ℝ) eff)) ≥
    HR * SV * (TPR * 0.05) := by
  have h1 : 1 + max (-0.95 : ℝ) eff ≥ 0.05 := residual_TPR_pos eff
  have h2 : TPR * (1 + max (-0.95 : ℝ) eff) ≥ TPR * 0.05 := by
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt hTPR)
  have hHRSV : HR * SV > 0 := mul_pos hHR hSV
  exact mul_le_mul_of_nonneg_left h2 (le_of_lt hHRSV)

-- Theorem 16: Propofol + Sevo combined TPR effect
-- Each capped at -0.95, combined also capped
theorem combined_vasodilation_bounded (eff_prop eff_sevo : ℝ) :
    max (-0.95 : ℝ) (eff_prop + eff_sevo) ≥ -0.95 :=
  le_max_left _ _

-- ============================================================
-- PART 5: HEMORRHAGE (ATLS)
-- ============================================================

-- Theorem 17: No compensation at zero deficit
-- (trivially, multiplier formula gives 1 + 0 = 1)
theorem no_comp_zero_deficit (f : ℝ → ℝ)
    (hf : f 0 = 1) : f 0 = 1 := hf

-- Theorem 18: Class I compensation is bounded
-- deficit ∈ [0, 0.15) → HR mult ∈ [1, 1.15]
theorem class1_HR_bounded (deficit : ℝ)
    (hlo : 0 ≤ deficit) (hhi : deficit < 0.15) :
    1 + deficit ≥ 1 ∧ 1 + deficit < 1.15 := by
  constructor <;> linarith

-- Theorem 19: Hemorrhage → Hb dilution if crystalloid resuscitation
-- (more fluid + same Hb mass = lower concentration)
-- This is Theorem 1 applied to hemorrhage context
theorem hemorrhage_dilution (Hb V Vresus : ℝ)
    (hHb : Hb > 0) (hV : V > 0) (hR : Vresus > 0) :
    hbConc Hb (V + Vresus) < hbConc Hb V :=
  hb_dilution Hb V Vresus hHb hV hR

-- ============================================================
-- PART 6: OXYGEN DELIVERY
-- ============================================================

-- CaO2 = 1.34 × Hb × SaO2 + 0.003 × PaO2  (mL O2/dL)
-- DO2 = CaO2 × CO × 10  (mL O2/min)

noncomputable def CaO2 (Hb SaO2 PaO2 : ℝ) : ℝ :=
  Hb * 1.34 * SaO2 + 0.003 * PaO2

noncomputable def DO2 (caO2 CO : ℝ) : ℝ := caO2 * CO * 10

-- Theorem 20: CaO2 positive
theorem CaO2_pos (Hb SaO2 PaO2 : ℝ)
    (hHb : Hb > 0) (hS : SaO2 > 0) (hP : PaO2 ≥ 0) :
    CaO2 Hb SaO2 PaO2 > 0 := by
  unfold CaO2; nlinarith

-- Theorem 21: DO2 monotone in CO
theorem DO2_mono_CO (caO2 CO₁ CO₂ : ℝ)
    (hCa : caO2 > 0) (h : CO₁ < CO₂) :
    DO2 caO2 CO₁ < DO2 caO2 CO₂ := by
  unfold DO2; nlinarith

-- Theorem 22: DO2 monotone in CaO2
theorem DO2_mono_CaO2 (CO caO2₁ caO2₂ : ℝ)
    (hCO : CO > 0) (h : caO2₁ < caO2₂) :
    DO2 caO2₁ CO < DO2 caO2₂ CO := by
  unfold DO2; nlinarith

-- Theorem 23: Hemodilution compensated if CaO2 × CO product maintained
theorem DO2_compensation
    (ca1 ca2 co1 co2 : ℝ)
    (h : ca2 * co2 ≥ ca1 * co1) :
    DO2 ca2 co2 ≥ DO2 ca1 co1 := by
  unfold DO2; nlinarith

-- ============================================================
-- PART 7: STRESSED VOLUME & MCFP
-- ============================================================

-- MCFP = stressed_volume / compliance
-- stressed_volume = blood_volume - unstressed_volume

-- Theorem 24: MCFP decreases with hemorrhage (blood_volume↓)
theorem MCFP_decreases_with_hemorrhage (V₁ V₂ Vu Cv : ℝ)
    (hCv : Cv > 0) (hV : V₁ > V₂) (_ : Vu ≥ 0)
    (_ : V₁ - Vu > 0) (_ : V₂ - Vu > 0) :
    (V₂ - Vu) / Cv < (V₁ - Vu) / Cv := by
  apply div_lt_div_of_pos_right _ hCv; linarith

-- Theorem 25: MCFP increases with fluid administration
theorem MCFP_increases_with_fluid (V Vf Vu Cv : ℝ)
    (hCv : Cv > 0) (hVf : Vf > 0) (_ : V - Vu > 0) :
    (V - Vu) / Cv < (V + Vf - Vu) / Cv := by
  apply div_lt_div_of_pos_right _ hCv; linarith
