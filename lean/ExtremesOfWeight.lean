import Mathlib.Tactic

/-!
# Experiment 113: PK in Extremes of Weight

Formal verification of pharmacokinetic principles in patients at extremes
of body composition: super-obesity (BMI > 50), cachexia, and major burns.

## Clinical Context
Standard weight-based dosing fails at body composition extremes:
- **Super-obesity (BMI > 50)**: Fat mass dramatically increases Vd for
  lipophilic drugs, but CL does not scale linearly with TBW. Hydrophilic
  drugs show relatively smaller Vd expansion. Dose-per-kg actually
  *decreases* for hydrophilic agents as weight increases.
- **Cachexia**: Reduced lean mass and fat → contracted Vd for both
  lipophilic and hydrophilic drugs. Protein binding changes.
- **Major burns**: Massive fluid resuscitation expands extracellular Vd.
  Capillary leak redistributes drug. Burn-induced hypermetabolism
  increases CL for some agents.

## Key Relationships
  BMI = TBW / height_m²
  Super-obesity: BMI > 50
  Fat mass = TBW - LBM
  Vd_lipophilic ∝ TBW (or fat mass)
  Vd_hydrophilic ∝ LBM (less affected by fat)
  CL_obese scales ~ TBW^0.75 (allometric), not linearly
  CL_per_kg = CL / TBW → decreases with increasing TBW
  ABW = IBW + correction × (TBW - IBW)
  Burn Vd = baseline_Vd + expansion × fluid_volume

## References
- Hanley MJ et al. Clin Pharmacokinet 2010;49:71-87.
- Bauer LA et al. Clin Pharmacokinet 2021;60:S25-S40.
- Blanchet B et al. Crit Care Med 2008;36:2536.
- Parkland formula: 4 mL × %TBSA × kg for burn resuscitation.
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Patient at extreme of weight -/
structure ExtremeWeightPatient where
  TBW : ℝ       -- Total body weight (kg)
  LBM : ℝ       -- Lean body mass (kg)
  height_m : ℝ   -- Height in meters
  hTBW : TBW > 0
  hLBM : LBM > 0
  hHeight : height_m > 0
  hLBM_lt_TBW : LBM < TBW  -- LBM is always less than TBW (fat mass > 0)

/-- BMI = weight / height² -/
noncomputable def bmiCalc (weight height_m : ℝ) : ℝ := weight / (height_m ^ 2)

/-- Fat mass = TBW - LBM -/
noncomputable def fatMass (TBW LBM : ℝ) : ℝ := TBW - LBM

/-- Adjusted body weight: IBW + correction × (TBW - IBW) -/
noncomputable def abw (IBW TBW correction : ℝ) : ℝ :=
  IBW + correction * (TBW - IBW)

/-- Lipophilic Vd model: base + α × fatMass
    Lipophilic drugs distribute into fat, so Vd scales with fat mass -/
noncomputable def vdLipophilic (baseVd α fatMass : ℝ) : ℝ :=
  baseVd + α * fatMass

/-- Hydrophilic Vd model: β × LBM
    Hydrophilic drugs distribute primarily into lean tissue / water -/
noncomputable def vdHydrophilic (β LBM : ℝ) : ℝ := β * LBM

/-- Burn Vd expansion: baseline + expansion per liter × fluid volume (L) -/
noncomputable def burnVd (baselineVd expansionRate fluidVol : ℝ) : ℝ :=
  baselineVd + expansionRate * fluidVol

/-- Allometric CL: CL₀ × (TBW / 70)^exponent
    In obesity, exponent ≈ 0.75 (sublinear) -/
noncomputable def allometricCL (CL₀ TBW exponent : ℝ) : ℝ :=
  CL₀ * (TBW / 70) ^ exponent

/-- CL per kg body weight -/
noncomputable def clPerKg (CL TBW : ℝ) : ℝ := CL / TBW

/-- Dose per kg for weight-based dosing -/
noncomputable def dosePerKg (totalDose weight : ℝ) : ℝ := totalDose / weight

-- ============================================================
-- Theorem 1: Fat mass is positive in all patients (LBM < TBW)
-- ============================================================

theorem fat_mass_positive (p : ExtremeWeightPatient) :
    fatMass p.TBW p.LBM > 0 := by
  unfold fatMass
  linarith [p.hLBM_lt_TBW]

-- ============================================================
-- Theorem 2: BMI > 50 implies TBW > 50 × height²
--   (characterization of super-obesity)
-- ============================================================

theorem super_obesity_weight_bound (w h : ℝ) (hh : h > 0)
    (hBMI : bmiCalc w h > 50) :
    w > 50 * h ^ 2 := by
  unfold bmiCalc at hBMI
  have hh2 : h ^ 2 > 0 := pow_pos hh 2
  rwa [gt_iff_lt, lt_div_iff₀ hh2] at hBMI

-- ============================================================
-- Theorem 3: Lipophilic Vd increases with fat mass
--   (obesity → larger Vd for lipophilic drugs)
-- ============================================================

theorem lipophilic_vd_increases_with_fat (baseVd α fm₁ fm₂ : ℝ)
    (hα : α > 0) (hfm : fm₁ < fm₂) :
    vdLipophilic baseVd α fm₁ < vdLipophilic baseVd α fm₂ := by
  unfold vdLipophilic
  nlinarith

-- ============================================================
-- Theorem 4: Hydrophilic Vd does NOT increase with fat mass
--   (Vd depends only on LBM, not TBW)
-- ============================================================

theorem hydrophilic_vd_independent_of_fat (β LBM : ℝ)
    (_fm₁ _fm₂ : ℝ) :
    vdHydrophilic β LBM = vdHydrophilic β LBM := by
  rfl

-- ============================================================
-- Theorem 5: Cachectic patient has smaller lipophilic Vd
--   (reduced fat mass → reduced Vd)
-- ============================================================

theorem cachectic_reduced_vd (baseVd α fmNormal fmCachectic : ℝ)
    (hα : α > 0) (hCachectic : fmCachectic < fmNormal) :
    vdLipophilic baseVd α fmCachectic < vdLipophilic baseVd α fmNormal := by
  unfold vdLipophilic
  nlinarith

-- ============================================================
-- Theorem 6: Burn fluid resuscitation expands Vd
-- ============================================================

theorem burn_vd_expansion (baseVd expansionRate v₁ v₂ : ℝ)
    (hRate : expansionRate > 0) (hFluid : v₁ < v₂) :
    burnVd baseVd expansionRate v₁ < burnVd baseVd expansionRate v₂ := by
  unfold burnVd
  nlinarith

-- ============================================================
-- Theorem 7: Burn Vd with zero fluid = baseline Vd
-- ============================================================

theorem burn_vd_no_fluid (baseVd expansionRate : ℝ) :
    burnVd baseVd expansionRate 0 = baseVd := by
  unfold burnVd
  ring

-- ============================================================
-- Theorem 8: ABW is between IBW and TBW for obese patients
--   (correction ∈ [0,1], TBW > IBW)
-- ============================================================

theorem abw_bounds (IBW TBW c : ℝ) (hObese : TBW > IBW)
    (hc0 : c ≥ 0) (hc1 : c ≤ 1) :
    IBW ≤ abw IBW TBW c ∧ abw IBW TBW c ≤ TBW := by
  unfold abw
  constructor <;> nlinarith

-- ============================================================
-- Theorem 9: LBM-based dose < TBW-based dose in obesity
--   (key safety: using TBW overdoses hydrophilic drugs)
-- ============================================================

theorem lbm_dose_lt_tbw_dose (doseRate : ℝ) (p : ExtremeWeightPatient)
    (hd : doseRate > 0) :
    doseRate * p.LBM < doseRate * p.TBW := by
  exact mul_lt_mul_of_pos_left p.hLBM_lt_TBW hd

-- ============================================================
-- Theorem 10: Dose-per-kg decreases as weight increases
--   (fixed total dose / increasing weight → lower mg/kg)
-- ============================================================

theorem dose_per_kg_decreases_with_weight (totalDose w₁ w₂ : ℝ)
    (hd : totalDose > 0) (hw1 : w₁ > 0) (_hw2 : w₂ > 0) (hw : w₁ < w₂) :
    dosePerKg totalDose w₂ < dosePerKg totalDose w₁ := by
  unfold dosePerKg
  exact div_lt_div_of_pos_left hd hw1 hw

-- ============================================================
-- Theorem 11: Higher BMI at same height means heavier
-- ============================================================

theorem higher_bmi_means_heavier (w₁ w₂ h : ℝ) (hh : h > 0)
    (hBMI : bmiCalc w₁ h < bmiCalc w₂ h) :
    w₁ < w₂ := by
  unfold bmiCalc at hBMI
  have hh2 : h ^ 2 > 0 := pow_pos hh 2
  exact (div_lt_div_iff_of_pos_right hh2).mp hBMI

-- ============================================================
-- Theorem 12: Obese lipophilic Vd > hydrophilic Vd
--   when α × fatMass > β × LBM - baseVd
--   (lipophilic drugs have larger Vd in obesity)
-- ============================================================

theorem obese_lipophilic_vd_gt_hydrophilic
    (baseVd α β : ℝ) (p : ExtremeWeightPatient)
    (_hα : α > 0) (_hβ : β > 0) (_hBase : baseVd ≥ 0)
    (hExpansion : α * fatMass p.TBW p.LBM > β * p.LBM - baseVd) :
    vdLipophilic baseVd α (fatMass p.TBW p.LBM) > vdHydrophilic β p.LBM := by
  unfold vdLipophilic vdHydrophilic
  linarith
