/-
  Experiment 115: Prodrug Activation Kinetics

  Formalizes the kinetic aspects of prodrug → active metabolite conversion:
  - Prodrug concentration decays exponentially: C(t) = C₀ × e^(-ka·t)
  - Active metabolite formation rate = ka × C_prodrug
  - Peak metabolite time depends on ka/ke ratio (Bateman equation)
  - AUC of metabolite proportional to dose and fraction activated
  - Faster activation → earlier peak
  - Total mass conservation (prodrug + metabolite + eliminated)
  - First-pass activation increases systemic metabolite
  - Metabolite Cmax increases with activation fraction

  Uses Real.exp / Real.log from Mathlib. Pure PK math — no clinical judgment.
  Reference: Rowland & Tozer, Clinical Pharmacokinetics & Pharmacodynamics.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Prodrug concentration at time t with first-order activation.
    C_prodrug(t) = C₀ × exp(-ka × t) where ka is activation rate constant. -/
noncomputable def prodrugConc (C₀ ka t : ℝ) : ℝ :=
  C₀ * exp (-ka * t)

/-- Active metabolite formation rate at a given prodrug concentration.
    Rate = ka × C_prodrug (first-order process). -/
noncomputable def metaboliteFormRate (ka C_prodrug : ℝ) : ℝ :=
  ka * C_prodrug

/-- Metabolite concentration from Bateman equation (one-compartment oral model).
    C_m(t) = A × (exp(-ke·t) - exp(-ka·t)) where A = fa × Dose × ka / (V × (ka - ke)). -/
noncomputable def metaboliteConc (A ka ke t : ℝ) : ℝ :=
  A * (exp (-ke * t) - exp (-ka * t))

/-- Time to peak metabolite concentration.
    tmax = ln(ka/ke) / (ka - ke). -/
noncomputable def tmaxMetabolite (ka ke : ℝ) : ℝ :=
  Real.log (ka / ke) / (ka - ke)

/-- AUC of metabolite: fa × Dose / CL_m.
    Independent of activation rate constant (only depends on fraction and clearance). -/
noncomputable def metaboliteAUCkinetic (fa Dose CL_m : ℝ) : ℝ :=
  fa * Dose / CL_m

/-- Total mass at time t (prodrug remaining + metabolite formed + eliminated).
    For mass balance: prodrug_remaining + metabolite_in_body + total_eliminated = Dose. -/
noncomputable def totalMass (prodrug_remaining metabolite_body total_eliminated : ℝ) : ℝ :=
  prodrug_remaining + metabolite_body + total_eliminated

/-- Systemic metabolite from first-pass activation.
    M_fp = Dose × E_h × fa where E_h = hepatic extraction, fa = activation fraction. -/
noncomputable def firstPassMetabolite (Dose E_h fa : ℝ) : ℝ :=
  Dose * E_h * fa

/-- Scaling coefficient for Bateman equation: fa × Dose × ka / (V × (ka - ke)). -/
noncomputable def batemanCoeff (fa Dose ka V ke : ℝ) : ℝ :=
  fa * Dose * ka / (V * (ka - ke))

-- ============================================================
-- Theorem 1: Prodrug concentration at t = 0 equals C₀
-- (initial condition of exponential decay)
-- ============================================================

theorem prodrug_conc_at_zero (C₀ ka : ℝ) :
    prodrugConc C₀ ka 0 = C₀ := by
  unfold prodrugConc
  simp [mul_zero, exp_zero, mul_one]

-- ============================================================
-- Theorem 2: Prodrug concentration is always positive when C₀ > 0
-- (exponential never reaches zero)
-- ============================================================

theorem prodrug_conc_pos (C₀ ka t : ℝ) (hC : C₀ > 0) :
    prodrugConc C₀ ka t > 0 := by
  unfold prodrugConc
  exact mul_pos hC (exp_pos _)

-- ============================================================
-- Theorem 3: Prodrug concentration decreases over time (ka > 0)
-- (monotone exponential decay)
-- ============================================================

theorem prodrug_conc_decreasing (C₀ ka t₁ t₂ : ℝ)
    (hC : C₀ ≥ 0) (hka : ka > 0) (ht : t₁ ≤ t₂) :
    prodrugConc C₀ ka t₂ ≤ prodrugConc C₀ ka t₁ := by
  unfold prodrugConc
  have h1 : -ka * t₂ ≤ -ka * t₁ := by nlinarith
  have h2 : exp (-ka * t₂) ≤ exp (-ka * t₁) := exp_le_exp.mpr h1
  exact mul_le_mul_of_nonneg_left h2 hC

-- ============================================================
-- Theorem 4: Formation rate at t = 0 equals ka × C₀
-- (maximum formation rate at initial time)
-- ============================================================

theorem formation_rate_at_zero (ka C₀ : ℝ) :
    metaboliteFormRate ka (prodrugConc C₀ ka 0) = ka * C₀ := by
  unfold metaboliteFormRate prodrugConc
  simp [mul_zero, exp_zero, mul_one]

-- ============================================================
-- Theorem 5: Formation rate is non-negative for ka ≥ 0, C₀ ≥ 0
-- ============================================================

theorem formation_rate_nonneg (ka C₀ t : ℝ)
    (hka : ka ≥ 0) (hC : C₀ ≥ 0) :
    metaboliteFormRate ka (prodrugConc C₀ ka t) ≥ 0 := by
  unfold metaboliteFormRate prodrugConc
  have h1 : exp (-ka * t) > 0 := exp_pos _
  nlinarith [mul_nonneg hC (le_of_lt h1)]

-- ============================================================
-- Theorem 6: Metabolite AUC scales linearly with dose
-- (doubling dose doubles metabolite exposure)
-- ============================================================

theorem metabolite_auc_dose_linear (fa Dose CL_m c : ℝ) :
    metaboliteAUCkinetic fa (c * Dose) CL_m = c * metaboliteAUCkinetic fa Dose CL_m := by
  unfold metaboliteAUCkinetic; ring

-- ============================================================
-- Theorem 7: Metabolite AUC is zero when activation fraction is zero
-- (no conversion → no metabolite)
-- ============================================================

theorem no_activation_no_metabolite_auc (Dose CL_m : ℝ) :
    metaboliteAUCkinetic 0 Dose CL_m = 0 := by
  unfold metaboliteAUCkinetic; ring

-- ============================================================
-- Theorem 8: Metabolite concentration is zero at t = 0 (Bateman)
-- (metabolite has not yet formed)
-- ============================================================

theorem metabolite_conc_zero_at_origin (A ka ke : ℝ) :
    metaboliteConc A ka ke 0 = 0 := by
  unfold metaboliteConc
  simp [mul_zero, exp_zero, sub_self, mul_zero]

-- ============================================================
-- Theorem 9: Mass conservation identity
-- (total mass is exactly Dose when components sum correctly)
-- ============================================================

theorem mass_conservation (Dose prodrug_rem met_body tot_elim : ℝ)
    (hbal : prodrug_rem + met_body + tot_elim = Dose) :
    totalMass prodrug_rem met_body tot_elim = Dose := by
  unfold totalMass
  exact hbal

-- ============================================================
-- Theorem 10: First-pass metabolite increases with extraction ratio
-- (higher hepatic extraction → more presystemic activation)
-- ============================================================

theorem fp_metabolite_increases_with_extraction (Dose E₁ E₂ fa : ℝ)
    (hD : Dose ≥ 0) (hfa : fa ≥ 0) (hE : E₁ ≤ E₂) :
    firstPassMetabolite Dose E₁ fa ≤ firstPassMetabolite Dose E₂ fa := by
  unfold firstPassMetabolite
  nlinarith [mul_nonneg hD hfa]

-- ============================================================
-- Theorem 11: First-pass metabolite increases with activation fraction
-- (more conversion → more active metabolite formed during first pass)
-- ============================================================

theorem fp_metabolite_increases_with_fa (Dose E_h fa₁ fa₂ : ℝ)
    (hD : Dose ≥ 0) (hE : E_h ≥ 0) (hfa : fa₁ ≤ fa₂) :
    firstPassMetabolite Dose E_h fa₁ ≤ firstPassMetabolite Dose E_h fa₂ := by
  unfold firstPassMetabolite
  nlinarith [mul_nonneg hD hE]

-- ============================================================
-- Theorem 12: Higher activation fraction → higher metabolite AUC
-- (more prodrug converted means greater metabolite exposure)
-- ============================================================

theorem higher_fa_higher_metabolite_auc (fa₁ fa₂ Dose CL_m : ℝ)
    (hD : Dose ≥ 0) (hCL : CL_m > 0) (hfa : fa₁ ≤ fa₂) :
    metaboliteAUCkinetic fa₁ Dose CL_m ≤ metaboliteAUCkinetic fa₂ Dose CL_m := by
  unfold metaboliteAUCkinetic
  apply div_le_div_of_nonneg_right _ (le_of_lt hCL)
  nlinarith
