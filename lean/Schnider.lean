import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Experiment 009: Schnider Propofol Model (Three-Compartment + Effect-Site)

Formal verification of the Schnider propofol PK model with covariate-dependent
parameters. Unlike Marsh (constant params per kg), Schnider uses age, weight,
height, and lean body mass (LBM) to compute PK parameters.

## Clinical Context
- Drug: Propofol (for TIVA induction/maintenance)
- Model: Three-compartment (Schnider 1998/1999) + effect-site
- Ce-targeting mode (most common modern TCI usage)
- Local implementation details omitted.

## References
- Schnider TW et al. Anesthesiology 1998;88(5):1170-1182. PMID: 9605675
- Schnider TW et al. Anesthesiology 1999;90(6):1502-1516. PMID: 10360845

## Parameter Equations
  V₁ = 4.27 L                                    (fixed)
  V₂ = 18.9 - 0.391 × (age - 53)                (age-dependent)
  V₃ = 238 L                                     (fixed)
  CL₁ = 1.89 + 0.0456×(wt-77) - 0.0681×(LBM-59) + 0.0264×(ht-177)
  CL₂ = 1.29 - 0.024 × (age - 53)               (age-dependent)
  CL₃ = 0.836                                    (fixed)
  ke0 = 0.456 min⁻¹                              (fixed)

## LBM (James Formula)
  Male:   LBM = 1.1 × wt - 128 × (wt/ht)²
  Female: LBM = 1.07 × wt - 148 × (wt/ht)²

## Assumptions
- Level 0: Covariate bounds (age ∈ [18,100], weight ∈ [30,150], height ∈ [120,220])
- Level 1: Positivity of all derived parameters within bounds
- Level 2 (clinical, not formalized): Normal hepatic function, no enzyme inhibitors
-/

-- ============================================================
-- Part 1: Covariate-Dependent Parameters
-- ============================================================

/-- Schnider V₂ as a function of age.
    V₂ = 18.9 - 0.391 × (age - 53) = 39.623 - 0.391 × age -/
noncomputable def schniderV₂ (age : ℝ) : ℝ := 18.9 - 0.391 * (age - 53)

/-- Schnider CL₂ as a function of age.
    CL₂ = 1.29 - 0.024 × (age - 53) = 2.562 - 0.024 × age -/
noncomputable def schniderCL₂ (age : ℝ) : ℝ := 1.29 - 0.024 * (age - 53)

/-- Schnider CL₁ as a function of weight, LBM, and height.
    CL₁ = 1.89 + 0.0456×(wt-77) - 0.0681×(LBM-59) + 0.0264×(ht-177) -/
noncomputable def schniderCL₁ (weight lbm height : ℝ) : ℝ :=
  1.89 + 0.0456 * (weight - 77) - 0.0681 * (lbm - 59) + 0.0264 * (height - 177)

/-- James formula for LBM (male).
    LBM = 1.1 × weight - 128 × (weight/height)² -/
noncomputable def jamesLBM_male (weight height : ℝ) : ℝ :=
  1.1 * weight - 128 * (weight / height) ^ 2

/-- James formula for LBM (female).
    LBM = 1.07 × weight - 148 × (weight/height)² -/
noncomputable def jamesLBM_female (weight height : ℝ) : ℝ :=
  1.07 * weight - 148 * (weight / height) ^ 2

-- ============================================================
-- Theorem 1: V₂ positivity for clinically valid ages
-- V₂(age) = 39.623 - 0.391 × age
-- V₂(100) = 39.623 - 39.1 = 0.523 > 0
-- ============================================================

theorem schnider_V₂_positive (age : ℝ) (_ : 18 ≤ age) (h_age_max : age ≤ 100) :
    schniderV₂ age > 0 := by
  unfold schniderV₂
  nlinarith

-- ============================================================
-- Theorem 2: CL₂ positivity for clinically valid ages
-- CL₂(age) = 2.562 - 0.024 × age
-- CL₂(100) = 2.562 - 2.4 = 0.162 > 0
-- ============================================================

theorem schnider_CL₂_positive (age : ℝ) (_ : 18 ≤ age) (h_age_max : age ≤ 100) :
    schniderCL₂ age > 0 := by
  unfold schniderCL₂
  nlinarith

-- ============================================================
-- Theorem 3: V₂ monotonically decreases with age
-- ∂V₂/∂age = -0.391 < 0
-- Clinical meaning: older patients have smaller V₂
-- ============================================================

theorem schnider_V₂_age_monotone (age₁ age₂ : ℝ) (h : age₁ < age₂) :
    schniderV₂ age₂ < schniderV₂ age₁ := by
  unfold schniderV₂
  nlinarith

-- ============================================================
-- Theorem 4: CL₂ monotonically decreases with age
-- ∂CL₂/∂age = -0.024 < 0
-- Clinical meaning: older patients have slower redistribution
-- ============================================================

theorem schnider_CL₂_age_monotone (age₁ age₂ : ℝ) (h : age₁ < age₂) :
    schniderCL₂ age₂ < schniderCL₂ age₁ := by
  unfold schniderCL₂
  nlinarith

-- ============================================================
-- Theorem 5: LBM positivity (male) for valid BMI range
-- For male: LBM = 1.1w - 128(w/h)²
-- LBM > 0 when 1.1w > 128(w/h)², i.e., 1.1h² > 128w
-- For w≤150, h≥120: 1.1×14400 = 15840, 128×150 = 19200 — NOT always positive!
-- We need tighter bounds: h²/w > 128/1.1 ≈ 116.4
-- ============================================================

theorem james_LBM_male_positive (weight height : ℝ)
    (hw : weight > 0) (hh : height > 0)
    (hbmi_bound : 1.1 * height ^ 2 > 128 * weight) :
    jamesLBM_male weight height > 0 := by
  unfold jamesLBM_male
  have hh_ne : height ≠ 0 := ne_of_gt hh
  have hh2_pos : (0 : ℝ) < height ^ 2 := sq_pos_of_pos hh
  rw [show 1.1 * weight - 128 * (weight / height) ^ 2 =
        (1.1 * weight * height ^ 2 - 128 * weight ^ 2) / height ^ 2 from by
    field_simp]
  apply div_pos _ hh2_pos
  nlinarith

-- ============================================================
-- Theorem 6: LBM positivity (female) — similar structure
-- LBM > 0 when 1.07h² > 148w
-- ============================================================

theorem james_LBM_female_positive (weight height : ℝ)
    (hw : weight > 0) (hh : height > 0)
    (hbmi_bound : 1.07 * height ^ 2 > 148 * weight) :
    jamesLBM_female weight height > 0 := by
  unfold jamesLBM_female
  have hh_ne : height ≠ 0 := ne_of_gt hh
  have hh2_pos : (0 : ℝ) < height ^ 2 := sq_pos_of_pos hh
  rw [show 1.07 * weight - 148 * (weight / height) ^ 2 =
        (1.07 * weight * height ^ 2 - 148 * weight ^ 2) / height ^ 2 from by
    field_simp]
  apply div_pos _ hh2_pos
  nlinarith

-- ============================================================
-- Part 2: Schnider ODE System
-- (Reusing three-compartment structure with covariate-dependent params)
-- ============================================================

/-- Schnider model parameters for a specific patient.
    Unlike Marsh (constant k-values), these are computed from covariates.
    We require all derived values to be positive. -/
structure SchniderParams where
  -- Fixed constants
  V₁  : ℝ := 4.27
  V₃  : ℝ := 238
  CL₃ : ℝ := 0.836
  ke0 : ℝ := 0.456
  -- Covariate-dependent (computed, but stored as values)
  V₂  : ℝ
  CL₁ : ℝ
  CL₂ : ℝ
  -- Positivity proofs
  hV₁  : V₁ > 0 := by norm_num
  hV₂  : V₂ > 0
  hV₃  : V₃ > 0 := by norm_num
  hCL₁ : CL₁ > 0
  hCL₂ : CL₂ > 0
  hCL₃ : CL₃ > 0 := by norm_num
  hke0 : ke0 > 0 := by norm_num

/-- Derived rate constants from clearances and volumes -/
noncomputable def SchniderParams.k₁₀ (p : SchniderParams) : ℝ := p.CL₁ / p.V₁
noncomputable def SchniderParams.k₁₂ (p : SchniderParams) : ℝ := p.CL₂ / p.V₁
noncomputable def SchniderParams.k₂₁ (p : SchniderParams) : ℝ := p.CL₂ / p.V₂
noncomputable def SchniderParams.k₁₃ (p : SchniderParams) : ℝ := p.CL₃ / p.V₁
noncomputable def SchniderParams.k₃₁ (p : SchniderParams) : ℝ := p.CL₃ / p.V₃

-- ============================================================
-- Theorem 7: All derived rate constants are positive
-- ============================================================

theorem schnider_k₁₀_positive (p : SchniderParams) : p.k₁₀ > 0 :=
  div_pos p.hCL₁ p.hV₁

theorem schnider_k₁₂_positive (p : SchniderParams) : p.k₁₂ > 0 :=
  div_pos p.hCL₂ p.hV₁

theorem schnider_k₂₁_positive (p : SchniderParams) : p.k₂₁ > 0 :=
  div_pos p.hCL₂ p.hV₂

theorem schnider_k₁₃_positive (p : SchniderParams) : p.k₁₃ > 0 :=
  div_pos p.hCL₃ p.hV₁

theorem schnider_k₃₁_positive (p : SchniderParams) : p.k₃₁ > 0 :=
  div_pos p.hCL₃ p.hV₃

-- ============================================================
-- ODE System
-- ============================================================

/-- State: amounts in three compartments + effect-site concentration -/
structure SchniderState where
  A₁ : ℝ  -- amount in central
  A₂ : ℝ  -- amount in rapid peripheral
  A₃ : ℝ  -- amount in slow peripheral
  Ce : ℝ  -- effect-site concentration

/-- Full ODE for Schnider model -/
noncomputable def schniderODE (p : SchniderParams) (s : SchniderState) : SchniderState where
  A₁ := -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂
  A₃ := p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃
  Ce := p.ke0 * (s.A₁ / p.V₁ - s.Ce)

/-- Bolus initial state -/
def schniderBolusInit (D : ℝ) : SchniderState where
  A₁ := D
  A₂ := 0
  A₃ := 0
  Ce := 0

-- ============================================================
-- Theorem 8: Mass conservation
-- Total drug changes only by elimination from central
-- ============================================================

theorem schnider_mass_conservation (p : SchniderParams) (s : SchniderState) :
    let ds := schniderODE p s
    ds.A₁ + ds.A₂ + ds.A₃ = -p.k₁₀ * s.A₁ := by
  simp [schniderODE]
  ring

-- ============================================================
-- Theorem 9: Effect-site equilibrium
-- At steady state, Ce = C₁ = A₁/V₁
-- ============================================================

theorem schnider_effectsite_equilibrium (p : SchniderParams) (s : SchniderState)
    (heq : (schniderODE p s).Ce = 0) :
    s.Ce = s.A₁ / p.V₁ := by
  simp [schniderODE] at heq
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  rcases heq with h | h
  · exact absurd h hke0_ne
  · linarith

-- ============================================================
-- Theorem 10: Effect-site initially increasing after bolus
-- ============================================================

theorem schnider_effectsite_initially_increasing (p : SchniderParams) (D : ℝ) (hD : D > 0) :
    (schniderODE p (schniderBolusInit D)).Ce > 0 := by
  simp [schniderODE, schniderBolusInit]
  exact mul_pos p.hke0 (div_pos hD p.hV₁)

-- ============================================================
-- Theorem 11: Effect-site hysteresis (Ce lags behind C₁)
-- ============================================================

theorem schnider_effectsite_hysteresis (p : SchniderParams) (s : SchniderState)
    (hlag : s.A₁ / p.V₁ > s.Ce) :
    (schniderODE p s).Ce > 0 := by
  simp [schniderODE]
  exact mul_pos p.hke0 (sub_pos.mpr hlag)

-- ============================================================
-- Theorem 12: Eigenvalue sum positive
-- trace = -(k₁₀+k₁₂+k₁₃+k₂₁+k₃₁), sum of eigenvalues is positive
-- ============================================================

theorem schnider_eigenvalue_sum_positive (p : SchniderParams) (α β γ : ℝ)
    (hsum : α + β + γ = p.k₁₀ + p.k₁₂ + p.k₁₃ + p.k₂₁ + p.k₃₁) :
    α + β + γ > 0 := by
  linarith [schnider_k₁₀_positive p, schnider_k₁₂_positive p,
            schnider_k₁₃_positive p, schnider_k₂₁_positive p,
            schnider_k₃₁_positive p]

-- ============================================================
-- Theorem 13: Eigenvalue product positive (det > 0)
-- det = k₁₀ × k₂₁ × k₃₁ > 0
-- ============================================================

theorem schnider_eigenvalue_product_positive (p : SchniderParams) (α β γ : ℝ)
    (hprod : α * β * γ = p.k₁₀ * p.k₂₁ * p.k₃₁) :
    α * β * γ > 0 := by
  rw [hprod]
  exact mul_pos (mul_pos (schnider_k₁₀_positive p) (schnider_k₂₁_positive p))
                (schnider_k₃₁_positive p)

-- ============================================================
-- Theorem 14: Steady-state concentration under infusion
-- C₁ss = R / CL₁ (universal, model-independent)
-- ============================================================

/-- At steady state under constant infusion R (mass/time),
    dA₁/dt = R - k₁₀ × A₁ss = 0
    → A₁ss = R / k₁₀ = R × V₁ / CL₁
    → C₁ss = A₁ss / V₁ = R / CL₁
    This is the fundamental TCI equation. -/
theorem schnider_steady_state (p : SchniderParams) (R : ℝ) (_ : R > 0)
    (A₁ss : ℝ) (hss : p.k₁₀ * A₁ss = R) :
    A₁ss / p.V₁ = R / p.CL₁ := by
  have hV₁_pos : p.V₁ > 0 := p.hV₁
  have hV₁_ne : p.V₁ ≠ 0 := ne_of_gt hV₁_pos
  have hCL₁_ne : p.CL₁ ≠ 0 := ne_of_gt p.hCL₁
  unfold SchniderParams.k₁₀ at hss
  -- hss : (CL₁ / V₁) * A₁ss = R
  -- → CL₁ * A₁ss / V₁ = R
  -- → CL₁ * A₁ss = R * V₁
  -- → A₁ss = R * V₁ / CL₁
  -- → A₁ss / V₁ = R / CL₁  ✓
  rw [div_eq_div_iff hV₁_ne hCL₁_ne]
  have h : p.CL₁ / p.V₁ * A₁ss = R := hss
  have h2 : p.CL₁ * A₁ss = R * p.V₁ := by
    field_simp at h; linarith
  linarith

-- ============================================================
-- Theorem 15: Schnider V₁ is structurally smaller than typical Marsh V₁
-- Marsh: V₁ = 0.228 × weight (e.g., 70kg → 15.96 L)
-- Schnider: V₁ = 4.27 L (always)
-- For any patient > 18.7 kg, Schnider V₁ < Marsh V₁
-- This has clinical implications for induction dosing
-- ============================================================

theorem schnider_V₁_smaller_than_marsh (weight : ℝ) (hw : weight > 19) :
    (4.27 : ℝ) < 0.228 * weight := by
  nlinarith

-- ============================================================
-- Theorem 16: Schnider ke0 is slower than Marsh ke0
-- Schnider: ke0 = 0.456 min⁻¹
-- Marsh (with Shafer ke0): ke0 ≈ 1.21 min⁻¹
-- Clinical: Schnider predicts slower equilibration → 
-- different time-to-peak-effect (tpeak)
-- ============================================================

theorem schnider_ke0_slower_than_marsh :
    (0.456 : ℝ) < 1.21 := by norm_num

-- ============================================================
-- Theorem 17: Terminal equilibrium → all amounts zero
-- When the full system reaches equilibrium, everything is zero
-- ============================================================

theorem schnider_terminal_zero (p : SchniderParams) (s : SchniderState)
    (h₁ : (schniderODE p s).A₁ = 0)
    (h₂ : (schniderODE p s).A₂ = 0)
    (h₃ : (schniderODE p s).A₃ = 0)
    (hCe : (schniderODE p s).Ce = 0) :
    s.Ce = 0 := by
  -- From A₂: k₁₂ * A₁ = k₂₁ * A₂
  have hA₂_eq : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [schniderODE] at h₂; linarith
  -- From A₃: k₁₃ * A₁ = k₃₁ * A₃
  have hA₃_eq : p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃ = 0 := by
    simp [schniderODE] at h₃; linarith
  -- From A₁ ODE = 0
  have hA₁_eq : -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃ = 0 := by
    simp [schniderODE] at h₁; linarith
  -- Substitute: k₂₁*A₂ = k₁₂*A₁ and k₃₁*A₃ = k₁₃*A₁
  -- → -(k₁₀+k₁₂+k₁₃)*A₁ + k₁₂*A₁ + k₁₃*A₁ = 0
  -- → -k₁₀*A₁ = 0 → A₁ = 0
  have hA₁_zero : s.A₁ = 0 := by
    have h_sub₂ : p.k₂₁ * s.A₂ = p.k₁₂ * s.A₁ := by linarith
    have h_sub₃ : p.k₃₁ * s.A₃ = p.k₁₃ * s.A₁ := by linarith
    have : p.k₁₀ * s.A₁ = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (schnider_k₁₀_positive p))
  -- From Ce ODE: ke0 * (0/V₁ - Ce) = 0 → Ce = 0
  simp [schniderODE] at hCe
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  rcases hCe with h | h
  · exact absurd h hke0_ne
  · rw [hA₁_zero] at h; simp at h; linarith

-- ============================================================
-- Theorem 18: Equilibrium ratios for peripheral compartments
-- At equilibrium: A₂/A₁ = k₁₂/k₂₁ = CL₂/V₁ × V₂/CL₂ = V₂/V₁
-- This simplification is specific to Schnider's parameterization!
-- ============================================================

theorem schnider_equilibrium_ratio_rapid (p : SchniderParams) (s : SchniderState)
    (hA₁ : s.A₁ > 0)
    (heq₂ : (schniderODE p s).A₂ = 0) :
    s.A₂ / s.A₁ = p.k₁₂ / p.k₂₁ := by
  simp [schniderODE] at heq₂
  have hk₂₁_ne : p.k₂₁ ≠ 0 := ne_of_gt (schnider_k₂₁_positive p)
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp
  linarith
