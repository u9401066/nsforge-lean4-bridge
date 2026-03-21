import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 011: Eleveld Propofol Population PK/PD Model

Formal verification of the Eleveld allometric propofol model —
the broadest validated population PK model for propofol.

## Clinical Context
- Drug: Propofol (TIVA)
- Model: Three-compartment + effect-site, allometric scaling
- Population: Neonates to elderly (PMA 27 weeks → 88 years), 0.68-160 kg
- Source: Eleveld DJ et al. Br J Anaesth 2018;120(5):942-959. PMID: 29661412
- Pooled from 30 studies, 660 subjects, 21,456 concentration measurements

## Key Innovation over Marsh/Schnider
- **Allometric scaling**: V and CL scale with body weight via power laws
  V ∝ weight^1.0, CL ∝ weight^0.75 (metabolic scaling)
- **Sigmoid maturation**: CL₁ increases with age (PMA) via sigmoid function
  faging = exp(kage × (age - 35))
  fmaturation = PMA^Hill / (PMA^Hill + PMA50^Hill)
- **Opioid interaction**: CL adjusts for concurrent opioid use
- **Sex-dependent**: different V₂ for male/female

## Parameter Structure (simplified for formalization)
  V₁ = θ₁ × (weight/70)^1.0 × fopioid
  V₂ = θ₂ × (weight/70)^1.0 × fsex
  V₃ = θ₃ × (weight/70)^1.0
  CL₁ = θ₄ × (weight/70)^0.75 × fmaturation × faging × fopioid
  CL₂ = θ₅ × (weight/70)^0.75 × faging
  CL₃ = θ₆ × (weight/70)^0.75 × exp(kage3 × (age - 35))
  ke0 = θ₇ × (weight/70)^(-0.25) × fmaturation_ce

where:
  faging = exp(kage × (age - 35))       [kage < 0, so decreasing with age]
  fmaturation = PMA^H / (PMA^H + T50^H) [sigmoid, H > 0, T50 > 0]
  fopioid = 1 + θ_opioid × opioid_flag  [categorical: 0 or 1]
  fsex = 1 + θ_sex × sex_flag           [categorical: 0 or 1]

## What we prove
1. Allometric scaling preserves positivity (weight > 0 → V, CL > 0)
2. Maturation sigmoid is bounded in [0, 1]
3. Aging factor is bounded in (0, 1] for age ≥ 35
4. Model reduces to adult-like behavior for typical 70 kg patient
5. Opioid co-administration changes clearance in correct direction
6. Mass conservation holds for allometrically-scaled system
7. Steady-state formula invariant under allometric scaling

## Assumptions (Level 2 — clinical, not formalized)
- Linear PK (no saturation)
- Stable hemodynamics
- No hepatic failure (changes clearance nonlinearly)
-/

-- ============================================================
-- Allometric Scaling Functions
-- ============================================================

/-- Allometric volume scaling: V = θ × (weight/70)^1.0 = θ × weight/70 -/
noncomputable def allometricV (θ weight : ℝ) : ℝ := θ * (weight / 70)

/-- Allometric clearance scaling: CL = θ × (weight/70)^0.75
    We model the allometric exponent abstractly: CL = θ × f(weight)
    where f is a positive monotone function with f(70) = 1.
    For proofs, we parameterize by the scaled factor directly. -/
noncomputable def allometricCL (θ scaledWeight : ℝ) : ℝ := θ * scaledWeight

/-- Aging factor: faging = exp(kage × (age - 35)), kage < 0 -/
noncomputable def agingFactor (kage age : ℝ) : ℝ := Real.exp (kage * (age - 35))

/-- Maturation sigmoid: fmat = PMA^H / (PMA^H + T50^H)
    Using natural number exponent H for tractability -/
noncomputable def maturationSigmoid (PMA T50 : ℝ) (H : ℕ) : ℝ :=
  PMA ^ H / (PMA ^ H + T50 ^ H)

-- ============================================================
-- Structure: Eleveld parameters
-- ============================================================

/-- Eleveld model base parameters (population typical values) -/
structure EleveldBaseParams where
  θ_V1  : ℝ   -- base V₁ (L)
  θ_V2  : ℝ   -- base V₂ (L)
  θ_V3  : ℝ   -- base V₃ (L)
  θ_CL1 : ℝ   -- base CL₁ (L/min)
  θ_CL2 : ℝ   -- base CL₂ (L/min)
  θ_CL3 : ℝ   -- base CL₃ (L/min)
  hV1  : θ_V1 > 0
  hV2  : θ_V2 > 0
  hV3  : θ_V3 > 0
  hCL1 : θ_CL1 > 0
  hCL2 : θ_CL2 > 0
  hCL3 : θ_CL3 > 0

/-- Patient covariates for Eleveld model -/
structure EleveldCovariates where
  weight : ℝ
  age    : ℝ      -- post-natal age in years
  PMA    : ℝ      -- post-menstrual age in weeks (≈ gestational + postnatal)
  isMale : Bool
  hasOpioid : Bool -- concurrent opioid administration
  hweight : weight > 0
  hage    : age ≥ 0
  hPMA    : PMA > 0

-- ============================================================
-- Theorem 1: Allometric volume is positive
-- ============================================================

theorem allometric_V_pos (θ weight : ℝ) (hθ : θ > 0) (hw : weight > 0) :
    allometricV θ weight > 0 := by
  unfold allometricV
  exact mul_pos hθ (div_pos hw (by norm_num : (70:ℝ) > 0))

-- ============================================================
-- Theorem 2: Allometric CL is positive
-- ============================================================

theorem allometric_CL_pos (θ scaledWeight : ℝ) (hθ : θ > 0) (hw : scaledWeight > 0) :
    allometricCL θ scaledWeight > 0 := by
  unfold allometricCL
  exact mul_pos hθ hw

-- ============================================================
-- Theorem 3: Allometric V scales linearly with weight
-- ============================================================

/-- Doubling weight doubles volume. This is the isometric (linear) scaling
    assumption for distribution volumes. -/
theorem allometric_V_linear (θ w₁ w₂ : ℝ) (hθ : θ > 0) :
    allometricV θ (2 * w₁) = 2 * allometricV θ w₁ := by
  unfold allometricV
  ring

-- ============================================================
-- Theorem 4: Reference patient (70 kg) gives base parameters
-- ============================================================

/-- A 70 kg patient gets exactly the base parameter values. -/
theorem allometric_V_reference (θ : ℝ) :
    allometricV θ 70 = θ := by
  unfold allometricV
  norm_num

theorem allometric_CL_reference (θ : ℝ) :
    allometricCL θ 1 = θ := by
  unfold allometricCL
  ring

-- ============================================================
-- Theorem 5: Aging factor is always positive
-- ============================================================

theorem aging_factor_pos (kage age : ℝ) :
    agingFactor kage age > 0 := by
  unfold agingFactor
  exact Real.exp_pos _

-- ============================================================
-- Theorem 6: Aging factor ≤ 1 for age ≥ 35 when kage ≤ 0
-- ============================================================

/-- For patients aged ≥ 35, the aging factor reduces clearance (≤ 1).
    Clinical: elderly patients clear propofol more slowly. -/
theorem aging_factor_le_one (kage age : ℝ) (hk : kage ≤ 0) (ha : age ≥ 35) :
    agingFactor kage age ≤ 1 := by
  unfold agingFactor
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith)

-- ============================================================
-- Theorem 7: Aging factor = 1 at reference age 35
-- ============================================================

theorem aging_factor_at_35 (kage : ℝ) :
    agingFactor kage 35 = 1 := by
  unfold agingFactor
  simp

-- ============================================================
-- Theorem 8: Maturation sigmoid is bounded in [0, 1)
-- ============================================================

/-- Maturation factor is always in [0, 1).
    Clinical: neonates have immature enzyme systems (fmat ≈ 0),
    adults have fully mature systems (fmat ≈ 1). -/
theorem maturation_nonneg (PMA T50 : ℝ) (H : ℕ) (hH : H ≥ 1)
    (hPMA : PMA ≥ 0) (hT50 : T50 > 0) :
    maturationSigmoid PMA T50 H ≥ 0 := by
  unfold maturationSigmoid
  apply div_nonneg
  · exact pow_nonneg hPMA H
  · have : T50 ^ H > 0 := pow_pos hT50 H
    linarith [pow_nonneg hPMA H]

theorem maturation_lt_one (PMA T50 : ℝ) (H : ℕ) (hH : H ≥ 1)
    (hPMA : PMA ≥ 0) (hT50 : T50 > 0) :
    maturationSigmoid PMA T50 H < 1 := by
  unfold maturationSigmoid
  have hT50H : T50 ^ H > 0 := pow_pos hT50 H
  have hPMAH : PMA ^ H ≥ 0 := pow_nonneg hPMA H
  have hdenom : PMA ^ H + T50 ^ H > 0 := by linarith
  rw [div_lt_one hdenom]
  linarith

-- ============================================================
-- Theorem 9: Maturation at PMA = T50 gives exactly 1/2
-- ============================================================

/-- At PMA = T50, maturation is exactly 50%. This is the definition of T50. -/
theorem maturation_at_T50 (T50 : ℝ) (H : ℕ) (hH : H ≥ 1) (hT50 : T50 > 0) :
    maturationSigmoid T50 T50 H = 1 / 2 := by
  unfold maturationSigmoid
  have hT50H : T50 ^ H > 0 := pow_pos hT50 H
  have hdenom_ne : T50 ^ H + T50 ^ H ≠ 0 := by positivity
  have : T50 ^ H + T50 ^ H = 2 * T50 ^ H := by ring
  rw [this]
  rw [div_eq_iff (by positivity : 2 * T50 ^ H ≠ 0)]
  ring

-- ============================================================
-- Theorem 10: Maturation is monotone in PMA (more mature with age)
-- ============================================================

/-- Older PMA → higher maturation. Uses t/(t+c) monotonicity. -/
theorem maturation_mono_H1 (PMA₁ PMA₂ T50 : ℝ)
    (hPMA₁ : PMA₁ ≥ 0) (hPMA₂ : PMA₂ ≥ 0) (hT50 : T50 > 0)
    (hlt : PMA₁ < PMA₂) :
    maturationSigmoid PMA₁ T50 1 < maturationSigmoid PMA₂ T50 1 := by
  simp [maturationSigmoid, pow_one]
  have hT : T50 > 0 := hT50
  have h1 : PMA₁ + T50 > 0 := by linarith
  have h2 : PMA₂ + T50 > 0 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

-- ============================================================
-- Theorem 11: Opioid factor adjusts in correct direction
-- ============================================================

/-- Concurrent opioid use modifies volume/clearance.
    If θ_opioid > 0, then opioid increases the parameter (fopioid > 1).
    If θ_opioid < 0, it decreases (fopioid < 1).
    For propofol CL₁: opioids reduce clearance (θ_opioid < 0). -/
theorem opioid_factor_reduces (θ_opioid : ℝ) (hθ : θ_opioid < 0) :
    1 + θ_opioid * 1 < 1 := by linarith

theorem opioid_factor_no_effect (θ_opioid : ℝ) :
    1 + θ_opioid * 0 = 1 := by ring

-- ============================================================
-- Theorem 12: Mass conservation for allometrically-scaled system
-- ============================================================

/-- Mass conservation holds regardless of how PK parameters are scaled.
    The allometric scaling only changes rate constants, not the ODE structure.
    d(A₁+A₂+A₃)/dt = -k₁₀ × A₁ -/
theorem eleveld_mass_conservation (k₁₀ k₁₂ k₂₁ k₁₃ k₃₁ A₁ A₂ A₃ : ℝ) :
    let dA₁ := -(k₁₀ + k₁₂ + k₁₃) * A₁ + k₂₁ * A₂ + k₃₁ * A₃
    let dA₂ := k₁₂ * A₁ - k₂₁ * A₂
    let dA₃ := k₁₃ * A₁ - k₃₁ * A₃
    dA₁ + dA₂ + dA₃ = -k₁₀ * A₁ := by ring

-- ============================================================
-- Theorem 13: Steady-state formula invariant under allometric scaling
-- ============================================================

/-- C₁ss = R / CL₁ regardless of how CL₁ was computed (allometric or not).
    This fundamental result from Exp 004 carries over unchanged. -/
theorem eleveld_steady_state (R CL₁ V₁ : ℝ) (hCL : CL₁ > 0) (hV : V₁ > 0) :
    let k₁₀ := CL₁ / V₁
    let A₁ss := R / k₁₀
    A₁ss / V₁ = R / CL₁ := by
  simp only
  have hk₁₀ : CL₁ / V₁ > 0 := div_pos hCL hV
  have hk₁₀_ne : CL₁ / V₁ ≠ 0 := ne_of_gt hk₁₀
  have hV_ne : V₁ ≠ 0 := ne_of_gt hV
  field_simp
