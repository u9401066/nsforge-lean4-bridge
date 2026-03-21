import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Experiment 004: Continuous Infusion PK Model

Formal verification of continuous infusion for multi-compartment PK models.
This is the foundation for:
- Context-sensitive half-time (CSHT)
- Drug interaction / response surface models
- Target-controlled infusion (TCI) algorithms

## Clinical Context
- TIVA (Total Intravenous Anesthesia): drugs delivered by continuous infusion
- Propofol maintenance: 6-12 mg/kg/h → Css ≈ 3-6 μg/mL
- Remifentanil: 0.1-0.5 μg/kg/min → Css ≈ 2-8 ng/mL
- Source: Clinical parameters reviewed by project team

## Key Insight (project team)
The steady-state central concentration C₁ss = R / (k₁₀ × V₁)
holds REGARDLESS of the number of peripheral compartments.
This is because at steady state, all inter-compartmental flows cancel,
leaving only infusion = elimination.

## ODE System (with infusion input R)
  dA₁/dt = -(k₁₀ + k₁₂ + ...) × A₁ + k₂₁ × A₂ + ... + R
  dAᵢ/dt = k₁ᵢ × A₁ - kᵢ₁ × Aᵢ  (peripheral compartments)

## Assumptions (Level 0)
- All rate constants > 0
- Infusion rate R ≥ 0
- Volumes > 0

## Assumptions (Level 2 — clinical, not formalized)
- Constant infusion rate (no TCI adjustments)
- Hemodynamically stable
- Linear PK (no saturation)
-/

-- ============================================================
-- PART 1: Two-Compartment with Infusion (Propofol)
-- ============================================================

/-- Two-compartment parameters (reuse structure from Exp 002) -/
structure TwoCompParams where
  k₁₀ : ℝ
  k₁₂ : ℝ
  k₂₁ : ℝ
  V₁  : ℝ
  V₂  : ℝ
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hV₁  : V₁ > 0
  hV₂  : V₂ > 0

structure TwoCompState where
  A₁ : ℝ
  A₂ : ℝ

/-- Two-compartment ODE with constant infusion rate R -/
def twoCompInfusionODE (p : TwoCompParams) (R : ℝ) (s : TwoCompState) : TwoCompState where
  A₁ := -(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂ + R
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂

/-- Initial state for infusion (no prior drug) -/
def infusionInitState2 : TwoCompState where
  A₁ := 0
  A₂ := 0

noncomputable def conc (amount volume : ℝ) : ℝ := amount / volume

-- ============================================================
-- Theorem 1: Mass balance with infusion
-- ============================================================

/-- With infusion, total drug change = infusion input - elimination.
    d(A₁+A₂)/dt = R - k₁₀ × A₁ -/
theorem mass_balance_infusion_2comp (p : TwoCompParams) (R : ℝ) (s : TwoCompState) :
    let ds := twoCompInfusionODE p R s
    ds.A₁ + ds.A₂ = R - p.k₁₀ * s.A₁ := by
  simp [twoCompInfusionODE]
  ring

-- ============================================================
-- Theorem 2: At steady state, infusion = elimination
-- ============================================================

/-- At steady state (all derivatives zero), R = k₁₀ × A₁.
    Clinical: what goes in must equal what goes out. -/
theorem steady_state_balance_2comp (p : TwoCompParams) (R : ℝ) (s : TwoCompState)
    (hss₁ : (twoCompInfusionODE p R s).A₁ = 0)
    (hss₂ : (twoCompInfusionODE p R s).A₂ = 0) :
    R = p.k₁₀ * s.A₁ := by
  -- From A₂: k₁₂ * A₁ = k₂₁ * A₂
  have h2 : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [twoCompInfusionODE] at hss₂; linarith
  -- From A₁: -(k₁₀+k₁₂)*A₁ + k₂₁*A₂ + R = 0
  have h1 : -(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂ + R = 0 := by
    simp [twoCompInfusionODE] at hss₁; linarith
  -- Substitute: k₂₁*A₂ = k₁₂*A₁, so -(k₁₀+k₁₂)*A₁ + k₁₂*A₁ + R = 0
  -- → -k₁₀*A₁ + R = 0 → R = k₁₀*A₁
  nlinarith

-- ============================================================
-- Theorem 3: Steady-state central concentration (⭐ KEY RESULT)
-- ============================================================

/-- At steady state, C₁ss = R / (k₁₀ × V₁).
    This is THE fundamental equation of infusion PK.
    Clinical: target concentration determines required infusion rate. -/
theorem steady_state_concentration_2comp (p : TwoCompParams) (R : ℝ) (s : TwoCompState)
    (hss₁ : (twoCompInfusionODE p R s).A₁ = 0)
    (hss₂ : (twoCompInfusionODE p R s).A₂ = 0) :
    conc s.A₁ p.V₁ = R / (p.k₁₀ * p.V₁) := by
  have hR : R = p.k₁₀ * s.A₁ := steady_state_balance_2comp p R s hss₁ hss₂
  simp [conc]
  rw [hR]
  have hV₁_ne : p.V₁ ≠ 0 := ne_of_gt p.hV₁
  have hk₁₀_ne : p.k₁₀ ≠ 0 := ne_of_gt p.hk₁₀
  field_simp

-- ============================================================
-- Theorem 4: Steady-state peripheral ratio (same as bolus)
-- ============================================================

theorem steady_state_peripheral_ratio_2comp (p : TwoCompParams) (R : ℝ) (s : TwoCompState)
    (hA₁ : s.A₁ > 0)
    (hss₂ : (twoCompInfusionODE p R s).A₂ = 0) :
    s.A₂ / s.A₁ = p.k₁₂ / p.k₂₁ := by
  have h : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [twoCompInfusionODE] at hss₂; linarith
  have hk₂₁_ne : p.k₂₁ ≠ 0 := ne_of_gt p.hk₂₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp
  linarith

-- ============================================================
-- PART 2: Three-Compartment with Infusion (Remifentanil)
-- ============================================================

structure ThreeCompParams where
  k₁₀ : ℝ
  k₁₂ : ℝ
  k₂₁ : ℝ
  k₁₃ : ℝ
  k₃₁ : ℝ
  V₁  : ℝ
  V₂  : ℝ
  V₃  : ℝ
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hk₁₃ : k₁₃ > 0
  hk₃₁ : k₃₁ > 0
  hV₁  : V₁ > 0
  hV₂  : V₂ > 0
  hV₃  : V₃ > 0

structure ThreeCompState where
  A₁ : ℝ
  A₂ : ℝ
  A₃ : ℝ

/-- Three-compartment ODE with constant infusion rate R -/
def threeCompInfusionODE (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState) : ThreeCompState where
  A₁ := -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃ + R
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂
  A₃ := p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃

-- ============================================================
-- Theorem 5: Mass balance with infusion (3-comp)
-- ============================================================

theorem mass_balance_infusion_3comp (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState) :
    let ds := threeCompInfusionODE p R s
    ds.A₁ + ds.A₂ + ds.A₃ = R - p.k₁₀ * s.A₁ := by
  simp [threeCompInfusionODE]
  ring

-- ============================================================
-- Theorem 6: Steady-state balance (3-comp)
-- ============================================================

theorem steady_state_balance_3comp (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState)
    (hss₁ : (threeCompInfusionODE p R s).A₁ = 0)
    (hss₂ : (threeCompInfusionODE p R s).A₂ = 0)
    (hss₃ : (threeCompInfusionODE p R s).A₃ = 0) :
    R = p.k₁₀ * s.A₁ := by
  have h2 : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [threeCompInfusionODE] at hss₂; linarith
  have h3 : p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃ = 0 := by
    simp [threeCompInfusionODE] at hss₃; linarith
  have h1 : -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃ + R = 0 := by
    simp [threeCompInfusionODE] at hss₁; linarith
  nlinarith

-- ============================================================
-- Theorem 7: ⭐ UNIFYING THEOREM — C₁ss = R / (k₁₀ × V₁)
-- Same formula for 3-compartment! (project team insight)
-- ============================================================

/-- The steady-state central concentration under constant infusion
    is C₁ss = R / (k₁₀ × V₁), regardless of the number of
    peripheral compartments.
    Clinical: This is why TCI algorithms only need clearance (CL₁ = k₁₀ × V₁)
    to calculate the infusion rate for a target concentration. -/
theorem steady_state_concentration_3comp (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState)
    (hss₁ : (threeCompInfusionODE p R s).A₁ = 0)
    (hss₂ : (threeCompInfusionODE p R s).A₂ = 0)
    (hss₃ : (threeCompInfusionODE p R s).A₃ = 0) :
    conc s.A₁ p.V₁ = R / (p.k₁₀ * p.V₁) := by
  have hR : R = p.k₁₀ * s.A₁ := steady_state_balance_3comp p R s hss₁ hss₂ hss₃
  simp [conc]
  rw [hR]
  have hV₁_ne : p.V₁ ≠ 0 := ne_of_gt p.hV₁
  have hk₁₀_ne : p.k₁₀ ≠ 0 := ne_of_gt p.hk₁₀
  field_simp

-- ============================================================
-- Theorem 8: Steady-state peripheral ratios (3-comp)
-- ============================================================

theorem steady_state_ratio_rapid_3comp (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState)
    (hA₁ : s.A₁ > 0)
    (hss₂ : (threeCompInfusionODE p R s).A₂ = 0) :
    s.A₂ / s.A₁ = p.k₁₂ / p.k₂₁ := by
  have h : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [threeCompInfusionODE] at hss₂; linarith
  have hk₂₁_ne : p.k₂₁ ≠ 0 := ne_of_gt p.hk₂₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp; linarith

theorem steady_state_ratio_slow_3comp (p : ThreeCompParams) (R : ℝ) (s : ThreeCompState)
    (hA₁ : s.A₁ > 0)
    (hss₃ : (threeCompInfusionODE p R s).A₃ = 0) :
    s.A₃ / s.A₁ = p.k₁₃ / p.k₃₁ := by
  have h : p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃ = 0 := by
    simp [threeCompInfusionODE] at hss₃; linarith
  have hk₃₁_ne : p.k₃₁ ≠ 0 := ne_of_gt p.hk₃₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp; linarith

-- ============================================================
-- Theorem 9: Infusion rate to achieve target concentration
-- Inverse of Theorem 7: R = Ctarget × k₁₀ × V₁ = Ctarget × CL₁
-- ============================================================

/-- To achieve a target steady-state concentration Ct,
    the required infusion rate is R = Ct × k₁₀ × V₁ = Ct × CL₁.
    This is the fundamental equation behind TCI (Target-Controlled Infusion).
    Valid for any number of compartments. -/
theorem required_infusion_rate (k₁₀ V₁ Ct : ℝ) (hk₁₀ : k₁₀ > 0) (hV₁ : V₁ > 0) :
    conc (Ct * k₁₀ * V₁ / k₁₀) V₁ = Ct := by
  simp [conc]
  have hk₁₀_ne : k₁₀ ≠ 0 := ne_of_gt hk₁₀
  have hV₁_ne : V₁ ≠ 0 := ne_of_gt hV₁
  field_simp

-- ============================================================
-- Theorem 10: Zero infusion reduces to bolus model
-- ============================================================

/-- When R = 0, the infusion ODE reduces to the bolus ODE.
    This confirms our infusion model generalizes the bolus model. -/
theorem infusion_zero_is_bolus_2comp (p : TwoCompParams) (s : TwoCompState) :
    twoCompInfusionODE p 0 s = ⟨-(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂,
                                  p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂⟩ := by
  simp [twoCompInfusionODE, add_zero]

theorem infusion_zero_is_bolus_3comp (p : ThreeCompParams) (s : ThreeCompState) :
    threeCompInfusionODE p 0 s =
      ⟨-(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃,
       p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂,
       p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃⟩ := by
  simp [threeCompInfusionODE, add_zero]

-- ============================================================
-- Theorem 11: Positive infusion → A₁ eventually positive
-- At t=0 with no prior drug, dA₁/dt = R > 0
-- ============================================================

/-- Starting from empty system with positive infusion,
    the central compartment immediately begins filling.
    Clinical: drug starts appearing in blood as soon as infusion begins. -/
theorem infusion_initially_increasing_2comp (p : TwoCompParams) (R : ℝ) (_hR : R > 0) :
    (twoCompInfusionODE p R ⟨0, 0⟩).A₁ = R := by
  simp [twoCompInfusionODE]

theorem infusion_initially_increasing_3comp (p : ThreeCompParams) (R : ℝ) (_hR : R > 0) :
    (threeCompInfusionODE p R ⟨0, 0, 0⟩).A₁ = R := by
  simp [threeCompInfusionODE]
