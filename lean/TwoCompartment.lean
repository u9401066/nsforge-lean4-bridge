import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Experiment 002: Propofol Two-Compartment PK Model (Marsh)

Formal verification of the two-compartment IV bolus PK model
using Marsh model parameters.

## Clinical Context
- Drug: Propofol (IV bolus for anesthesia induction)
- Model: Two-compartment (central + peripheral)
- Source: Marsh et al. — standard TCI model

## ODE System
  dA₁/dt = -(k₁₀ + k₁₂) × A₁ + k₂₁ × A₂
  dA₂/dt = k₁₂ × A₁ - k₂₁ × A₂

## Assumptions (Level 0)
- All rate constants > 0
- Dose D > 0, Volumes V₁, V₂ > 0
- t ≥ 0

## Assumptions (Level 2 — clinical, not formalized)
- Hemodynamically stable patient
- Normal hepatic function
- No enzyme-inducing co-medications
-/

-- ============================================================
-- Structure: Two-compartment PK parameters
-- ============================================================

/-- Marsh model rate constants and volumes -/
structure TwoCompParams where
  k₁₀ : ℝ  -- elimination from central
  k₁₂ : ℝ  -- central → peripheral transfer
  k₂₁ : ℝ  -- peripheral → central transfer
  V₁  : ℝ  -- central volume
  V₂  : ℝ  -- peripheral volume
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hV₁  : V₁ > 0
  hV₂  : V₂ > 0

/-- State of the two-compartment system: drug amounts in each compartment -/
structure TwoCompState where
  A₁ : ℝ  -- amount in central compartment
  A₂ : ℝ  -- amount in peripheral compartment

-- ============================================================
-- The ODE right-hand side
-- ============================================================

/-- Rate of change of drug amounts given current state -/
def twoCompODE (p : TwoCompParams) (s : TwoCompState) : TwoCompState where
  A₁ := -(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂

/-- Total drug amount in the system -/
def totalAmount (s : TwoCompState) : ℝ := s.A₁ + s.A₂

/-- Concentration in a compartment = Amount / Volume -/
noncomputable def concentration (amount volume : ℝ) : ℝ := amount / volume

-- ============================================================
-- Theorem 1: Initial state after IV bolus
-- ============================================================

/-- After IV bolus of dose D, all drug is in central compartment -/
def bolusInitialState (D : ℝ) : TwoCompState where
  A₁ := D
  A₂ := 0

theorem initial_central_amount (D : ℝ) :
    (bolusInitialState D).A₁ = D := by
  rfl

theorem initial_peripheral_amount (D : ℝ) :
    (bolusInitialState D).A₂ = 0 := by
  rfl

-- ============================================================
-- Theorem 2: Mass conservation (only elimination from central)
-- ============================================================

/-- The rate of change of total drug amount equals -k₁₀ × A₁
    (drug only leaves the system via elimination from central compartment) -/
theorem mass_conservation (p : TwoCompParams) (s : TwoCompState) :
    let ds := twoCompODE p s
    ds.A₁ + ds.A₂ = -p.k₁₀ * s.A₁ := by
  simp [twoCompODE]
  ring

-- ============================================================
-- Theorem 3: At equilibrium, compartment ratio is determined by rate constants
-- ============================================================

/-- If the system is at steady state (derivatives = 0) and A₁ > 0,
    then A₂/A₁ = k₁₂/k₂₁ -/
theorem equilibrium_ratio (p : TwoCompParams) (s : TwoCompState)
    (hA₁ : s.A₁ > 0)
    (heq : twoCompODE p s = ⟨0, 0⟩) :
    s.A₂ / s.A₁ = p.k₁₂ / p.k₂₁ := by
  have h2 : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    have := congr_arg TwoCompState.A₂ heq
    simp [twoCompODE] at this
    linarith
  have hk₂₁_ne : p.k₂₁ ≠ 0 := ne_of_gt p.hk₂₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp
  linarith

-- ============================================================
-- Theorem 4: Eigenvalue characterization (for bi-exponential solution)
-- ============================================================

/-- The characteristic equation of the system matrix has roots α, β where
    α + β = k₁₀ + k₁₂ + k₂₁ and α × β = k₁₀ × k₂₁ -/
theorem eigenvalue_sum_product (p : TwoCompParams) (α β : ℝ)
    (hsum : α + β = p.k₁₀ + p.k₁₂ + p.k₂₁)
    (hprod : α * β = p.k₁₀ * p.k₂₁) :
    ∀ μ ∈ ({α, β} : Set ℝ),
      μ ^ 2 - (p.k₁₀ + p.k₁₂ + p.k₂₁) * μ + p.k₁₀ * p.k₂₁ = 0 := by
  intro μ hμ
  simp [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl <;> {rw [← hsum, ← hprod]; ring}

-- ============================================================
-- Theorem 5: Both eigenvalues are positive (no bootstrap needed)
-- Improvement per project team review: derive from sum > 0 and product > 0
-- ============================================================

/-- Both eigenvalues are positive, derived purely from sum > 0 and product > 0.
    No bootstrap hypothesis needed — if αβ > 0, they have same sign;
    if α + β > 0, that sign must be positive. -/
theorem eigenvalues_positive (p : TwoCompParams) (α β : ℝ)
    (hsum : α + β = p.k₁₀ + p.k₁₂ + p.k₂₁)
    (hprod : α * β = p.k₁₀ * p.k₂₁) :
    α > 0 ∧ β > 0 := by
  have hprod_pos : α * β > 0 := hprod ▸ mul_pos p.hk₁₀ p.hk₂₁
  have hsum_pos : α + β > 0 := by linarith [p.hk₁₀, p.hk₁₂, p.hk₂₁]
  -- From αβ > 0: same sign. From α + β > 0: both positive.
  -- Proof by contradiction: if α ≤ 0, then β > 0 (from sum), but then αβ ≤ 0, contradiction.
  refine ⟨?_, ?_⟩ <;> by_contra h <;> push_neg at h <;> nlinarith [sq_nonneg α, sq_nonneg β]

-- ============================================================
-- Theorem 6: Amount ↔ Concentration bridge
-- (project team review: needed for Step 2 effect-site)
-- ============================================================

/-- Total drug in system equals V₁×C₁ + V₂×C₂ when expressed as concentrations -/
theorem amount_concentration_bridge (p : TwoCompParams) (s : TwoCompState) :
    totalAmount s =
      p.V₁ * concentration s.A₁ p.V₁ + p.V₂ * concentration s.A₂ p.V₂ := by
  simp only [totalAmount, concentration]
  have hV₁ : p.V₁ ≠ 0 := ne_of_gt p.hV₁
  have hV₂ : p.V₂ ≠ 0 := ne_of_gt p.hV₂
  rw [mul_div_cancel₀ _ hV₁, mul_div_cancel₀ _ hV₂]

/-- Central concentration after bolus equals D/V₁ -/
theorem initial_central_concentration (p : TwoCompParams) (D : ℝ) :
    concentration (bolusInitialState D).A₁ p.V₁ = D / p.V₁ := by
  simp [concentration, bolusInitialState]

/-- Peripheral concentration after bolus is zero -/
theorem initial_peripheral_concentration (p : TwoCompParams) (D : ℝ) :
    concentration (bolusInitialState D).A₂ p.V₂ = 0 := by
  simp [concentration, bolusInitialState, zero_div]

-- ============================================================
-- Theorem 7: ODE expressed in concentration terms
-- (bridge for effect-site: dCe/dt = ke0 × (C₁ - Ce))
-- ============================================================

/-- Rate of change of central concentration from the ODE -/
theorem central_concentration_ode (p : TwoCompParams) (s : TwoCompState) :
    let ds := twoCompODE p s
    let C₁ := concentration s.A₁ p.V₁
    let C₂ := concentration s.A₂ p.V₂
    concentration ds.A₁ p.V₁ = -(p.k₁₀ + p.k₁₂) * C₁ + p.k₂₁ * (p.V₂ / p.V₁) * C₂ := by
  simp only [twoCompODE, concentration]
  have hV₁ : p.V₁ ≠ 0 := ne_of_gt p.hV₁
  have hV₂ : p.V₂ ≠ 0 := ne_of_gt p.hV₂
  field_simp

-- ============================================================
-- STEP 2: Effect-Site Compartment
-- ============================================================
-- Clinical context: The effect-site (biophase) is a virtual compartment
-- representing drug concentration at the site of action (brain for propofol).
-- Ce correlates with clinical effect (BIS, consciousness level).
--
-- Key property: Ce LAGS behind C₁ (plasma), creating hysteresis.
-- This lag explains why peak clinical effect occurs AFTER peak plasma concentration.
--
-- dCe/dt = ke0 × (C₁ - Ce)
-- where C₁ = A₁/V₁ (plasma concentration)
-- Ce has NO associated volume (virtual compartment)
-- ke0 = 1.21 min⁻¹ for Marsh model

/-- Extended parameters including effect-site -/
structure EffectSiteParams extends TwoCompParams where
  ke0 : ℝ  -- effect-site equilibration rate constant
  hke0 : ke0 > 0

/-- Full state including effect-site concentration -/
structure FullState extends TwoCompState where
  Ce : ℝ  -- effect-site concentration (virtual, no volume)

/-- Rate of change of effect-site concentration
    dCe/dt = ke0 × (C₁ - Ce) where C₁ = A₁/V₁ -/
noncomputable def effectSiteODE (p : EffectSiteParams) (s : FullState) : ℝ :=
  p.ke0 * (s.A₁ / p.V₁ - s.Ce)

/-- Full system ODE: two-compartment amounts + effect-site concentration -/
noncomputable def fullODE (p : EffectSiteParams) (s : FullState) : FullState where
  A₁ := -(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂
  Ce := p.ke0 * (s.A₁ / p.V₁ - s.Ce)

/-- Initial state after IV bolus: all drug in central, no effect yet -/
noncomputable def bolusFullInitialState (D : ℝ) : FullState where
  A₁ := D
  A₂ := 0
  Ce := 0

-- ============================================================
-- Theorem 8: Effect-site initial condition
-- ============================================================

/-- At t=0, effect-site concentration is zero (no drug at site of action yet)
    Clinical meaning: patient not yet anesthetized at moment of injection -/
theorem effectsite_initial_zero (D : ℝ) :
    (bolusFullInitialState D).Ce = 0 := by
  rfl

-- ============================================================
-- Theorem 9: Effect-site ODE at t=0 is positive (Ce starts increasing)
-- ============================================================

/-- Immediately after bolus, dCe/dt > 0 (effect-site concentration rises)
    Clinical meaning: anesthetic effect begins to develop after injection -/
theorem effectsite_initially_increasing (p : EffectSiteParams) (D : ℝ)
    (hD : D > 0) :
    effectSiteODE p (bolusFullInitialState D) > 0 := by
  simp [effectSiteODE, bolusFullInitialState]
  apply mul_pos p.hke0
  exact div_pos hD p.hV₁

-- ============================================================
-- Theorem 10: At equilibrium, Ce = C₁ (= A₁/V₁)
-- ============================================================

/-- When effect-site is at equilibrium (dCe/dt = 0), Ce equals plasma concentration.
    Clinical meaning: at steady state, brain concentration matches blood concentration -/
theorem effectsite_equilibrium (p : EffectSiteParams) (s : FullState)
    (heq : effectSiteODE p s = 0) :
    s.Ce = s.A₁ / p.V₁ := by
  unfold effectSiteODE at heq
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  have h : s.A₁ / p.V₁ - s.Ce = 0 := by
    by_contra hne
    exact absurd (mul_ne_zero hke0_ne hne) (not_not.mpr heq)
  linarith [h]

-- ============================================================
-- Theorem 11: Effect-site does not affect PK mass balance
-- ============================================================

/-- Adding effect-site does not change the PK mass balance.
    dA_total/dt is still -k₁₀ × A₁ (Ce is virtual, no mass transfer)
    Clinical meaning: monitoring the brain doesn't remove drug from the body -/
theorem effectsite_no_mass_effect (p : EffectSiteParams) (s : FullState) :
    let ds := fullODE p s
    ds.A₁ + ds.A₂ = -p.k₁₀ * s.A₁ := by
  simp [fullODE]
  ring

-- ============================================================
-- Theorem 12: Ce peak lag (hysteresis property)
-- When C₁ is at its peak (dC₁/dt = 0, C₁ > Ce), dCe/dt > 0
-- meaning Ce is still RISING when plasma starts falling.
-- ============================================================

/-- When plasma concentration is at its peak and higher than effect-site,
    effect-site is still rising. This is the hysteresis property.
    Clinical meaning: maximum anesthetic effect occurs AFTER peak blood level -/
theorem effectsite_hysteresis (p : EffectSiteParams) (s : FullState)
    (hC₁_gt_Ce : s.A₁ / p.V₁ > s.Ce) :
    effectSiteODE p s > 0 := by
  simp [effectSiteODE]
  exact mul_pos p.hke0 (sub_pos.mpr hC₁_gt_Ce)

-- ============================================================
-- Theorem 13: At full system equilibrium, Ce = 0
-- ============================================================

/-- At full system equilibrium (all derivatives zero), Ce = 0.
    Clinical meaning: after drug is fully eliminated, patient wakes up -/
theorem effectsite_terminal_zero (p : EffectSiteParams) (s : FullState)
    (hA₁_eq : (fullODE p s).A₁ = 0)
    (hA₂_eq : (fullODE p s).A₂ = 0)
    (hCe_eq : (fullODE p s).Ce = 0) :
    s.Ce = 0 := by
  -- From A₂ ODE: k₁₂ * A₁ - k₂₁ * A₂ = 0
  have h2 : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [fullODE] at hA₂_eq; linarith
  -- From A₁ ODE: -(k₁₀+k₁₂)*A₁ + k₂₁*A₂ = 0
  have h1 : -(p.k₁₀ + p.k₁₂) * s.A₁ + p.k₂₁ * s.A₂ = 0 := by
    simp [fullODE] at hA₁_eq; linarith
  -- Combine: -k₁₀*A₁ = 0 → A₁ = 0
  have hA₁_zero : s.A₁ = 0 := by
    have : p.k₁₀ * s.A₁ = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt p.hk₁₀)
  -- From Ce ODE: ke0 * (A₁/V₁ - Ce) = 0, with A₁ = 0: Ce = 0
  have hCe_ode_raw : (fullODE p s).Ce = 0 := hCe_eq
  simp only [fullODE] at hCe_ode_raw
  -- hCe_ode_raw : p.ke0 * (s.A₁ / p.V₁ - s.Ce) = 0 (or simplified form)
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  have hsub : s.A₁ / p.V₁ - s.Ce = 0 := by
    rcases mul_eq_zero.mp hCe_ode_raw with h | h
    · exact absurd h hke0_ne
    · exact h
  rw [hA₁_zero] at hsub
  simp at hsub
  linarith
