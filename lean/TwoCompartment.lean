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
