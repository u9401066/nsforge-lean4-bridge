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
    -- α and β satisfy the characteristic polynomial: λ² - (trace)λ + det = 0
    ∀ μ ∈ ({α, β} : Set ℝ),
      μ ^ 2 - (p.k₁₀ + p.k₁₂ + p.k₂₁) * μ + p.k₁₀ * p.k₂₁ = 0 := by
  intro μ hμ
  simp [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl <;> {rw [← hsum, ← hprod]; ring}

-- ============================================================
-- Theorem 5: Both eigenvalues are positive (ensuring decay)
-- ============================================================

/-- Both eigenvalues are positive, guaranteeing exponential decay -/
theorem eigenvalues_positive (p : TwoCompParams) (α β : ℝ)
    (_hsum : α + β = p.k₁₀ + p.k₁₂ + p.k₂₁)
    (hprod : α * β = p.k₁₀ * p.k₂₁)
    (_hα_ne_β : α ≠ β)
    (hα_pos_or : α > 0 ∨ β > 0) :  -- bootstrap: at least one is positive
    α > 0 ∧ β > 0 := by
  constructor
  · -- α > 0: product is positive, so same sign; sum is positive, so both positive
    by_contra h
    push_neg at h
    have : α * β ≤ 0 := by
      rcases hα_pos_or with hβ | hβ
      · exact absurd hβ (not_lt.mpr (le_of_lt (lt_of_le_of_lt h (by linarith))))
      · exact mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hβ)
    linarith [mul_pos p.hk₁₀ p.hk₂₁]
  · -- β > 0: symmetric argument
    by_contra h
    push_neg at h
    have : α * β ≤ 0 := by
      rcases hα_pos_or with hα | hα
      · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) h
      · exact absurd hα (not_lt.mpr (le_of_lt (lt_of_le_of_lt h (by linarith))))
    linarith [mul_pos p.hk₁₀ p.hk₂₁]
