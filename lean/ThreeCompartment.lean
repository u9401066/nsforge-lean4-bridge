import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Experiment 003: Remifentanil Three-Compartment PK Model (Minto)

Formal verification of the three-compartment IV bolus PK model
for remifentanil using Minto model parameters.

## Clinical Context
- Drug: Remifentanil (ultra-short acting opioid for TIVA)
- Model: Three-compartment (central + rapid peripheral + slow peripheral) + effect-site
- Source: Minto CF et al. Anesthesiology 1997;86(1):10-23. PMID: 9009935
- Parameters: typical values for 40-yr male, 70 kg (project team review)

## ODE System
  dA₁/dt = -(k₁₀ + k₁₂ + k₁₃) × A₁ + k₂₁ × A₂ + k₃₁ × A₃
  dA₂/dt = k₁₂ × A₁ - k₂₁ × A₂
  dA₃/dt = k₁₃ × A₁ - k₃₁ × A₃
  dCe/dt = ke0 × (A₁/V₁ - Ce)

## Key clinical property
- Organ-independent elimination (esterase hydrolysis, NOT hepatic/renal)
- Ultra-short: k₁₀ = 0.510 min⁻¹ vs propofol's 0.119 min⁻¹
- Nearly constant context-sensitive half-time (future: infusion model)

## Assumptions (Level 0)
- All rate constants > 0
- Dose D > 0, Volumes V₁, V₂, V₃ > 0
- t ≥ 0

## Assumptions (Level 2 — clinical, not formalized)
- Normal esterase activity
- No esterase inhibitors
- No hypothermia (slows ester hydrolysis)
-/

-- ============================================================
-- Structure: Three-compartment PK parameters
-- ============================================================

/-- Minto model rate constants and volumes for remifentanil -/
structure ThreeCompParams where
  k₁₀ : ℝ  -- elimination from central (esterase hydrolysis)
  k₁₂ : ℝ  -- central → rapid peripheral
  k₂₁ : ℝ  -- rapid peripheral → central
  k₁₃ : ℝ  -- central → slow peripheral
  k₃₁ : ℝ  -- slow peripheral → central
  V₁  : ℝ  -- central volume
  V₂  : ℝ  -- rapid peripheral volume
  V₃  : ℝ  -- slow peripheral volume
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hk₁₃ : k₁₃ > 0
  hk₃₁ : k₃₁ > 0
  hV₁  : V₁ > 0
  hV₂  : V₂ > 0
  hV₃  : V₃ > 0

/-- State of the three-compartment system -/
structure ThreeCompState where
  A₁ : ℝ  -- amount in central
  A₂ : ℝ  -- amount in rapid peripheral
  A₃ : ℝ  -- amount in slow peripheral

-- ============================================================
-- The ODE right-hand side
-- ============================================================

/-- Rate of change of drug amounts given current state -/
def threeCompODE (p : ThreeCompParams) (s : ThreeCompState) : ThreeCompState where
  A₁ := -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂
  A₃ := p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃

/-- Total drug amount in the system -/
def totalAmount3 (s : ThreeCompState) : ℝ := s.A₁ + s.A₂ + s.A₃

/-- Concentration = Amount / Volume -/
noncomputable def conc (amount volume : ℝ) : ℝ := amount / volume

-- ============================================================
-- Theorem 1: Initial state after IV bolus
-- ============================================================

def bolusInitState3 (D : ℝ) : ThreeCompState where
  A₁ := D
  A₂ := 0
  A₃ := 0

theorem initial_central_amount (D : ℝ) :
    (bolusInitState3 D).A₁ = D := rfl

theorem initial_rapid_peripheral (D : ℝ) :
    (bolusInitState3 D).A₂ = 0 := rfl

theorem initial_slow_peripheral (D : ℝ) :
    (bolusInitState3 D).A₃ = 0 := rfl

-- ============================================================
-- Theorem 2: Mass conservation (elimination only from central)
-- ============================================================

/-- The total drug amount changes only by elimination from central.
    This holds regardless of how many peripheral compartments there are.
    Clinical: remifentanil is hydrolyzed by esterases in blood and tissues,
    modeled as elimination from the central compartment. -/
theorem mass_conservation_3comp (p : ThreeCompParams) (s : ThreeCompState) :
    let ds := threeCompODE p s
    ds.A₁ + ds.A₂ + ds.A₃ = -p.k₁₀ * s.A₁ := by
  simp [threeCompODE]
  ring

-- ============================================================
-- Theorem 3: Equilibrium ratios
-- ============================================================

/-- At steady state with A₁ > 0, the peripheral compartments
    are in fixed ratio with central -/
theorem equilibrium_ratio_rapid (p : ThreeCompParams) (s : ThreeCompState)
    (hA₁ : s.A₁ > 0)
    (heq₂ : (threeCompODE p s).A₂ = 0) :
    s.A₂ / s.A₁ = p.k₁₂ / p.k₂₁ := by
  simp [threeCompODE] at heq₂
  have hk₂₁_ne : p.k₂₁ ≠ 0 := ne_of_gt p.hk₂₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp
  linarith

theorem equilibrium_ratio_slow (p : ThreeCompParams) (s : ThreeCompState)
    (hA₁ : s.A₁ > 0)
    (heq₃ : (threeCompODE p s).A₃ = 0) :
    s.A₃ / s.A₁ = p.k₁₃ / p.k₃₁ := by
  simp [threeCompODE] at heq₃
  have hk₃₁_ne : p.k₃₁ ≠ 0 := ne_of_gt p.hk₃₁
  have hA₁_ne : s.A₁ ≠ 0 := ne_of_gt hA₁
  field_simp
  linarith

-- ============================================================
-- Theorem 4: System matrix trace (sum of eigenvalues)
-- ============================================================

/-- The trace of the 3×3 system matrix equals -(k₁₀+k₁₂+k₁₃+k₂₁+k₃₁).
    This equals -(α+β+γ) where α,β,γ are eigenvalues.
    All rate constants positive ⟹ trace is negative ⟹ eigenvalue sum is positive. -/
theorem eigenvalue_sum_positive (p : ThreeCompParams) (α β γ : ℝ)
    (hsum : α + β + γ = p.k₁₀ + p.k₁₂ + p.k₁₃ + p.k₂₁ + p.k₃₁) :
    α + β + γ > 0 := by
  linarith [p.hk₁₀, p.hk₁₂, p.hk₁₃, p.hk₂₁, p.hk₃₁]

-- ============================================================
-- Theorem 5: Eigenvalue product (determinant) is positive
-- ============================================================

/-- Product of eigenvalues = det of system matrix = k₁₀ × k₂₁ × k₃₁.
    All positive ⟹ product positive.
    Combined with sum positive: at least one eigenvalue is positive. -/
theorem eigenvalue_product_positive (p : ThreeCompParams) (α β γ : ℝ)
    (hprod : α * β * γ = p.k₁₀ * p.k₂₁ * p.k₃₁) :
    α * β * γ > 0 := by
  rw [hprod]
  exact mul_pos (mul_pos p.hk₁₀ p.hk₂₁) p.hk₃₁

-- ============================================================
-- Theorem 6: Pairwise eigenvalue products (from system matrix cofactors)
-- ============================================================

/-- Sum of pairwise products of eigenvalues.
    αβ + αγ + βγ = k₂₁×k₃₁ + k₁₀×k₂₁ + k₁₀×k₃₁ + k₁₂×k₂₁ + k₁₃×k₃₁ -/
theorem eigenvalue_pairwise_positive (p : ThreeCompParams) (α β γ : ℝ)
    (hpair : α * β + α * γ + β * γ =
      p.k₂₁ * p.k₃₁ + p.k₁₀ * p.k₂₁ + p.k₁₀ * p.k₃₁ + p.k₁₂ * p.k₂₁ + p.k₁₃ * p.k₃₁) :
    α * β + α * γ + β * γ > 0 := by
  rw [hpair]
  have := mul_pos p.hk₂₁ p.hk₃₁
  have := mul_pos p.hk₁₀ p.hk₂₁
  have := mul_pos p.hk₁₀ p.hk₃₁
  have := mul_pos p.hk₁₂ p.hk₂₁
  have := mul_pos p.hk₁₃ p.hk₃₁
  linarith

-- ============================================================
-- Theorem 7: All three eigenvalues are positive
-- Given sum > 0, pairwise products > 0, and triple product > 0
-- ============================================================

/-- All three eigenvalues of the system matrix are positive,
    guaranteeing tri-exponential decay.
    Proof: product > 0 means odd number of negatives (0 or 2).
    Pairwise sum > 0 rules out 2 negatives.
    Therefore all positive. -/
theorem eigenvalues_all_positive (α β γ : ℝ)
    (hsum : α + β + γ > 0)
    (hpair : α * β + α * γ + β * γ > 0)
    (hprod : α * β * γ > 0) :
    α > 0 ∧ β > 0 ∧ γ > 0 := by
  -- Product > 0 means 0 or 2 negatives among {α, β, γ}
  -- If 2 negatives (say β ≤ 0, γ ≤ 0): βγ ≥ 0, but αβ ≤ 0, αγ ≤ 0
  -- so αβ + αγ + βγ ≤ βγ. But we also need αβ + αγ + βγ > 0.
  -- Meanwhile α + β + γ > 0 with β,γ ≤ 0 means α > -(β+γ) ≥ 0.
  -- If β < 0: αβ < 0 and αγ ≤ 0, so αβ + αγ + βγ < βγ ≤ 0 unless... 
  -- We use nlinarith to close all cases.
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push_neg at h; nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ,
      sq_nonneg (α - β), sq_nonneg (α - γ), sq_nonneg (β - γ),
      mul_self_nonneg (α * β), mul_self_nonneg (α * γ)]
  · by_contra h; push_neg at h; nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ,
      sq_nonneg (α - β), sq_nonneg (α - γ), sq_nonneg (β - γ),
      mul_self_nonneg (α * β), mul_self_nonneg (β * γ)]
  · by_contra h; push_neg at h; nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ,
      sq_nonneg (α - β), sq_nonneg (α - γ), sq_nonneg (β - γ),
      mul_self_nonneg (α * γ), mul_self_nonneg (β * γ)]

-- ============================================================
-- STEP 2: Effect-Site (same structure as Exp 002)
-- ============================================================

/-- Extended parameters including effect-site -/
structure ThreeCompEffectParams extends ThreeCompParams where
  ke0 : ℝ  -- effect-site equilibration rate constant
  hke0 : ke0 > 0

/-- Full state including effect-site concentration -/
structure ThreeCompFullState extends ThreeCompState where
  Ce : ℝ  -- effect-site concentration

/-- Rate of change of effect-site concentration -/
noncomputable def effectSiteODE3 (p : ThreeCompEffectParams) (s : ThreeCompFullState) : ℝ :=
  p.ke0 * (s.A₁ / p.V₁ - s.Ce)

/-- Full system ODE -/
noncomputable def fullODE3 (p : ThreeCompEffectParams) (s : ThreeCompFullState) : ThreeCompFullState where
  A₁ := -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃
  A₂ := p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂
  A₃ := p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃
  Ce := p.ke0 * (s.A₁ / p.V₁ - s.Ce)

noncomputable def bolusFullInit3 (D : ℝ) : ThreeCompFullState where
  A₁ := D
  A₂ := 0
  A₃ := 0
  Ce := 0

-- ============================================================
-- Theorem 8: Effect-site initial condition
-- ============================================================

theorem effectsite_initial_zero_3 (D : ℝ) :
    (bolusFullInit3 D).Ce = 0 := rfl

-- ============================================================
-- Theorem 9: Effect-site initially increasing
-- ============================================================

theorem effectsite_initially_increasing_3 (p : ThreeCompEffectParams) (D : ℝ)
    (hD : D > 0) :
    effectSiteODE3 p (bolusFullInit3 D) > 0 := by
  simp [effectSiteODE3, bolusFullInit3]
  exact mul_pos p.hke0 (div_pos hD p.hV₁)

-- ============================================================
-- Theorem 10: Effect-site equilibrium
-- ============================================================

theorem effectsite_equilibrium_3 (p : ThreeCompEffectParams) (s : ThreeCompFullState)
    (heq : effectSiteODE3 p s = 0) :
    s.Ce = s.A₁ / p.V₁ := by
  unfold effectSiteODE3 at heq
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  have h : s.A₁ / p.V₁ - s.Ce = 0 := by
    by_contra hne
    exact absurd (mul_ne_zero hke0_ne hne) (not_not.mpr heq)
  linarith [h]

-- ============================================================
-- Theorem 11: Hysteresis
-- ============================================================

theorem effectsite_hysteresis_3 (p : ThreeCompEffectParams) (s : ThreeCompFullState)
    (hC₁_gt_Ce : s.A₁ / p.V₁ > s.Ce) :
    effectSiteODE3 p s > 0 := by
  simp [effectSiteODE3]
  exact mul_pos p.hke0 (sub_pos.mpr hC₁_gt_Ce)

-- ============================================================
-- Theorem 12: Mass balance unaffected by effect-site
-- ============================================================

theorem effectsite_no_mass_effect_3 (p : ThreeCompEffectParams) (s : ThreeCompFullState) :
    let ds := fullODE3 p s
    ds.A₁ + ds.A₂ + ds.A₃ = -p.k₁₀ * s.A₁ := by
  simp [fullODE3]
  ring

-- ============================================================
-- Theorem 13: Terminal zero (full system equilibrium → Ce = 0)
-- ============================================================

theorem effectsite_terminal_zero_3 (p : ThreeCompEffectParams) (s : ThreeCompFullState)
    (hA₁_eq : (fullODE3 p s).A₁ = 0)
    (hA₂_eq : (fullODE3 p s).A₂ = 0)
    (hA₃_eq : (fullODE3 p s).A₃ = 0)
    (hCe_eq : (fullODE3 p s).Ce = 0) :
    s.Ce = 0 := by
  -- From A₂: k₁₂ * A₁ = k₂₁ * A₂
  have h2 : p.k₁₂ * s.A₁ - p.k₂₁ * s.A₂ = 0 := by
    simp [fullODE3] at hA₂_eq; linarith
  -- From A₃: k₁₃ * A₁ = k₃₁ * A₃
  have h3 : p.k₁₃ * s.A₁ - p.k₃₁ * s.A₃ = 0 := by
    simp [fullODE3] at hA₃_eq; linarith
  -- From A₁: -(k₁₀+k₁₂+k₁₃)*A₁ + k₂₁*A₂ + k₃₁*A₃ = 0
  have h1 : -(p.k₁₀ + p.k₁₂ + p.k₁₃) * s.A₁ + p.k₂₁ * s.A₂ + p.k₃₁ * s.A₃ = 0 := by
    simp [fullODE3] at hA₁_eq; linarith
  -- Substitute h2, h3 into h1: -k₁₀*A₁ = 0 → A₁ = 0
  have hA₁_zero : s.A₁ = 0 := by
    have : p.k₁₀ * s.A₁ = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt p.hk₁₀)
  -- From Ce ODE: ke0 * (0/V₁ - Ce) = 0 → Ce = 0
  have hCe_ode : (fullODE3 p s).Ce = 0 := hCe_eq
  simp only [fullODE3] at hCe_ode
  have hke0_ne : p.ke0 ≠ 0 := ne_of_gt p.hke0
  have hsub : s.A₁ / p.V₁ - s.Ce = 0 := by
    rcases mul_eq_zero.mp hCe_ode with h | h
    · exact absurd h hke0_ne
    · exact h
  rw [hA₁_zero] at hsub
  simp at hsub
  linarith
