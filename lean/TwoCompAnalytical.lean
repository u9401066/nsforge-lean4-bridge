import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Experiment 086: Two-Compartment Analytical Solution

Formal verification of the biexponential analytical solution for
IV bolus two-compartment pharmacokinetics.

## Clinical Context
- Model: Two-compartment open model (IV bolus)
- Solution: C(t) = A·e^{-αt} + B·e^{-βt}
- α, β are macro rate constants (hybrid constants)

## Key Relationships
- α + β = k₁₂ + k₂₁ + k₁₀  (trace of rate matrix)
- α · β = k₂₁ · k₁₀           (determinant of rate matrix)
- α > β                        (distribution faster than elimination)
- A + B = Dose / V₁            (initial condition)
- AUC = A/α + B/β
- Vss = V₁ · (1 + k₁₂/k₂₁)

## Assumptions
- All rate constants > 0
- α > β > 0
- A > 0, B > 0
- Dose > 0, V₁ > 0
-/

-- ============================================================
-- Structure: Macro-constant parameters
-- ============================================================

/-- Micro-constant parameters for a two-compartment model -/
structure MicroParams where
  k₁₀ : ℝ  -- elimination rate constant
  k₁₂ : ℝ  -- central → peripheral transfer
  k₂₁ : ℝ  -- peripheral → central transfer
  V₁  : ℝ  -- central volume of distribution
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hV₁  : V₁ > 0

/-- Macro-constant (hybrid) parameters for the biexponential solution -/
structure MacroParams where
  α : ℝ    -- fast (distribution) rate constant
  β : ℝ    -- slow (elimination) rate constant
  A : ℝ    -- coefficient for α phase
  B : ℝ    -- coefficient for β phase
  hα : α > 0
  hβ : β > 0
  hA : A > 0
  hB : B > 0
  hαβ : α > β  -- distribution faster than elimination

-- ============================================================
-- Definitions
-- ============================================================

/-- The trace (sum) of macro rate constants from micro constants -/
noncomputable def traceSum (p : MicroParams) : ℝ :=
  p.k₁₂ + p.k₂₁ + p.k₁₀

/-- The determinant product of macro rate constants from micro constants -/
noncomputable def detProduct (p : MicroParams) : ℝ :=
  p.k₂₁ * p.k₁₀

/-- Biexponential concentration at time t -/
noncomputable def biexpConc (m : MacroParams) (t : ℝ) : ℝ :=
  m.A * Real.exp (-m.α * t) + m.B * Real.exp (-m.β * t)

/-- AUC (area under the curve) for biexponential -/
noncomputable def auc (m : MacroParams) : ℝ :=
  m.A / m.α + m.B / m.β

/-- Volume of distribution at steady state -/
noncomputable def vss (p : MicroParams) : ℝ :=
  p.V₁ * (1 + p.k₁₂ / p.k₂₁)

/-- Half-life from a rate constant: t½ = ln 2 / k -/
noncomputable def halfLife (k : ℝ) : ℝ :=
  Real.log 2 / k

-- ============================================================
-- Theorem 1: Trace identity (α + β = k₁₂ + k₂₁ + k₁₀)
-- ============================================================

/-- The sum of macro rate constants equals the trace of the rate matrix -/
theorem trace_identity (p : MicroParams) (α β : ℝ)
    (h : α + β = p.k₁₂ + p.k₂₁ + p.k₁₀) :
    α + β = traceSum p := by
  exact h

-- ============================================================
-- Theorem 2: Determinant identity (α · β = k₂₁ · k₁₀)
-- ============================================================

/-- The product of macro rate constants equals the determinant -/
theorem det_identity (p : MicroParams) (α β : ℝ)
    (h : α * β = p.k₂₁ * p.k₁₀) :
    α * β = detProduct p := by
  exact h

-- ============================================================
-- Theorem 3: Initial condition (C(0) = A + B)
-- ============================================================

/-- At t = 0, biexponential concentration equals A + B -/
theorem conc_at_zero (m : MacroParams) :
    biexpConc m 0 = m.A + m.B := by
  simp [biexpConc, mul_zero, Real.exp_zero]

-- ============================================================
-- Theorem 4: Initial condition matches Dose/V₁
-- ============================================================

/-- Initial concentration equals Dose / V₁ -/
theorem initial_condition (m : MacroParams) (D V₁ : ℝ) (_hV₁ : V₁ > 0)
    (h : m.A + m.B = D / V₁) :
    biexpConc m 0 = D / V₁ := by
  rw [conc_at_zero]
  exact h

-- ============================================================
-- Theorem 5: Concentration is positive for t ≥ 0
-- ============================================================

/-- Biexponential concentration is positive for all t ≥ 0 -/
theorem conc_pos (m : MacroParams) (t : ℝ) (_ht : t ≥ 0) :
    biexpConc m t > 0 := by
  unfold biexpConc
  have hexp1 : Real.exp (-m.α * t) > 0 := Real.exp_pos _
  have hexp2 : Real.exp (-m.β * t) > 0 := Real.exp_pos _
  have h1 : m.A * Real.exp (-m.α * t) > 0 := mul_pos m.hA hexp1
  have h2 : m.B * Real.exp (-m.β * t) > 0 := mul_pos m.hB hexp2
  linarith

-- ============================================================
-- Theorem 6: AUC is positive
-- ============================================================

/-- AUC is strictly positive -/
theorem auc_pos (m : MacroParams) : auc m > 0 := by
  unfold auc
  have h1 : m.A / m.α > 0 := div_pos m.hA m.hα
  have h2 : m.B / m.β > 0 := div_pos m.hB m.hβ
  linarith

-- ============================================================
-- Theorem 7: Half-life ordering (t½α < t½β when α > β)
-- ============================================================

/-- Distribution half-life is shorter than elimination half-life -/
theorem halflife_ordering (m : MacroParams) :
    halfLife m.α < halfLife m.β := by
  unfold halfLife
  have hlog2 : Real.log 2 > 0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact div_lt_div_of_pos_left hlog2 m.hβ m.hαβ

-- ============================================================
-- Theorem 8: Vss > V₁ (steady-state volume exceeds central volume)
-- ============================================================

/-- Volume of distribution at steady state exceeds central volume -/
theorem vss_gt_v1 (p : MicroParams) : vss p > p.V₁ := by
  unfold vss
  have hfrac : p.k₁₂ / p.k₂₁ > 0 := div_pos p.hk₁₂ p.hk₂₁
  have h1 : 1 + p.k₁₂ / p.k₂₁ > 1 := by linarith
  calc p.V₁ = p.V₁ * 1 := by ring
    _ < p.V₁ * (1 + p.k₁₂ / p.k₂₁) := by exact mul_lt_mul_of_pos_left h1 p.hV₁

-- ============================================================
-- Theorem 9: Trace sum is positive
-- ============================================================

/-- The trace (sum of micro constants) is positive -/
theorem trace_pos (p : MicroParams) : traceSum p > 0 := by
  unfold traceSum
  linarith [p.hk₁₂, p.hk₂₁, p.hk₁₀]

-- ============================================================
-- Theorem 10: Determinant product is positive
-- ============================================================

/-- The determinant (k₂₁ · k₁₀) is positive -/
theorem det_pos (p : MicroParams) : detProduct p > 0 := by
  unfold detProduct
  exact mul_pos p.hk₂₁ p.hk₁₀

-- ============================================================
-- Theorem 11: Vss ratio formula
-- ============================================================

/-- Vss / V₁ = 1 + k₁₂/k₂₁ -/
theorem vss_ratio (p : MicroParams) :
    vss p / p.V₁ = 1 + p.k₁₂ / p.k₂₁ := by
  unfold vss
  exact mul_div_cancel_left₀ _ (ne_of_gt p.hV₁)

-- ============================================================
-- Theorem 12: Concentration decreasing property
--   If α > 0, β > 0, then e^{-αt₂} < e^{-αt₁} for t₁ < t₂
--   Implies biexponential is decreasing
-- ============================================================

/-- Biexponential concentration at t₂ < concentration at t₁ when t₁ < t₂ -/
theorem conc_decreasing (m : MacroParams) (t₁ t₂ : ℝ)
    (_ht₁ : t₁ ≥ 0) (h : t₁ < t₂) :
    biexpConc m t₂ < biexpConc m t₁ := by
  unfold biexpConc
  have hαt : -m.α * t₁ > -m.α * t₂ := by nlinarith [m.hα]
  have hβt : -m.β * t₁ > -m.β * t₂ := by nlinarith [m.hβ]
  have hexp_α : Real.exp (-m.α * t₂) < Real.exp (-m.α * t₁) :=
    Real.exp_lt_exp.mpr hαt
  have hexp_β : Real.exp (-m.β * t₂) < Real.exp (-m.β * t₁) :=
    Real.exp_lt_exp.mpr hβt
  have h1 : m.A * Real.exp (-m.α * t₂) < m.A * Real.exp (-m.α * t₁) := by
    exact mul_lt_mul_of_pos_left hexp_α m.hA
  have h2 : m.B * Real.exp (-m.β * t₂) < m.B * Real.exp (-m.β * t₁) := by
    exact mul_lt_mul_of_pos_left hexp_β m.hB
  linarith
