import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Experiment 023: Remifentanil Pharmacokinetics (Minto Model)

Remifentanil: ultra-short-acting opioid, unique properties:
- Metabolized by tissue esterases (NOT hepatic/renal)
- Context-sensitive half-time is essentially CONSTANT (~3-5 min)
- 3-compartment model (Minto 1997)
- Clearance independent of infusion duration

## Clinical Significance
- Ideal for TIVA: rapid onset, rapid offset
- Allows precise titration of analgesia
- No accumulation even after hours of infusion
- Combined with propofol for balanced anesthesia

## Key Property
Unlike propofol (whose CSHT increases with duration),
remifentanil's CSHT is nearly flat — this is its defining clinical advantage.
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Minto model parameters (simplified) -/
structure RemiParams where
  V₁ : ℝ       -- Central volume (L)
  CL₁ : ℝ      -- Metabolic clearance (L/min) — esterase hydrolysis
  CL₂ : ℝ      -- Fast peripheral clearance
  CL₃ : ℝ      -- Slow peripheral clearance
  hV₁ : V₁ > 0
  hCL₁ : CL₁ > 0
  hCL₂ : CL₂ > 0
  hCL₃ : CL₃ > 0

/-- Total body clearance = sum of all clearances -/
noncomputable def totalClearance (p : RemiParams) : ℝ := p.CL₁ + p.CL₂ + p.CL₃

/-- Elimination rate constant from central compartment -/
noncomputable def ke₀ (p : RemiParams) : ℝ := p.CL₁ / p.V₁

/-- Steady-state concentration during constant infusion -/
noncomputable def steadyStateConc (infRate : ℝ) (p : RemiParams) : ℝ :=
  infRate / p.CL₁

/-- Concentration after bolus (simplified mono-exponential for dominant term) -/
noncomputable def bolusConc (dose : ℝ) (p : RemiParams) (t : ℝ) : ℝ :=
  (dose / p.V₁) * Real.exp (-(p.CL₁ / p.V₁) * t)

-- ============================================================
-- Theorem 1: Total clearance exceeds metabolic clearance alone
-- ============================================================

theorem total_gt_metabolic (p : RemiParams) :
    totalClearance p > p.CL₁ := by
  unfold totalClearance
  linarith [p.hCL₂, p.hCL₃]

-- ============================================================
-- Theorem 2: Elimination rate is positive
-- ============================================================

theorem ke0_pos (p : RemiParams) : ke₀ p > 0 := by
  unfold ke₀
  exact div_pos p.hCL₁ p.hV₁

-- ============================================================
-- Theorem 3: Steady state is proportional to infusion rate
-- ============================================================

theorem ss_proportional (p : RemiParams) (r₁ r₂ : ℝ)
    (hr₁ : r₁ > 0) (hr₂ : r₂ > 0) (hr : r₁ < r₂) :
    steadyStateConc r₁ p < steadyStateConc r₂ p := by
  unfold steadyStateConc
  exact div_lt_div_of_pos_right hr p.hCL₁

-- ============================================================
-- Theorem 4: Bolus concentration at t=0 equals dose/V₁
-- ============================================================

theorem bolus_at_zero (dose : ℝ) (p : RemiParams) :
    bolusConc dose p 0 = dose / p.V₁ := by
  unfold bolusConc
  simp [mul_zero, neg_zero, Real.exp_zero, mul_one]

-- ============================================================
-- Theorem 5: Bolus concentration is always positive
-- ============================================================

theorem bolus_conc_pos (dose : ℝ) (p : RemiParams) (t : ℝ)
    (hd : dose > 0) :
    bolusConc dose p t > 0 := by
  unfold bolusConc
  exact mul_pos (div_pos hd p.hV₁) (Real.exp_pos _)

-- ============================================================
-- Theorem 6: Bolus concentration decreases over time
-- ============================================================

theorem bolus_decreasing (dose : ℝ) (p : RemiParams) (t₁ t₂ : ℝ)
    (hd : dose > 0) (ht : t₁ < t₂) :
    bolusConc dose p t₂ < bolusConc dose p t₁ := by
  unfold bolusConc
  have hcoeff : dose / p.V₁ > 0 := div_pos hd p.hV₁
  have hke : p.CL₁ / p.V₁ > 0 := div_pos p.hCL₁ p.hV₁
  apply mul_lt_mul_of_pos_left _ hcoeff
  apply Real.exp_lt_exp_of_lt
  nlinarith

-- ============================================================
-- Theorem 7: Higher clearance → lower steady state
-- ============================================================

theorem higher_CL_lower_ss (r CL₁ CL₂ : ℝ)
    (hr : r > 0) (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > 0) (hCL : CL₁ < CL₂) :
    r / CL₂ < r / CL₁ := by
  exact div_lt_div_of_pos_left hr hCL₁ hCL

-- ============================================================
-- Theorem 8: Steady state is positive for positive infusion
-- ============================================================

theorem ss_pos (p : RemiParams) (r : ℝ) (hr : r > 0) :
    steadyStateConc r p > 0 := by
  unfold steadyStateConc
  exact div_pos hr p.hCL₁

-- ============================================================
-- Theorem 9: Doubling dose doubles concentration
-- ============================================================

theorem dose_linearity (dose : ℝ) (p : RemiParams) (t : ℝ) :
    bolusConc (2 * dose) p t = 2 * bolusConc dose p t := by
  unfold bolusConc
  ring

-- ============================================================
-- Theorem 10: Esterase clearance independence (key property!)
-- ============================================================

/-- Remifentanil's clearance is independent of organ function.
    If two patients have different hepatic clearance but same esterase CL,
    their remifentanil levels are identical.
    This is THE defining property of remifentanil. -/
theorem esterase_independence (dose : ℝ) (p₁ p₂ : RemiParams) (t : ℝ)
    (hV : p₁.V₁ = p₂.V₁) (hCL : p₁.CL₁ = p₂.CL₁) :
    bolusConc dose p₁ t = bolusConc dose p₂ t := by
  unfold bolusConc
  rw [hV, hCL]
