import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 001: Propofol One-Compartment Bolus PK Model

Formal verification of the one-compartment IV bolus pharmacokinetic model.

## Clinical Context
- Drug: Propofol (IV bolus for anesthesia induction)
- Model: C(t) = D/V_d × exp(-k_e × t)

## Assumptions (Level 0 — fully formalizable)
- D > 0 (dose), V_d > 0 (volume of distribution)
- k_e > 0 (elimination rate constant), t ≥ 0 (time)
-/

noncomputable def C_bolus (D V_d k_e t : ℝ) : ℝ :=
  D / V_d * Real.exp (-k_e * t)

/-- Theorem 1: Initial concentration equals D/V_d -/
theorem initial_concentration
    (D V_d k_e : ℝ)
    (hVd : V_d ≠ 0) :
    C_bolus D V_d k_e 0 = D / V_d := by
  unfold C_bolus
  simp [Real.exp_zero]

/-- Theorem 2: Concentration is always positive for positive dose -/
theorem concentration_positive
    (D V_d k_e t : ℝ)
    (hD : D > 0)
    (hVd : V_d > 0)
    (hke : k_e > 0)
    (ht : t ≥ 0) :
    C_bolus D V_d k_e t > 0 := by
  unfold C_bolus
  apply mul_pos
  · exact div_pos hD hVd
  · exact Real.exp_pos _

/-- Theorem 3: Concentration equals original formula times exp decay -/
theorem concentration_factored
    (D V_d k_e t : ℝ)
    (hVd : V_d ≠ 0) :
    C_bolus D V_d k_e t = C_bolus D V_d k_e 0 * Real.exp (-k_e * t) := by
  unfold C_bolus
  simp [Real.exp_zero]
