/-
  Experiment 136: Physiologically-Based Pharmacokinetic (PBPK) Compartmental Structure

  Formalizes the core mathematical structure of PBPK models:
  - Organ blood flow rates (Q_i)
  - Tissue partition coefficients (Kp_i)
  - Venous equilibrium model: C_tissue_i = Kp_i * C_venous_i
  - Steady-state mass balance
  - Organ clearance: CL_org_i = Q_i * E_i
  - Sequential organ chain concentrations
  - Body-wide steady-state volume of distribution (Vss)

  Pure mathematical formalization — no clinical judgment.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Real Finset BigOperators

-- ============================================================
-- Section 1: Core Parameter Definitions
-- ============================================================

/-- Blood flow rate to organ i (L/h or L/min). -/
noncomputable def organBloodFlow {n : Nat} (Q : Fin n → ℝ) (i : Fin n) : ℝ := Q i

/-- Tissue-to-plasma partition coefficient for organ i.
    Kp_i = C_tissue_i / C_venous_i at equilibrium. -/
noncomputable def tissuePartitionCoeff {n : Nat} (Kp : Fin n → ℝ) (i : Fin n) : ℝ := Kp i

/-- Organ tissue volume for compartment i. -/
noncomputable def organVolume {n : Nat} (V : Fin n → ℝ) (i : Fin n) : ℝ := V i

/-- Organ elimination clearance for compartment i. -/
noncomputable def organEliminationClearance {n : Nat} (CL : Fin n → ℝ) (i : Fin n) : ℝ := CL i

/-- Fraction of drug unbound in plasma. -/
noncomputable def plasmaUnboundFraction (fu : ℝ) : ℝ := fu

-- ============================================================
-- Section 2: Venous Equilibrium Model
-- ============================================================

/-- Venous equilibrium: C_tissue = Kp * C_venous. -/
noncomputable def venousEquilibriumConc (Kp Cv : ℝ) : ℝ := Kp * Cv

/-- Tissue concentration at steady state:
    C_tissue = Kp * Q * Ca / (Q + CL) -/
noncomputable def tissueConcSteadyState (Kp Q CL Ca : ℝ) : ℝ :=
  Kp * Q * Ca / (Q + CL)

-- ============================================================
-- Section 3: Organ Chain Concentration Propagation
-- ============================================================

/-- Arterial concentration entering the first organ. -/
noncomputable def systemicArterialConc (Ca : ℝ) : ℝ := Ca

/-- Venous outflow fraction: Q / (Q + CL). -/
noncomputable def venousOutflowFraction (Q CL : ℝ) : ℝ := Q / (Q + CL)

/-- Venous concentration leaving an organ. -/
noncomputable def venousConcFromOrgan (Q CL Ca : ℝ) : ℝ := (Q / (Q + CL)) * Ca

/-- Concentration after blood passes through n organs. -/
noncomputable def concAfterOrganChain {n : Nat} (Q CL : Fin n → ℝ) (Ca0 : ℝ) : ℝ :=
  Ca0 * ∏ i, (Q i / (Q i + CL i))

-- ============================================================
-- Section 4: Steady-State Distribution Volume
-- ============================================================

/-- Drug amount in organ i at steady state. -/
noncomputable def organDrugAmount (V Kp Q CL Ca : ℝ) : ℝ := V * Kp * Q * Ca / (Q + CL)

/-- Total drug at steady state: plasma + all organs. -/
noncomputable def totalDrugAtSteadyState (Vp Cp : ℝ)
    {n : Nat} (V Kp Q CL Ca : Fin n → ℝ) : ℝ :=
  Vp * Cp + ∑ i, V i * Kp i * Q i * Ca i / (Q i + CL i)

/-- Steady-state volume of distribution: Vss = A_total / Cp. -/
noncomputable def steadyStateVolumeDistribution (Vp Cp : ℝ)
    {n : Nat} (V Kp Q CL Ca : Fin n → ℝ) : ℝ :=
  totalDrugAtSteadyState Vp Cp V Kp Q CL Ca / Cp

/-- Total organ blood flow (cardiac output). -/
noncomputable def totalOrganBloodFlow {n : Nat} (Q : Fin n → ℝ) : ℝ := ∑ i, Q i

-- ============================================================
-- Section 5: Extraction Ratio and Organ Clearance
-- ============================================================

/-- Extraction ratio: E = CL / (Q + CL). -/
noncomputable def extractionRatio (Q CL : ℝ) : ℝ := CL / (Q + CL)

/-- Organ clearance from extraction ratio: CL_org = Q * E. -/
noncomputable def organClearanceFromExtraction (Q E : ℝ) : ℝ := Q * E

/-- First-pass fraction: F = 1 - E = Q / (Q + CL). -/
noncomputable def firstPassFraction (Q CL : ℝ) : ℝ := Q / (Q + CL)

-- ============================================================
-- Section 6: Theorems
-- ============================================================

/-- Theorem 1: Organ clearance is nonnegative for nonnegative CL. -/
theorem organClearance_nonneg {n : Nat} (CL : Fin n → ℝ) :
    (∀ i, CL i ≥ 0) → ∀ i, organEliminationClearance CL i ≥ 0 := by
  intro hCL i
  exact hCL i

/-- Theorem 2: Venous equilibrium concentration definition. -/
theorem venousEquilibriumConc_def (Kp Cv : ℝ) :
    venousEquilibriumConc Kp Cv = Kp * Cv := rfl

/-- Theorem 3: Tissue concentration at steady state definition. -/
theorem tissueConcSteadyState_def (Kp Q CL Ca : ℝ) :
    tissueConcSteadyState Kp Q CL Ca = Kp * Q * Ca / (Q + CL) := rfl

/-- Theorem 4: Venous outflow fraction definition. -/
theorem venousOutflowFraction_def (Q CL : ℝ) :
    venousOutflowFraction Q CL = Q / (Q + CL) := rfl

/-- Theorem 5: Venous concentration leaving organ definition. -/
theorem venousConcFromOrgan_def (Q CL Ca : ℝ) :
    venousConcFromOrgan Q CL Ca = (Q / (Q + CL)) * Ca := rfl

/-- Theorem 6: Total blood flow = sum of individual organ flows. -/
theorem totalFlow_is_sum {n : Nat} (Q : Fin n → ℝ) :
    totalOrganBloodFlow Q = ∑ i, Q i := rfl

/-- Theorem 7: Extraction ratio = 1 - first-pass fraction. -/
theorem extraction_equals_one_minus_firstPass (Q CL : ℝ)
    (hQ : Q > 0) (hCL : CL > 0) :
    extractionRatio Q CL = 1 - firstPassFraction Q CL := by
  unfold extractionRatio firstPassFraction
  calc
    CL / (Q + CL) = (Q + CL - Q) / (Q + CL) := by rw [add_sub_cancel_left]
    _ = 1 - Q / (Q + CL) := by field_simp

/-- Theorem 8: Extraction ratio definition. -/
theorem extractionRatio_def (Q CL : ℝ) : extractionRatio Q CL = CL / (Q + CL) := rfl

/-- Theorem 9: First-pass fraction definition. -/
theorem firstPassFraction_def (Q CL : ℝ) : firstPassFraction Q CL = Q / (Q + CL) := rfl

/-- Theorem 10: Steady-state volume definition. -/
theorem steadyStateVolumeDistribution_def (Vp Cp : ℝ) {n : Nat}
    (V Kp Q CL Ca : Fin n → ℝ) :
    steadyStateVolumeDistribution Vp Cp V Kp Q CL Ca =
    (Vp * Cp + ∑ i, V i * Kp i * Q i * Ca i / (Q i + CL i)) / Cp := rfl

/-- Theorem 11: Organ clearance from extraction = Q*E. -/
theorem organClearanceFromExtraction_def (Q E : ℝ) :
    organClearanceFromExtraction Q E = Q * E := rfl

/-- Theorem 12: Plasma unbound fraction definition. -/
theorem plasmaUnboundFraction_def (fu : ℝ) : plasmaUnboundFraction fu = fu := rfl
