/-
  Experiment 131: Algebraic Graph Theory of PBPK Networks

  Formalizes graph-theoretic structure in compartmental / PBPK models:
  - weighted Laplacian of a 3-compartment graph
  - quadratic-form / energy identity
  - Kirchhoff spanning-tree weight for connectivity
  - log-connectivity index
  - exponential attenuation across graph distance
  - tissue partition amplification with Real.rpow

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Laplacian diagonal entry for node 1 in a 3-node PBPK graph. -/
def laplacianDiag1 (w12 w13 : ℝ) : ℝ :=
  w12 + w13

/-- Laplacian diagonal entry for node 2 in a 3-node PBPK graph. -/
def laplacianDiag2 (w12 w23 : ℝ) : ℝ :=
  w12 + w23

/-- Laplacian diagonal entry for node 3 in a 3-node PBPK graph. -/
def laplacianDiag3 (w13 w23 : ℝ) : ℝ :=
  w13 + w23

/-- Off-diagonal Laplacian entry: minus the edge conductance. -/
def laplacianOffDiag (w : ℝ) : ℝ :=
  -w

/-- Quadratic form xᵀLx for the weighted 3-node Laplacian. -/
def laplacianQuadratic3 (w12 w13 w23 x1 x2 x3 : ℝ) : ℝ :=
  (w12 + w13) * x1 ^ 2 + (w12 + w23) * x2 ^ 2 + (w13 + w23) * x3 ^ 2
    - 2 * w12 * x1 * x2 - 2 * w13 * x1 * x3 - 2 * w23 * x2 * x3

/-- Edge-energy decomposition of xᵀLx. -/
def laplacianEnergy3 (w12 w13 w23 x1 x2 x3 : ℝ) : ℝ :=
  w12 * (x1 - x2) ^ 2 + w13 * (x1 - x3) ^ 2 + w23 * (x2 - x3) ^ 2

/-- Kirchhoff spanning-tree weight for the complete 3-node graph.
    In PBPK language this summarizes how strongly all compartments stay
    connected through exchange edges. -/
def pkTreeWeight3 (w12 w13 w23 : ℝ) : ℝ :=
  w12 * w13 + w12 * w23 + w13 * w23

/-- Log-connectivity index of the PBPK graph. -/
noncomputable def pkConnectivityIndex (w12 w13 w23 : ℝ) : ℝ :=
  Real.log (1 + pkTreeWeight3 w12 w13 w23)

/-- Exponential attenuation of transport across graph distance. -/
noncomputable def diffusionAttenuation (κ d : ℝ) : ℝ :=
  Real.exp (-κ * d)

/-- Tissue partition amplification with real-valued exponent. -/
noncomputable def partitionAmplification (Kp α : ℝ) : ℝ :=
  Real.rpow Kp α

/-- A simple graph-informed exposure score: connectivity times attenuation. -/
noncomputable def graphExposureScore (w12 w13 w23 κ d : ℝ) : ℝ :=
  pkTreeWeight3 w12 w13 w23 * diffusionAttenuation κ d

-- ============================================================
-- Theorem 1: Laplacian row sums are zero
-- ============================================================

theorem laplacian_row_sums_zero (w12 w13 w23 : ℝ) :
    laplacianDiag1 w12 w13 + laplacianOffDiag w12 + laplacianOffDiag w13 = 0 ∧
    laplacianOffDiag w12 + laplacianDiag2 w12 w23 + laplacianOffDiag w23 = 0 ∧
    laplacianOffDiag w13 + laplacianOffDiag w23 + laplacianDiag3 w13 w23 = 0 := by
  unfold laplacianDiag1 laplacianDiag2 laplacianDiag3 laplacianOffDiag
  constructor
  · ring
  · constructor <;> ring

-- ============================================================
-- Theorem 2: Laplacian quadratic form = edge energy
-- ============================================================

theorem laplacian_quadratic_eq_energy (w12 w13 w23 x1 x2 x3 : ℝ) :
    laplacianQuadratic3 w12 w13 w23 x1 x2 x3 =
    laplacianEnergy3 w12 w13 w23 x1 x2 x3 := by
  unfold laplacianQuadratic3 laplacianEnergy3
  ring

-- ============================================================
-- Theorem 3: Laplacian energy is nonnegative for nonnegative weights
-- ============================================================

theorem laplacian_energy_nonneg (w12 w13 w23 x1 x2 x3 : ℝ)
    (h12 : w12 ≥ 0) (h13 : w13 ≥ 0) (h23 : w23 ≥ 0) :
    laplacianEnergy3 w12 w13 w23 x1 x2 x3 ≥ 0 := by
  unfold laplacianEnergy3
  have h1 : 0 ≤ w12 * (x1 - x2) ^ 2 := by
    exact mul_nonneg h12 (sq_nonneg _)
  have h2 : 0 ≤ w13 * (x1 - x3) ^ 2 := by
    exact mul_nonneg h13 (sq_nonneg _)
  have h3 : 0 ≤ w23 * (x2 - x3) ^ 2 := by
    exact mul_nonneg h23 (sq_nonneg _)
  linarith

-- ============================================================
-- Theorem 4: Kirchhoff tree weight is positive for positive edges
-- ============================================================

theorem pk_tree_weight_positive (w12 w13 w23 : ℝ)
    (h12 : w12 > 0) (h13 : w13 > 0) (h23 : w23 > 0) :
    pkTreeWeight3 w12 w13 w23 > 0 := by
  unfold pkTreeWeight3
  have h1 : w12 * w13 > 0 := mul_pos h12 h13
  have h2 : w12 * w23 > 0 := mul_pos h12 h23
  have h3 : w13 * w23 > 0 := mul_pos h13 h23
  linarith

-- ============================================================
-- Theorem 5: Uniform conductance gives explicit Kirchhoff weight
-- ============================================================

theorem pk_tree_weight_uniform (w : ℝ) :
    pkTreeWeight3 w w w = 3 * w ^ 2 := by
  unfold pkTreeWeight3
  ring

-- ============================================================
-- Theorem 6: Connectivity index is nonnegative for nonnegative edges
-- ============================================================

theorem pk_connectivity_nonneg (w12 w13 w23 : ℝ)
    (h12 : w12 ≥ 0) (h13 : w13 ≥ 0) (h23 : w23 ≥ 0) :
    pkConnectivityIndex w12 w13 w23 ≥ 0 := by
  unfold pkConnectivityIndex
  apply Real.log_nonneg
  unfold pkTreeWeight3
  have h1 : 0 ≤ w12 * w13 := mul_nonneg h12 h13
  have h2 : 0 ≤ w12 * w23 := mul_nonneg h12 h23
  have h3 : 0 ≤ w13 * w23 := mul_nonneg h13 h23
  linarith

-- ============================================================
-- Theorem 7: Positive tree weight gives positive connectivity index
-- ============================================================

theorem pk_connectivity_pos (w12 w13 w23 : ℝ)
    (htree : pkTreeWeight3 w12 w13 w23 > 0) :
    pkConnectivityIndex w12 w13 w23 > 0 := by
  unfold pkConnectivityIndex
  apply Real.log_pos
  linarith

-- ============================================================
-- Theorem 8: Attenuation at zero distance is one
-- ============================================================

theorem attenuation_at_zero (κ : ℝ) :
    diffusionAttenuation κ 0 = 1 := by
  unfold diffusionAttenuation
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 9: Attenuation is always positive
-- ============================================================

theorem attenuation_pos (κ d : ℝ) :
    diffusionAttenuation κ d > 0 := by
  unfold diffusionAttenuation
  exact Real.exp_pos _

-- ============================================================
-- Theorem 10: Larger graph distance decreases exposure attenuation
-- ============================================================

theorem attenuation_decreases_with_distance (κ d1 d2 : ℝ)
    (hκ : κ > 0) (hd : d1 < d2) :
    diffusionAttenuation κ d2 < diffusionAttenuation κ d1 := by
  unfold diffusionAttenuation
  apply Real.exp_lt_exp.mpr
  nlinarith

-- ============================================================
-- Theorem 11: Partition amplification is positive for positive Kp
-- ============================================================

theorem partition_amplification_pos (Kp α : ℝ) (hKp : Kp > 0) :
    partitionAmplification Kp α > 0 := by
  unfold partitionAmplification
  exact Real.rpow_pos_of_pos hKp α

-- ============================================================
-- Theorem 12: Positive connectivity + attenuation gives positive exposure
-- ============================================================

theorem graph_exposure_positive (w12 w13 w23 κ d : ℝ)
    (h12 : w12 > 0) (h13 : w13 > 0) (h23 : w23 > 0) :
    graphExposureScore w12 w13 w23 κ d > 0 := by
  unfold graphExposureScore
  have htree : pkTreeWeight3 w12 w13 w23 > 0 :=
    pk_tree_weight_positive w12 w13 w23 h12 h13 h23
  have hatt : diffusionAttenuation κ d > 0 := attenuation_pos κ d
  exact mul_pos htree hatt
