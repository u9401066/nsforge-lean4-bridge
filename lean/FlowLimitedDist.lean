/-
  Experiment 102: Physiological Flow-Limited Distribution

  Formalizes organ-level flow-limited drug distribution models:

  - Well-stirred model: organ clearance CLorgan = Q × E where
    E = fu × CLint / (Q + fu × CLint)
  - Parallel tube (undistributed sinusoidal) model:
    E = 1 - exp(-fu × CLint / Q)
  - Tissue:plasma concentration ratio (Kp = Ctissue / Cplasma)
  - Organ uptake clearance: CLuptake = Q × Kp / (Q + Kp × ...)
  - Flow-limited regime: when CLint >> Q, clearance ≈ Q
  - Capacity-limited regime: when Q >> CLint, clearance ≈ fu × CLint

  These models are essential in PBPK for predicting organ-level
  drug disposition and are the foundation for multi-organ PK.

  Pure pharmacokinetic math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Well-stirred hepatic extraction ratio:
    E_ws = fu × CLint / (Q + fu × CLint) -/
noncomputable def wellStirredE (Q fu CLint : ℝ) : ℝ :=
  fu * CLint / (Q + fu * CLint)

/-- Well-stirred organ clearance:
    CL_ws = Q × E = Q × fu × CLint / (Q + fu × CLint) -/
noncomputable def wellStirredCL (Q fu CLint : ℝ) : ℝ :=
  Q * wellStirredE Q fu CLint

/-- Parallel tube (undistributed sinusoidal) extraction ratio:
    E_pt = 1 - exp(-fu × CLint / Q) -/
noncomputable def parallelTubeE (Q fu CLint : ℝ) : ℝ :=
  1 - exp (-fu * CLint / Q)

/-- Parallel tube organ clearance:
    CL_pt = Q × (1 - exp(-fu × CLint / Q)) -/
noncomputable def parallelTubeCL (Q fu CLint : ℝ) : ℝ :=
  Q * parallelTubeE Q fu CLint

/-- Tissue-to-plasma concentration ratio at steady state.
    Kp = Ctissue / Cplasma.
    For flow-limited distribution: Kp = fu_b × Vt / (fu_t × Vb)
    simplified here as Kp = numerator / denominator -/
noncomputable def tissuePlasmaRatio (num denom : ℝ) : ℝ :=
  num / denom

/-- Organ uptake rate: rate = Q × (Carterial - Cvenous)
    At steady state for well-stirred: Cvenous = Carterial × (1 - E)
    So rate = Q × Carterial × E -/
noncomputable def organUptakeRate (Q Ca E : ℝ) : ℝ :=
  Q * Ca * E

-- ============================================================
-- Theorem 1: Well-stirred extraction ratio is positive
-- ============================================================

theorem wellStirredE_pos (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    0 < wellStirredE Q fu CLint := by
  unfold wellStirredE
  exact div_pos (mul_pos hfu hCL) (add_pos hQ (mul_pos hfu hCL))

-- ============================================================
-- Theorem 2: Well-stirred extraction ratio < 1
-- ============================================================

theorem wellStirredE_lt_one (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    wellStirredE Q fu CLint < 1 := by
  unfold wellStirredE
  have hdenom : 0 < Q + fu * CLint := add_pos hQ (mul_pos hfu hCL)
  rw [div_lt_one hdenom]
  linarith

-- ============================================================
-- Theorem 3: Well-stirred CL is positive
-- ============================================================

theorem wellStirredCL_pos (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    0 < wellStirredCL Q fu CLint := by
  unfold wellStirredCL
  exact mul_pos hQ (wellStirredE_pos Q fu CLint hQ hfu hCL)

-- ============================================================
-- Theorem 4: Well-stirred CL < Q (clearance bounded by flow)
-- ============================================================

theorem wellStirredCL_lt_flow (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    wellStirredCL Q fu CLint < Q := by
  unfold wellStirredCL
  have hE_lt : wellStirredE Q fu CLint < 1 :=
    wellStirredE_lt_one Q fu CLint hQ hfu hCL
  calc Q * wellStirredE Q fu CLint < Q * 1 := by
        apply mul_lt_mul_of_pos_left hE_lt hQ
    _ = Q := mul_one Q

-- ============================================================
-- Theorem 5: Parallel tube E is positive (for positive parameters)
-- ============================================================

theorem parallelTubeE_pos (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    0 < parallelTubeE Q fu CLint := by
  unfold parallelTubeE
  have harg : -fu * CLint / Q < 0 := by
    apply div_neg_of_neg_of_pos
    · linarith [mul_pos hfu hCL]
    · exact hQ
  have hlt : exp (-fu * CLint / Q) < 1 := by
    calc exp (-fu * CLint / Q) < exp 0 := by
          exact exp_strictMono harg
      _ = 1 := exp_zero
  linarith

-- ============================================================
-- Theorem 6: Parallel tube E < 1
-- ============================================================

theorem parallelTubeE_lt_one (Q fu CLint : ℝ)
    (_hQ : 0 < Q) (_hfu : 0 < fu) (_hCL : 0 < CLint) :
    parallelTubeE Q fu CLint < 1 := by
  unfold parallelTubeE
  linarith [exp_pos (-fu * CLint / Q)]

-- ============================================================
-- Theorem 7: Parallel tube CL < Q (flow-limited bound)
-- ============================================================

theorem parallelTubeCL_lt_flow (Q fu CLint : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL : 0 < CLint) :
    parallelTubeCL Q fu CLint < Q := by
  unfold parallelTubeCL
  have hE_lt : parallelTubeE Q fu CLint < 1 :=
    parallelTubeE_lt_one Q fu CLint hQ hfu hCL
  calc Q * parallelTubeE Q fu CLint < Q * 1 := by
        apply mul_lt_mul_of_pos_left hE_lt hQ
    _ = Q := mul_one Q

-- ============================================================
-- Theorem 8: Well-stirred E increases with CLint (monotonicity)
-- ============================================================

theorem wellStirredE_mono_CLint (Q fu CL₁ CL₂ : ℝ)
    (hQ : 0 < Q) (hfu : 0 < fu) (hCL₁ : 0 < CL₁)
    (hCL₂ : 0 < CL₂) (h : CL₁ < CL₂) :
    wellStirredE Q fu CL₁ < wellStirredE Q fu CL₂ := by
  unfold wellStirredE
  have hd₁ : 0 < Q + fu * CL₁ := add_pos hQ (mul_pos hfu hCL₁)
  have hd₂ : 0 < Q + fu * CL₂ := add_pos hQ (mul_pos hfu hCL₂)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  -- Need: fu * CL₁ * (Q + fu * CL₂) < fu * CL₂ * (Q + fu * CL₁)
  -- Expand: fu * CL₁ * Q + fu² * CL₁ * CL₂ < fu * CL₂ * Q + fu² * CL₁ * CL₂
  -- Simplifies to: fu * CL₁ * Q < fu * CL₂ * Q
  nlinarith [mul_pos hfu hQ]

-- ============================================================
-- Theorem 9: Well-stirred E decreases with Q (higher flow → lower E)
-- ============================================================

theorem wellStirredE_antimono_Q (Q₁ Q₂ fu CLint : ℝ)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂)
    (hfu : 0 < fu) (hCL : 0 < CLint)
    (h : Q₁ < Q₂) :
    wellStirredE Q₂ fu CLint < wellStirredE Q₁ fu CLint := by
  unfold wellStirredE
  have hfuCL : 0 < fu * CLint := mul_pos hfu hCL
  have hd₁ : 0 < Q₁ + fu * CLint := add_pos hQ₁ hfuCL
  have hd₂ : 0 < Q₂ + fu * CLint := add_pos hQ₂ hfuCL
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith [sq_nonneg (fu * CLint)]

-- ============================================================
-- Theorem 10: Tissue:plasma ratio is positive
-- ============================================================

theorem tissuePlasmaRatio_pos (num denom : ℝ)
    (hnum : 0 < num) (hdenom : 0 < denom) :
    0 < tissuePlasmaRatio num denom := by
  unfold tissuePlasmaRatio
  exact div_pos hnum hdenom

-- ============================================================
-- Theorem 11: Organ uptake rate is nonneg
-- ============================================================

theorem organUptakeRate_nonneg (Q Ca E : ℝ)
    (hQ : 0 ≤ Q) (hCa : 0 ≤ Ca) (hE : 0 ≤ E) :
    0 ≤ organUptakeRate Q Ca E := by
  unfold organUptakeRate
  exact mul_nonneg (mul_nonneg hQ hCa) hE

-- ============================================================
-- Theorem 12: Organ uptake rate monotone in extraction ratio
-- ============================================================

theorem organUptakeRate_mono_E (Q Ca E₁ E₂ : ℝ)
    (hQ : 0 < Q) (hCa : 0 < Ca) (h : E₁ < E₂) :
    organUptakeRate Q Ca E₁ < organUptakeRate Q Ca E₂ := by
  unfold organUptakeRate
  have hQCa : 0 < Q * Ca := mul_pos hQ hCa
  exact mul_lt_mul_of_pos_left h hQCa
