/-
  Experiment 128: Spectral Theory of Compartmental Matrices

  Eigenvalue bounds, Gershgorin circles for rate constants, spectral gap,
  and mixing time applied to pharmacokinetic compartmental systems.

  Core ideas:

  - **Gershgorin circles**: For a compartmental rate matrix, each
    eigenvalue lies in a disc centered at the diagonal entry −kᵢ
    with radius equal to the sum of off-diagonal transfer rates.
    This gives immediate bounds on system dynamics from rate constants.

  - **Spectral gap**: The difference between the dominant (least negative)
    eigenvalue and the subdominant eigenvalue determines how quickly
    the system approaches its terminal phase. Larger gaps mean faster
    separation of distribution and elimination.

  - **Mixing time**: For mass-conserving compartmental systems (e.g.,
    redistribution without elimination), the time to reach approximate
    equilibrium scales as 1/spectral_gap.

  - **Eigenvalue bounds from rate constants**: The trace of the
    compartmental matrix equals the sum of all eigenvalues. For
    two-compartment systems, explicit eigenvalue bounds are derivable
    from rate constants via the discriminant.

  We work with explicit scalar representations of eigenvalue theory,
  keeping all proofs Mathlib-verifiable with zero sorry.

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Gershgorin disc center for compartment i with elimination rate kₑ
    and total outflow to other compartments k_out.
    Center = −(kₑ + k_out), the diagonal entry of the rate matrix. -/
noncomputable def gershgorinCenter (ke k_out : ℝ) : ℝ :=
  -(ke + k_out)

/-- Gershgorin disc radius: sum of off-diagonal transfer rates into
    compartment i. -/
noncomputable def gershgorinRadius (k_in : ℝ) : ℝ :=
  k_in

/-- Gershgorin disc left boundary: center − radius. -/
noncomputable def gershgorinLeft (ke k_out k_in : ℝ) : ℝ :=
  gershgorinCenter ke k_out - gershgorinRadius k_in

/-- Gershgorin disc right boundary: center + radius. -/
noncomputable def gershgorinRight (ke k_out k_in : ℝ) : ℝ :=
  gershgorinCenter ke k_out + gershgorinRadius k_in

/-- Spectral gap: difference between dominant (least negative) eigenvalue
    ev1 and subdominant eigenvalue ev2. Both are negative for an
    eliminating system; gap = ev1 - ev2 > 0 since ev1 > ev2. -/
noncomputable def spectralGap (ev1 ev2 : ℝ) : ℝ :=
  ev1 - ev2

/-- Mixing time estimate: τ_mix ≈ 1/gap. -/
noncomputable def mixingTime (gap : ℝ) : ℝ :=
  1 / gap

/-- Terminal half-life from dominant eigenvalue: t₁/₂ = ln2 / |ev1|. -/
noncomputable def terminalHalfLife (ev1 : ℝ) : ℝ :=
  Real.log 2 / (-ev1)

/-- Two-compartment trace: sum of diagonal entries = −(k10 + k12 + k21).
    Equals sum of eigenvalues ev1 + ev2. -/
noncomputable def twoCompTrace (k10 k12 k21 : ℝ) : ℝ :=
  -(k10 + k12 + k21)

/-- Two-compartment determinant of the rate matrix:
    det = k10 · k21 (equals product of eigenvalues). -/
noncomputable def twoCompDet (k10 k21 : ℝ) : ℝ :=
  k10 * k21

/-- Discriminant of the characteristic polynomial for a 2-compartment
    system: disc = (k10 + k12 + k21)² − 4·k10·k21 -/
noncomputable def twoCompDiscriminant (k10 k12 k21 : ℝ) : ℝ :=
  (k10 + k12 + k21) ^ 2 - 4 * k10 * k21

/-- Spectral decay bound: C(t) ≤ C₀ · exp(ev_dom · t). -/
noncomputable def spectralDecayBound (C0 ev_dom t : ℝ) : ℝ :=
  C0 * Real.exp (ev_dom * t)

/-- Condition number of eigenvalue spread: ratio of fastest to slowest
    decay rate, ev_fast / ev_slow. Measures stiffness. -/
noncomputable def eigenvalueCondition (ev_slow ev_fast : ℝ) : ℝ :=
  ev_fast / ev_slow

-- ============================================================
-- Theorem 1: Gershgorin right boundary ≤ 0 when ke + k_out ≥ k_in
-- (column/row sum condition for compartmental matrices)
-- ============================================================

theorem gershgorin_right_nonpos (ke k_out k_in : ℝ)
    (h : ke + k_out ≥ k_in) :
    gershgorinRight ke k_out k_in ≤ 0 := by
  unfold gershgorinRight gershgorinCenter gershgorinRadius
  linarith

-- ============================================================
-- Theorem 2: Gershgorin center is negative when rates are positive
-- ============================================================

theorem gershgorin_center_neg (ke k_out : ℝ) (hke : ke > 0) (hk : k_out ≥ 0) :
    gershgorinCenter ke k_out < 0 := by
  unfold gershgorinCenter
  linarith

-- ============================================================
-- Theorem 3: Gershgorin left ≤ center ≤ right (disc ordering)
-- ============================================================

theorem gershgorin_disc_ordering (ke k_out k_in : ℝ) (hk_in : k_in ≥ 0) :
    gershgorinLeft ke k_out k_in ≤ gershgorinCenter ke k_out ∧
    gershgorinCenter ke k_out ≤ gershgorinRight ke k_out k_in := by
  unfold gershgorinLeft gershgorinRight gershgorinRadius
  constructor <;> linarith

-- ============================================================
-- Theorem 4: Spectral gap is positive when ev1 > ev2
-- ============================================================

theorem spectral_gap_pos (ev1 ev2 : ℝ) (h : ev1 > ev2) :
    spectralGap ev1 ev2 > 0 := by
  unfold spectralGap
  linarith

-- ============================================================
-- Theorem 5: Mixing time is positive when spectral gap is positive
-- ============================================================

theorem mixing_time_pos (gap : ℝ) (hg : gap > 0) :
    mixingTime gap > 0 := by
  unfold mixingTime
  exact div_pos one_pos hg

-- ============================================================
-- Theorem 6: Larger spectral gap → shorter mixing time
-- ============================================================

theorem larger_gap_shorter_mixing (g1 g2 : ℝ) (hg1 : g1 > 0) (_hg2 : g2 > 0)
    (hlt : g1 < g2) :
    mixingTime g2 < mixingTime g1 := by
  unfold mixingTime
  exact div_lt_div_of_pos_left one_pos hg1 hlt

-- ============================================================
-- Theorem 7: Two-compartment trace decomposes as sum of eigenvalues
-- ============================================================

theorem trace_eigenvalue_sum (k10 k12 k21 ev1 ev2 : ℝ)
    (h : ev1 + ev2 = twoCompTrace k10 k12 k21) :
    ev1 + ev2 = -(k10 + k12 + k21) := by
  unfold twoCompTrace at h
  exact h

-- ============================================================
-- Theorem 8: Two-compartment determinant as eigenvalue product
-- ============================================================

theorem det_eigenvalue_product (k10 k21 ev1 ev2 : ℝ)
    (h : ev1 * ev2 = twoCompDet k10 k21) :
    ev1 * ev2 = k10 * k21 := by
  unfold twoCompDet at h
  exact h

-- ============================================================
-- Theorem 9: Discriminant is nonneg for the standard 2-comp model
-- (ensures real eigenvalues)
-- ============================================================

theorem two_comp_discriminant_nonneg (k10 k12 k21 : ℝ)
    (h12 : k12 ≥ 0) (h21 : k21 ≥ 0) :
    twoCompDiscriminant k10 k12 k21 ≥ 0 := by
  unfold twoCompDiscriminant
  nlinarith [sq_nonneg (k10 + k12 - k21)]

-- ============================================================
-- Theorem 10: Spectral decay bound at t=0 equals C₀
-- ============================================================

theorem spectral_decay_at_zero (C0 ev_dom : ℝ) :
    spectralDecayBound C0 ev_dom 0 = C0 := by
  unfold spectralDecayBound
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 11: Spectral decay bound is monotone decreasing
-- when ev_dom < 0 and C₀ > 0
-- ============================================================

theorem spectral_decay_monotone (C0 ev_dom t1 t2 : ℝ)
    (hC : C0 > 0) (hev : ev_dom < 0) (ht : t1 < t2) :
    spectralDecayBound C0 ev_dom t2 < spectralDecayBound C0 ev_dom t1 := by
  unfold spectralDecayBound
  have hexp : Real.exp (ev_dom * t2) < Real.exp (ev_dom * t1) := by
    exact Real.exp_strictMono (by nlinarith)
  exact mul_lt_mul_of_pos_left hexp hC

-- ============================================================
-- Theorem 12: Eigenvalue condition number is 1 for equal eigenvalues
-- (non-stiff system)
-- ============================================================

theorem condition_number_equal (ev0 : ℝ) (hev : ev0 ≠ 0) :
    eigenvalueCondition ev0 ev0 = 1 := by
  unfold eigenvalueCondition
  exact div_self hev
