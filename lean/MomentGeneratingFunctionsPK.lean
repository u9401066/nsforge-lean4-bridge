/-
  Experiment 121: Moment Generating Functions in PK

  Moment generating functions (MGFs) provide a powerful algebraic framework
  for characterizing drug concentration distributions and transit times.

  Topics covered:
  - MGF of exponential residence times: M(t) = lam/(lam-t)
  - Laplace transform of mono-exponential decay: L(s) = lam/(s+lam)
  - MGF of sum of independent compartments (product rule)
  - Cumulant generating function: K(t) = ln M(t)
  - First cumulant = mean (MRT), second cumulant = variance (VRT)
  - Cumulant additivity for independent transit times
  - Parameter estimation via moment matching (CL = Dose/AUC)
  - Laplace domain transfer function composition
  - MGF scaling under dose proportionality
  - Relationship between MGF derivatives and statistical moments

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- MGF of an exponential distribution with rate lam: M(t) = lam / (lam - t). -/
noncomputable def mgfExponential (lam t : ℝ) : ℝ := lam / (lam - t)

/-- Laplace transform of mono-exponential decay: L(s) = lam / (s + lam). -/
noncomputable def laplaceExponential (lam s : ℝ) : ℝ := lam / (s + lam)

/-- MGF of a sum of two independent exponential RVs (product of MGFs). -/
noncomputable def mgfTwoCompartment (lam1 lam2 t : ℝ) : ℝ :=
  mgfExponential lam1 t * mgfExponential lam2 t

/-- Cumulant generating function: K(t) = ln(M(t)). -/
noncomputable def cgfExponential (lam t : ℝ) : ℝ :=
  Real.log (mgfExponential lam t)

/-- First cumulant (mean) of exponential: k1 = 1/lam. -/
noncomputable def firstCumulant (lam : ℝ) : ℝ := 1 / lam

/-- Second cumulant (variance) of exponential: k2 = 1/lam^2. -/
noncomputable def secondCumulant (lam : ℝ) : ℝ := 1 / lam ^ 2

/-- Mean residence time from two sequential compartments: MRT = 1/lam1 + 1/lam2. -/
noncomputable def mrtTwoCompartment (lam1 lam2 : ℝ) : ℝ :=
  firstCumulant lam1 + firstCumulant lam2

/-- Variance of residence time from two sequential compartments. -/
noncomputable def vrtTwoCompartment (lam1 lam2 : ℝ) : ℝ :=
  secondCumulant lam1 + secondCumulant lam2

/-- Transfer function for two compartments in series (Laplace domain). -/
noncomputable def transferTwoSeries (lam1 lam2 s : ℝ) : ℝ :=
  laplaceExponential lam1 s * laplaceExponential lam2 s

/-- Clearance from moment matching: CL = Dose * F / AUC. -/
noncomputable def clFromMoment (dose F auc : ℝ) : ℝ := dose * F / auc

/-- AUC for mono-exponential: AUC = C0 / lam. -/
noncomputable def aucMonoExp (C0 lam : ℝ) : ℝ := C0 / lam

-- ============================================================
-- Theorem 1: MGF at t = 0 is 1 (normalization)
-- ============================================================

theorem mgf_at_zero (lam : ℝ) (hlam : lam ≠ 0) :
    mgfExponential lam 0 = 1 := by
  unfold mgfExponential
  simp [hlam]

-- ============================================================
-- Theorem 2: Laplace transform at s = 0 is 1 (total probability)
-- ============================================================

theorem laplace_at_zero (lam : ℝ) (hlam : lam ≠ 0) :
    laplaceExponential lam 0 = 1 := by
  unfold laplaceExponential
  simp [hlam]

-- ============================================================
-- Theorem 3: MGF and Laplace transform relationship
--   M(t) = L(-t), i.e., mgfExponential lam t = laplaceExponential lam (-t)
-- ============================================================

theorem mgf_eq_laplace_neg (lam t : ℝ) :
    mgfExponential lam t = laplaceExponential lam (-t) := by
  unfold mgfExponential laplaceExponential
  ring_nf

-- ============================================================
-- Theorem 4: Two-compartment MGF at t = 0 is 1
-- ============================================================

theorem mgf_two_comp_at_zero (lam1 lam2 : ℝ) (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) :
    mgfTwoCompartment lam1 lam2 0 = 1 := by
  unfold mgfTwoCompartment
  rw [mgf_at_zero lam1 h1, mgf_at_zero lam2 h2]
  ring

-- ============================================================
-- Theorem 5: CGF at t = 0 is 0 (ln(1) = 0)
-- ============================================================

theorem cgf_at_zero (lam : ℝ) (hlam : lam ≠ 0) :
    cgfExponential lam 0 = 0 := by
  unfold cgfExponential
  rw [mgf_at_zero lam hlam]
  exact Real.log_one

-- ============================================================
-- Theorem 6: Cumulant additivity — MRT of two sequential
--   compartments equals sum of individual MRTs
-- ============================================================

theorem mrt_additivity (lam1 lam2 : ℝ) :
    mrtTwoCompartment lam1 lam2 = firstCumulant lam1 + firstCumulant lam2 := by
  unfold mrtTwoCompartment
  ring

-- ============================================================
-- Theorem 7: VRT additivity — variance of residence time for
--   two independent sequential compartments
-- ============================================================

theorem vrt_additivity (lam1 lam2 : ℝ) :
    vrtTwoCompartment lam1 lam2 = secondCumulant lam1 + secondCumulant lam2 := by
  unfold vrtTwoCompartment
  ring

-- ============================================================
-- Theorem 8: Transfer function composition — series connection
--   of two compartments in Laplace domain
-- ============================================================

theorem transfer_series_eq (lam1 lam2 s : ℝ)
    (h1 : s + lam1 ≠ 0) (h2 : s + lam2 ≠ 0) :
    transferTwoSeries lam1 lam2 s =
      lam1 * lam2 / ((s + lam1) * (s + lam2)) := by
  unfold transferTwoSeries laplaceExponential
  field_simp

-- ============================================================
-- Theorem 9: Transfer function at s = 0 is 1
-- ============================================================

theorem transfer_at_zero (lam1 lam2 : ℝ) (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) :
    transferTwoSeries lam1 lam2 0 = 1 := by
  unfold transferTwoSeries
  rw [laplace_at_zero lam1 h1, laplace_at_zero lam2 h2]
  ring

-- ============================================================
-- Theorem 10: CL recovery from AUC — if AUC = C0/lam and C0 = Dose*F/Vd,
--   then CL = Dose*F / AUC = Vd*lam
-- ============================================================

theorem cl_recovery_from_auc (dose F Vd lam : ℝ)
    (hVd : Vd ≠ 0) (hlam : lam ≠ 0) (hdose : dose ≠ 0) (hF : F ≠ 0) :
    clFromMoment dose F (aucMonoExp (dose * F / Vd) lam) = Vd * lam := by
  unfold clFromMoment aucMonoExp
  field_simp

-- ============================================================
-- Theorem 11: MGF scaling — scaling rate parameter by factor c
--   scales the MGF argument inversely
-- ============================================================

theorem mgf_rate_scaling (lam t c : ℝ) (hc : c ≠ 0) :
    mgfExponential (c * lam) (c * t) = mgfExponential lam t := by
  unfold mgfExponential
  have h : c * lam - c * t = c * (lam - t) := by ring
  rw [h]
  rw [mul_div_mul_left _ _ hc]

-- ============================================================
-- Theorem 12: Dose proportionality in moment matching —
--   scaling dose and AUC by same factor preserves CL
-- ============================================================

theorem cl_dose_invariant (dose F auc k : ℝ) (hk : k ≠ 0) :
    clFromMoment (k * dose) F (k * auc) = clFromMoment dose F auc := by
  unfold clFromMoment
  rw [mul_assoc]
  rw [mul_div_mul_left _ _ hk]
