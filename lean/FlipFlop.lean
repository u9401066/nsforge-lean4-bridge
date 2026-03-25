/-
  FlipFlop.lean — Flip-Flop Pharmacokinetics

  Formalizes the mathematical basis of flip-flop kinetics in oral PK:
  - Normal case: ka > ke → absorption is faster, terminal phase reflects elimination
  - Flip-flop case: ka < ke → elimination is faster, terminal phase reflects absorption
  - The Bateman function C(t) = A × (e^{-ke·t} − e^{-ka·t})
  - AUC independence from absorption rate constant

  Clinical relevance:
  - Controlled-release formulations often exhibit flip-flop kinetics
  - Misidentifying ka and ke leads to incorrect PK interpretation
  - Terminal half-life may reflect absorption, not elimination

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Bateman coefficient: scaling factor for oral one-compartment model.
    A = F × Dose × ka / (Vd × δ) where δ = ka − ke.
    Positive when ka > ke (normal), negative when ka < ke (flip-flop). -/
noncomputable def batemanCoeff (F Dose ka Vd delta : ℝ) : ℝ :=
  F * Dose * ka / (Vd * delta)

/-- Bateman function: plasma concentration after oral dose.
    C(t) = A × (e^{-ke·t} − e^{-ka·t}).
    The coefficient A encodes the sign from the ka vs ke relationship. -/
noncomputable def batemanFn (A ke ka t : ℝ) : ℝ :=
  A * (exp (-ke * t) - exp (-ka * t))

/-- Oral AUC: F × Dose / CL (independent of absorption rate constant). -/
noncomputable def oralAUC (F Dose CL : ℝ) : ℝ :=
  F * Dose / CL

/-- Terminal rate constant: the slower of ka and ke determines the terminal phase.
    Normal case: terminal = ke; flip-flop: terminal = ka. -/
noncomputable def terminalRate (ka ke : ℝ) : ℝ :=
  min ka ke

/-- Degenerate Bateman function for the ka = ke limit (L'Hôpital):
    C(t) = B × t × e^{-ke·t} where B = F × Dose × ke / Vd. -/
noncomputable def degenerateBateman (B ke t : ℝ) : ℝ :=
  B * t * exp (-ke * t)

-- ============================================================
-- Theorem 1: C(0) = 0 — no drug in plasma at time zero
-- ============================================================

theorem bateman_at_zero (A ke ka : ℝ) :
    batemanFn A ke ka 0 = 0 := by
  unfold batemanFn
  have h1 : -ke * (0 : ℝ) = 0 := by ring
  have h2 : -ka * (0 : ℝ) = 0 := by ring
  rw [h1, h2, exp_zero, sub_self, mul_zero]

-- ============================================================
-- Theorem 2: Bateman coefficient is positive in normal case
-- (ka > ke ⇒ δ > 0, with positive F, Dose, ka, Vd ⇒ A > 0)
-- ============================================================

theorem bateman_coeff_pos (F Dose ka Vd delta : ℝ)
    (hF : F > 0) (hD : Dose > 0) (hka : ka > 0) (hVd : Vd > 0) (hdelta : delta > 0) :
    batemanCoeff F Dose ka Vd delta > 0 := by
  unfold batemanCoeff
  exact div_pos (by positivity) (mul_pos hVd hdelta)

-- ============================================================
-- Theorem 3: Bateman coefficient is negative in flip-flop case
-- (ka < ke ⇒ δ < 0 ⇒ A < 0)
-- ============================================================

theorem bateman_coeff_neg (F Dose ka Vd delta : ℝ)
    (hF : F > 0) (hD : Dose > 0) (hka : ka > 0) (hVd : Vd > 0) (hdelta : delta < 0) :
    batemanCoeff F Dose ka Vd delta < 0 := by
  unfold batemanCoeff
  apply div_neg_of_pos_of_neg
  · positivity
  · exact mul_neg_of_pos_of_neg hVd hdelta

-- ============================================================
-- Theorem 4: Bateman function is positive in normal case
-- (A > 0, ka > ke, t > 0 ⇒ e^{-ke·t} > e^{-ka·t} ⇒ C(t) > 0)
-- ============================================================

theorem bateman_pos_normal (A ke ka t : ℝ)
    (hA : A > 0) (hka_gt_ke : ka > ke) (ht : t > 0) :
    batemanFn A ke ka t > 0 := by
  unfold batemanFn
  apply mul_pos hA
  have hlt : -ka * t < -ke * t := by nlinarith
  linarith [exp_strictMono hlt]

-- ============================================================
-- Theorem 5: Bateman function is positive in flip-flop case
-- (A < 0, ka < ke, t > 0 ⇒ e^{-ke·t} < e^{-ka·t}
--  ⇒ difference < 0, A < 0 ⇒ product > 0)
-- ============================================================

theorem bateman_pos_flipflop (A ke ka t : ℝ)
    (hA : A < 0) (hka_lt_ke : ka < ke) (ht : t > 0) :
    batemanFn A ke ka t > 0 := by
  unfold batemanFn
  apply mul_pos_of_neg_of_neg hA
  have hlt : -ke * t < -ka * t := by nlinarith
  linarith [exp_strictMono hlt]

-- ============================================================
-- Theorem 6: Swapping ke ↔ ka negates the Bateman function
-- (fundamental symmetry of the two-exponential difference)
-- ============================================================

theorem bateman_swap_negates (A ke ka t : ℝ) :
    batemanFn A ka ke t = -batemanFn A ke ka t := by
  unfold batemanFn; ring

-- ============================================================
-- Theorem 7: Bateman function is linear in dose
-- (scaling dose by c scales concentration by c at all times)
-- ============================================================

theorem bateman_dose_linear (F Dose ka Vd delta ke t c : ℝ) :
    batemanFn (batemanCoeff F (c * Dose) ka Vd delta) ke ka t =
    c * batemanFn (batemanCoeff F Dose ka Vd delta) ke ka t := by
  unfold batemanFn batemanCoeff; ring

-- ============================================================
-- Theorem 8: AUC is independent of absorption rate (ka)
-- ∫₀^∞ C(t) dt = A × (1/ke − 1/ka) = F·Dose/(Vd·ke)
-- The ka terms cancel: AUC depends only on F, Dose, Vd, ke (= CL).
-- ============================================================

theorem auc_bateman_identity (F Dose ka ke Vd : ℝ)
    (hka : ka ≠ 0) (hke : ke ≠ 0) (hVd : Vd ≠ 0) (hdelta : ka - ke ≠ 0) :
    batemanCoeff F Dose ka Vd (ka - ke) * (1 / ke - 1 / ka) =
    F * Dose / (Vd * ke) := by
  unfold batemanCoeff
  field_simp

-- ============================================================
-- Theorem 9: Oral AUC is positive for positive parameters
-- ============================================================

theorem oral_auc_pos (F Dose CL : ℝ) (hF : F > 0) (hD : Dose > 0) (hCL : CL > 0) :
    oralAUC F Dose CL > 0 := by
  unfold oralAUC
  exact div_pos (mul_pos hF hD) hCL

-- ============================================================
-- Theorem 10: Normal case — terminal rate equals ke
-- (ka > ke ⇒ elimination is slower ⇒ ke governs terminal phase)
-- ============================================================

theorem normal_terminal_is_ke (ka ke : ℝ) (h : ka > ke) :
    terminalRate ka ke = ke := by
  unfold terminalRate
  exact min_eq_right (le_of_lt h)

-- ============================================================
-- Theorem 11: Flip-flop case — terminal rate equals ka
-- (ka < ke ⇒ absorption is slower ⇒ ka governs terminal phase)
-- ============================================================

theorem flipflop_terminal_is_ka (ka ke : ℝ) (h : ka < ke) :
    terminalRate ka ke = ka := by
  unfold terminalRate
  exact min_eq_left (le_of_lt h)

-- ============================================================
-- Theorem 12: Degenerate Bateman (ka = ke limit) is non-negative
-- B·t·e^{-ke·t} ≥ 0 for non-negative B, t
-- ============================================================

theorem degenerate_bateman_nonneg (B ke t : ℝ) (hB : B ≥ 0) (ht : t ≥ 0) :
    degenerateBateman B ke t ≥ 0 := by
  unfold degenerateBateman
  apply mul_nonneg
  · exact mul_nonneg hB ht
  · exact le_of_lt (exp_pos _)
