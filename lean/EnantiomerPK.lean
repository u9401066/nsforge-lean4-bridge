/-
  EnantiomerPK.lean — Enantiomer Pharmacokinetics

  Formalizes chirality effects on drug elimination:
  - Racemic mixtures contain R and S enantiomers in equal amounts
  - Each enantiomer may have different elimination rate constants (k = CL/Vd)
  - Chiral inversion: interconversion between R and S forms preserves total mass
  - AUC additivity for enantiomeric mixtures

  Clinical relevance:
  - Many anesthetic drugs are chiral (ketamine, bupivacaine, ropivacaine)
  - S(+)-ketamine has ~4× potency of R(−)-ketamine
  - Enantiomers may exhibit different CL, Vd, protein binding
  - Understanding enantiomer-specific PK is essential for stereoselective dosing

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Single enantiomer concentration following first-order elimination:
    C(t) = C₀ · e^{−k·t} where k = CL/Vd for that enantiomer. -/
noncomputable def enantiomerConc (C0 k t : ℝ) : ℝ :=
  C0 * exp (-k * t)

/-- Total concentration of a racemic mixture: C_total = C_R + C_S. -/
noncomputable def racemicTotal (C_R C_S : ℝ) : ℝ :=
  C_R + C_S

/-- AUC for a single enantiomer under first-order elimination:
    AUC = C₀ / k = ∫₀^∞ C₀ · e^{−k·t} dt. -/
noncomputable def enantiomerAUC (C0 k : ℝ) : ℝ :=
  C0 / k

/-- Chiral inversion: when amount δ converts from R → S,
    new amounts are (A_R − δ, A_S + δ). -/
noncomputable def chiralInversion (A_R A_S delta : ℝ) : ℝ × ℝ :=
  (A_R - delta, A_S + delta)

/-- Elimination rate constant from clearance and volume:
    k = CL / Vd. -/
noncomputable def elimRate (CL Vd : ℝ) : ℝ :=
  CL / Vd

-- ============================================================
-- Theorem 1: Enantiomer concentration at t = 0 equals C₀
-- ============================================================

theorem enantiomer_conc_at_zero (C0 k : ℝ) :
    enantiomerConc C0 k 0 = C0 := by
  unfold enantiomerConc
  have h : -k * (0 : ℝ) = 0 := by ring
  rw [h, exp_zero, mul_one]

-- ============================================================
-- Theorem 2: Enantiomer concentration is strictly positive
-- (C₀ > 0 ⇒ C(t) > 0 for all t, since e^x > 0 always)
-- ============================================================

theorem enantiomer_conc_pos (C0 k t : ℝ) (hC0 : C0 > 0) :
    enantiomerConc C0 k t > 0 := by
  unfold enantiomerConc
  exact mul_pos hC0 (exp_pos _)

-- ============================================================
-- Theorem 3: Racemic total is positive when both components positive
-- ============================================================

theorem racemic_total_pos (C_R C_S : ℝ) (hR : C_R > 0) (hS : C_S > 0) :
    racemicTotal C_R C_S > 0 := by
  unfold racemicTotal
  linarith

-- ============================================================
-- Theorem 4: Racemic mixture at t = 0 — total equals sum of initial
-- concentrations
-- ============================================================

theorem racemic_total_at_zero (C0R kR C0S kS : ℝ) :
    racemicTotal (enantiomerConc C0R kR 0) (enantiomerConc C0S kS 0) =
    C0R + C0S := by
  unfold racemicTotal
  rw [enantiomer_conc_at_zero, enantiomer_conc_at_zero]

-- ============================================================
-- Theorem 5: Equal initial doses ⇒ enantiomers start at same
-- concentration (racemic = equal parts R and S)
-- ============================================================

theorem equal_dose_equal_initial (C0 kR kS : ℝ) :
    enantiomerConc C0 kR 0 = enantiomerConc C0 kS 0 := by
  rw [enantiomer_conc_at_zero, enantiomer_conc_at_zero]

-- ============================================================
-- Theorem 6: Higher elimination rate ⇒ lower concentration at t > 0
-- (enantiomer with higher CL/Vd is cleared faster)
-- ============================================================

theorem higher_k_lower_conc (C0 kR kS t : ℝ)
    (hC0 : C0 > 0) (hk : kR > kS) (ht : t > 0) :
    enantiomerConc C0 kR t < enantiomerConc C0 kS t := by
  unfold enantiomerConc
  apply mul_lt_mul_of_pos_left _ hC0
  exact exp_strictMono (by nlinarith : -kR * t < -kS * t)

-- ============================================================
-- Theorem 7: Enantiomer ratio expressed as exponential
-- C_R(t) = e^{(kS − kR)·t} · C_S(t) when both start from same C₀
-- (shows how the ratio of enantiomers evolves over time)
-- ============================================================

theorem enantiomer_ratio_exp (C0 kR kS t : ℝ) :
    enantiomerConc C0 kR t =
    exp ((kS - kR) * t) * enantiomerConc C0 kS t := by
  unfold enantiomerConc
  rw [show -kR * t = (kS - kR) * t + (-kS * t) from by ring, exp_add]
  ring

-- ============================================================
-- Theorem 8: Chiral inversion conserves total mass
-- R → S transfer of amount δ: (A_R − δ) + (A_S + δ) = A_R + A_S
-- ============================================================

theorem chiral_inversion_conserves (A_R A_S delta : ℝ) :
    (chiralInversion A_R A_S delta).1 +
    (chiralInversion A_R A_S delta).2 = A_R + A_S := by
  unfold chiralInversion
  show A_R - delta + (A_S + delta) = A_R + A_S
  ring

-- ============================================================
-- Theorem 9: AUC is positive for positive C₀ and k
-- ============================================================

theorem enantiomer_auc_pos (C0 k : ℝ) (hC0 : C0 > 0) (hk : k > 0) :
    enantiomerAUC C0 k > 0 := by
  unfold enantiomerAUC
  exact div_pos hC0 hk

-- ============================================================
-- Theorem 10: AUC additivity with common denominator
-- AUC_R + AUC_S = (C₀_R · k_S + C₀_S · k_R) / (k_R · k_S)
-- ============================================================

theorem auc_total_additive (C0R kR C0S kS : ℝ)
    (hkR : kR ≠ 0) (hkS : kS ≠ 0) :
    enantiomerAUC C0R kR + enantiomerAUC C0S kS =
    (C0R * kS + C0S * kR) / (kR * kS) := by
  unfold enantiomerAUC
  field_simp

-- ============================================================
-- Theorem 11: Dose linearity — scaling initial concentration
-- scales C(t) proportionally
-- ============================================================

theorem enantiomer_dose_linear (C0 k t c : ℝ) :
    enantiomerConc (c * C0) k t = c * enantiomerConc C0 k t := by
  unfold enantiomerConc
  ring

-- ============================================================
-- Theorem 12: When kR = kS, racemic mixture behaves as single
-- compound with total initial concentration C₀_R + C₀_S
-- ============================================================

theorem racemic_equal_k (C0R C0S k t : ℝ) :
    racemicTotal (enantiomerConc C0R k t) (enantiomerConc C0S k t) =
    enantiomerConc (C0R + C0S) k t := by
  unfold racemicTotal enantiomerConc
  ring
