/-
  MetaboliteKinetics.lean — Metabolite Pharmacokinetics

  Formalizes the mathematics of metabolite formation and disposition:
  - Formation-rate-limited metabolite: ke_m > ke_p
    (metabolite elimination is faster than parent elimination → terminal phase
     of metabolite parallels parent)
  - Elimination-rate-limited metabolite: ke_p > ke_m
    (parent elimination is faster than metabolite elimination → terminal phase
     of metabolite reflects its own slow elimination)
  - Metabolite AUC ratio: AUC_m / AUC_p = fm × CL_p / CL_m

  The metabolite concentration after IV bolus of parent follows a
  Bateman-like bi-exponential:
    C_m(t) = A_m × (e^{-ke_p·t} − e^{-ke_m·t})

  where A_m = fm × ke_p × Dose / (Vm × (ke_m − ke_p))

  Clinical relevance:
  - Morphine-6-glucuronide (active metabolite of morphine)
  - Midazolam → α-hydroxymidazolam
  - Codeine → morphine (prodrug CYP2D6 pathway)
  - Misidentifying rate-limitation leads to wrong metabolite half-life attribution

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Fraction metabolized: fm = km / ke_p where km is the formation rate constant
    for the metabolite and ke_p is the total elimination rate constant of the parent. -/
noncomputable def fracMetabolized (km ke_p : ℝ) : ℝ :=
  km / ke_p

/-- Metabolite Bateman coefficient:
    A_m = fm × ke_p × Dose / (Vm × δ)
    where δ = ke_m − ke_p.
    Positive when ke_m > ke_p (formation-rate-limited),
    negative when ke_m < ke_p (elimination-rate-limited). -/
noncomputable def metaboliteCoeff (fm ke_p Dose Vm delta : ℝ) : ℝ :=
  fm * ke_p * Dose / (Vm * delta)

/-- Metabolite concentration (Bateman-like):
    C_m(t) = A_m × (e^{-ke_p·t} − e^{-ke_m·t}).
    ke_p governs the formation side, ke_m governs elimination side. -/
noncomputable def metaboliteFn (Am ke_p ke_m t : ℝ) : ℝ :=
  Am * (exp (-ke_p * t) - exp (-ke_m * t))

/-- Metabolite AUC: AUC_m = fm × Dose / (Vm × ke_m).
    Independent of ke_p after integration. -/
noncomputable def metaboliteAUC (fm Dose Vm ke_m : ℝ) : ℝ :=
  fm * Dose / (Vm * ke_m)

/-- Parent AUC: AUC_p = Dose / (Vp × ke_p). -/
noncomputable def parentAUC (Dose Vp ke_p : ℝ) : ℝ :=
  Dose / (Vp * ke_p)

/-- AUC ratio: AUC_m / AUC_p = fm × CL_p / CL_m.
    Where CL_p = Vp × ke_p, CL_m = Vm × ke_m. -/
noncomputable def aucRatio (fm CLp CLm : ℝ) : ℝ :=
  fm * CLp / CLm

/-- Terminal rate of metabolite curve: the slower of ke_p and ke_m. -/
noncomputable def metaboliteTerminalRate (ke_p ke_m : ℝ) : ℝ :=
  min ke_p ke_m

/-- Clearance: CL = V × ke. -/
noncomputable def clearance (V ke : ℝ) : ℝ :=
  V * ke

-- ============================================================
-- Theorem 1: Metabolite concentration at t = 0 is zero
-- ============================================================

theorem metabolite_at_zero (Am ke_p ke_m : ℝ) :
    metaboliteFn Am ke_p ke_m 0 = 0 := by
  unfold metaboliteFn
  have h1 : -ke_p * (0 : ℝ) = 0 := by ring
  have h2 : -ke_m * (0 : ℝ) = 0 := by ring
  rw [h1, h2, exp_zero, sub_self, mul_zero]

-- ============================================================
-- Theorem 2: fm is between 0 and 1 when 0 < km < ke_p
-- ============================================================

theorem fm_lt_one (km ke_p : ℝ) (_hkm : km > 0) (hke : ke_p > 0) (hlt : km < ke_p) :
    fracMetabolized km ke_p < 1 := by
  unfold fracMetabolized
  rw [div_lt_one hke]
  exact hlt

theorem fm_pos (km ke_p : ℝ) (hkm : km > 0) (hke : ke_p > 0) :
    fracMetabolized km ke_p > 0 := by
  unfold fracMetabolized
  exact div_pos hkm hke

-- ============================================================
-- Theorem 3: Metabolite coefficient is positive in
-- formation-rate-limited case (ke_m > ke_p → δ > 0)
-- ============================================================

theorem metabolite_coeff_pos_frl (fm ke_p Dose Vm delta : ℝ)
    (hfm : fm > 0) (hke : ke_p > 0) (hD : Dose > 0) (hVm : Vm > 0) (hdelta : delta > 0) :
    metaboliteCoeff fm ke_p Dose Vm delta > 0 := by
  unfold metaboliteCoeff
  exact div_pos (by positivity) (mul_pos hVm hdelta)

-- ============================================================
-- Theorem 4: Metabolite coefficient is negative in
-- elimination-rate-limited case (ke_m < ke_p → δ < 0)
-- ============================================================

theorem metabolite_coeff_neg_erl (fm ke_p Dose Vm delta : ℝ)
    (hfm : fm > 0) (hke : ke_p > 0) (hD : Dose > 0) (hVm : Vm > 0) (hdelta : delta < 0) :
    metaboliteCoeff fm ke_p Dose Vm delta < 0 := by
  unfold metaboliteCoeff
  apply div_neg_of_pos_of_neg
  · positivity
  · exact mul_neg_of_pos_of_neg hVm hdelta

-- ============================================================
-- Theorem 5: Metabolite concentration is positive
-- in formation-rate-limited case
-- (Am > 0, ke_m > ke_p ⇒ e^{-ke_p·t} > e^{-ke_m·t})
-- ============================================================

theorem metabolite_pos_frl (Am ke_p ke_m t : ℝ)
    (hAm : Am > 0) (hkem_gt : ke_m > ke_p) (ht : t > 0) :
    metaboliteFn Am ke_p ke_m t > 0 := by
  unfold metaboliteFn
  apply mul_pos hAm
  have hlt : -ke_m * t < -ke_p * t := by nlinarith
  linarith [exp_strictMono hlt]

-- ============================================================
-- Theorem 6: Metabolite concentration is positive
-- in elimination-rate-limited case
-- (Am < 0, ke_p > ke_m ⇒ e^{-ke_p·t} < e^{-ke_m·t}
--  ⇒ difference < 0, Am < 0 ⇒ product > 0)
-- ============================================================

theorem metabolite_pos_erl (Am ke_p ke_m t : ℝ)
    (hAm : Am < 0) (hkep_gt : ke_p > ke_m) (ht : t > 0) :
    metaboliteFn Am ke_p ke_m t > 0 := by
  unfold metaboliteFn
  apply mul_pos_of_neg_of_neg hAm
  have hlt : -ke_p * t < -ke_m * t := by nlinarith
  linarith [exp_strictMono hlt]

-- ============================================================
-- Theorem 7: Formation-rate-limited → terminal rate = ke_p
-- (ke_m > ke_p → parent elimination is the slower process)
-- ============================================================

theorem frl_terminal_is_parent (ke_p ke_m : ℝ) (h : ke_m > ke_p) :
    metaboliteTerminalRate ke_p ke_m = ke_p := by
  unfold metaboliteTerminalRate
  exact min_eq_left (le_of_lt h)

-- ============================================================
-- Theorem 8: Elimination-rate-limited → terminal rate = ke_m
-- (ke_p > ke_m → metabolite elimination is the slower process)
-- ============================================================

theorem erl_terminal_is_metabolite (ke_p ke_m : ℝ) (h : ke_p > ke_m) :
    metaboliteTerminalRate ke_p ke_m = ke_m := by
  unfold metaboliteTerminalRate
  exact min_eq_right (le_of_lt h)

-- ============================================================
-- Theorem 9: AUC ratio identity
-- AUC_m / AUC_p = fm × (Vp × ke_p) / (Vm × ke_m)
-- ============================================================

theorem auc_ratio_identity (fm Dose Vp Vm ke_p ke_m : ℝ)
    (hVm : Vm ≠ 0) (hke_m : ke_m ≠ 0) (hDose : Dose ≠ 0)
    (_hAUCp : parentAUC Dose Vp ke_p ≠ 0) :
    metaboliteAUC fm Dose Vm ke_m / parentAUC Dose Vp ke_p =
    aucRatio fm (clearance Vp ke_p) (clearance Vm ke_m) := by
  unfold metaboliteAUC parentAUC aucRatio clearance
  field_simp

-- ============================================================
-- Theorem 10: Metabolite AUC is positive for positive parameters
-- ============================================================

theorem metabolite_auc_pos (fm Dose Vm ke_m : ℝ)
    (hfm : fm > 0) (hD : Dose > 0) (hVm : Vm > 0) (hkem : ke_m > 0) :
    metaboliteAUC fm Dose Vm ke_m > 0 := by
  unfold metaboliteAUC
  exact div_pos (by positivity) (mul_pos hVm hkem)

-- ============================================================
-- Theorem 11: Metabolite function is dose-linear
-- ============================================================

theorem metabolite_dose_linear (fm ke_p Dose Vm delta ke_m t c : ℝ) :
    metaboliteFn (metaboliteCoeff fm ke_p (c * Dose) Vm delta) ke_p ke_m t =
    c * metaboliteFn (metaboliteCoeff fm ke_p Dose Vm delta) ke_p ke_m t := by
  unfold metaboliteFn metaboliteCoeff; ring

-- ============================================================
-- Theorem 12: Swapping ke_p ↔ ke_m negates the metabolite function
-- ============================================================

theorem metabolite_swap_negates (Am ke_p ke_m t : ℝ) :
    metaboliteFn Am ke_m ke_p t = -metaboliteFn Am ke_p ke_m t := by
  unfold metaboliteFn; ring
