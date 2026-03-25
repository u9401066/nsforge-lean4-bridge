/-
  TMDDAdvanced.lean — Target-Mediated Drug Disposition: Advanced

  Extends the basic TMDD model (TMDD.lean) with:
  1. **Receptor turnover** — synthesis (ksyn) and degradation (kdeg)
     define the baseline receptor pool: R₀ = ksyn / kdeg
  2. **QSS with turnover** — free receptor Rfree under drug presence
  3. **Nonlinear clearance at low concentrations** — at sub-Kss levels,
     target-mediated clearance dominates creating steep nonlinearity
  4. **Drug-induced receptor suppression** — bound drug internalizes,
     reducing available receptor pool below baseline
  5. **Concentration thresholds** — crossover from nonlinear to linear PK

  Clinical relevance: monoclonal antibodies (mAbs) exhibit TMDD prominently.
  At low doses, rapid clearance via receptor internalization; at high doses,
  receptor saturation leads to dose-proportional (linear) PK.

  Mathematical framework:
    Kss = (koff + kint) / kon   (quasi-steady-state constant)
    R₀  = ksyn / kdeg            (baseline receptor level)
    Rfree(L) = R₀ · Kss / (Kss + L)  (free receptor at QSS with turnover)
    CL_TMDD(L) = kint · Vd · Rfree(L) · L / (Kss + L)
               = kint · Vd · R₀ · Kss · L / (Kss + L)²

  References:
  - Mager DE, Jusko WJ. General pharmacokinetic model for drugs exhibiting
    target-mediated drug disposition. J Pharmacokinet Pharmacodyn. 2001.
  - Gibiansky L, et al. Approximations of the TMDD model. J Pharmacokinet
    Pharmacodyn. 2008.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- Baseline receptor concentration at steady-state turnover.
    R₀ = ksyn / kdeg, where ksyn = synthesis rate, kdeg = degradation rate. -/
noncomputable def baselineReceptor (ksyn kdeg : ℝ) : ℝ :=
  ksyn / kdeg

/-- QSS constant: Kss = (koff + kint) / kon. -/
noncomputable def tmddAdvKss (koff kint kon : ℝ) : ℝ :=
  (koff + kint) / kon

/-- Free receptor concentration under QSS with turnover:
    Rfree(L) = R₀ · Kss / (Kss + L).
    As drug concentration L increases, free receptors decrease. -/
noncomputable def freeReceptor (R₀ L Kss : ℝ) : ℝ :=
  R₀ * Kss / (Kss + L)

/-- Bound receptor-drug complex at QSS with turnover:
    RL(L) = R₀ · L / (Kss + L). -/
noncomputable def boundComplex (R₀ L Kss : ℝ) : ℝ :=
  R₀ * L / (Kss + L)

/-- Total receptor (free + bound) under QSS with turnover:
    Rtot(L) = Rfree(L) + RL(L) = R₀ · (Kss + L) / (Kss + L) = R₀.
    Conservation at QSS with turnover. -/
noncomputable def totalReceptor (R₀ L Kss : ℝ) : ℝ :=
  freeReceptor R₀ L Kss + boundComplex R₀ L Kss

/-- Target-mediated clearance with receptor turnover (per volume):
    CL_tm(L) = kint · R₀ · Kss · L / (Kss + L)²
    This captures the bell-shaped dependence on L. -/
noncomputable def tmddClearanceRate (kint R₀ L Kss : ℝ) : ℝ :=
  kint * R₀ * Kss * L / (Kss + L) ^ 2

/-- Total apparent clearance: linear + target-mediated.
    CL_total(L) = CLlin + kint · R₀ · Kss / (Kss + L)². -/
noncomputable def totalAppClearance (CLlin kint R₀ L Kss : ℝ) : ℝ :=
  CLlin + kint * R₀ * Kss / (Kss + L) ^ 2

/-- Receptor suppression ratio: fraction of baseline receptor remaining free.
    σ(L) = Rfree(L) / R₀ = Kss / (Kss + L). -/
noncomputable def receptorSuppression (L Kss : ℝ) : ℝ :=
  Kss / (Kss + L)

/-- Nonlinear clearance contribution normalized to maximum:
    The fraction of maximal TMDD clearance at concentration L.
    f(L) = 4 · Kss · L / (Kss + L)²  — peaks at L = Kss. -/
noncomputable def nonlinCLFraction (L Kss : ℝ) : ℝ :=
  4 * Kss * L / (Kss + L) ^ 2

-- ============================================================
-- Theorem 1: Baseline receptor is positive when synthesis and
-- degradation rates are positive
-- ============================================================

theorem baselineReceptor_pos (ksyn kdeg : ℝ) (hksyn : ksyn > 0) (hkdeg : kdeg > 0) :
    baselineReceptor ksyn kdeg > 0 := by
  unfold baselineReceptor
  exact div_pos hksyn hkdeg

-- ============================================================
-- Theorem 2: Total receptor at QSS equals baseline R₀
-- (receptor conservation under QSS turnover assumption)
-- ============================================================

theorem totalReceptor_eq_baseline (R₀ L Kss : ℝ) (hKss : Kss > 0) (hL : L ≥ 0) :
    totalReceptor R₀ L Kss = R₀ := by
  unfold totalReceptor freeReceptor boundComplex
  have hne : Kss + L ≠ 0 := ne_of_gt (by linarith)
  field_simp

-- ============================================================
-- Theorem 3: Free receptor decreases with drug concentration
-- (drug suppresses available receptor pool)
-- ============================================================

theorem freeReceptor_decreasing (R₀ L₁ L₂ Kss : ℝ)
    (hR₀ : R₀ > 0) (hKss : Kss > 0) (hL₁ : L₁ ≥ 0) (_hL₂ : L₂ ≥ 0)
    (hlt : L₁ < L₂) :
    freeReceptor R₀ L₂ Kss < freeReceptor R₀ L₁ Kss := by
  unfold freeReceptor
  have hRK : R₀ * Kss > 0 := mul_pos hR₀ hKss
  exact div_lt_div_of_pos_left hRK (by linarith) (by linarith)

-- ============================================================
-- Theorem 4: Free receptor at zero drug equals baseline
-- (no drug → full receptor pool available)
-- ============================================================

theorem freeReceptor_at_zero (R₀ Kss : ℝ) (hKss : Kss > 0) :
    freeReceptor R₀ 0 Kss = R₀ := by
  unfold freeReceptor
  simp
  rw [mul_div_cancel_right₀ R₀ (ne_of_gt hKss)]

-- ============================================================
-- Theorem 5: Free receptor is nonneg for positive parameters
-- ============================================================

theorem freeReceptor_nonneg (R₀ L Kss : ℝ) (hR₀ : R₀ ≥ 0) (hKss : Kss > 0) (hL : L ≥ 0) :
    freeReceptor R₀ L Kss ≥ 0 := by
  unfold freeReceptor
  exact div_nonneg (mul_nonneg hR₀ (le_of_lt hKss)) (by linarith)

-- ============================================================
-- Theorem 6: Receptor suppression ratio is between 0 and 1
-- ============================================================

theorem receptorSuppression_nonneg (L Kss : ℝ) (hKss : Kss > 0) (hL : L ≥ 0) :
    receptorSuppression L Kss ≥ 0 := by
  unfold receptorSuppression
  exact div_nonneg (le_of_lt hKss) (by linarith)

theorem receptorSuppression_le_one (L Kss : ℝ) (hKss : Kss > 0) (hL : L ≥ 0) :
    receptorSuppression L Kss ≤ 1 := by
  unfold receptorSuppression
  rw [div_le_one (by linarith : Kss + L > 0)]
  linarith

-- ============================================================
-- Theorem 7: At L = Kss, half the receptors are suppressed
-- ============================================================

theorem receptorSuppression_half (Kss : ℝ) (hKss : Kss > 0) :
    receptorSuppression Kss Kss = 1 / 2 := by
  unfold receptorSuppression
  have hne : Kss + Kss ≠ 0 := by linarith
  field_simp
  linarith

-- ============================================================
-- Theorem 8: Bound complex increases with drug concentration
-- (monotone in L)
-- ============================================================

theorem boundComplex_monotone (R₀ L₁ L₂ Kss : ℝ)
    (hR₀ : R₀ > 0) (hKss : Kss > 0) (hL₁ : L₁ > 0) (_hL₂ : L₂ > 0)
    (hlt : L₁ < L₂) :
    boundComplex R₀ L₁ Kss < boundComplex R₀ L₂ Kss := by
  unfold boundComplex
  have h1 : Kss + L₁ > 0 := by linarith
  have h2 : Kss + L₂ > 0 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos hR₀ hKss]

-- ============================================================
-- Theorem 9: Bound complex is bounded above by R₀
-- (can't bind more drug than available receptors)
-- ============================================================

theorem boundComplex_le_R₀ (R₀ L Kss : ℝ) (hR₀ : R₀ ≥ 0) (hKss : Kss > 0) (hL : L ≥ 0) :
    boundComplex R₀ L Kss ≤ R₀ := by
  unfold boundComplex
  rw [div_le_iff₀ (by linarith : Kss + L > 0)]
  nlinarith

-- ============================================================
-- Theorem 10: TMDD clearance rate is nonneg
-- ============================================================

theorem tmddClearanceRate_nonneg (kint R₀ L Kss : ℝ)
    (hkint : kint ≥ 0) (hR₀ : R₀ ≥ 0) (hL : L ≥ 0) (hKss : Kss > 0) :
    tmddClearanceRate kint R₀ L Kss ≥ 0 := by
  unfold tmddClearanceRate
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg hkint hR₀) (le_of_lt hKss)) hL
  · exact sq_nonneg _

-- ============================================================
-- Theorem 11: Nonlinear CL fraction peaks at L = Kss
-- (the bell-shaped TMDD clearance: maximum nonlinearity at L = Kss)
-- ============================================================

theorem nonlinCLFraction_at_kss (Kss : ℝ) (hKss : Kss > 0) :
    nonlinCLFraction Kss Kss = 1 := by
  unfold nonlinCLFraction
  have hne : Kss + Kss ≠ 0 := by linarith
  have hne2 : (Kss + Kss) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  field_simp
  ring

-- ============================================================
-- Theorem 12: Nonlinear CL fraction ≤ 1 for all L ≥ 0
-- (AM-GM inequality: 4xy ≤ (x+y)² for nonneg x,y)
-- ============================================================

theorem nonlinCLFraction_le_one (L Kss : ℝ) (hL : L ≥ 0) (hKss : Kss > 0) :
    nonlinCLFraction L Kss ≤ 1 := by
  unfold nonlinCLFraction
  rw [div_le_one (sq_pos_of_pos (by linarith : Kss + L > 0))]
  nlinarith [sq_nonneg (Kss - L)]
