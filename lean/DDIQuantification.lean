/-
  DDIQuantification.lean — Drug-Drug Interaction Quantification

  Formalizes the quantitative prediction of pharmacokinetic drug-drug
  interactions (DDIs) via enzyme inhibition and induction models.

  Key concepts:
  - AUC ratio as the primary DDI metric
  - Competitive (reversible) inhibition: AUC_ratio = 1 + [I]/Ki
  - Mechanism-based (irreversible) inhibition: AUC_ratio = 1 + Kinact·[I]/(Kdeg·(Ki + [I]))
  - Fraction metabolized (fm) and its role in DDI magnitude
  - Enzyme induction and net effect equations

  Clinical relevance:
  - FDA/EMA DDI guidance uses these equations for in vitro → in vivo extrapolation
  - AUC ratio ≥ 5 = strong inhibitor, 2-5 = moderate, 1.25-2 = weak
  - Ki (inhibition constant) determines potency of reversible inhibitors
  - Kinact/Ki ratio determines potency of mechanism-based inhibitors
  - fm determines victim drug sensitivity to metabolic DDIs

  References:
  - FDA Guidance: In Vitro Drug Interaction Studies (2020)
  - Rowland & Matin, Clinical Pharmacokinetics (6th ed.)
  - Obach et al. J Pharmacol Exp Ther 2006;316:336-348
-/
import Mathlib

-- ============================================================
-- Definitions
-- ============================================================

/-- AUC ratio for competitive (reversible) inhibition.
    AUC_ratio = 1 + [I] / Ki
    where [I] = inhibitor concentration, Ki = inhibition constant. -/
noncomputable def aucRatioCompetitive (I Ki : ℝ) : ℝ :=
  1 + I / Ki

/-- AUC ratio for mechanism-based (irreversible) inhibition.
    AUC_ratio = 1 + Kinact × [I] / (Kdeg × (Ki + [I]))
    where Kinact = max inactivation rate, Kdeg = enzyme degradation rate. -/
noncomputable def aucRatioMBI (Kinact I Kdeg Ki : ℝ) : ℝ :=
  1 + Kinact * I / (Kdeg * (Ki + I))

/-- AUC ratio incorporating fraction metabolized (fm).
    AUC_ratio = 1 / (fm / R + (1 - fm))
    where R = fold-change in enzyme activity (R = 1 + [I]/Ki for competitive). -/
noncomputable def aucRatioFm (fm R : ℝ) : ℝ :=
  1 / (fm / R + (1 - fm))

/-- Net effect ratio combining inhibition and induction on the same enzyme.
    R_net = 1 / (A_inh × (1 + d × Emax × [I]_u / (EC50 + [I]_u)))
    Simplified: R_net = R_inh × R_ind
    We model: net = inhibitionFactor × inductionFactor -/
noncomputable def netEffectRatio (R_inh R_ind : ℝ) : ℝ :=
  R_inh * R_ind

/-- Cheng-Prusoff equation: Ki = IC50 / (1 + [S] / Km)
    Relates experimentally measured IC50 to true Ki. -/
noncomputable def chengPrusoff (IC50 S Km : ℝ) : ℝ :=
  IC50 / (1 + S / Km)

/-- MBI efficiency ratio: Kinact / Ki (analogous to catalytic efficiency).
    Higher ratio = more potent mechanism-based inhibitor. -/
noncomputable def mbiEfficiency (Kinact Ki : ℝ) : ℝ :=
  Kinact / Ki

-- ============================================================
-- Theorem 1: No inhibitor → AUC ratio = 1 (competitive)
-- ============================================================

/-- Without inhibitor ([I] = 0), AUC ratio is 1 (no interaction). -/
theorem competitive_no_inhibitor (Ki : ℝ) (_hKi : Ki ≠ 0) :
    aucRatioCompetitive 0 Ki = 1 := by
  unfold aucRatioCompetitive
  simp

-- ============================================================
-- Theorem 2: Competitive AUC ratio > 1 with inhibitor present
-- ============================================================

/-- With a positive inhibitor concentration, AUC ratio exceeds 1. -/
theorem competitive_increases_auc (I Ki : ℝ) (hI : I > 0) (hKi : Ki > 0) :
    aucRatioCompetitive I Ki > 1 := by
  unfold aucRatioCompetitive
  linarith [div_pos hI hKi]

-- ============================================================
-- Theorem 3: Higher [I] → higher AUC ratio (competitive monotonicity)
-- ============================================================

/-- Increasing inhibitor concentration increases the AUC ratio. -/
theorem competitive_monotone (I₁ I₂ Ki : ℝ) (hKi : Ki > 0) (hlt : I₁ < I₂) :
    aucRatioCompetitive I₁ Ki < aucRatioCompetitive I₂ Ki := by
  unfold aucRatioCompetitive
  have : I₁ / Ki < I₂ / Ki := div_lt_div_of_pos_right hlt hKi
  linarith

-- ============================================================
-- Theorem 4: Higher Ki → lower AUC ratio (weaker inhibitor)
-- ============================================================

/-- A larger Ki (weaker inhibitor) produces a smaller AUC ratio.
    Clinical: high Ki means more inhibitor needed for same effect. -/
theorem higher_Ki_lower_auc (I Ki₁ Ki₂ : ℝ) (hI : I > 0)
    (hKi₁ : Ki₁ > 0) (hKi₂ : Ki₂ > 0) (hlt : Ki₁ < Ki₂) :
    aucRatioCompetitive I Ki₂ < aucRatioCompetitive I Ki₁ := by
  unfold aucRatioCompetitive
  have h1 : I / Ki₂ < I / Ki₁ := by
    rw [div_lt_div_iff₀ hKi₂ hKi₁]
    nlinarith
  linarith

-- ============================================================
-- Theorem 5: No inhibitor → MBI AUC ratio = 1
-- ============================================================

/-- Without inhibitor, MBI AUC ratio is also 1. -/
theorem mbi_no_inhibitor (Kinact Kdeg Ki : ℝ)
    (_hKdeg : Kdeg > 0) (_hKi : Ki > 0) :
    aucRatioMBI Kinact 0 Kdeg Ki = 1 := by
  unfold aucRatioMBI
  simp

-- ============================================================
-- Theorem 6: MBI AUC ratio > 1 with inhibitor present
-- ============================================================

/-- Mechanism-based inhibition always increases AUC. -/
theorem mbi_increases_auc (Kinact I Kdeg Ki : ℝ)
    (hKinact : Kinact > 0) (hI : I > 0) (hKdeg : Kdeg > 0) (hKi : Ki > 0) :
    aucRatioMBI Kinact I Kdeg Ki > 1 := by
  unfold aucRatioMBI
  have hKiI : Ki + I > 0 := by linarith
  have hdenom : Kdeg * (Ki + I) > 0 := mul_pos hKdeg hKiI
  have hnum : Kinact * I > 0 := mul_pos hKinact hI
  linarith [div_pos hnum hdenom]

-- ============================================================
-- Theorem 7: MBI AUC ratio bounded by 1 + Kinact/Kdeg
-- ============================================================

/-- The MBI AUC ratio has an upper bound at saturating [I].
    As [I] → ∞, AUC_ratio → 1 + Kinact/Kdeg.
    Clinical: even at infinite [I], there is a maximum DDI magnitude. -/
theorem mbi_upper_bound (Kinact I Kdeg Ki : ℝ)
    (hKinact : Kinact > 0) (hI : I > 0) (hKdeg : Kdeg > 0) (hKi : Ki > 0) :
    aucRatioMBI Kinact I Kdeg Ki ≤ 1 + Kinact / Kdeg := by
  unfold aucRatioMBI
  have hKiI : Ki + I > 0 := by linarith
  have hdenom : Kdeg * (Ki + I) > 0 := mul_pos hKdeg hKiI
  -- Need: Kinact * I / (Kdeg * (Ki + I)) ≤ Kinact / Kdeg
  suffices h : Kinact * I / (Kdeg * (Ki + I)) ≤ Kinact / Kdeg by linarith
  rw [div_le_div_iff₀ hdenom hKdeg]
  -- Kinact * I * Kdeg ≤ Kinact * (Kdeg * (Ki + I))
  nlinarith [mul_pos hKinact hKi]

-- ============================================================
-- Theorem 8: Competitive AUC ratio doubles when [I] = Ki
-- ============================================================

/-- At [I] = Ki, the AUC ratio is exactly 2.
    This is a fundamental benchmark: 2-fold increase at [I] = Ki. -/
theorem competitive_at_Ki (Ki : ℝ) (hKi : Ki > 0) :
    aucRatioCompetitive Ki Ki = 2 := by
  unfold aucRatioCompetitive
  rw [div_self (ne_of_gt hKi)]
  norm_num

-- ============================================================
-- Theorem 9: Cheng-Prusoff: Ki ≤ IC50 (Ki is always ≤ IC50)
-- ============================================================

/-- Ki is always less than or equal to IC50 (since 1 + [S]/Km ≥ 1). -/
theorem ki_le_ic50 (IC50 S Km : ℝ) (hIC50 : IC50 > 0)
    (hS : S ≥ 0) (hKm : Km > 0) :
    chengPrusoff IC50 S Km ≤ IC50 := by
  unfold chengPrusoff
  have hSKm : S / Km ≥ 0 := div_nonneg hS (le_of_lt hKm)
  have hdenom : 1 + S / Km ≥ 1 := by linarith
  have hdenom_pos : 1 + S / Km > 0 := by linarith
  rw [div_le_iff₀ hdenom_pos]
  nlinarith

-- ============================================================
-- Theorem 10: Cheng-Prusoff: no substrate → Ki = IC50
-- ============================================================

/-- Without competing substrate ([S] = 0), Ki equals IC50. -/
theorem ki_eq_ic50_no_substrate (IC50 Km : ℝ) (_hKm : Km ≠ 0) :
    chengPrusoff IC50 0 Km = IC50 := by
  unfold chengPrusoff
  simp

-- ============================================================
-- Theorem 11: Doubling [I] less-than-doubles the AUC ratio change (competitive)
-- ============================================================

/-- For competitive inhibition, AUC ratio is linear in [I]/Ki,
    so doubling [I] exactly doubles the incremental AUC change. -/
theorem competitive_linear_increment (I Ki : ℝ) (hKi : Ki > 0) :
    aucRatioCompetitive (2 * I) Ki - 1 = 2 * (aucRatioCompetitive I Ki - 1) := by
  unfold aucRatioCompetitive
  field_simp
  ring

-- ============================================================
-- Theorem 12: MBI efficiency determines low-[I] potency
-- ============================================================

/-- At low [I] (I ≪ Ki), MBI AUC ratio ≈ 1 + (Kinact/Ki) × [I]/Kdeg.
    We prove the exact relationship: the MBI formula can be rewritten
    using efficiency ratio. Specifically:
    aucRatioMBI Kinact I Kdeg Ki = 1 + (Kinact/Ki) × I / (Kdeg × (1 + I/Ki)) -/
theorem mbi_efficiency_form (Kinact I Kdeg Ki : ℝ)
    (hKi : Ki > 0) (hKdeg : Kdeg > 0) (hI : I ≥ 0) :
    aucRatioMBI Kinact I Kdeg Ki =
      1 + mbiEfficiency Kinact Ki * I / (Kdeg * (1 + I / Ki)) := by
  unfold aucRatioMBI mbiEfficiency
  have hKi_ne : Ki ≠ 0 := ne_of_gt hKi
  have hKiI_pos : Ki + I > 0 := by linarith
  have hKiI_ne : Ki + I ≠ 0 := ne_of_gt hKiI_pos
  have h1IKi_pos : 1 + I / Ki > 0 := by positivity
  have h1IKi_ne : 1 + I / Ki ≠ 0 := ne_of_gt h1IKi_pos
  have hKdeg_ne : Kdeg ≠ 0 := ne_of_gt hKdeg
  -- Both sides equal 1 + Kinact * I / (Kdeg * (Ki + I))
  -- RHS: Kinact / Ki * I / (Kdeg * (1 + I / Ki))
  -- = Kinact * I / (Ki * Kdeg * (1 + I / Ki))
  -- = Kinact * I / (Ki * Kdeg * ((Ki + I) / Ki))
  -- = Kinact * I / (Kdeg * (Ki + I))
  congr 1
  field_simp
