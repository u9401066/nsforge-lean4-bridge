/-
  CYPInhibition.lean — Drug Interaction: CYP Enzyme Inhibition

  Formalizes the pharmacokinetic consequences of cytochrome P450
  (CYP) enzyme inhibition on drug metabolism.

  Key concepts:
  - Competitive inhibition: increases apparent Km, Vmax unchanged
  - Noncompetitive inhibition: decreases apparent Vmax, Km unchanged
  - Mechanism-based (irreversible) inhibition: enzyme destruction,
    recovery governed by de novo synthesis rate (kdeg)
  - Fold-change AUC = 1 + Iu/Ki for competitive inhibition
  - Strong inhibitor classification: Iu/Ki > 5

  Clinical relevance:
  - CYP3A4 metabolizes ~50% of drugs; inhibition causes major DDIs
  - Ketoconazole (competitive, CYP3A4): Ki ~ 0.015 μM
  - Erythromycin (mechanism-based, CYP3A4): Kinact/Ki ~ 28 mL/(μmol·min)
  - FDA classifies inhibitors as strong (≥5-fold), moderate (2-5), weak (1.25-2)

  References:
  - FDA Guidance: Clinical DDI Studies (2020)
  - Rowland & Tozer, Clinical Pharmacokinetics (5th ed.), Ch. 17
  - Lin & Lu, Pharmacol Rev 1998;50:629-673
-/
import Mathlib

-- ============================================================
-- Section 1: Michaelis-Menten and Inhibited Enzyme Kinetics
-- ============================================================

/-- Michaelis-Menten reaction rate: v = Vmax × S / (Km + S) -/
noncomputable def mmRate (Vmax S Km : ℝ) : ℝ :=
  Vmax * S / (Km + S)

/-- Apparent Km under competitive inhibition: Km_app = Km × (1 + Iu / Ki)
    The inhibitor competes for the active site, effectively increasing Km. -/
noncomputable def competitiveKmApp (Km Iu Ki : ℝ) : ℝ :=
  Km * (1 + Iu / Ki)

/-- Rate under competitive inhibition: Vmax unchanged, Km increased.
    v_comp = Vmax × S / (Km × (1 + Iu/Ki) + S) -/
noncomputable def competitiveRate (Vmax S Km Iu Ki : ℝ) : ℝ :=
  mmRate Vmax S (competitiveKmApp Km Iu Ki)

/-- Apparent Vmax under noncompetitive inhibition: Vmax_app = Vmax / (1 + Iu / Ki)
    The inhibitor binds away from the active site, reducing catalytic capacity. -/
noncomputable def noncompetitiveVmaxApp (Vmax Iu Ki : ℝ) : ℝ :=
  Vmax / (1 + Iu / Ki)

/-- Rate under noncompetitive inhibition: Vmax reduced, Km unchanged.
    v_noncomp = (Vmax / (1 + Iu/Ki)) × S / (Km + S) -/
noncomputable def noncompetitiveRate (Vmax S Km Iu Ki : ℝ) : ℝ :=
  mmRate (noncompetitiveVmaxApp Vmax Iu Ki) S Km

/-- Fold-change in AUC for competitive CYP inhibition.
    AUC_ratio = 1 + Iu / Ki, where Iu = unbound inhibitor concentration. -/
noncomputable def foldChangeAUC (Iu Ki : ℝ) : ℝ :=
  1 + Iu / Ki

/-- Fractional enzyme activity remaining under mechanism-based inhibition
    at steady state: fraction = kdeg / (kdeg + Kinact × Iu / (Ki + Iu))
    where kdeg = endogenous enzyme degradation rate constant. -/
noncomputable def mbiEnzymeActivity (kdeg Kinact Iu Ki : ℝ) : ℝ :=
  kdeg / (kdeg + Kinact * Iu / (Ki + Iu))

/-- AUC ratio for mechanism-based inhibition:
    AUC_ratio = 1 / (enzyme activity fraction) -/
noncomputable def mbiAUCRatio (kdeg Kinact Iu Ki : ℝ) : ℝ :=
  1 / mbiEnzymeActivity kdeg Kinact Iu Ki

-- ============================================================
-- Theorem 1: No inhibitor → fold-change AUC = 1
-- ============================================================

/-- Without inhibitor (Iu = 0), fold-change AUC is 1 — no interaction. -/
theorem foldChange_no_inhibitor (Ki : ℝ) (_hKi : Ki ≠ 0) :
    foldChangeAUC 0 Ki = 1 := by
  unfold foldChangeAUC
  simp

-- ============================================================
-- Theorem 2: Fold-change AUC > 1 with inhibitor present
-- ============================================================

/-- Any positive unbound inhibitor concentration increases AUC. -/
theorem foldChange_gt_one (Iu Ki : ℝ) (hIu : Iu > 0) (hKi : Ki > 0) :
    foldChangeAUC Iu Ki > 1 := by
  unfold foldChangeAUC
  linarith [div_pos hIu hKi]

-- ============================================================
-- Theorem 3: Higher inhibitor concentration → greater fold-change
-- ============================================================

/-- Fold-change AUC is strictly monotone increasing in Iu. -/
theorem foldChange_monotone (Iu₁ Iu₂ Ki : ℝ) (hKi : Ki > 0) (hlt : Iu₁ < Iu₂) :
    foldChangeAUC Iu₁ Ki < foldChangeAUC Iu₂ Ki := by
  unfold foldChangeAUC
  linarith [div_lt_div_of_pos_right hlt hKi]

-- ============================================================
-- Theorem 4: Competitive inhibition increases apparent Km
-- ============================================================

/-- With positive inhibitor, apparent Km exceeds true Km.
    Clinical: substrate needs higher concentration to reach half-Vmax. -/
theorem competitive_Km_increases (Km Iu Ki : ℝ) (hKm : Km > 0)
    (hIu : Iu > 0) (hKi : Ki > 0) :
    competitiveKmApp Km Iu Ki > Km := by
  unfold competitiveKmApp
  have hRatio : Iu / Ki > 0 := div_pos hIu hKi
  nlinarith

-- ============================================================
-- Theorem 5: Competitive inhibition preserves Vmax
--   (structural: competitiveRate uses original Vmax)
-- ============================================================

/-- Competitive inhibition does not alter Vmax — only Km changes.
    This is structural: competitiveRate's Vmax argument is unchanged. -/
theorem competitive_preserves_Vmax (Vmax S Km Iu Ki : ℝ)
    (_hKm : Km > 0) (_hIu : Iu ≥ 0) (_hKi : Ki > 0) (_hS : S > 0) :
    competitiveRate Vmax S Km Iu Ki =
      Vmax * S / (competitiveKmApp Km Iu Ki + S) := by
  unfold competitiveRate mmRate
  ring

-- ============================================================
-- Theorem 6: Noncompetitive inhibition reduces apparent Vmax
-- ============================================================

/-- With positive inhibitor, apparent Vmax is less than true Vmax.
    Clinical: the enzyme's maximal capacity is reduced. -/
theorem noncompetitive_Vmax_decreases (Vmax Iu Ki : ℝ)
    (hVmax : Vmax > 0) (hIu : Iu > 0) (hKi : Ki > 0) :
    noncompetitiveVmaxApp Vmax Iu Ki < Vmax := by
  unfold noncompetitiveVmaxApp
  have hRatio : Iu / Ki > 0 := div_pos hIu hKi
  have hDenom : 1 + Iu / Ki > 1 := by linarith
  have hDenom_pos : 1 + Iu / Ki > 0 := by linarith
  rw [div_lt_iff₀ hDenom_pos]
  nlinarith

-- ============================================================
-- Theorem 7: Noncompetitive inhibition preserves Km
-- ============================================================

/-- Noncompetitive inhibition does not change Km.
    This is structural: the Km argument passes through unchanged. -/
theorem noncompetitive_preserves_Km (Vmax S Km Iu Ki : ℝ) :
    noncompetitiveRate Vmax S Km Iu Ki =
      noncompetitiveVmaxApp Vmax Iu Ki * S / (Km + S) := by
  unfold noncompetitiveRate mmRate
  ring

-- ============================================================
-- Theorem 8: Competitive vs noncompetitive Km comparison
-- ============================================================

/-- At same Iu/Ki, competitive inhibition has higher apparent Km
    than noncompetitive (which leaves Km unchanged).
    This is why competitive inhibition is "overcome" by high substrate. -/
theorem competitive_higher_Km_than_noncompetitive (Km Iu Ki : ℝ)
    (hKm : Km > 0) (hIu : Iu > 0) (hKi : Ki > 0) :
    competitiveKmApp Km Iu Ki > Km := by
  exact competitive_Km_increases Km Iu Ki hKm hIu hKi

-- ============================================================
-- Theorem 9: Fold-change AUC = 2 when Iu = Ki
-- ============================================================

/-- When Iu equals Ki, AUC exactly doubles.
    Clinical benchmark: [I]u = Ki is the threshold for 2-fold interaction. -/
theorem foldChange_at_Ki (Ki : ℝ) (hKi : Ki > 0) :
    foldChangeAUC Ki Ki = 2 := by
  unfold foldChangeAUC
  rw [div_self (ne_of_gt hKi)]
  norm_num

-- ============================================================
-- Theorem 10: Strong inhibitor classification (Iu/Ki > 5 → AUC > 6)
-- ============================================================

/-- If Iu/Ki > 5, fold-change AUC exceeds 6.
    FDA classification: strong inhibitor causes ≥5-fold AUC increase.
    (Fold-change = 1 + Iu/Ki > 1 + 5 = 6.) -/
theorem strong_inhibitor_auc (Iu Ki : ℝ) (_hKi : Ki > 0)
    (hStrong : Iu / Ki > 5) :
    foldChangeAUC Iu Ki > 6 := by
  unfold foldChangeAUC
  linarith

-- ============================================================
-- Theorem 11: MBI — no inhibitor → full enzyme activity
-- ============================================================

/-- Without inhibitor, mechanism-based enzyme activity fraction = 1. -/
theorem mbi_no_inhibitor_full_activity (kdeg Kinact Ki : ℝ)
    (hkdeg : kdeg > 0) (_hKi : Ki > 0) :
    mbiEnzymeActivity kdeg Kinact 0 Ki = 1 := by
  unfold mbiEnzymeActivity
  simp [ne_of_gt hkdeg]

-- ============================================================
-- Theorem 12: MBI enzyme recovery depends on kdeg
--   Higher kdeg → more enzyme activity remaining (faster recovery)
-- ============================================================

/-- Higher kdeg (faster enzyme turnover) preserves more enzyme activity
    under mechanism-based inhibition. Clinical: CYP3A4 (high kdeg)
    recovers faster than CYP2D6 (low kdeg). -/
theorem mbi_higher_kdeg_more_activity (kdeg₁ kdeg₂ Kinact Iu Ki : ℝ)
    (hkdeg₁ : kdeg₁ > 0) (_hkdeg₂ : kdeg₂ > 0)
    (hKinact : Kinact > 0) (hIu : Iu > 0) (hKi : Ki > 0)
    (hlt : kdeg₁ < kdeg₂) :
    mbiEnzymeActivity kdeg₁ Kinact Iu Ki < mbiEnzymeActivity kdeg₂ Kinact Iu Ki := by
  unfold mbiEnzymeActivity
  -- Let r = Kinact * Iu / (Ki + Iu) > 0
  have hKiIu : Ki + Iu > 0 := by linarith
  have hr : Kinact * Iu / (Ki + Iu) > 0 := div_pos (mul_pos hKinact hIu) hKiIu
  set r := Kinact * Iu / (Ki + Iu) with hr_def
  -- Need: kdeg₁ / (kdeg₁ + r) < kdeg₂ / (kdeg₂ + r)
  have h1 : kdeg₁ + r > 0 := by linarith
  have h2 : kdeg₂ + r > 0 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  -- kdeg₁ * (kdeg₂ + r) < kdeg₂ * (kdeg₁ + r)
  nlinarith
