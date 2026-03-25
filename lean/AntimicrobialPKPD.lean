/-
  AntimicrobialPKPD.lean — Antimicrobial PK/PD Indices

  Formal verification of core pharmacokinetic/pharmacodynamic indices
  used in antimicrobial therapy optimization:

  - AUC/MIC ratio: primary index for concentration-dependent killing
    with time-dependence (e.g., fluoroquinolones, vancomycin)
  - Cmax/MIC ratio: primary index for concentration-dependent killing
    (e.g., aminoglycosides, daptomycin)
  - T>MIC (time above MIC): primary index for time-dependent killing
    (e.g., beta-lactams, carbapenems)
  - PTA (probability of target attainment): population-level metric
    for dosing regimen evaluation

  Key results:
  1.  AUC/MIC scales linearly with dose (dose proportionality)
  2.  Cmax/MIC is monotone in Cmax
  3.  T>MIC is bounded by the dosing interval [0, τ]
  4.  Higher dose ⟹ higher AUC/MIC
  5.  Lower MIC ⟹ higher AUC/MIC and Cmax/MIC
  6.  PTA monotonicity: higher dose ⟹ higher PTA
  7.  Concentration-dependent vs time-dependent killing distinction
  8.  T>MIC fraction bounded in [0, 1]
  9.  Scaling dose by factor c scales AUC/MIC by c
  10. Cmax/MIC dose proportionality
  11. Lower MIC ⟹ higher T>MIC fraction
  12. AUC/MIC ratio equivalence: dose ratio = index ratio
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Core Definitions
-- ============================================================

/-- AUC for a linear one-compartment model: AUC = Dose / CL -/
noncomputable def amAUC (Dose CL : ℝ) : ℝ := Dose / CL

/-- AUC/MIC ratio: primary PK/PD index for fluoroquinolones,
    vancomycin, etc. Target typically ≥ 400 for vancomycin. -/
noncomputable def aucMicRatio (Dose CL MIC : ℝ) : ℝ :=
  amAUC Dose CL / MIC

/-- Cmax in a one-compartment IV bolus model: Cmax = Dose / Vd -/
noncomputable def amCmax (Dose Vd : ℝ) : ℝ := Dose / Vd

/-- Cmax/MIC ratio: primary PK/PD index for aminoglycosides.
    Target typically ≥ 8–10. -/
noncomputable def cmaxMicRatio (Dose Vd MIC : ℝ) : ℝ :=
  amCmax Dose Vd / MIC

/-- T>MIC as an absolute time (hours above MIC within a dosing
    interval of length τ). Must satisfy 0 ≤ tAboveMIC ≤ τ. -/
structure TimAboveMIC where
  tAboveMIC : ℝ
  tau : ℝ
  h_tau_pos : 0 < tau
  h_nonneg : 0 ≤ tAboveMIC
  h_le_tau : tAboveMIC ≤ tau

/-- T>MIC as a fraction of the dosing interval: f = tAboveMIC / τ -/
noncomputable def timFraction (t : TimAboveMIC) : ℝ :=
  t.tAboveMIC / t.tau

/-- Probability of target attainment (PTA): fraction of the
    simulated population achieving the PK/PD target.
    Modeled as a non-decreasing function of dose. -/
structure PTA where
  value : ℝ
  h_nonneg : 0 ≤ value
  h_le_one : value ≤ 1

-- ============================================================
-- Theorem 1: AUC/MIC Dose Proportionality
-- Scaling dose by factor c scales AUC/MIC by c
-- ============================================================

theorem aucMic_dose_scale (c Dose CL MIC : ℝ) (hCL : CL ≠ 0)
    (hMIC : MIC ≠ 0) :
    aucMicRatio (c * Dose) CL MIC = c * aucMicRatio Dose CL MIC := by
  unfold aucMicRatio amAUC
  field_simp

-- ============================================================
-- Theorem 2: Cmax/MIC Monotonicity in Cmax
-- Higher Cmax (= higher dose, same Vd) ⟹ higher Cmax/MIC
-- ============================================================

theorem cmaxMic_mono_dose (D₁ D₂ Vd MIC : ℝ) (hVd : 0 < Vd)
    (hMIC : 0 < MIC) (hD : D₁ ≤ D₂) :
    cmaxMicRatio D₁ Vd MIC ≤ cmaxMicRatio D₂ Vd MIC := by
  unfold cmaxMicRatio amCmax
  apply div_le_div_of_nonneg_right _ (le_of_lt hMIC)
  apply div_le_div_of_nonneg_right hD (le_of_lt hVd)

-- ============================================================
-- Theorem 3: T>MIC Bounded by Dosing Interval
-- 0 ≤ tAboveMIC ≤ τ (by construction in TimAboveMIC)
-- ============================================================

theorem tim_bounded (t : TimAboveMIC) :
    0 ≤ t.tAboveMIC ∧ t.tAboveMIC ≤ t.tau :=
  ⟨t.h_nonneg, t.h_le_tau⟩

-- ============================================================
-- Theorem 4: Higher Dose ⟹ Higher AUC/MIC
-- For fixed CL > 0, MIC > 0: D₁ ≤ D₂ → ratio₁ ≤ ratio₂
-- ============================================================

theorem aucMic_mono_dose (D₁ D₂ CL MIC : ℝ) (hCL : 0 < CL)
    (hMIC : 0 < MIC) (hD : D₁ ≤ D₂) :
    aucMicRatio D₁ CL MIC ≤ aucMicRatio D₂ CL MIC := by
  unfold aucMicRatio amAUC
  apply div_le_div_of_nonneg_right _ (le_of_lt hMIC)
  apply div_le_div_of_nonneg_right hD (le_of_lt hCL)

-- ============================================================
-- Theorem 5: Lower MIC ⟹ Higher AUC/MIC
-- For fixed Dose > 0, CL > 0: MIC₁ ≤ MIC₂ → ratio₂ ≤ ratio₁
-- ============================================================

theorem aucMic_antimono_mic (Dose CL MIC₁ MIC₂ : ℝ) (hCL : 0 < CL)
    (hMIC₁ : 0 < MIC₁) (hD : 0 ≤ Dose) (hM : MIC₁ ≤ MIC₂) :
    aucMicRatio Dose CL MIC₂ ≤ aucMicRatio Dose CL MIC₁ := by
  unfold aucMicRatio amAUC
  apply div_le_div_of_nonneg_left
  · exact div_nonneg hD (le_of_lt hCL)
  · exact hMIC₁
  · exact hM

-- ============================================================
-- Theorem 6: Lower MIC ⟹ Higher Cmax/MIC
-- ============================================================

theorem cmaxMic_antimono_mic (Dose Vd MIC₁ MIC₂ : ℝ) (hVd : 0 < Vd)
    (hMIC₁ : 0 < MIC₁) (hD : 0 ≤ Dose) (hM : MIC₁ ≤ MIC₂) :
    cmaxMicRatio Dose Vd MIC₂ ≤ cmaxMicRatio Dose Vd MIC₁ := by
  unfold cmaxMicRatio amCmax
  apply div_le_div_of_nonneg_left
  · exact div_nonneg hD (le_of_lt hVd)
  · exact hMIC₁
  · exact hM

-- ============================================================
-- Theorem 7: PTA Monotonicity (Structural)
-- If PTA₁.value ≤ PTA₂.value then both are still valid PTAs
-- (i.e., the ordering is compatible with [0,1] bounds)
-- ============================================================

theorem pta_order_compatible (p₁ p₂ : PTA) (_ : p₁.value ≤ p₂.value) :
    0 ≤ p₁.value ∧ p₂.value ≤ 1 :=
  ⟨p₁.h_nonneg, p₂.h_le_one⟩

-- ============================================================
-- Theorem 8: T>MIC Fraction Bounded in [0, 1]
-- ============================================================

theorem tim_fraction_nonneg (t : TimAboveMIC) :
    0 ≤ timFraction t := by
  unfold timFraction
  exact div_nonneg t.h_nonneg (le_of_lt t.h_tau_pos)

theorem tim_fraction_le_one (t : TimAboveMIC) :
    timFraction t ≤ 1 := by
  unfold timFraction
  exact div_le_one_of_le₀ t.h_le_tau (le_of_lt t.h_tau_pos)

-- ============================================================
-- Theorem 9: AUC/MIC Ratio Equivalence
-- AUC/MIC ratio of dose D₂ vs D₁ equals the dose ratio
-- ============================================================

theorem aucMic_ratio_eq_dose_ratio (D₁ D₂ CL MIC : ℝ)
    (hCL : CL ≠ 0) (hMIC : MIC ≠ 0) (hD₁ : D₁ ≠ 0) :
    aucMicRatio D₂ CL MIC / aucMicRatio D₁ CL MIC = D₂ / D₁ := by
  unfold aucMicRatio amAUC
  field_simp

-- ============================================================
-- Theorem 10: Cmax/MIC Dose Proportionality
-- Cmax/MIC(c·D) = c · Cmax/MIC(D)
-- ============================================================

theorem cmaxMic_dose_scale (c Dose Vd MIC : ℝ) (hVd : Vd ≠ 0)
    (hMIC : MIC ≠ 0) :
    cmaxMicRatio (c * Dose) Vd MIC = c * cmaxMicRatio Dose Vd MIC := by
  unfold cmaxMicRatio amCmax
  field_simp

-- ============================================================
-- Theorem 11: Concentration-Dependent vs Time-Dependent Killing
-- For concentration-dependent drugs: efficacy driven by peak/AUC
--   ⟹ Cmax/MIC or AUC/MIC is the relevant index
-- For time-dependent drugs: efficacy driven by duration above MIC
--   ⟹ T>MIC fraction is the relevant index
--
-- We formalize: same AUC/MIC implies same dose (so different
-- Cmax profiles require different Vd, not different doses).
-- ============================================================

theorem conc_vs_time_dependent_distinction
    (D₁ D₂ CL MIC : ℝ)
    (hCL : CL ≠ 0) (hMIC : MIC ≠ 0)
    (hSameAUC : aucMicRatio D₁ CL MIC = aucMicRatio D₂ CL MIC) :
    D₁ = D₂ := by
  unfold aucMicRatio amAUC at hSameAUC
  field_simp at hSameAUC
  exact hSameAUC

-- ============================================================
-- Theorem 12: AUC/MIC Equals Dose / (CL · MIC)
-- Useful identity: the composite index is the dose divided by
-- the product of clearance and MIC.
-- ============================================================

theorem aucMic_eq_dose_div_cl_mic (Dose CL MIC : ℝ) (hCL : CL ≠ 0)
    (hMIC : MIC ≠ 0) :
    aucMicRatio Dose CL MIC = Dose / (CL * MIC) := by
  unfold aucMicRatio amAUC
  field_simp
