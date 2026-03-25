/-
  Experiment 072: Volume of Distribution Relationships

  Formalizes steady-state volume of distribution (Vss) and related concepts:
  - Vss = Vc + Σ(Vt_i × fu/fut_i)  (multi-tissue distribution)
  - Vss ≥ Vc  (distribution volume is at least the central compartment)
  - fu↑ → Vss↑  (decreased protein binding increases distribution)
  - Vd_area = CL × MRT  (from AUC relationship)
  - Positivity, monotonicity, sensitivity to tissue binding

  Pure mathematical relations — no clinical judgment.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Steady-state volume of distribution for a single tissue compartment:
    Vss = Vc + Vt × (fu / fut) -/
noncomputable def vss_single (Vc Vt fu fut : ℝ) : ℝ :=
  Vc + Vt * (fu / fut)

/-- Steady-state volume of distribution for two tissue compartments:
    Vss = Vc + Vt₁ × (fu / fut₁) + Vt₂ × (fu / fut₂) -/
noncomputable def vss_two (Vc Vt₁ fut₁ Vt₂ fut₂ fu : ℝ) : ℝ :=
  Vc + Vt₁ * (fu / fut₁) + Vt₂ * (fu / fut₂)

/-- Volume of distribution from AUC relationship:
    Vd_area = CL × MRT -/
noncomputable def vd_area (CL MRT : ℝ) : ℝ :=
  CL * MRT

/-- Tissue distribution term: Vt × fu / fut -/
noncomputable def tissueTerm (Vt fu fut : ℝ) : ℝ :=
  Vt * (fu / fut)

/-- Fraction unbound in plasma: fu = Cu / Ctotal -/
noncomputable def fractionUnbound (cu ctotal : ℝ) : ℝ :=
  cu / ctotal

-- ============================================================
-- Theorem 1: Vss ≥ Vc (distribution volume is at least central compartment)
-- ============================================================

theorem vss_ge_vc (Vc Vt fu fut : ℝ)
    (hVt : Vt ≥ 0) (hfu : fu ≥ 0) (hfut : fut > 0) :
    vss_single Vc Vt fu fut ≥ Vc := by
  unfold vss_single
  have h1 : fu / fut ≥ 0 := div_nonneg hfu (le_of_lt hfut)
  have h2 : Vt * (fu / fut) ≥ 0 := mul_nonneg hVt h1
  linarith

-- ============================================================
-- Theorem 2: Vss is positive when Vc is positive and tissue term is non-negative
-- ============================================================

theorem vss_pos (Vc Vt fu fut : ℝ)
    (hVc : Vc > 0) (hVt : Vt ≥ 0) (hfu : fu ≥ 0) (hfut : fut > 0) :
    vss_single Vc Vt fu fut > 0 := by
  unfold vss_single
  have h1 : fu / fut ≥ 0 := div_nonneg hfu (le_of_lt hfut)
  have h2 : Vt * (fu / fut) ≥ 0 := mul_nonneg hVt h1
  linarith

-- ============================================================
-- Theorem 3: Higher fu → higher Vss (decreased protein binding increases distribution)
-- ============================================================

theorem vss_mono_fu (Vc Vt fu₁ fu₂ fut : ℝ)
    (hVt : Vt > 0) (hfut : fut > 0) (hfu : fu₁ < fu₂) :
    vss_single Vc Vt fu₁ fut < vss_single Vc Vt fu₂ fut := by
  unfold vss_single
  have h1 : fu₁ / fut < fu₂ / fut := div_lt_div_of_pos_right hfu hfut
  nlinarith

-- ============================================================
-- Theorem 4: Higher fut → lower Vss (stronger tissue binding reduces Vss)
-- ============================================================

theorem vss_antimono_fut (Vc Vt fu fut₁ fut₂ : ℝ)
    (hVt : Vt > 0) (hfu : fu > 0) (hfut₁ : fut₁ > 0) (hfut₂ : fut₂ > fut₁) :
    vss_single Vc Vt fu fut₂ < vss_single Vc Vt fu fut₁ := by
  unfold vss_single
  have h1 : fu / fut₂ < fu / fut₁ := by
    exact div_lt_div_of_pos_left hfu (by linarith) hfut₂
  nlinarith

-- ============================================================
-- Theorem 5: When fu = fut, Vss = Vc + Vt (no net binding effect)
-- ============================================================

theorem vss_eq_when_fu_eq_fut (Vc Vt f : ℝ) (hf : f > 0) :
    vss_single Vc Vt f f = Vc + Vt := by
  unfold vss_single
  rw [div_self (ne_of_gt hf)]
  ring

-- ============================================================
-- Theorem 6: Vd_area is positive for positive CL and MRT
-- ============================================================

theorem vd_area_pos (CL MRT : ℝ) (hCL : CL > 0) (hMRT : MRT > 0) :
    vd_area CL MRT > 0 := by
  unfold vd_area
  exact mul_pos hCL hMRT

-- ============================================================
-- Theorem 7: Higher CL → higher Vd_area (at constant MRT)
-- ============================================================

theorem vd_area_mono_cl (CL₁ CL₂ MRT : ℝ) (hMRT : MRT > 0) (hCL : CL₁ < CL₂) :
    vd_area CL₁ MRT < vd_area CL₂ MRT := by
  unfold vd_area
  exact mul_lt_mul_of_pos_right hCL hMRT

-- ============================================================
-- Theorem 8: Two-tissue Vss ≥ single-tissue Vss (adding tissue increases Vss)
-- ============================================================

theorem vss_two_ge_single (Vc Vt₁ fut₁ Vt₂ fut₂ fu : ℝ)
    (hVt₂ : Vt₂ ≥ 0) (hfu : fu ≥ 0) (hfut₂ : fut₂ > 0) :
    vss_two Vc Vt₁ fut₁ Vt₂ fut₂ fu ≥ vss_single Vc Vt₁ fu fut₁ := by
  unfold vss_two vss_single
  have h1 : fu / fut₂ ≥ 0 := div_nonneg hfu (le_of_lt hfut₂)
  have h2 : Vt₂ * (fu / fut₂) ≥ 0 := mul_nonneg hVt₂ h1
  linarith

-- ============================================================
-- Theorem 9: Tissue term is non-negative for positive inputs
-- ============================================================

theorem tissueTerm_nonneg (Vt fu fut : ℝ)
    (hVt : Vt ≥ 0) (hfu : fu ≥ 0) (hfut : fut > 0) :
    tissueTerm Vt fu fut ≥ 0 := by
  unfold tissueTerm
  exact mul_nonneg hVt (div_nonneg hfu (le_of_lt hfut))

-- ============================================================
-- Theorem 10: Tissue term monotone in Vt (larger tissue → more distribution)
-- ============================================================

theorem tissueTerm_mono_vt (Vt₁ Vt₂ fu fut : ℝ)
    (hfu : fu > 0) (hfut : fut > 0) (hVt : Vt₁ < Vt₂) :
    tissueTerm Vt₁ fu fut < tissueTerm Vt₂ fu fut := by
  unfold tissueTerm
  have h1 : fu / fut > 0 := div_pos hfu hfut
  exact mul_lt_mul_of_pos_right hVt h1

-- ============================================================
-- Theorem 11: Fraction unbound is in (0, 1] when Cu ≤ Ctotal
-- ============================================================

theorem fraction_unbound_le_one (cu ctotal : ℝ)
    (hcu : 0 < cu) (hle : cu ≤ ctotal) :
    fractionUnbound cu ctotal ≤ 1 := by
  unfold fractionUnbound
  have hct : (0 : ℝ) < ctotal := by linarith
  rw [div_le_iff₀ hct]
  linarith

-- ============================================================
-- Theorem 12: Scaling Vd_area — doubling CL and halving MRT preserves Vd
-- ============================================================

theorem vd_area_cl_mrt_tradeoff (CL MRT : ℝ) :
    vd_area (2 * CL) (MRT / 2) = vd_area CL MRT := by
  unfold vd_area
  ring
