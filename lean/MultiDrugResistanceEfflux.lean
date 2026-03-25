/-
  MultiDrugResistanceEfflux.lean — P-glycoprotein Transport & ABC Transporter Kinetics

  Multi-drug resistance (MDR) arises when ABC transporters (especially P-gp/ABCB1)
  actively pump drugs out of cells, reducing intracellular concentrations. This is
  clinically significant for:

  - Cancer chemotherapy resistance (tumor cells overexpress P-gp)
  - Blood-brain barrier penetration (brain endothelial P-gp limits CNS drug delivery)
  - Oral bioavailability (intestinal P-gp reduces absorption)
  - Drug-drug interactions (P-gp inhibitors/inducers)

  Key principles formalized here:
  1. Efflux follows Michaelis-Menten kinetics: J = Jmax × C / (Km + C)
  2. Net cellular uptake = passive influx − active efflux
  3. Higher P-gp expression (↑Jmax) → lower intracellular concentration
  4. Tissue penetration ratio = Ctissue / Cplasma
  5. P-gp inhibition (↓effective Jmax) increases tissue penetration
  6. Competing substrates increase each other's apparent Km → reduced efflux
  7. Blood-brain barrier penetration is limited by efflux transporters
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- P-gp efflux rate (Michaelis-Menten): J = Jmax × C / (Km + C).
    Jmax = maximal efflux rate (proportional to P-gp expression level),
    Km = substrate concentration at half-maximal efflux,
    C = intracellular substrate concentration. -/
noncomputable def effluxRate (Jmax Km C : ℝ) : ℝ :=
  Jmax * C / (Km + C)

/-- Net cellular uptake: passive influx minus active efflux.
    Jinflux = passive permeability × concentration gradient (treated as constant),
    efflux follows Michaelis-Menten kinetics. -/
noncomputable def netUptake (Jinflux Jmax Km C : ℝ) : ℝ :=
  Jinflux - Jmax * C / (Km + C)

/-- Tissue penetration ratio: Ctissue / Cplasma.
    Lower ratio indicates greater efflux limitation. -/
noncomputable def penetrationRatio (Ctissue Cplasma : ℝ) : ℝ :=
  Ctissue / Cplasma

/-- Apparent Km in presence of a competing substrate:
    Km_app = Km × (1 + Ccompetitor / Ki).
    Competitive inhibition at the transporter binding site. -/
noncomputable def apparentKm (Km Ccompetitor Ki : ℝ) : ℝ :=
  Km * (1 + Ccompetitor / Ki)

/-- Steady-state intracellular concentration when passive influx = efflux.
    At steady state: Jinflux = Jmax × Css / (Km + Css).
    Solving: Css = Jinflux × Km / (Jmax - Jinflux), valid when Jmax > Jinflux. -/
noncomputable def steadyStateConc (Jinflux Jmax Km : ℝ) : ℝ :=
  Jinflux * Km / (Jmax - Jinflux)

-- ============================================================
-- Theorem 1: Efflux at zero concentration is zero
-- (no substrate → no transport)
-- ============================================================

theorem efflux_zero_conc (Jmax Km : ℝ) (_hKm : Km > 0) :
    effluxRate Jmax Km 0 = 0 := by
  unfold effluxRate
  simp

-- ============================================================
-- Theorem 2: At C = Km, efflux = Jmax/2
-- (defines the Michaelis constant for P-gp transport)
-- ============================================================

theorem efflux_half_at_Km (Jmax Km : ℝ) (hKm : Km > 0) :
    effluxRate Jmax Km Km = Jmax / 2 := by
  unfold effluxRate
  have hne : Km + Km ≠ 0 := by linarith
  field_simp
  ring

-- ============================================================
-- Theorem 3: Efflux rate is strictly bounded by Jmax
-- (transporter saturation: no matter how high C gets, J < Jmax)
-- ============================================================

theorem efflux_lt_Jmax (Jmax Km C : ℝ) (hJmax : Jmax > 0) (hKm : Km > 0) (hC : C > 0) :
    effluxRate Jmax Km C < Jmax := by
  unfold effluxRate
  rw [div_lt_iff₀ (by linarith : Km + C > 0)]
  nlinarith

-- ============================================================
-- Theorem 4: Efflux rate is positive for positive inputs
-- ============================================================

theorem efflux_pos (Jmax Km C : ℝ) (hJmax : Jmax > 0) (hKm : Km > 0) (hC : C > 0) :
    effluxRate Jmax Km C > 0 := by
  unfold effluxRate
  exact div_pos (mul_pos hJmax hC) (by linarith)

-- ============================================================
-- Theorem 5: Efflux is monotonically increasing in concentration
-- (higher intracellular C → more drug pumped out)
-- ============================================================

theorem efflux_monotone (Jmax Km C₁ C₂ : ℝ) (hJmax : Jmax > 0) (hKm : Km > 0)
    (hC₁ : C₁ > 0) (_hC₂ : C₂ > 0) (hlt : C₁ < C₂) :
    effluxRate Jmax Km C₁ < effluxRate Jmax Km C₂ := by
  unfold effluxRate
  rw [div_lt_div_iff₀ (by linarith : Km + C₁ > 0) (by linarith : Km + C₂ > 0)]
  nlinarith [mul_pos hJmax hKm, mul_pos hJmax (sub_pos.mpr hlt)]

-- ============================================================
-- Theorem 6: Net uptake is positive when influx exceeds efflux
-- (drug accumulates intracellularly when passive influx > active efflux)
-- ============================================================

theorem net_uptake_positive (Jinflux Jmax Km C : ℝ) (_hKm : Km > 0) (_hC : C ≥ 0)
    (hExceed : Jinflux > Jmax * C / (Km + C)) :
    netUptake Jinflux Jmax Km C > 0 := by
  unfold netUptake
  linarith

-- ============================================================
-- Theorem 7: Higher P-gp expression (↑Jmax) → greater efflux at same C
-- (MDR cells overexpress P-gp, pumping out more drug)
-- ============================================================

theorem higher_pgp_higher_efflux (Jmax₁ Jmax₂ Km C : ℝ) (hKm : Km > 0)
    (hC : C > 0) (hJmax : Jmax₁ < Jmax₂) :
    effluxRate Jmax₁ Km C < effluxRate Jmax₂ Km C := by
  unfold effluxRate
  have hdenom : Km + C > 0 := by linarith
  apply div_lt_div_of_pos_right _ hdenom
  exact mul_lt_mul_of_pos_right hJmax hC

-- ============================================================
-- Theorem 8: Higher P-gp expression → lower net uptake
-- (more transporter → less drug retained in cell)
-- ============================================================

theorem higher_pgp_lower_net_uptake (Jinflux Jmax₁ Jmax₂ Km C : ℝ)
    (hKm : Km > 0) (hC : C > 0) (hJmax : Jmax₁ < Jmax₂) :
    netUptake Jinflux Jmax₂ Km C < netUptake Jinflux Jmax₁ Km C := by
  unfold netUptake
  have hdenom : Km + C > 0 := by linarith
  have : Jmax₁ * C / (Km + C) < Jmax₂ * C / (Km + C) := by
    apply div_lt_div_of_pos_right _ hdenom
    exact mul_lt_mul_of_pos_right hJmax hC
  linarith

-- ============================================================
-- Theorem 9: P-gp inhibition (↓Jmax) reduces efflux
-- (P-gp inhibitors like verapamil, cyclosporin A restore drug sensitivity)
-- ============================================================

theorem pgp_inhibition_reduces_efflux (Jmax_uninhibited Jmax_inhibited Km C : ℝ)
    (hKm : Km > 0) (hC : C > 0) (hInhib : Jmax_inhibited < Jmax_uninhibited) :
    effluxRate Jmax_inhibited Km C < effluxRate Jmax_uninhibited Km C := by
  exact higher_pgp_higher_efflux Jmax_inhibited Jmax_uninhibited Km C hKm hC hInhib

-- ============================================================
-- Theorem 10: Competing substrate increases apparent Km
-- (second substrate competes for P-gp binding → apparent Km rises)
-- ============================================================

theorem competing_substrate_increases_Km (Km Ccompetitor Ki : ℝ)
    (hKm : Km > 0) (hComp : Ccompetitor > 0) (hKi : Ki > 0) :
    apparentKm Km Ccompetitor Ki > Km := by
  unfold apparentKm
  have hfrac : Ccompetitor / Ki > 0 := div_pos hComp hKi
  nlinarith

-- ============================================================
-- Theorem 11: Higher apparent Km → lower efflux at same concentration
-- (competing substrates reduce each other's transport efficiency)
-- ============================================================

theorem higher_Km_lower_efflux (Jmax Km₁ Km₂ C : ℝ) (hJmax : Jmax > 0)
    (hKm₁ : Km₁ > 0) (_hKm₂ : Km₂ > 0) (hC : C > 0) (hKm : Km₁ < Km₂) :
    effluxRate Jmax Km₂ C < effluxRate Jmax Km₁ C := by
  unfold effluxRate
  rw [div_lt_div_iff₀ (by linarith : Km₂ + C > 0) (by linarith : Km₁ + C > 0)]
  nlinarith [mul_pos hJmax hC]

-- ============================================================
-- Theorem 12: Steady-state intracellular concentration is positive
-- when Jmax > Jinflux > 0 (efflux capacity exceeds influx)
-- ============================================================

theorem steady_state_conc_pos (Jinflux Jmax Km : ℝ)
    (hJin : Jinflux > 0) (hKm : Km > 0) (hCap : Jmax > Jinflux) :
    steadyStateConc Jinflux Jmax Km > 0 := by
  unfold steadyStateConc
  exact div_pos (mul_pos hJin hKm) (by linarith)
