/-
  StereoselectivePK.lean — Stereoselective Pharmacokinetics (R/S Enantiomers)
  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

noncomputable def concR (C0_R k_R t : ℝ) : ℝ := C0_R * exp (-k_R * t)
noncomputable def concS (C0_S k_S t : ℝ) : ℝ := C0_S * exp (-k_S * t)
noncomputable def kR (CL_R Vd_R : ℝ) : ℝ := CL_R / Vd_R
noncomputable def kS (CL_S Vd_S : ℝ) : ℝ := CL_S / Vd_S
noncomputable def halfLifeR (k_R : ℝ) : ℝ := log 2 / k_R
noncomputable def halfLifeS (k_S : ℝ) : ℝ := log 2 / k_S
noncomputable def mmRate (Vmax Km C : ℝ) : ℝ := Vmax * C / (Km + C)
noncomputable def hepaticClearance (Q E R : ℝ) : ℝ := Q * E / (E + R)
noncomputable def stereoselectivityFactor (k_R k_S : ℝ) : ℝ := k_S / k_R

-- Theorem 1: Elimination rate constant difference
theorem elim_rate_diff (CL_R CL_S Vd_R Vd_S : ℝ)
    (hVdR : Vd_R ≠ 0) (hVdS : Vd_S ≠ 0) :
    kS CL_S Vd_S - kR CL_R Vd_R =
    (CL_S * Vd_R - CL_R * Vd_S) / (Vd_R * Vd_S) := by
  unfold kS kR; field_simp

-- Theorem 2: Half-life formula
theorem half_life_formula (k : ℝ) (hk : k > 0) :
    halfLifeR k = log 2 / k := by rfl

-- Theorem 3: Half-life is always positive for positive k
theorem half_life_pos (k : ℝ) (hk : k > 0) :
    halfLifeR k > 0 := by
  exact div_pos (Real.log_pos (by norm_num)) hk

-- Theorem 4: k = CL / Vd from CL = k · Vd
theorem cl_eq_k_times_vd (CL Vd k : ℝ) (hCL : CL = k * Vd)
    (hVd : Vd ≠ 0) :
    k = CL / Vd := by
  calc
    k = k * Vd / Vd := by field_simp [hVd]
    _ = CL / Vd := by rw [hCL]

-- Theorem 5: Hepatic clearance definition
theorem hepatic_cl_def (Q E R : ℝ) :
    hepaticClearance Q E R = Q * E / (E + R) := by rfl

-- Theorem 6: Unbound clearance relationship
theorem unbound_clearance (f_u CL_int CL : ℝ)
    (hf_u : 0 < f_u) (hCL : CL = f_u * CL_int) :
    CL_int = CL / f_u := by
  calc
    CL_int = f_u * CL_int / f_u := by field_simp [hf_u]
    _ = CL / f_u := by rw [hCL]

-- Theorem 7: Hepatic clearance with intrinsic clearance
theorem hepatic_clearance_intrinsic (Q E CL_int : ℝ)
    (hQ : Q > 0) (hE : E ≥ 0) (hCLint : CL_int > 0) :
    hepaticClearance Q E (Q / CL_int) = Q * E / (E + Q / CL_int) := by
  rfl

-- Theorem 8: AUC ratio = k_S / k_R for equal doses
theorem auc_ratio_equals_rate_ratio (k_R k_S C0 : ℝ)
    (hkR : k_R ≠ 0) (hkS : k_S ≠ 0) (hC0 : C0 ≠ 0) :
    (C0 / k_R) / (C0 / k_S) = k_S / k_R := by
  calc
    (C0 / k_R) / (C0 / k_S) = C0 * k_S / (k_R * C0) := by field_simp [hC0, hkR, hkS]
    _ = k_S / k_R := by field_simp [hkR, hkS]

-- Theorem 9: Stereoselectivity factor = rate ratio
theorem stereoselectivity_factor_eq_rate_ratio
    (CL_R CL_S Vd_R Vd_S : ℝ)
    (hkR : kR CL_R Vd_R ≠ 0) :
    stereoselectivityFactor (kR CL_R Vd_R) (kS CL_S Vd_S) =
    (CL_S * Vd_R) / (CL_R * Vd_S) := by
  unfold stereoselectivityFactor kS kR; field_simp

-- Theorem 10: MM rate at C = 0 equals 0
theorem mm_rate_at_zero (Vmax Km : ℝ) (hKm : Km > 0) :
    mmRate Vmax Km 0 = 0 := by
  unfold mmRate; simp

-- Theorem 11: Steady-state ratio for continuous infusion
theorem steady_state_ratio (IR_R IR_S CL_R CL_S : ℝ)
    (hCLR : CL_R ≠ 0) (hCLS : CL_S ≠ 0) :
    (IR_R / CL_R) / (IR_S / CL_S) = IR_R * CL_S / (IR_S * CL_R) := by
  calc
    (IR_R / CL_R) / (IR_S / CL_S) = IR_R * CL_S / (CL_R * IR_S) := by field_simp [hCLR, hCLS]
    _ = IR_R * CL_S / (IR_S * CL_R) := by ring

-- Theorem 12: Concentration ratio is exponential
theorem conc_ratio_is_exp (C0 k_R k_S t : ℝ) :
    concR C0 k_R t = exp ((k_S - k_R) * t) * concS C0 k_S t := by
  unfold concR concS
  have : -k_R * t = (k_S - k_R) * t + (-k_S * t) := by ring
  rw [this, exp_add]; ring
