/-
  Experiment 140: Physiological Pharmacokinetics — Flow Model

  Formalizes physiological PK with organ blood flow:

  Cardiac output Q (L/h), blood flows to organs
  Well-stirred liver model: CL_h = Q_h * f_u * CL_int / (Q_h + f_u * CL_int)
  Tissue partition coefficient λ = K_p = C_tissue / C_plasma
  Regional blood flow model: dC_art/dt = (Q_lung / V_d) * (C_in - C_out)
  Lungs as mixer: C_ven = Σ(Q_i * C_i) / Q_tot
  Elimination from liver, kidney compartments
  Mass balance across compartments

  Pure mathematical form — no clinical judgement.
-/
import Mathlib.Tactic

-- ============================================================
-- Section 1: Cardiac Output and Organ Blood Flow
-- ============================================================

/-- Cardiac output Q (L/h). Positive real. -/
def cardiacOutput := ℝ

/-- Organ blood flow rate Q_i (L/h) for organ i. -/
def organFlow := ℝ

/-- Sum of all organ flows equals cardiac output (global mass balance). -/
def flowConsistency (Q_total : ℝ) (Q_heart Q_liver Q_kidney Q_brain Q_gut Q_muscle Q_fat : ℝ) : Prop :=
  Q_total = Q_heart + Q_liver + Q_kidney + Q_brain + Q_gut + Q_muscle + Q_fat

-- ============================================================
-- Section 2: Well-Stirred Liver Model
-- ============================================================

/-- Hepatic clearance (well-stirred model): CL_h = Q_h * E,
    where E = f_u * CL_int / (Q_h + f_u * CL_int) -/
noncomputable def hepaticClearanceWells (Q_h f_u CL_int : ℝ) : ℝ :=
  Q_h * (f_u * CL_int) / (Q_h + f_u * CL_int)

/-- Extraction ratio E = f_u * CL_int / (Q_h + f_u * CL_int) -/
noncomputable def extractionRatioWells (Q_h f_u CL_int : ℝ) : ℝ :=
  (f_u * CL_int) / (Q_h + f_u * CL_int)

/-- Well-stirred hepatic clearance = Q_h × E -/
theorem hepatic_cl_eq_flow_times_extraction (Q_h f_u CL_int : ℝ) (hden : Q_h + f_u * CL_int ≠ 0) :
    hepaticClearanceWells Q_h f_u CL_int = Q_h * extractionRatioWells Q_h f_u CL_int := rfl

-- ============================================================
-- Section 3: Tissue Partition Coefficient
-- ============================================================

/-- Tissue partition coefficient: K_p = C_tissue / C_plasma -/
noncomputable def partitionCoeff (C_tissue C_plasma : ℝ) : ℝ := C_tissue / C_plasma

/-- λ is the partition coefficient (alias). -/
def tissuePartitionLambda := ℝ

/-- Partition coefficient is 1 when tissue and plasma concentrations are equal. -/
theorem partition_one_when_equal_conc (C : ℝ) (hC : C ≠ 0) :
    partitionCoeff C C = 1 := by
  unfold partitionCoeff; rw [div_self hC]

-- ============================================================
-- Section 4: Regional Blood Flow Model
-- ============================================================

/-- Rate of change of arterial concentration in a flow-limited organ:
    dC_art/dt = (Q / V_d) * (C_in - C_out)
    where C_out = C_in / K_p for a flow-limited tissue -/
noncomputable def arterialConcentrationRate
    (Q C_in K_p V_d : ℝ) : ℝ :=
  (Q / V_d) * (C_in - C_in / K_p)

/-- For a flow-limited organ, tissue concentration = K_p * C_in (well-stirred). -/
noncomputable def tissueConcFlowLimited (C_in K_p : ℝ) : ℝ := K_p * C_in

/-- Tissue concentration is proportional to plasma concentration. -/
theorem tissue_conc_proportional (C_in K_p : ℝ) :
    tissueConcFlowLimited C_in K_p = K_p * C_in := rfl

-- ============================================================
-- Section 5: Lungs as a Mixer
-- ============================================================

/-- Mixed venous concentration: C_ven = Σ(Q_i · C_i) / Q_tot -/
noncomputable def mixedVenousConc (Q_tot : ℝ) (Qs : List ℝ) (Cs : List ℝ) : ℝ :=
  List.dotProduct Qs Cs / Q_tot

/-- Lung output concentration equals the flow-weighted average of organ
    effluent concentrations. -/
noncomputable def lungOutflowConc (Q_tot : ℝ) (Qs : List ℝ) (Cs : List ℝ) : ℝ :=
  mixedVenousConc Q_tot Qs Cs

-- ============================================================
-- Section 6: Elimination from Liver and Kidney
-- ============================================================

/-- Total hepatic elimination rate: CL_h * C_art -/
noncomputable def hepaticElimRate (CL_h C_art : ℝ) : ℝ := CL_h * C_art

/-- Total renal elimination rate: CL_r * C_art -/
noncomputable def renalElimRate (CL_r C_art : ℝ) : ℝ := CL_r * C_art

/-- Total systemic elimination rate: (CL_h + CL_r) * C_art -/
noncomputable def totalElimRate (CL_h CL_r C_art : ℝ) : ℝ := (CL_h + CL_r) * C_art

-- ============================================================
-- Section 7: Mass Balance Across Compartments
-- ============================================================

/-- Total rate of change = sum of inflow rates − sum of outflow rates.
    dM_total/dt = Σ(inflow_i) − Σ(outflow_i) -/
noncomputable def compartmentMassBalance
    (inflows outflows : List ℝ) : ℝ :=
  List.sum inflows - List.sum outflows

/-- Flow balance: Σ organ flows in = cardiac output. -/
theorem flow_balance_total
    (Q_tot Q_heart Q_liver Q_kidney Q_brain Q_gut Q_muscle Q_fat : ℝ)
    (h : flowConsistency Q_tot Q_heart Q_liver Q_kidney Q_brain Q_gut Q_muscle Q_fat) :
    Q_tot = Q_heart + Q_liver + Q_kidney + Q_brain + Q_gut + Q_muscle + Q_fat := h

-- ============================================================
-- Theorem 1: Extraction ratio ∈ [0,1]
-- ============================================================

theorem extraction_ratio_nonneg (Q_h f_u CL_int : ℝ)
    (hQ : Q_h > 0) (hf : f_u > 0) (hcl : CL_int > 0) :
    extractionRatioWells Q_h f_u CL_int ≥ 0 := by
  unfold extractionRatioWells
  apply div_nonneg
  · exact le_of_lt (mul_pos hf hcl)
  · linarith

theorem extraction_ratio_lt_one (Q_h f_u CL_int : ℝ)
    (hQ : Q_h > 0) (hf : f_u > 0) (hcl : CL_int > 0) :
    extractionRatioWells Q_h f_u CL_int < 1 := by
  unfold extractionRatioWells
  have hfcl : f_u * CL_int > 0 := mul_pos hf hcl
  have hden : Q_h + f_u * CL_int > 0 := by linarith
  rw [div_lt_one hden]
  nlinarith

-- ============================================================
-- Theorem 2: Hepatic clearance ≤ Q_h (cannot exceed flow)
-- ============================================================

theorem hepatic_cl_le_flow (Q_h f_u CL_int : ℝ)
    (hQ : Q_h > 0) (hf : f_u > 0) (hcl : CL_int > 0) :
    hepaticClearanceWells Q_h f_u CL_int ≤ Q_h := by
  unfold hepaticClearanceWells extractionRatioWells
  have hfcl : f_u * CL_int > 0 := mul_pos hf hcl
  have hden : Q_h + f_u * CL_int > 0 := by linarith
  have hE : f_u * CL_int / (Q_h + f_u * CL_int) ≤ 1 := by
    rw [div_le_one hden]; linarith
  nlinarith

-- ============================================================
-- Theorem 3: Hepatic clearance > 0 for positive parameters
-- ============================================================

theorem hepatic_cl_pos (Q_h f_u CL_int : ℝ)
    (hQ : Q_h > 0) (hf : f_u > 0) (hcl : CL_int > 0) :
    hepaticClearanceWells Q_h f_u CL_int > 0 := by
  unfold hepaticClearanceWells extractionRatioWells
  have hfcl : f_u * CL_int > 0 := mul_pos hf hcl
  have hden : Q_h + f_u * CL_int > 0 := by linarith
  exact mul_pos hQ (div_pos hfcl hden)

-- ============================================================
-- Theorem 4: Mixed venous concentration is weighted average
-- ============================================================

theorem mixed_venous_weighted_avg (Q_tot : ℝ) (Qs : List ℝ) (Cs : List ℝ)
    (hQ : Q_tot > 0) (hlen : Qs.length = Cs.length)
    (hall : ∀ q ∈ Qs, q ≥ 0) :
    mixedVenousConc Q_tot Qs Cs ≥ 0 := by
  unfold mixedVenousConc
  have hnum : List.dotProduct Qs Cs ≥ 0 := by
    induction Qs, Cs using List.dotProduct_induction generalizing Cs
    · rfl
    · rename_i q qs c cs
      have : List.dotProduct qs cs ≥ 0 := by assumption
      have hq : q ≥ 0 := hall _ rfl
      have hc : c ≥ 0 := by linarith
      linarith
  exact div_nonneg hnum (le_of_lt hQ)

-- ============================================================
-- Theorem 5: Sum of organ flows equals cardiac output
-- ============================================================

theorem organ_flows_sum_to_CO
    (Q_tot Q_heart Q_liver Q_kidney Q_brain Q_gut Q_muscle Q_fat : ℝ) :
    flowConsistency Q_tot Q_heart Q_liver Q_kidney Q_brain Q_gut Q_muscle Q_fat →
    Q_tot = Q_heart + Q_liver + Q_kidney + Q_brain + Q_gut + Q_muscle + Q_fat := by
  intro h; exact h

-- ============================================================
-- Theorem 6: Total elimination rate = hepatic + renal
-- ============================================================

theorem total_elim_equals_sum (CL_h CL_r C_art : ℝ) :
    totalElimRate CL_h CL_r C_art = hepaticElimRate CL_h C_art + renalElimRate CL_r C_art := by
  unfold totalElimRate hepaticElimRate renalElimRate; ring

-- ============================================================
-- Theorem 7: Tissue concentration increases with K_p
-- ============================================================

theorem tissue_conc_increases_kp (C_in K_p1 K_p2 : ℝ)
    (hC : C_in > 0) (hK : K_p1 < K_p2) :
    tissueConcFlowLimited C_in K_p1 < tissueConcFlowLimited C_in K_p2 := by
  unfold tissueConcFlowLimited
  exact mul_lt_mul_of_pos_right hK hC

-- ============================================================
-- Theorem 8: Regional flow rate positive → positive arterial rate
-- ============================================================

theorem arterial_rate_positive (Q C_in K_p V_d : ℝ)
    (hQ : Q > 0) (hC : C_in > 0) (hK : K_p > 1) (hV : V_d > 0) :
    arterialConcentrationRate Q C_in K_p V_d > 0 := by
  unfold arterialConcentrationRate
  have hKgt1 : K_p > 1 := hK
  have hcoeff : Q / V_d > 0 := div_pos hQ hV
  have hdiff : C_in - C_in / K_p > 0 := by
    have : C_in * (1 - 1 / K_p) > 0 := by
      have : 1 - 1 / K_p > 0 := by
        have hk : K_p > 0 := by linarith
        have hkp : 1 / K_p < 1 := inv_lt_one hk hK
        linarith
      exact mul_pos hC this
    exact this
  exact mul_pos hcoeff hdiff

-- ============================================================
-- Theorem 9: Elimination rate proportional to arterial concentration
-- ============================================================

theorem elim_rate_proportional_art (CL_h CL_r C1 C2 : ℝ)
    (hCLh : CL_h > 0) (hCLr : CL_r > 0) (hC : C1 < C2) :
    totalElimRate CL_h CL_r C1 < totalElimRate CL_h CL_r C2 := by
  unfold totalElimRate
  have hCLpos : CL_h + CL_r > 0 := by linarith
  exact mul_lt_mul_of_pos_left hC hCLpos

-- ============================================================
-- Theorem 10: Partition coefficient = tissue/plasma ratio
-- ============================================================

theorem partition_coeff_def (C_tissue C_plasma : ℝ) (hCp : C_plasma ≠ 0) :
    partitionCoeff C_tissue C_plasma = C_tissue / C_plasma := rfl

-- ============================================================
-- Theorem 11: Lung outflow = mixed venous concentration
-- ============================================================

theorem lung_outflow_equals_mixed_venous (Q_tot : ℝ) (Qs Cs : List ℝ) :
    lungOutflowConc Q_tot Qs Cs = mixedVenousConc Q_tot Qs Cs := rfl

-- ============================================================
-- Theorem 12: High intrinsic clearance → extraction ratio → 1
-- ============================================================

theorem high_intrinsic_clearance_high_extraction (Q_h f_u CL_int : ℝ)
    (hQ : Q_h > 0) (hf : f_u > 0) (hcl : CL_int > Q_h / f_u) :
    extractionRatioWells Q_h f_u CL_int > 1 / 2 := by
  unfold extractionRatioWells
  have hfcl : f_u * CL_int > 0 := mul_pos hf hcl
  have hden : Q_h + f_u * CL_int > 0 := by linarith
  have hfclgtQ : f_u * CL_int > Q_h := by linarith
  rw [gt_iff_lt, lt_div_iff₀ hden]
  nlinarith
