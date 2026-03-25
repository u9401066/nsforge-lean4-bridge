/-
  Experiment 101: Tissue Partition Coefficient Prediction

  Formalizes the Rodgers-Rowland / Poulin-Theil tissue partition
  coefficient prediction framework:

  - Kp (tissue-to-plasma ratio) as weighted sum of lipid, water, and
    protein binding components
  - Kp positivity for physiologically meaningful partitioning
  - Total volume of distribution at steady state (Vss) from organ Kp values
  - Lipophilicity effects on tissue uptake
  - Mass balance / conservation across organs

  Pure pharmacokinetic math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Real Finset BigOperators

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Tissue partition coefficient Kp as weighted sum of lipid, water,
    and protein binding components:
    Kp = f_lipid * P + f_water + f_protein * fu_t / fu_p
    where P = lipid/water partition, fu_t = fraction unbound in tissue,
    fu_p = fraction unbound in plasma -/
noncomputable def tissueKp (f_lipid f_water f_protein P fu_t fu_p : ℝ) : ℝ :=
  f_lipid * P + f_water + f_protein * (fu_t / fu_p)

/-- Volume of distribution at steady state:
    Vss = Vp + Σᵢ (Vᵢ × Kpᵢ)
    where Vp = plasma volume, Vᵢ = organ volume, Kpᵢ = organ partition coeff -/
noncomputable def vss (Vp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ) : ℝ :=
  Vp + ∑ i, V i * Kp i

/-- Drug amount in a single organ: A_organ = V_organ × C_tissue = V_organ × Kp × Cp -/
noncomputable def organAmount (V_organ Kp Cp : ℝ) : ℝ :=
  V_organ * Kp * Cp

/-- Total body drug at steady state: plasma + all organs -/
noncomputable def totalDrug (Vp Cp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ) : ℝ :=
  Vp * Cp + ∑ i, V i * (Kp i) * Cp

-- ============================================================
-- Theorem 1: Kp is positive when all components are positive
-- ============================================================

theorem tissueKp_pos (f_lipid f_water f_protein P fu_t fu_p : ℝ)
    (hfl : 0 < f_lipid) (hfw : 0 < f_water) (hfp : 0 < f_protein)
    (hP : 0 < P) (hfut : 0 < fu_t) (hfup : 0 < fu_p) :
    0 < tissueKp f_lipid f_water f_protein P fu_t fu_p := by
  unfold tissueKp
  have h1 : 0 < f_lipid * P := mul_pos hfl hP
  have h2 : 0 < f_protein * (fu_t / fu_p) := mul_pos hfp (div_pos hfut hfup)
  linarith

-- ============================================================
-- Theorem 2: Kp ≥ f_water (water term is a lower bound)
-- ============================================================

theorem tissueKp_ge_water (f_lipid f_water f_protein P fu_t fu_p : ℝ)
    (hfl : 0 ≤ f_lipid) (hfp : 0 ≤ f_protein)
    (hP : 0 ≤ P) (hfut : 0 ≤ fu_t) (hfup : 0 < fu_p) :
    f_water ≤ tissueKp f_lipid f_water f_protein P fu_t fu_p := by
  unfold tissueKp
  have h1 : 0 ≤ f_lipid * P := mul_nonneg hfl hP
  have h2 : 0 ≤ f_protein * (fu_t / fu_p) :=
    mul_nonneg hfp (div_nonneg hfut (le_of_lt hfup))
  linarith

-- ============================================================
-- Theorem 3: Higher lipophilicity (P) → higher Kp (monotone)
-- ============================================================

theorem tissueKp_mono_P (f_lipid f_water f_protein fu_t fu_p P₁ P₂ : ℝ)
    (hfl : 0 < f_lipid) (hP : P₁ < P₂) :
    tissueKp f_lipid f_water f_protein P₁ fu_t fu_p <
    tissueKp f_lipid f_water f_protein P₂ fu_t fu_p := by
  unfold tissueKp
  linarith [mul_lt_mul_of_pos_left hP hfl]

-- ============================================================
-- Theorem 4: Kp scales linearly with lipid fraction
-- ============================================================

theorem tissueKp_scale_lipid (f_lipid f_water f_protein P fu_t fu_p k : ℝ) :
    tissueKp (k * f_lipid) f_water f_protein P fu_t fu_p =
    tissueKp f_lipid f_water f_protein P fu_t fu_p + (k - 1) * f_lipid * P := by
  unfold tissueKp
  ring

-- ============================================================
-- Theorem 5: Vss is positive when plasma volume and Kp are positive
-- ============================================================

theorem vss_pos (Vp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ)
    (hVp : 0 < Vp)
    (hV : ∀ i, 0 ≤ V i)
    (hKp : ∀ i, 0 ≤ Kp i) :
    0 < vss Vp V Kp := by
  unfold vss
  have hsum : 0 ≤ ∑ i, V i * Kp i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hV i) (hKp i)
  linarith

-- ============================================================
-- Theorem 6: Vss ≥ Vp (distribution is at least plasma)
-- ============================================================

theorem vss_ge_plasma (Vp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ)
    (hV : ∀ i, 0 ≤ V i)
    (hKp : ∀ i, 0 ≤ Kp i) :
    Vp ≤ vss Vp V Kp := by
  unfold vss
  have hsum : 0 ≤ ∑ i, V i * Kp i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hV i) (hKp i)
  linarith

-- ============================================================
-- Theorem 7: Doubling all Kp doubles the tissue contribution to Vss
-- ============================================================

theorem vss_double_kp (Vp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ) :
    vss Vp V (fun i => 2 * Kp i) = Vp + 2 * (∑ i, V i * Kp i) := by
  unfold vss
  congr 1
  have : ∀ i, V i * (2 * Kp i) = 2 * (V i * Kp i) := fun i => by ring
  simp_rw [this, Finset.mul_sum]

-- ============================================================
-- Theorem 8: Total drug = Cp × Vss (mass balance identity)
-- ============================================================

theorem totalDrug_eq_cp_mul_vss (Vp Cp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ) :
    totalDrug Vp Cp V Kp = Cp * vss Vp V Kp := by
  unfold totalDrug vss
  rw [mul_add, mul_comm Cp Vp]
  congr 1
  rw [Finset.mul_sum]
  congr 1
  ext i
  ring

-- ============================================================
-- Theorem 9: Organ drug amount is nonneg when inputs are nonneg
-- ============================================================

theorem organAmount_nonneg (V_organ Kp Cp : ℝ)
    (hV : 0 ≤ V_organ) (hKp : 0 ≤ Kp) (hCp : 0 ≤ Cp) :
    0 ≤ organAmount V_organ Kp Cp := by
  unfold organAmount
  exact mul_nonneg (mul_nonneg hV hKp) hCp

-- ============================================================
-- Theorem 10: Higher Kp in an organ → larger organ contribution to Vss
-- ============================================================

theorem vss_mono_single_kp (Vp : ℝ) {n : ℕ} (V Kp₁ Kp₂ : Fin n → ℝ)
    (hV : ∀ i, 0 ≤ V i)
    (hle : ∀ i, Kp₁ i ≤ Kp₂ i) :
    vss Vp V Kp₁ ≤ vss Vp V Kp₂ := by
  unfold vss
  have : ∑ i, V i * Kp₁ i ≤ ∑ i, V i * Kp₂ i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hV i)
  linarith

-- ============================================================
-- Theorem 11: Kp with zero lipid fraction reduces to water + protein term
-- ============================================================

theorem tissueKp_zero_lipid (f_water f_protein fu_t fu_p P : ℝ) :
    tissueKp 0 f_water f_protein P fu_t fu_p = f_water + f_protein * (fu_t / fu_p) := by
  unfold tissueKp
  ring

-- ============================================================
-- Theorem 12: Additivity — Vss splits into individual organ contributions
-- ============================================================

theorem vss_split (Vp : ℝ) {n : ℕ} (V Kp : Fin n → ℝ) (j : Fin n) :
    vss Vp V Kp = Vp + V j * Kp j + ∑ i ∈ Finset.univ.erase j, V i * Kp i := by
  unfold vss
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
