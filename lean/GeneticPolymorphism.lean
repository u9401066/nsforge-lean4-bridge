import Mathlib.Tactic

/-!
# Experiment 100: Genetic Polymorphism Quantification

Formal verification of population genetics fundamentals relevant to
pharmacogenomic dosing — from Hardy-Weinberg equilibrium through
phenotype-based metabolizer classification and population clearance.

## Clinical Context
- Drug-metabolizing enzyme genes (CYP2D6, CYP2C19, CYP3A4) exhibit
  genetic polymorphism → variable enzyme activity across individuals
- Hardy-Weinberg equilibrium: given allele frequencies p + q = 1,
  genotype frequencies are p², 2pq, q² (homozygous dominant,
  heterozygote, homozygous recessive)
- Phenotype mapping: genotype → metabolizer status (PM/IM/EM/UM)
  → activity score → clearance adjustment
- Population-level clearance: CL_pop = Σ (genotype frequency × CL_genotype)

## Theorems (12 total, 0 sorry)
1–2.  HW binomial expansion and sum-to-one
3–4.  Heterozygote frequency bounds and maximum
5–6.  Genotype frequency nonnegativity
7.    Allele frequency complement (sum to 1)
8–9.  Population clearance: uniform genotype, all-AA corner case
10.   Activity score at reference → identity
11.   Monotonicity: higher activity score → higher CL
12.   Linearity: double activity score → double CL
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Homozygous dominant genotype frequency under HW equilibrium -/
noncomputable def hwHomozygDom (p : ℝ) : ℝ := p ^ 2

/-- Heterozygote genotype frequency under HW equilibrium -/
noncomputable def hwHeterozygote (p q : ℝ) : ℝ := 2 * p * q

/-- Homozygous recessive genotype frequency under HW equilibrium -/
noncomputable def hwHomozygRec (q : ℝ) : ℝ := q ^ 2

/-- Population clearance as genotype-frequency-weighted average -/
noncomputable def popClearance (fAA fAa faa CL_AA CL_Aa CL_aa : ℝ) : ℝ :=
  fAA * CL_AA + fAa * CL_Aa + faa * CL_aa

/-- Allele frequency estimated from genotype counts:
    freq(A) = (2 × nHomA + nHet) / (2 × nTotal) -/
noncomputable def alleleFreqFromCounts (nHom nHet nTotal : ℝ) : ℝ :=
  (2 * nHom + nHet) / (2 * nTotal)

/-- Clearance adjusted by enzyme activity score relative to reference -/
noncomputable def clFromActivityScore (CL_ref AS AS_ref : ℝ) : ℝ :=
  CL_ref * (AS / AS_ref)

-- ============================================================
-- Theorem 1: HW frequencies equal the binomial square (p+q)²
-- ============================================================

theorem hw_is_binomial_square (p q : ℝ) :
    hwHomozygDom p + hwHeterozygote p q + hwHomozygRec q = (p + q) ^ 2 := by
  unfold hwHomozygDom hwHeterozygote hwHomozygRec; ring

-- ============================================================
-- Theorem 2: HW frequencies sum to 1 when p + q = 1
-- ============================================================

theorem hw_freq_sum_one (p q : ℝ) (hpq : p + q = 1) :
    hwHomozygDom p + hwHeterozygote p q + hwHomozygRec q = 1 := by
  rw [hw_is_binomial_square, hpq]; norm_num

-- ============================================================
-- Theorem 3: Heterozygote frequency ≤ 1/2
--   Proof sketch: (p−q)² ≥ 0 ⟹ p²+q² ≥ 2pq;
--   combined with p+q=1 ⟹ 4pq ≤ 1 ⟹ 2pq ≤ 1/2
-- ============================================================

theorem hw_het_le_half (p q : ℝ) (hpq : p + q = 1)
    (_hp : 0 ≤ p) (_hq : 0 ≤ q) :
    hwHeterozygote p q ≤ 1 / 2 := by
  unfold hwHeterozygote
  nlinarith [sq_nonneg (p - q)]

-- ============================================================
-- Theorem 4: Maximum heterozygote frequency at p = q = 1/2
-- ============================================================

theorem hw_het_max_at_half :
    hwHeterozygote (1 / 2) (1 / 2) = 1 / 2 := by
  unfold hwHeterozygote; norm_num

-- ============================================================
-- Theorem 5: Homozygous genotype frequency is nonnegative
-- ============================================================

theorem hw_homoz_nonneg (p : ℝ) : 0 ≤ hwHomozygDom p := by
  unfold hwHomozygDom; positivity

-- ============================================================
-- Theorem 6: Heterozygote frequency is nonnegative
-- ============================================================

theorem hw_het_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ hwHeterozygote p q := by
  unfold hwHeterozygote; positivity

-- ============================================================
-- Theorem 7: Allele frequencies (A and a) sum to 1
-- ============================================================

theorem allele_freq_complement (nAA nAa naa : ℝ)
    (hn : nAA + nAa + naa ≠ 0) :
    alleleFreqFromCounts nAA nAa (nAA + nAa + naa) +
    alleleFreqFromCounts naa nAa (nAA + nAa + naa) = 1 := by
  unfold alleleFreqFromCounts
  field_simp
  ring

-- ============================================================
-- Theorem 8: If all genotypes share the same CL, pop CL = CL
-- ============================================================

theorem pop_cl_uniform (f1 f2 f3 CL : ℝ) (hf : f1 + f2 + f3 = 1) :
    popClearance f1 f2 f3 CL CL CL = CL := by
  unfold popClearance; linear_combination CL * hf

-- ============================================================
-- Theorem 9: Pure AA population → pop CL = CL_AA
-- ============================================================

theorem pop_cl_all_aa (CL_AA CL_Aa CL_aa : ℝ) :
    popClearance 1 0 0 CL_AA CL_Aa CL_aa = CL_AA := by
  unfold popClearance; ring

-- ============================================================
-- Theorem 10: Activity score at reference → CL unchanged
-- ============================================================

theorem cl_at_reference (CL_ref AS_ref : ℝ) (h : AS_ref ≠ 0) :
    clFromActivityScore CL_ref AS_ref AS_ref = CL_ref := by
  unfold clFromActivityScore; field_simp

-- ============================================================
-- Theorem 11: Higher activity score → higher clearance
-- ============================================================

theorem higher_as_higher_cl (CL_ref AS₁ AS₂ AS_ref : ℝ)
    (hCL : CL_ref > 0) (hRef : AS_ref > 0) (h : AS₁ < AS₂) :
    clFromActivityScore CL_ref AS₁ AS_ref <
    clFromActivityScore CL_ref AS₂ AS_ref := by
  unfold clFromActivityScore
  apply mul_lt_mul_of_pos_left _ hCL
  exact div_lt_div_of_pos_right h hRef

-- ============================================================
-- Theorem 12: Double activity score → double clearance
-- ============================================================

theorem double_as_double_cl (CL_ref AS AS_ref : ℝ) (hRef : AS_ref ≠ 0) :
    clFromActivityScore CL_ref (2 * AS) AS_ref =
    2 * clFromActivityScore CL_ref AS AS_ref := by
  unfold clFromActivityScore; field_simp
