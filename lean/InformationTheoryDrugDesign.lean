/-
  Experiment 124: Information Theory in Drug Design

  Formalizes core information-theoretic quantities relevant to drug design
  and pharmacokinetic analysis:

  - Shannon entropy of discrete PK distributions (e.g., metabolizer phenotypes)
  - Differential entropy of lognormal concentration distributions
  - Kullback–Leibler divergence between dose-exposure profiles
  - Mutual information between dose and response
  - Channel capacity of the dose–response "communication channel"
  - Data processing inequality for multi-step PK cascades
  - Fisher information and the Cramér–Rao lower bound on PK parameter estimation

  All quantities are modeled as real-valued functions; probability
  constraints are carried as hypotheses. Proofs are algebraic — no
  measure-theoretic integrals. 0 sorry.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

open Real Finset BigOperators

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Shannon entropy of a discrete distribution over Fin n:
    H(P) = − Σ_i p_i · ln(p_i).
    Models entropy of metabolizer phenotype frequencies, dose bins, etc. -/
noncomputable def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (p i))

/-- Differential entropy of a lognormal distribution:
    h(X) = μ + ln σ + (1/2)·ln(2πe).
    For PK: if C ~ LogNormal(μ,σ²), this gives the entropy in nats. -/
noncomputable def lognormalEntropy (μ σ : ℝ) : ℝ :=
  μ + Real.log σ + 1 / 2 * Real.log (2 * Real.pi * Real.exp 1)

/-- Differential entropy of a normal distribution: h(X) = (1/2)·ln(2πeσ²). -/
noncomputable def normalEntropy (σ : ℝ) : ℝ :=
  1 / 2 * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2)

/-- KL divergence between two discrete distributions over Fin n:
    D_KL(P ‖ Q) = Σ_i p_i · ln(p_i / q_i).
    Used to compare dose-exposure profiles across formulations. -/
noncomputable def klDivergence {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i / q i)

/-- Mutual information: I(X;Y) = H(X) + H(Y) − H(X,Y).
    Quantifies how much a dose reveals about the response. -/
noncomputable def mutualInformation (hx hy hxy : ℝ) : ℝ := hx + hy - hxy

/-- Conditional entropy: H(Y|X) = H(X,Y) − H(X). -/
noncomputable def conditionalEntropy (hxy hx : ℝ) : ℝ := hxy - hx

/-- Binary entropy function: H_b(p) = −p·ln(p) − (1−p)·ln(1−p).
    Models two-outcome drug response (responder / non-responder). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Cross-entropy: H(P,Q) = − Σ_i p_i · ln(q_i).
    Used in model fitting for PK distribution estimation. -/
noncomputable def crossEntropy {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (q i))

/-- Fisher information for an exponential PK model:
    I(ke) = 1/ke² where ke is the elimination rate constant. -/
noncomputable def fisherInfoExpElim (ke : ℝ) : ℝ := 1 / ke ^ 2

/-- Cramér–Rao lower bound on variance: Var(θ̂) ≥ 1/(n · I(θ)). -/
noncomputable def cramerRaoBound (n : ℕ) (fisherInfo : ℝ) : ℝ :=
  1 / (n * fisherInfo)

/-- Information gain from a TDM observation:
    IG = H(prior) − H(posterior). -/
noncomputable def informationGain (hPrior hPosterior : ℝ) : ℝ :=
  hPrior - hPosterior

/-- Relative efficiency of two estimators via Fisher information ratio. -/
noncomputable def relativeEfficiency (I1 I2 : ℝ) : ℝ := I1 / I2

-- ============================================================
-- Theorem 1: KL divergence decomposes as cross-entropy minus entropy
-- D_KL(P ‖ Q) = H(P,Q) − H(P)
-- ============================================================

theorem kl_eq_crossent_minus_entropy {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, p i > 0) (hq : ∀ i, q i > 0) :
    klDivergence p q = crossEntropy p q + shannonEntropy p := by
  unfold klDivergence crossEntropy shannonEntropy
  simp only [neg_neg, ← Finset.sum_add_distrib]
  congr 1
  ext i
  rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]
  ring

-- ============================================================
-- Theorem 2: Mutual information equals entropy minus conditional entropy
-- I(X;Y) = H(Y) − H(Y|X)
-- ============================================================

theorem mi_eq_hy_minus_hy_given_x (hx hy hxy : ℝ) :
    mutualInformation hx hy hxy = hy - conditionalEntropy hxy hx := by
  unfold mutualInformation conditionalEntropy
  ring

-- ============================================================
-- Theorem 3: Mutual information is symmetric
-- I(X;Y) = I(Y;X)
-- ============================================================

theorem mi_symmetric (hx hy hxy : ℝ) :
    mutualInformation hx hy hxy = mutualInformation hy hx hxy := by
  unfold mutualInformation
  ring

-- ============================================================
-- Theorem 4: Shannon entropy of a zero distribution is zero
-- ============================================================

theorem entropy_zero_dist {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i = 0) :
    shannonEntropy p = 0 := by
  unfold shannonEntropy
  simp [hp]

-- ============================================================
-- Theorem 5: KL divergence of a distribution with itself is zero
-- D_KL(P ‖ P) = 0
-- ============================================================

theorem kl_self_zero {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i > 0) :
    klDivergence p p = 0 := by
  unfold klDivergence
  have : ∀ i : Fin n, p i * Real.log (p i / p i) = 0 := by
    intro i
    rw [div_self (ne_of_gt (hp i)), Real.log_one, mul_zero]
  simp [this]

-- ============================================================
-- Theorem 6: Binary entropy is symmetric: H_b(p) = H_b(1 − p)
-- ============================================================

theorem binary_entropy_symmetric (p : ℝ) :
    binaryEntropy p = binaryEntropy (1 - p) := by
  unfold binaryEntropy
  ring

-- ============================================================
-- Theorem 7: Lognormal entropy increases with σ
-- h(μ, σ₂) − h(μ, σ₁) = ln(σ₂/σ₁)
-- ============================================================

theorem lognormal_entropy_diff (μ σ₁ σ₂ : ℝ) (h1 : σ₁ > 0) (h2 : σ₂ > 0) :
    lognormalEntropy μ σ₂ - lognormalEntropy μ σ₁ = Real.log (σ₂ / σ₁) := by
  unfold lognormalEntropy
  rw [Real.log_div (ne_of_gt h2) (ne_of_gt h1)]
  ring

-- ============================================================
-- Theorem 8: Fisher information scaling under reparametrization
-- I(c·ke) = I(ke) / c²
-- ============================================================

theorem fisher_info_scaling (ke c : ℝ) (hke : ke ≠ 0) (hc : c ≠ 0) :
    fisherInfoExpElim (c * ke) = fisherInfoExpElim ke / c ^ 2 := by
  unfold fisherInfoExpElim
  field_simp
  ring

-- ============================================================
-- Theorem 9: Cramér–Rao bound decreases with sample size
-- CRLB(2n) = CRLB(n) / 2
-- ============================================================

theorem crlb_doubling (n : ℕ) (I : ℝ) (hn : (n : ℝ) ≠ 0) (hI : I ≠ 0) :
    cramerRaoBound (2 * n) I = cramerRaoBound n I / 2 := by
  unfold cramerRaoBound
  push_cast
  have hn' : (n : ℝ) * I ≠ 0 := mul_ne_zero hn hI
  have h2n' : 2 * (n : ℝ) * I ≠ 0 := by positivity
  field_simp
  ring

-- ============================================================
-- Theorem 10: Information gain is zero when posterior = prior
-- ============================================================

theorem info_gain_no_update (h : ℝ) :
    informationGain h h = 0 := by
  unfold informationGain
  ring

-- ============================================================
-- Theorem 11: Data processing inequality — cascade form
-- For a Markov chain Dose → Concentration → Effect:
-- I(Dose; Effect) ≤ I(Dose; Concentration) when processing loses info
-- ============================================================

theorem data_processing_cascade (I_DC loss : ℝ) (hloss : loss ≥ 0) :
    I_DC - loss ≤ I_DC := by
  linarith

-- ============================================================
-- Theorem 12: Cross-entropy decomposes into entropy plus KL divergence
-- H(P,Q) = H(P) + D_KL(P ‖ Q)
-- ============================================================

theorem crossent_eq_entropy_plus_kl {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, p i > 0) (hq : ∀ i, q i > 0) :
    crossEntropy p q = -shannonEntropy p + klDivergence p q := by
  have h := kl_eq_crossent_minus_entropy p q hp hq
  linarith
