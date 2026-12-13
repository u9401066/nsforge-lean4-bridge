import Mathlib.Tactic

/-!
# Experiment 034: Pain & Nociception Model

Formal verification of nociceptive balance during anesthesia.

## Clinical Context
- Nociception-Antinociception (NAN) balance determines hemodynamic response to pain
- Surgical stimulation generates nociceptive input (N)
- Opioids provide antinociception (A)
- Response = N - A: positive → sympathetic activation (↑HR, ↑BP)
- Nociceptive response index: NRI = sigmoid(N - A)
- Clinical goal: keep NRI in a safe zone (not too high = pain, not too low = overdose)
- Analgesia Nociception Index (ANI), Surgical Pleth Index (SPI) monitor this

## Model
  NRI = Emax × (N-A)^γ / ((N-A)^γ + C50^γ) when N > A
  NRI = 0 when N ≤ A
-/

/- NOTE (all Hill equation experiments): γ is modeled as ℕ for proof convenience.
   Clinical γ values are often non-integer (e.g., BIS γ=1.47, NMB γ=3-4).
   Qualitative properties (monotonicity, boundedness, synergy) are preserved.
   Quantitative sigmoid shape may differ slightly. See Exp 008 caveat. -/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Nociceptive balance: stimulus minus antinociception -/
noncomputable def nociBalance (N A : ℝ) : ℝ := N - A

/-- Nociceptive Response Index (sigmoid of positive balance) -/
noncomputable def nri (Emax balance C50 : ℝ) (γ : ℕ) : ℝ :=
  if balance ≤ 0 then 0
  else Emax * balance ^ γ / (balance ^ γ + C50 ^ γ)

/-- Simple linear pain score (0-10 scale) -/
noncomputable def painScore (stimulus threshold sensitivity : ℝ) : ℝ :=
  sensitivity * (stimulus - threshold)

-- ============================================================
-- Theorem 1: Sufficient analgesia → zero NRI
-- ============================================================

theorem sufficient_analgesia_zero_nri (Emax N A C50 : ℝ) (γ : ℕ)
    (h : A ≥ N) :
    nri Emax (nociBalance N A) C50 γ = 0 := by
  unfold nri nociBalance
  simp [show N - A ≤ 0 by linarith]

-- ============================================================
-- Theorem 2: No analgesia with stimulus → positive NRI
-- ============================================================

theorem stimulus_without_analgesia (Emax N C50 : ℝ) (γ : ℕ)
    (hEmax : Emax > 0) (hN : N > 0) (hC50 : C50 > 0) (hγ : γ ≥ 1) :
    nri Emax (nociBalance N 0) C50 γ > 0 := by
  unfold nri nociBalance
  simp only [sub_zero]
  rw [if_neg (by linarith : ¬N ≤ 0)]
  apply div_pos
  · exact mul_pos hEmax (pow_pos hN γ)
  · exact add_pos (pow_pos hN γ) (pow_pos hC50 γ)

-- ============================================================
-- Theorem 3: NRI is bounded by Emax
-- ============================================================

theorem nri_le_emax (Emax balance C50 : ℝ) (γ : ℕ)
    (hEmax : Emax > 0) (hC50 : C50 > 0) (hγ : γ ≥ 1) :
    nri Emax balance C50 γ ≤ Emax := by
  unfold nri
  split
  · linarith
  · rename_i h
    push_neg at h
    have hb : balance ^ γ > 0 := pow_pos h γ
    have hc : C50 ^ γ > 0 := pow_pos hC50 γ
    have hdenom : balance ^ γ + C50 ^ γ > 0 := add_pos hb hc
    rw [div_le_iff₀ hdenom]
    have : balance ^ γ ≤ balance ^ γ + C50 ^ γ := le_add_of_nonneg_right (le_of_lt hc)
    nlinarith

-- ============================================================
-- Theorem 4: More stimulus → higher NRI (when A fixed, balance > 0)
-- ============================================================

theorem more_stimulus_higher_balance (N₁ N₂ A : ℝ)
    (h : N₁ < N₂) :
    nociBalance N₁ A < nociBalance N₂ A := by
  unfold nociBalance; linarith

-- ============================================================
-- Theorem 5: More opioid → lower balance
-- ============================================================

theorem more_opioid_lower_balance (N A₁ A₂ : ℝ)
    (h : A₁ < A₂) :
    nociBalance N A₂ < nociBalance N A₁ := by
  unfold nociBalance; linarith

-- ============================================================
-- Theorem 6: Pain score is zero at threshold
-- ============================================================

theorem pain_zero_at_threshold (threshold sensitivity : ℝ) :
    painScore threshold threshold sensitivity = 0 := by
  unfold painScore; ring

-- ============================================================
-- Theorem 7: Pain score increases with stimulus
-- ============================================================

theorem pain_increases_with_stimulus (s₁ s₂ threshold sensitivity : ℝ)
    (hs : sensitivity > 0) (h : s₁ < s₂) :
    painScore s₁ threshold sensitivity < painScore s₂ threshold sensitivity := by
  unfold painScore; nlinarith

-- ============================================================
-- Theorem 8: Higher sensitivity → more pain for same stimulus
-- ============================================================

theorem higher_sensitivity_more_pain (stimulus threshold k₁ k₂ : ℝ)
    (hst : stimulus > threshold) (h : k₁ < k₂) :
    painScore stimulus threshold k₁ < painScore stimulus threshold k₂ := by
  unfold painScore; nlinarith

-- ============================================================
-- Theorem 9: Balance is antisymmetric
-- ============================================================

theorem balance_antisymmetric (N A : ℝ) :
    nociBalance N A = -nociBalance A N := by
  unfold nociBalance; ring

-- ============================================================
-- Theorem 10: Equal N and A → zero balance
-- ============================================================

theorem equal_stimulus_analgesia (N : ℝ) :
    nociBalance N N = 0 := by
  unfold nociBalance; ring

namespace StressDrive

/-- Bounds for the afferent drive before either temporal filter. -/
theorem attenuated {stimulus block attenuation : ℝ} (hs : 0 ≤ stimulus)
    (hb : block ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ attenuation) :
    stimulus * ((1 - block) / attenuation) ∈ Set.Icc 0 stimulus := by
  have hp : 0 < attenuation := by linarith
  exact ⟨mul_nonneg hs (div_nonneg (sub_nonneg.mpr hb.2) hp.le),
    mul_le_of_le_one_right hs ((div_le_one hp).mpr (by linarith [hb.1]))⟩

/-- A lag step stays inside a unit interval. Its residual after removal is
strictly positive for positive prior drive, despite zero current stimulus. -/
theorem lag_bounds {x y dt tau : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < dt) (ht : 0 < tau) :
    let z := x + dt / (tau + dt) * (y - x)
    z ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < x → 0 < z) := by
  have hp : 0 < tau + dt := by positivity
  dsimp
  rw [show x + dt / (tau + dt) * (y - x) = (tau*x + dt*y)/(tau+dt) by
    field_simp
    ring]
  have hn := mul_nonneg hd.le hy.1
  refine ⟨⟨div_nonneg (add_nonneg (mul_nonneg ht.le hx.1) hn) hp.le, (div_le_one hp).mpr ?_⟩, ?_⟩
  · exact add_le_add (mul_le_of_le_one_right ht.le hx.2) (mul_le_of_le_one_right hd.le hy.2)
  · intro h
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos ht h) hn) hp

end StressDrive

/-! ## S1. Only the response shape is shared with the Hill curve above.
No identity between the two stimuli or their physiological gains is assumed. -/
namespace ChemoReserve

namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := ((x0 * x1) / (x1 + (1 : ℝ)))
def admissible (x0 x1 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ ((x1 + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := ((((1 : ℝ) + x1) * (value x0 x1)) = (x0 * x1))
end NSForgeExport

open NSForgeExport

theorem as_hill {stimulus : ℝ} (reserve : ℝ) (hs : 0 ≤ stimulus) :
    value reserve stimulus = nri reserve stimulus 1 1 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, value, nri]
  · simp [value, nri, not_le.mpr h]

theorem recruitment {reserve stimulus : ℝ} (h : admissible reserve stimulus) :
    satisfies reserve stimulus ∧ value reserve stimulus ∈ Set.Icc 0 reserve ∧
    (value reserve stimulus = 0 ↔ reserve = 0 ∨ stimulus = 0) := by
  obtain ⟨hr, hs, hn⟩ := h
  refine ⟨?_, ⟨div_nonneg (mul_nonneg hr hs) (by positivity), ?_⟩, ?_⟩
  · unfold satisfies value
    rw [add_comm (1 : ℝ), mul_div_cancel₀ _ hn]
  · rcases hr.eq_or_lt with hzero | hpos
    · simp [← hzero, value]
    rw [as_hill reserve hs]
    exact nri_le_emax reserve stimulus 1 1 hpos zero_lt_one le_rfl
  · simp [value, div_eq_zero_iff, hn, mul_eq_zero]

open Filter Topology

/-- A positive reserve is approached from below at finite nonnegative stimulus. -/
theorem saturation {reserve : ℝ} (hr : 0 < reserve) :
    (∀ s : ℝ, 0 ≤ s → value reserve s < reserve) ∧
    Tendsto (value reserve) atTop (𝓝 reserve) := by
  have gap : ∀ s : ℝ, 0 ≤ s → reserve - reserve / (s + 1) = value reserve s := by
    intro s hs
    have hp : 0 < s + 1 := by positivity
    unfold value
    field_simp
    ring
  constructor
  · intro s hs
    rw [← gap s hs]
    exact sub_lt_self _ (div_pos hr (by positivity))
  · have ht : Tendsto (fun s : ℝ => s + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hz := (ht.const_div_atTop reserve).const_sub reserve
    rw [sub_zero] at hz
    exact hz.congr' ((eventually_ge_atTop (0 : ℝ)).mono gap)

end ChemoReserve

/-! ## N1. A dimensionless slow unavailable fraction, advanced by an
implicit two-state step. The fast factor is an independent input. -/
namespace JunctionState

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x1) + x2) / (((x0 * x1) + (x0 * x3)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ ((((x0 * x1) + (x0 * x3)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((value x0 x1 x2 x3) = (x2 + (x0 * ((x1 * ((1 : ℝ) - (value x0 x1 x2 x3))) - (x3 * (value x0 x1 x2 x3))))))
end NSForgeExport

open NSForgeExport

/-- With positive total exposure, use the existing bounded lag at unit time
constant and target x/(x+y). The zero-exposure case is the identity. -/
theorem implicit_step {dt entry prior recovery : ℝ}
    (h : admissible dt entry prior recovery) :
    satisfies dt entry prior recovery ∧
    value dt entry prior recovery ∈ Set.Icc 0 1 ∧
    (dt = 0 → value dt entry prior recovery = prior) := by
  obtain ⟨hp, hp', hd, he, hr, hn⟩ := h
  refine ⟨?_, ?_, by intro hz; simp [hz, value]⟩
  · unfold satisfies value
    field_simp
    ring
  · have hx := mul_nonneg hd he
    have hy := mul_nonneg hd hr
    rcases (add_nonneg hx hy).eq_or_lt with hz | hz
    · have hz' : dt * entry = 0 := by linarith
      have hz'' : dt * recovery = 0 := by linarith
      simpa [value, hz', hz''] using (show prior ∈ Set.Icc (0 : ℝ) 1 from ⟨hp, hp'⟩)
    · have hb := StressDrive.lag_bounds (x := prior) (tau := 1) ⟨hp, hp'⟩
        (y := dt * entry / (dt * entry + dt * recovery))
        ⟨div_nonneg hx hz.le, (div_le_one hz).mpr (le_add_of_nonneg_right hy)⟩ hz zero_lt_one
      have hm : prior + (dt * entry + dt * recovery) / (1 + (dt * entry + dt * recovery)) *
          (dt * entry / (dt * entry + dt * recovery) - prior) =
          value dt entry prior recovery := by
        suffices ∀ a z : ℝ, 0 < z →
            prior + z / (1 + z) * (a / z - prior) = (a + prior) / (z + 1) from
          this (dt * entry) (dt * entry + dt * recovery) hz
        intro a z hpos
        have hden : 0 < z + 1 := by positivity
        rw [add_comm (1 : ℝ)]
        field_simp
        ring
      rw [← hm]
      exact hb.1

theorem recovery_only {dt prior recovery : ℝ} (h : admissible dt 0 prior recovery) :
    value dt 0 prior recovery = prior / (dt * recovery + 1) ∧
    value dt 0 prior recovery ≤ prior ∧
    (0 < prior → 0 < dt → 0 < recovery → value dt 0 prior recovery < prior) := by
  obtain ⟨hp, _, hd, _, hr, _⟩ := h
  have ht : 0 < dt * recovery + 1 := by positivity
  simp only [value, mul_zero, zero_add]
  refine ⟨trivial, (div_le_iff₀ ht).mpr ?_, ?_⟩
  · linarith [mul_nonneg hp (mul_nonneg hd hr)]
  · intro h1 h2 h3
    exact (div_lt_iff₀ ht).mpr (by linarith [mul_pos h1 (mul_pos h2 h3)])

theorem fast_product {dt entry prior recovery fast : ℝ}
    (h : admissible dt entry prior recovery) (hf : fast ∈ Set.Icc 0 1) :
    fast * (1 - value dt entry prior recovery) ∈ Set.Icc 0 fast ∧
    fast * (1 - value dt entry prior recovery) ≤ 1 := by
  have hb := StressDrive.attenuated hf.1 (implicit_step h).2.1 (le_refl 1)
  rw [div_one] at hb
  exact ⟨hb, hb.2.trans hf.2⟩

end JunctionState

/-! ## L1. A normalized regional state follows a fixed target during
one implicit step. Only the scalar lag is shared with StressDrive. -/
namespace LungRecruitment

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((x0 * x2) + (x1 * x3)) / (x0 + x3))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ ((x0 + x3) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((x3 * ((value x0 x1 x2 x3) - x1)) = (x0 * (x2 - (value x0 x1 x2 x3))))
end NSForgeExport

open NSForgeExport

theorem implicit_step {dt prior target tau : ℝ}
    (h : admissible dt prior target tau) :
    satisfies dt prior target tau ∧ value dt prior target tau ∈ Set.Icc 0 1 ∧
    (dt = 0 → value dt prior target tau = prior) := by
  obtain ⟨hp, hp', hy, hy', hd, ht, hn⟩ := h
  have hm : value dt prior target tau = prior + dt / (tau + dt) * (target - prior) := by
    unfold value
    rw [add_comm tau dt]
    field_simp
    ring
  refine ⟨?_, ?_, by intro hz; rw [hm, hz]; simp⟩
  · unfold satisfies value
    field_simp
    ring
  · rw [hm]
    rcases hd.eq_or_lt with hz | hpos
    · simpa [← hz] using (show prior ∈ Set.Icc (0 : ℝ) 1 from ⟨hp, hp'⟩)
    · exact (StressDrive.lag_bounds ⟨hp, hp'⟩ ⟨hy, hy'⟩ hpos ht).1

/-- No reversal in either direction, even when dt exceeds tau. -/
theorem no_overshoot {dt prior target tau : ℝ} (h : admissible dt prior target tau) :
    let current := value dt prior target tau
    current ∈ Set.Icc (min prior target) (max prior target) ∧
    target - current = tau / (dt + tau) * (target - prior) := by
  obtain ⟨_, _, _, _, hd, ht, _⟩ := h
  have hden := add_pos_of_nonneg_of_pos hd ht
  dsimp only [value]
  refine ⟨⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩, ?_⟩
  · rw [mul_add, mul_comm (min prior target) dt]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hd)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le)
  · rw [mul_add (max prior target), mul_comm (max prior target) dt]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · field_simp
    ring

end LungRecruitment

/-! ## L2. Interpolate between residual and full patency.
The result is dimensionless. No flow or pressure law is assumed. -/
namespace LungPatency

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := (x1 * (((((0 : ℝ) - x0) * x2) + x0) + x2))
def admissible (x0 x1 x2 : ℝ) : Prop := (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x0 ≤ (1 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((value x0 x1 x2) = (x1 * (x2 + (((1 : ℝ) - x2) * x0))))
end NSForgeExport

open NSForgeExport

theorem bounds {fraction patency residual : ℝ} (h : admissible fraction patency residual) :
    satisfies fraction patency residual ∧
    value fraction patency residual ∈ Set.Icc (patency * residual) patency ∧
    value fraction patency residual ∈ Set.Icc 0 1 := by
  obtain ⟨hp, hp', hr, hr', hf, hf'⟩ := h
  have eq : satisfies fraction patency residual := by
    unfold satisfies value
    ring
  have hb := StressDrive.attenuated (sub_nonneg.mpr hr')
    (show 1 - fraction ∈ Set.Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr hf', sub_le_self _ hf⟩)
    (le_refl 1)
  rw [div_one, sub_sub_cancel] at hb
  have hlow : patency * residual ≤ value fraction patency residual := by
    rw [show value fraction patency residual = _ from eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.1) hp
  have hhigh : value fraction patency residual ≤ patency := by
    rw [show value fraction patency residual = _ from eq]
    exact mul_le_of_le_one_right hp (by linarith [hb.2])
  exact ⟨eq, ⟨hlow, hhigh⟩, (mul_nonneg hp hr).trans hlow, hhigh.trans hp'⟩

/-- Full regional collapse leaves the residual channel. Complete upstream
occlusion removes even this residual channel. -/
theorem endpoints (fraction patency residual : ℝ) :
    value 0 patency residual = patency * residual ∧
    value 1 patency residual = patency ∧ value fraction 0 residual = 0 ∧
    value fraction patency 0 = patency * fraction := by
  unfold value
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end LungPatency

/-! ## N5. Voltage shift, fast availability and a slow unavailable state.
The opening fraction is supplied externally. All voltages and the
positive slope parameter use the same units. -/
namespace EndplateShift

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := ((((x0 * x1) * x3) * (x2 - (1 : ℝ))) / ((((x0 * x1) * x2) - (x0 * x1)) - (1 : ℝ)))
def admissible (x0 x1 x2 x3 : ℝ) : Prop := (x3 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x1 ≤ (1 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x2 ≤ (1 : ℝ)) ∧ (((((x0 * x1) * x2) - (x0 * x1)) - (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := ((value x0 x1 x2 x3) = (((x0 * x1) * ((1 : ℝ) - x2)) * (x3 - (value x0 x1 x2 x3))))
end NSForgeExport

open NSForgeExport

variable {gain opening slow span dt k prior recovery slope : ℝ}

/-- Map the current balance to the existing bounded recruitment curve
with reserve span and stimulus equal to the effective conductance ratio. -/
theorem current_balance (hg : 0 ≤ gain) (ho : opening ∈ Set.Icc (0 : ℝ) 1)
    (hs : slow ∈ Set.Icc (0 : ℝ) 1) (hv : 0 ≤ span) :
    let shift := value gain opening slow span
    admissible gain opening slow span ∧ satisfies gain opening slow span ∧
    shift ∈ Set.Icc 0 span ∧
    (shift = 0 ↔ span = 0 ∨ gain = 0 ∨ opening = 0 ∨ slow = 1) := by
  intro shift
  let w := gain * opening * (1 - slow)
  have hw : 0 ≤ w := mul_nonneg (mul_nonneg hg ho.1) (sub_nonneg.mpr hs.2)
  have hp : 0 < w + 1 := by positivity
  have hn : gain * opening * slow - gain * opening - 1 ≠ 0 := by
    unfold w at hp
    linarith
  have eq : shift = ChemoReserve.NSForgeExport.value span w := by
    unfold shift value ChemoReserve.NSForgeExport.value
    rw [div_eq_div_iff hn hp.ne']
    unfold w
    ring
  obtain ⟨he, hb, hz⟩ := ChemoReserve.recruitment
    (show ChemoReserve.NSForgeExport.admissible span w from ⟨hv, hw, hp.ne'⟩)
  unfold ChemoReserve.NSForgeExport.satisfies at he
  rw [← eq] at he hb hz
  refine ⟨⟨hv, hg, ho.1, ho.2, hs.1, hs.2, hn⟩, ?_, hb, ?_⟩
  · change shift = w * (span - shift)
    linarith only [he]
  · rw [hz]
    unfold w
    simp only [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]

/-- Hold opening, span and gain fixed when comparing slow states. -/
theorem slow_attenuation (hg : 0 ≤ gain) (ho : opening ∈ Set.Icc (0 : ℝ) 1)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) (hv : 0 ≤ span) :
    value gain opening t span ≤ value gain opening s span := by
  obtain ⟨_, es, _⟩ := current_balance hg ho hs hv
  obtain ⟨_, et, bt, _⟩ := current_balance hg ho ht hv
  unfold satisfies at es et
  have hw := mul_nonneg hg ho.1
  have ht' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hst 1) hw) (sub_nonneg.mpr bt.2)
  by_contra! hlt
  have hs' := mul_le_mul_of_nonneg_left (sub_le_sub_left hlt.le span)
    (mul_nonneg hw (sub_nonneg.mpr hs.2))
  exact hlt.not_ge (et.le.trans (ht'.trans (hs'.trans es.ge)))

noncomputable def gate (voltage half slope : ℝ) : ℝ :=
  1 / (1 + Real.exp ((voltage - half) / slope))

/-- First advance the slow state, then evaluate the voltage shift and
the fast gate relative to its strictly positive resting value. -/
theorem availability (hg : 0 ≤ gain) (ho : opening ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 ≤ span) (hd : 0 ≤ dt) (hk : 0 ≤ k) (hp : prior ∈ Set.Icc (0 : ℝ) 1)
    (hr : 0 ≤ recovery) (hl : 0 < slope) (rest half : ℝ) :
    let s := JunctionState.NSForgeExport.value dt (k * opening) prior recovery
    let shift := value gain opening s span
    let q := gate (rest + shift) half slope / gate rest half slope
    JunctionState.NSForgeExport.satisfies dt (k * opening) prior recovery ∧
    s ∈ Set.Icc 0 1 ∧ admissible gain opening s span ∧
    0 < gate rest half slope ∧ q ∈ Set.Ioc 0 1 ∧
    q * (1 - s) ∈ Set.Icc 0 q ∧ q * (1 - s) ≤ 1 := by
  intro s shift q
  have he := mul_nonneg hk ho.1
  have hj := show JunctionState.NSForgeExport.admissible dt (k * opening) prior recovery
    from ⟨hp.1, hp.2, hd, he, hr, by positivity⟩
  obtain ⟨eq, bs, _⟩ := JunctionState.implicit_step hj
  obtain ⟨ha, _, bv, _⟩ := current_balance hg ho bs hv
  have pos (v : ℝ) : 0 < gate v half slope :=
    one_div_pos.mpr (add_pos zero_lt_one (Real.exp_pos _))
  have hm : gate (rest + shift) half slope ≤ gate rest half slope := by
    apply div_le_div_of_nonneg_left zero_le_one (add_pos zero_lt_one (Real.exp_pos _))
    apply add_le_add_right
    apply Real.exp_le_exp_of_le
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (le_add_of_nonneg_right bv.1) half) hl.le
  have bq : q ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (pos _) (pos _), (div_le_one (pos _)).mpr hm⟩
  exact ⟨eq, bs, ha, pos _, bq, JunctionState.fast_product hj
    (show q ∈ Set.Icc (0 : ℝ) 1 from ⟨bq.1.le, bq.2⟩)⟩

/-- With zero activation the resting fast gate is restored immediately.
A positive prior slow state remains positive at every finite step. -/
theorem washout (hg : 0 ≤ gain) (hv : 0 ≤ span) (hd : 0 ≤ dt)
    (hp : prior ∈ Set.Ioc (0 : ℝ) 1) (hr : 0 ≤ recovery)
    (hl : 0 < slope) (rest half : ℝ) :
    let s := JunctionState.NSForgeExport.value dt 0 prior recovery
    let shift := value gain 0 s span
    let q := gate (rest + shift) half slope / gate rest half slope
    0 < s ∧ s ≤ prior ∧ shift = 0 ∧ q = 1 ∧ q * (1 - s) ∈ Set.Ico 0 1 := by
  intro s shift q
  have hj := show JunctionState.NSForgeExport.admissible dt 0 prior recovery
    from ⟨hp.1.le, hp.2, hd, le_rfl, hr, by positivity⟩
  obtain ⟨eq, hle, _⟩ := JunctionState.recovery_only hj
  have hs : 0 < s := (div_pos hp.1 (show 0 < dt * recovery + 1 by positivity)).trans_eq eq.symm
  have h1 : s ≤ 1 := hle.trans hp.2
  have hz : shift = 0 := (current_balance hg (show (0 : ℝ) ∈ Set.Icc 0 1 from
    ⟨le_rfl, zero_le_one⟩) ⟨hs.le, h1⟩ hv).2.2.2.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hb : 0 < gate rest half slope := (availability hg
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hv hd
    (show (0 : ℝ) ≤ 0 from le_rfl) ⟨hp.1.le, hp.2⟩ hr hl rest half).2.2.2.1
  have hq : q = 1 := by
    unfold q
    rw [hz, add_zero, div_self hb.ne']
  refine ⟨hs, hle, hz, hq, ?_⟩
  rw [hq, one_mul]
  exact ⟨sub_nonneg.mpr h1, sub_lt_self _ hs⟩

end EndplateShift

/-! ## M7. Methemoglobin fraction after a local redox interval.
Hold the total heme and CO-bound amount fixed during this interval.
M1 uses only non-CO sites. M7 reports against all sites. -/
namespace HemeRedoxShare

namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((((((0 : ℝ) - x0) * x1) * x2) + (x1 * x2)) + x3) / (((x1 * x2) + (x1 * x4)) + (1 : ℝ)))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 ≥ (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ ((x0 + x3) ≤ (1 : ℝ)) ∧ (x1 ≥ (0 : ℝ)) ∧ (x2 ≥ (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ)) ∧ ((((x1 * x2) + (x1 * x4)) + (1 : ℝ)) ≠ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := ((value x0 x1 x2 x3 x4) = (x3 + (x1 * ((x2 * (((1 : ℝ) - x0) - (value x0 x1 x2 x3 x4))) - (x4 * (value x0 x1 x2 x3 x4))))))
end NSForgeExport

open NSForgeExport

variable {c t a m b : ℝ}

/-- Evaluate M1 only on a nonempty non-CO pool. At complete CO
occupancy the total-basis methemoglobin fraction is zero throughout. -/
theorem normalized_step (h : admissible c t a m b) :
    let final := value c t a m b
    satisfies c t a m b ∧ final ∈ Set.Icc 0 (1 - c) ∧
    (c = 1 → m = 0 ∧ final = 0) ∧
    (c < 1 →
      let prior := m / (1 - c)
      let slow := JunctionState.NSForgeExport.value t a prior b
      JunctionState.NSForgeExport.admissible t a prior b ∧
      JunctionState.NSForgeExport.satisfies t a prior b ∧
      slow ∈ Set.Icc 0 1 ∧ final = (1 - c) * slow) := by
  intro final
  obtain ⟨hc, hm, hs, ht, ha, hb, hd⟩ := h
  have he : satisfies c t a m b := by
    unfold satisfies value
    field_simp
    <;> ring
  have full (hz : c = 1) : m = 0 ∧ final = 0 := by
    have hm0 : m = 0 := by linarith
    exact ⟨hm0, by simp [final, value, hz, hm0]⟩
  have step (hlt : c < 1) :
      let prior := m / (1 - c)
      let slow := JunctionState.NSForgeExport.value t a prior b
      JunctionState.NSForgeExport.admissible t a prior b ∧
      JunctionState.NSForgeExport.satisfies t a prior b ∧
      slow ∈ Set.Icc 0 1 ∧ final = (1 - c) * slow := by
    intro prior slow
    have hp := sub_pos.mpr hlt
    have hj : JunctionState.NSForgeExport.admissible t a prior b :=
      ⟨div_nonneg hm hp.le, (div_le_one hp).mpr (by linarith), ht, ha, hb, hd⟩
    obtain ⟨eq, bound, _⟩ := JunctionState.implicit_step hj
    refine ⟨hj, eq, bound, ?_⟩
    unfold final value slow JunctionState.NSForgeExport.value prior
    field_simp
    <;> ring
  refine ⟨he, ?_, full, step⟩
  rcases (show c ≤ 1 by linarith).eq_or_lt with hz | hlt
  · rw [(full hz).2, hz, sub_self]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨_, _, bounds, eq⟩ := step hlt
    rw [eq]
    exact ⟨mul_nonneg (sub_nonneg.mpr hlt.le) bounds.1,
      mul_le_of_le_one_right (sub_nonneg.mpr hlt.le) bounds.2⟩

/-- Use opening inventories to describe the net redistribution by two
bounded transfers. Neither can spend a same-step incoming amount. -/
theorem reaction_ledger (h : admissible c t a m b) {H : ℝ} (hh : 0 < H) :
    let D := t * a + t * b + 1
    let C := H * c
    let M := H * m
    let F := H * (1 - c - m)
    let oxidized := F * (t * a / D)
    let reduced := M * (t * b / D)
    let final := value c t a m b
    oxidized ∈ Set.Icc 0 F ∧ reduced ∈ Set.Icc 0 M ∧
    M - reduced + oxidized = H * final ∧ F - oxidized + reduced = H * (1 - c - final) ∧
    (M - reduced + oxidized) + (F - oxidized + reduced) + C = H ∧
    H - (M - reduced + oxidized) - (F - oxidized + reduced) = C := by
  intro D C M F oxidized reduced final
  obtain ⟨hc, hm, hs, ht, ha, hb, hd⟩ := h
  have hx := mul_nonneg ht ha
  have hy := mul_nonneg ht hb
  have hp : 0 < D := by unfold D; positivity
  have hf : 0 ≤ F := mul_nonneg hh.le (by linarith)
  have hm' : 0 ≤ M := mul_nonneg hh.le hm
  have ox := (div_le_one hp).mpr (show t * a ≤ D by unfold D; linarith)
  have red := (div_le_one hp).mpr (show t * b ≤ D by unfold D; linarith)
  have eq : M - reduced + oxidized = H * final := by
    unfold reduced oxidized F M final value D
    field_simp
    <;> ring
  have sum : M + F + C = H := by unfold M F C; ring
  refine ⟨⟨mul_nonneg hf (div_nonneg hx hp.le), mul_le_of_le_one_right hf ox⟩,
    ⟨mul_nonneg hm' (div_nonneg hy hp.le), mul_le_of_le_one_right hm' red⟩,
    eq, ?_, by linarith only [sum], by linarith only [sum]⟩
  unfold C at sum
  linarith only [sum, eq]

/-- Using m as a prior over the entire population admits oxidation of
CO-bound sites. Multiplying the total-basis result by 1-c a second time
instead loses methemoglobin. A raw M1 output can also overstate it. -/
theorem denominator_bias (h : admissible c t a m b) :
    let final := value c t a m b
    let wrong := JunctionState.NSForgeExport.value t a m b
    wrong - final = c * t * a / (t * a + t * b + 1) ∧
    final - (1 - c) * final = c * final ∧
    (1 - c) * final ≤ final ∧ final ≤ wrong ∧
    (c < 1 →
      let slow := JunctionState.NSForgeExport.value t a (m / (1 - c)) b
      slow - final = c * slow ∧ final ≤ slow) := by
  intro final wrong
  obtain ⟨_, bounds, _, step⟩ := normalized_step h
  obtain ⟨hc, _, _, ht, ha, hb, hd⟩ := h
  have eq : wrong - final = c * t * a / (t * a + t * b + 1) := by
    unfold wrong final JunctionState.NSForgeExport.value value
    rw [← sub_div]
    ring
  refine ⟨eq, by ring, mul_le_of_le_one_left bounds.1 (sub_le_self _ hc),
    sub_nonneg.mp (by rw [eq]; positivity), ?_⟩
  intro hlt slow
  obtain ⟨_, _, hslow, he⟩ := step hlt
  change final = (1 - c) * slow at he
  rw [he]
  exact ⟨by unfold slow; ring, mul_le_of_le_one_left hslow.1 (sub_le_self _ hc)⟩

end HemeRedoxShare
