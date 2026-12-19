import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed
namespace CRB

noncomputable def pulseVariation (hi lo : ℝ) : ℝ := 200 * (hi - lo) / (hi + lo)

/-- The respiratory metric is bounded throughout the admissible upstream parameter domain. -/
theorem pulseVariation_bounds {hi lo : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    0 ≤ pulseVariation hi lo ∧ pulseVariation hi lo < 200 := by
  have hp : 0 < hi + lo := by linarith
  unfold pulseVariation
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hp.le
  · apply (div_lt_iff₀ hp).2
    linarith

end CRB

-- Reviewed NSForge export, x0 = hi and x1 = lo in the same units.
-- Model SHA-256 b4f94d1cf8600c52af59eb7eede90481389ca3021f77b9d699de01bf4e594fb6
namespace PulseExport
namespace NSForgeExport
noncomputable def value (x0 x1 : ℝ) : ℝ := (((200 : ℝ) * (x0 - x1)) / (x0 + x1))
def admissible (x0 x1 : ℝ) : Prop := ((0 : ℝ) < x1) ∧ (x1 ≤ x0) ∧ ((x0 + x1) ≠ (0 : ℝ)) ∧ ((200 : ℝ) ≠ (0 : ℝ))
def satisfies (x0 x1 : ℝ) : Prop := (x0 = (x1 + (((value x0 x1) * (x0 + x1)) / (200 : ℝ))))
end NSForgeExport

open NSForgeExport

/-- The exported solution meets the original equation and inherits the existing bounds. -/
theorem solves_ppv {hi lo : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    admissible hi lo ∧ satisfies hi lo ∧
    value hi lo = CRB.pulseVariation hi lo ∧
    0 ≤ value hi lo ∧ value hi lo < 200 := by
  have hp : 0 < hi + lo := by linarith
  refine ⟨⟨hlo, hle, hp.ne', by norm_num⟩, ?_, rfl, CRB.pulseVariation_bounds hlo hle⟩
  unfold satisfies value
  field_simp [hp.ne']
  ring

end PulseExport

namespace PulseExport
open NSForgeExport

/-- Positive rescaling preserves the admissible solution. With a nonunit factor
the low pressure really changes, so PPV alone cannot recover both pressures. -/
theorem scale_ambiguity {hi lo k : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hk : 0 < k) (hne : k ≠ 1) :
    admissible (k * hi) (k * lo) ∧ satisfies (k * hi) (k * lo) ∧
    k * lo ≠ lo ∧ value (k * hi) (k * lo) = value hi lo := by
  obtain ⟨ha, hs, _⟩ := solves_ppv (mul_pos hk hlo) (mul_le_mul_of_nonneg_left hle hk.le)
  refine ⟨ha, hs, ?_, ?_⟩
  · intro he
    apply hne
    exact mul_right_cancel₀ hlo.ne' (he.trans (one_mul lo).symm)
  · unfold value
    rw [← mul_sub, ← mul_add, mul_left_comm (200 : ℝ) k]
    exact mul_div_mul_left _ _ hk.ne'

end PulseExport

/-! ## Twelve synchronous ECG leads from nine measuring potentials

R, L, F are right arm, left arm and left leg. C indexes the six chest
potentials. The driven right leg is outside this ideal observation map.
All equations apply pointwise in time, before lead-specific processing. -/
namespace ElectrodeProjection

structure Tracing where
  I : ℝ
  II : ℝ
  III : ℝ
  aVR : ℝ
  aVL : ℝ
  aVF : ℝ
  V : Fin 6 → ℝ

noncomputable def wilson (R L F : ℝ) : ℝ := (R + L + F) / 3

noncomputable def leads (R L F : ℝ) (C : Fin 6 → ℝ) : Tracing :=
  ⟨L - R, F - R, F - L, R - (L + F) / 2, L - (R + F) / 2, F - (R + L) / 2,
    fun i => C i - wilson R L F⟩

/-- I, II and V1–V6 generate the complete tracing. This relation also holds
for consistently mislabelled electrodes. -/
theorem from_basis (R L F : ℝ) (C : Fin 6 → ℝ) :
    let y := leads R L F C
    y = ⟨y.I, y.II, y.II - y.I, -(y.I + y.II) / 2,
      y.I - y.II / 2, y.II - y.I / 2, y.V⟩ := by
  simp only [leads, Tracing.mk.injEq, true_and, and_true]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Conversely every choice of the eight independent measurements has an
explicit realization at any chosen Wilson reference W. -/
theorem reconstruct (I II W : ℝ) (V : Fin 6 → ℝ) :
    let R := W - (I + II) / 3
    wilson R (R + I) (R + II) = W ∧
    leads R (R + I) (R + II) (fun i => V i + W) =
      ⟨I, II, II - I, -(I + II) / 2, I - II / 2, II - I / 2, V⟩ := by
  have hw : wilson (W - (I + II) / 3) (W - (I + II) / 3 + I)
      (W - (I + II) / 3 + II) = W := by unfold wilson; ring
  refine ⟨hw, ?_⟩
  simp only [leads, Tracing.mk.injEq, hw, add_sub_cancel_right]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, trivial⟩

/-- Complete characterization of indistinguishable electrode potentials.
The common offset is arbitrary at each instant. -/
theorem same_iff_common_shift (R L F R' L' F' : ℝ) (C C' : Fin 6 → ℝ) :
    leads R L F C = leads R' L' F' C' ↔
    ∃ k : ℝ, R' = R + k ∧ L' = L + k ∧ F' = F + k ∧ ∀ i, C' i = C i + k := by
  constructor
  · intro h
    have hl : L - R = L' - R' := congrArg Tracing.I h
    have hf : F - R = F' - R' := congrArg Tracing.II h
    refine ⟨R' - R, by ring, by linarith, by linarith, ?_⟩
    intro i
    have hc : C i - wilson R L F = C' i - wilson R' L' F' :=
      congrArg (fun y => y.V i) h
    unfold wilson at hc
    linarith
  · rintro ⟨k, rfl, rfl, rfl, hc⟩
    simp only [leads, wilson, Tracing.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
    funext i
    rw [hc]
    ring

/-- Exact pointwise signature of an isolated RA/LA exchange with all other
electrodes fixed. Observing the signature does not establish its cause. -/
theorem swap_arms (R L F : ℝ) (C : Fin 6 → ℝ) :
    let y := leads R L F C
    leads L R F C = ⟨-y.I, y.III, y.II, y.aVL, y.aVR, y.aVF, y.V⟩ := by
  simp only [leads, wilson, Tracing.mk.injEq, true_and]
  refine ⟨by ring, by ring, ?_⟩
  funext i
  ring

/-- A right-arm voltage perturbation shifts every Wilson-referenced lead.
A chest-only perturbation is local. Set one input change to zero to isolate
the other. Voltage changes need a separate geometric or contact model. -/
theorem perturbation (R L F dR : ℝ) (C dC : Fin 6 → ℝ) :
    let y := leads R L F C
    leads (R + dR) L F (C + dC) =
      ⟨y.I - dR, y.II - dR, y.III, y.aVR + dR, y.aVL - dR / 2, y.aVF - dR / 2,
       fun i => y.V i + dC i - dR / 3⟩ := by
  simp only [leads, wilson, Tracing.mk.injEq, Pi.add_apply, true_and]
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
  funext i
  ring

/-- Recover the relative lead-field vector from its projections only when
a calibrated source matrix and a left inverse are supplied. -/
theorem calibrated_recovery {n : ℕ}
    (P : Matrix (Fin n) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin n) ℝ)
    (h : B * P = 1) (w : Fin 3 → ℝ) :
    B.mulVec (P.mulVec w) = w := by
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- If the cardiac source stays in one plane, nonzero changes normal to the
plane in chest lead fields leave the full twelve-lead time series unchanged.
Lead fields are coefficients, not anatomical coordinates. -/
theorem planar_ambiguity (p : ℝ → Fin 3 → ℝ) (hp : ∀ t, p t 2 = 0)
    (R L F : ℝ → ℝ) (w : Fin 6 → Fin 3 → ℝ) (d : Fin 6 → ℝ)
    (hd : ∃ i, d i ≠ 0) :
    let w' := fun i => w i + Pi.single 2 (d i)
    w' ≠ w ∧ ∀ t,
      leads (R t) (L t) (F t) (fun i => dotProduct (p t) (w' i)) =
      leads (R t) (L t) (F t) (fun i => dotProduct (p t) (w i)) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hd
    have hz := congrFun (congrFun h i) 2
    simp only [Pi.add_apply, Pi.single_eq_same] at hz
    exact hi (by linarith)
  · intro t
    simp only [dotProduct_add, dotProduct_single, hp t, zero_mul, add_zero]

end ElectrodeProjection

/-! ## Pure rewiring of the same nine signals

A permutation maps a recorder socket to its source electrode. Sockets may
cross between limbs and chest. The driven right leg, simultaneous contact
changes and lead-specific filtering are outside this model. -/
namespace ElectrodeProjection

/-- The three limb sockets R, L, F in order, then six chest sockets. -/
abbrev Socket := Fin 3 ⊕ Fin 6

noncomputable def recordNine (x : Socket → ℝ) : Tracing :=
  leads (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (fun i => x (.inr i))

/-- Recover a representative from the eight independent leads at W = 0. -/
noncomputable def recoverNine (y : Tracing) : Socket → ℝ :=
  let R := 0 - (y.I + y.II) / 3
  fun
  | .inl i => ![R, R + y.I, R + y.II] i
  | .inr i => y.V i

noncomputable def rewire (σ : Equiv.Perm Socket) (y : Tracing) : Tracing :=
  recordNine (fun i => recoverNine y (σ i))

/-- On realizable inputs, reconstructing before a permutation gives the same
leads as routing the raw potentials. Reconstruct again and use the inverse to
restore all twelve leads, even when the Wilson reference changed. -/
theorem rewire_inverse (x : Socket → ℝ) (σ : Equiv.Perm Socket) :
    rewire σ (recordNine x) = recordNine (x ∘ σ) ∧
    rewire σ.symm (rewire σ (recordNine x)) = recordNine x := by
  have route (z : Socket → ℝ) (ρ : Equiv.Perm Socket) :
      rewire ρ (recordNine z) = recordNine (z ∘ ρ) := by
    have hrec : recordNine (recoverNine (recordNine z)) = recordNine z := by
      let y := recordNine z
      have hry := (reconstruct y.I y.II 0 y.V).2
      simp only [add_zero] at hry
      exact hry.trans (from_basis (z (.inl 0)) (z (.inl 1)) (z (.inl 2))
        (fun i => z (.inr i))).symm
    obtain ⟨k, hr, hl, hf, hc⟩ := (same_iff_common_shift _ _ _ _ _ _ _ _).mp hrec.symm
    have hs : ∀ i, recoverNine (recordNine z) i = z i + k := by
      rintro (i | i)
      · fin_cases i <;> assumption
      · exact hc i
    symm
    apply (same_iff_common_shift _ _ _ _ _ _ _ _).mpr
    exact ⟨k, hs (ρ (.inl 0)), hs (ρ (.inl 1)), hs (ρ (.inl 2)), fun i => hs (ρ (.inr i))⟩
  refine ⟨route x σ, ?_⟩
  rw [route, route]
  simp [Function.comp_def]

/-- Two permutations of a fixed input produce identical leads exactly when
the signals routed to each socket coincide. The sum of the nine potentials
is fixed by permutation, forcing the common shift to vanish. Apply this
pointwise across all times to compare two complete synchronized traces. -/
theorem rewire_eq_iff (x : Socket → ℝ) (σ τ : Equiv.Perm Socket) :
    rewire σ (recordNine x) = rewire τ (recordNine x) ↔ ∀ i, x (σ i) = x (τ i) := by
  rw [(rewire_inverse x σ).1, (rewire_inverse x τ).1]
  constructor
  · intro h
    obtain ⟨k, hr, hl, hf, hc⟩ := (same_iff_common_shift _ _ _ _ _ _ _ _).mp h
    have hs : ∀ i, x (τ i) = x (σ i) + k := by
      rintro (i | i)
      · fin_cases i <;> assumption
      · exact hc i
    have totals : (∑ i, x (τ i)) = ∑ i, (x (σ i) + k) :=
      Finset.sum_congr rfl fun i _ => hs i
    rw [Equiv.sum_comp τ x, Finset.sum_add_distrib, Equiv.sum_comp σ x] at totals
    have hz : k = 0 := by
      norm_num [Socket, nsmul_eq_mul] at totals
      exact totals
    intro i
    simpa only [hz, add_zero] using (hs i).symm
  · intro h
    exact congrArg recordNine (funext h)

end ElectrodeProjection

/-! ## Calibrated paths through synchronized signals

Coordinates are dimensionless fractions. None of the identities establishes
that a physical displacement produces an affine change in body potentials. -/
namespace ElectrodeProjection

/-- Interpolation in signal space, with a shared coordinate for every lead. -/
noncomputable def leadPath (a b : Tracing) (x : ℝ) : Tracing :=
  let f (u v : ℝ) := AffineMap.lineMap u v x
  ⟨f a.I b.I, f a.II b.II, f a.III b.III, f a.aVR b.aVR, f a.aVL b.aVL,
    f a.aVF b.aVF, fun i => f (a.V i) (b.V i)⟩

/-- The Wilson reference and all twelve leads respect the same interpolation
of nine potentials, even if several of the potentials change together. -/
theorem record_path (a b : Socket → ℝ) (x : ℝ) :
    recordNine (fun i => (1 - x) * a i + x * b i) =
      leadPath (recordNine a) (recordNine b) x := by
  simp only [recordNine, leads, wilson, leadPath, AffineMap.lineMap_apply_ring, Tracing.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
  funext i
  ring

/-- A necessary residual bound for one synchronized channel at one instant.
Lowercase a, b, y are the true signals. A, B, Y are their observations.
The interpolation error m is separate from all three observation errors. -/
theorem path_residual (x A B Y a b y m eA eB eY eM : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hmodel : y = (1 - x) * a + x * b + m)
    (ha : |A - a| ≤ eA) (hb : |B - b| ≤ eB) (hy : |Y - y| ≤ eY) (hm : |m| ≤ eM) :
    |Y - ((1 - x) * A + x * B)| ≤ eY + eM + (1 - x) * eA + x * eB := by
  have add {u v c d : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ d) : |u + v| ≤ c + d :=
    (abs_add_le u v).trans (add_le_add hu hv)
  have scale {w u c : ℝ} (hw : 0 ≤ w) (hu : |u| ≤ c) : |w * u| ≤ w * c := by
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left hu hw
  rw [abs_sub_comm] at ha hb
  rw [show Y - ((1 - x) * A + x * B) =
    (Y - y) + m + (1 - x) * (a - A) + x * (b - B) by rw [hmodel]; ring]
  exact add (add (add hy hm) (scale (sub_nonneg.mpr hx.2) ha)) (scale hx.1 hb)

/-- Two coordinates fitting the same reading cannot be farther apart than
their combined budgets divided by the measured endpoint contrast. -/
theorem path_diameter (x z A B Y dx dz : ℝ) (h : B ≠ A)
    (hx : |Y - ((1 - x) * A + x * B)| ≤ dx)
    (hz : |Y - ((1 - z) * A + z * B)| ≤ dz) :
    |x - z| ≤ (dx + dz) / |B - A| := by
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)), ← abs_mul,
    show (x - z) * (B - A) =
      -(Y - ((1 - x) * A + x * B)) + (Y - ((1 - z) * A + z * B)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  exact add_le_add hx hz

/-- Even strict monotonicity of the path parameter is insufficient.
The identity and the square agree at both ends. An interior reading at
one quarter on the affine path occurs at one half on the squared path. -/
theorem endpoint_ambiguity (A B : ℝ) (h : A ≠ B) :
    let f : ℝ → ℝ := AffineMap.lineMap A B
    let s : ℝ → ℝ := fun x => x ^ 2
    StrictMonoOn s (Set.Icc 0 1) ∧ f (s 0) = f 0 ∧ f (s 1) = f 1 ∧
      f (s (1/2)) = f (1/4) ∧ f (s (1/2)) ≠ f (1/2) := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro x hx z hz hxz
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hx.1, abs_of_nonneg hz.1])
  · rw [Ne, AffineMap.lineMap_eq_lineMap_iff]
    norm_num [h]

end ElectrodeProjection

/-! ## Ordered observations with bounded errors -/
namespace IntervalSelection

/-- A finite family of closed intervals admits one nondecreasing signal
through all observations exactly when no earlier lower bound exceeds a
later upper bound. Use the dual order on positions for a decreasing signal.
Repeated positions must share one value, including at calibration anchors. -/
theorem monotone_iff {ι α β : Type*} [Finite ι] [Preorder α] [LinearOrder β] [Nonempty β]
    (pos : ι → α) (lo hi : ι → β) :
    (∃ f : α → β, Monotone f ∧ ∀ i, f (pos i) ∈ Set.Icc (lo i) (hi i)) ↔
      ∀ i j, pos i ≤ pos j → lo i ≤ hi j := by
  constructor
  · rintro ⟨f, hf, h⟩ i j hij
    exact (h i).1.trans ((hf hij).trans (h j).2)
  · intro h
    classical
    let := Fintype.ofFinite ι
    -- A bottom for this data alone makes every prefix nonempty.
    obtain ⟨base, hbase⟩ := Finite.exists_ge lo
    let earlier (x : α) := insert base ((Finset.univ.filter (fun i => pos i ≤ x)).image lo)
    have ne (x) : (earlier x).Nonempty := Finset.insert_nonempty _ _
    refine ⟨fun x => (earlier x).max' (ne x), ?_, ?_⟩
    · intro x y hxy
      exact Finset.max'_subset (ne x) (Finset.insert_subset_insert _ (Finset.image_subset_image
        (Finset.monotone_filter_right _ fun _ _ hx => hx.trans hxy)))
    · intro j
      constructor
      · exact Finset.le_max' (earlier (pos j)) _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem lo (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩)))
      · apply Finset.max'_le
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hm
        · exact (hbase j).trans (h j j le_rfl)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact h i j (Finset.mem_filter.mp hi).2

end IntervalSelection

/-! ## Common conductivity and geometry scales in a diagonal volume conductor -/
namespace ElectrodeProjection

/-- Algebraic law for one electrode. The dimensional constant is left explicit.
Assume a homogeneous unbounded medium and a point source away from the electrode. -/
noncomputable def dipole (c : ℝ) (p r σ : Fin 3 → ℝ) : ℝ :=
  let d := ∑ i, r i ^ 2 / σ i
  c * (∑ i, p i * r i / σ i) / (Real.sqrt (σ 0 * σ 1 * σ 2) * d * Real.sqrt d)

/-- Simultaneous scale ambiguity. The same positive factors must be applied
to all electrodes and every time sample. No claim about boundaries or a PDE. -/
theorem torso_scaling (c : ℝ) (p r σ : Fin 3 → ℝ) {h k : ℝ}
    (hs : ∀ i, 0 < σ i) (hr : 0 < ∑ i, r i ^ 2 / σ i) (hh : 0 < h) (hk : 0 < k) :
    dipole c (fun i => k * h ^ 2 * p i) (fun i => h * r i) (fun i => k * σ i) =
      dipole c p r σ := by
  let d := ∑ i, r i ^ 2 / σ i
  let det := σ 0 * σ 1 * σ 2
  have hd : 0 < d := hr
  have ht : 0 < det := mul_pos (mul_pos (hs 0) (hs 1)) (hs 2)
  have num :
      (∑ i, k * h ^ 2 * p i * (h * r i) / (k * σ i)) =
      h ^ 3 * ∑ i, p i * r i / σ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k * h ^ 2 * p i * (h * r i) = k * (h ^ 3 * (p i * r i)) by ring,
      mul_div_mul_left _ _ hk.ne', mul_div_assoc]
  have norm : (∑ i, (h * r i) ^ 2 / (k * σ i)) = h ^ 2 / k * d := by
    unfold d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, div_mul_div_comm]
  have root (a b : ℝ) (ha : 0 < a) :
      Real.sqrt a * b * Real.sqrt b = b * Real.sqrt (a * b) := by
    rw [Real.sqrt_mul ha.le]; ring
  have den :
      Real.sqrt (k ^ 3 * det) * (h ^ 2 / k * d) * Real.sqrt (h ^ 2 / k * d) =
      h ^ 3 * (Real.sqrt det * d * Real.sqrt d) := by
    rw [root _ _ (by positivity), root _ _ ht,
      show k ^ 3 * det * (h ^ 2 / k * d) = (k * h) ^ 2 * (det * d) by field_simp,
      Real.sqrt_mul (sq_nonneg (k * h)), Real.sqrt_sq (mul_pos hk hh).le]
    field_simp
  have nonsingular : 0 < Real.sqrt det * d * Real.sqrt d := by positivity
  refine (div_eq_iff (show _ ≠ 0 from ?_)).mpr ?_
  · simp only [norm, show k * σ 0 * (k * σ 1) * (k * σ 2) = k ^ 3 * det by unfold det; ring, den]
    exact (mul_pos (pow_pos hh 3) nonsingular).ne'
  · simp only [dipole, norm, num,
      show k * σ 0 * (k * σ 1) * (k * σ 2) = k ^ 3 * det by unfold det; ring, den]
    change c * (h ^ 3 * _) =
      c * _ / (Real.sqrt det * d * Real.sqrt d) * (h ^ 3 * (Real.sqrt det * d * Real.sqrt d))
    rw [mul_left_comm (_ / _) (h ^ 3), div_mul_cancel₀ _ nonsingular.ne', mul_left_comm]

end ElectrodeProjection

/-! ## Worst remaining labels after one bounded scalar measurement -/
namespace IntervalSelection

/-- Each retained row contributes one closed interval. Different rows may
represent the same mechanism. Always apply deduplication after filtering. -/
def labels {ι α γ : Type*} [LinearOrder α] [DecidableEq γ] (s : Finset ι)
    (lo hi : ι → α) (label : ι → γ) (x : α) : Finset γ :=
  (s.filter fun i => lo i ≤ x ∧ x ≤ hi i).image label

/-- The exact maximum over the whole measurement line occurs at some lower
endpoint for nonempty s. Zero is also attained for an empty s. -/
theorem worst_labels {ι α γ : Type*} [LinearOrder α] [Nonempty α] [DecidableEq γ]
    (s : Finset ι) (lo hi : ι → α) (label : ι → γ) :
    IsGreatest (Set.range fun x => (labels s lo hi label x).card)
      (s.sup fun i => (labels s lo hi label (lo i)).card) := by
  constructor
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨x⟩ := ‹Nonempty α›
      exact ⟨x, by simp [labels]⟩
    · obtain ⟨i, _, h⟩ := Finset.sup_mem_of_nonempty
        (f := fun i => (labels s lo hi label (lo i)).card) hs
      exact ⟨lo i, h⟩
  · rintro _ ⟨x, rfl⟩
    let active := s.filter fun i => lo i ≤ x ∧ x ≤ hi i
    change (active.image label).card ≤ _
    rcases active.eq_empty_or_nonempty with h | hs
    · simp [h]
    obtain ⟨j, hj, latest⟩ := active.exists_max_image lo hs
    obtain ⟨hjs, hjx, _⟩ := Finset.mem_filter.mp hj
    refine Finset.le_sup_of_le hjs (Finset.card_le_card (Finset.image_subset_image ?_))
    intro i hi'
    obtain ⟨his, _, hxi⟩ := Finset.mem_filter.mp hi'
    exact Finset.mem_filter.mpr ⟨his, latest i hi', hjx.trans hxi⟩


/-- Some labels have at least one unbounded row. Keep them for every
numeric reading and remove their bounded rows before maximizing. -/
theorem worst_with_unknown {ι α γ : Type*} [LinearOrder α] [Nonempty α] [DecidableEq γ]
    (s : Finset ι) (lo hi : ι → α) (label : ι → γ) (unknown : Finset γ) :
    let known := s.filter fun i => label i ∉ unknown
    IsGreatest (Set.range fun x => (unknown ∪ labels s lo hi label x).card)
      (unknown.card + known.sup fun i => (labels known lo hi label (lo i)).card) := by
  intro known
  have count (x : α) : (unknown ∪ labels s lo hi label x).card =
      unknown.card + (labels known lo hi label x).card := by
    have keep : labels known lo hi label x = labels s lo hi label x \ unknown := by
      ext a
      simp only [known, labels, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, ⟨⟨his, hne⟩, hx⟩, rfl⟩
        exact ⟨⟨i, ⟨his, hx⟩, rfl⟩, hne⟩
      · rintro ⟨⟨i, ⟨his, hx⟩, rfl⟩, hne⟩
        exact ⟨i, ⟨⟨his, hne⟩, hx⟩, rfl⟩
    rw [keep, ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
      Finset.disjoint_sdiff]
  obtain ⟨⟨x, hx⟩, bound⟩ := worst_labels known lo hi label
  constructor
  · exact ⟨x, (count x).trans (congrArg (unknown.card + ·) hx)⟩
  · rintro _ ⟨y, rfl⟩
    exact (count y).le.trans (add_le_add le_rfl (bound ⟨y, rfl⟩))
end IntervalSelection

/-! ## A target lead held out of a simultaneous linear projection -/
namespace ElectrodeProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One instant, one common source s. Rows of A feed a signed prediction with weights w.
The target has field b. Keep the field mismatch explicit, including for approximate inverses. -/
theorem transfer_residual (A : Matrix ι κ ℝ) (b : κ → ℝ) (w : ι → ℝ)
    (s : κ → ℝ) (x eX : ι → ℝ) (y eY : ℝ)
    (hx : ∀ i, |x i - A.mulVec s i| ≤ eX i) (hy : |y - dotProduct b s| ≤ eY) :
    |y - dotProduct w x| ≤ eY + (∑ i, |w i| * eX i) +
      |dotProduct (b - Matrix.vecMul w A) s| := by
  have inputs : |dotProduct w (x - A.mulVec s)| ≤ ∑ i, |w i| * eX i := by
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  rw [show y - dotProduct w x =
      (y - dotProduct b s - dotProduct w (x - A.mulVec s)) +
        dotProduct (b - Matrix.vecMul w A) s by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, sub_dotProduct]
    ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hy inputs)) le_rfl)

/-- Exactly when w A = b, measurement errors alone bound the prediction error
for every unrestricted source. No rank assumption or constancy across time is required.
The converse uses unbounded scaling and need not hold on a restricted source set. -/
theorem source_uniform_iff (A : Matrix ι κ ℝ) (b : κ → ℝ) (w eX : ι → ℝ) (eY : ℝ)
    (hx0 : ∀ i, 0 ≤ eX i) (hy0 : 0 ≤ eY) :
    (∀ (s : κ → ℝ) (x : ι → ℝ) (y : ℝ),
      (∀ i, |x i - A.mulVec s i| ≤ eX i) → |y - dotProduct b s| ≤ eY →
        |y - dotProduct w x| ≤ eY + ∑ i, |w i| * eX i) ↔
      Matrix.vecMul w A = b := by
  constructor
  · intro h
    let budget := eY + ∑ i, |w i| * eX i
    have bound (t : κ → ℝ) :
        dotProduct b t - dotProduct (Matrix.vecMul w A) t ≤ budget := by
      rw [← Matrix.dotProduct_mulVec]
      exact (le_abs_self _).trans (h t (A.mulVec t) (dotProduct b t)
        (fun i => by simpa using hx0 i) (by simpa using hy0))
    apply dotProduct_eq
    intro s
    by_contra hne
    have hd := sub_ne_zero.mpr (Ne.symm hne)
    let c := (budget + 1) / (dotProduct b s - dotProduct (Matrix.vecMul w A) s)
    have scaled := bound (c • s)
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_sub] at scaled
    dsimp only [c] at scaled
    rw [div_mul_cancel₀ _ hd] at scaled
    exact (lt_add_one budget).not_ge scaled
  · intro h s x y hx hy
    simpa [h] using transfer_residual A b w s x eX y eY hx hy

open scoped Matrix.Norms.Operator in
/-- Bound the source using only the trusted channels and an approximate left inverse.
Matrix norms are maximum absolute row sums. Certified upper bounds r and ρ suffice. -/
theorem controls_source_bound [DecidableEq κ] (A : Matrix ι κ ℝ) (R : Matrix κ ι ℝ)
    (s : κ → ℝ) (x : ι → ℝ) (e r ρ : ℝ)
    (hx : ‖x - A.mulVec s‖ ≤ e) (hr : ‖R‖ ≤ r)
    (hρ : ‖1 - R * A‖ ≤ ρ) (hρ1 : ρ < 1) :
    ‖s‖ ≤ r * (‖x‖ + e) / (1 - ρ) := by
  have rev (u v : ι → ℝ) (h : ‖u - v‖ ≤ e) : ‖v‖ ≤ ‖u‖ + e := by
    have h1 := norm_sub_le u (u - v)
    rw [sub_sub_cancel] at h1
    exact h1.trans (add_le_add le_rfl h)
  have solve (u v : κ → ℝ) (hs : u + v = s) (hu : ‖u‖ ≤ ρ * ‖s‖)
      (hv : ‖v‖ ≤ r * (‖x‖ + e)) : ‖s‖ ≤ r * (‖x‖ + e) / (1 - ρ) := by
    have h := (norm_add_le u v).trans (add_le_add hu hv)
    rw [hs] at h
    apply (le_div_iff₀ (sub_pos.mpr hρ1)).2
    rw [mul_sub, mul_one, mul_comm _ ρ]
    exact sub_le_iff_le_add'.mpr h
  refine solve ((1 - R * A).mulVec s) (R.mulVec (A.mulVec s)) ?_ ?_ ?_
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
  · exact (Matrix.linfty_opNorm_mulVec (1 - R * A) s).trans
      (mul_le_mul_of_nonneg_right hρ (norm_nonneg s))
  · exact (Matrix.linfty_opNorm_mulVec R (A.mulVec s)).trans (mul_le_mul hr
      (rev x (A.mulVec s) hx) (norm_nonneg (A.mulVec s)) ((norm_nonneg R).trans hr))

end ElectrodeProjection
