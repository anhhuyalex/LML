/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Convex.Width
public import TauCeti.Probability.Distributions.Gaussian.Width
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MaximalDisjointFamily
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The dual Sudakov inequality

Let `γ` be the standard Gaussian measure on a finite-dimensional inner product space `E`, and let
`A` be a symmetric set. A translate of `A` satisfies `γ (v + A) ≥ exp (-‖v‖² / 2) γ A`. If `A` is
also convex and `γ A ≥ 2 / 3`, then the volume argument with `γ` in place of the Lebesgue measure
covers a ball of radius `R` by at most `exp (5 R² / ε²)` translates of `ε A`, in every dimension.

For a bounded set `T` with Gaussian width `w`, let `A` be the set of all `z` for which the linear
function `⟪·, z⟫` varies on `T` by at most `6 w`. By Markov's inequality `γ A ≥ 2 / 3`. This gives
the dual Sudakov inequality: a ball of radius `R` has a subset `F` with
`log #F ≤ 180 R² w² / ε²`, such that every point `x` of the ball has a `y ∈ F` for which
`⟪·, x - y⟫` varies on `T` by at most `ε`.

Sudakov's inequality follows without a comparison of Gaussian processes. If `x, y ∈ T` and
`⟪·, x - y⟫` varies on `T` by at most `ε²`, then `‖x - y‖² = ⟪x, x - y⟫ - ⟪y, x - y⟫ ≤ ε²`. So a net
of `T` at scale `√2 ε` is refined to a net at scale `ε` by covering each ball with the dual
inequality. Summing the geometric series gives a net `F` of `T` with `ε √(log #F) ≤ 27 w`.

## Main results

* `ProbabilityTheory.integral_comp_add_right_stdGaussian_of_even`: the mean of a translate of an
  even function, with the density `cosh ⟪x, v⟫`.
* `ProbabilityTheory.exp_neg_mul_measureReal_stdGaussian_le_vadd`: the measure of a translate.
* `ProbabilityTheory.exists_finset_subset_add_smul_log_card_le`: the covering of a ball by
  translates of a symmetric convex set.
* `ProbabilityTheory.exists_finset_forall_inner_sub_le_log_card_le`: the dual Sudakov inequality.
* `ProbabilityTheory.exists_finset_forall_norm_sub_le_log_card_le`: Sudakov's inequality.

## References

* R. van Handel, *Probability in High Dimension*, Problem 6.3.
* A. Pajor, N. Tomczak-Jaegermann, *Subspaces of small codimension of finite-dimensional Banach
  spaces*, Proc. Amer. Math. Soc. 97 (1986), 637-642.
-/

public section

open MeasureTheory Set Metric
open scoped Pointwise RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A T K : Set E}

/-- **The Gaussian mean of an even function around `v`** is `exp (-‖v‖² / 2)` times a mean around
`0` with the density `cosh ⟪x, v⟫`. -/
theorem integral_comp_add_right_stdGaussian_of_even {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (heven : g.Even) (v : E)
    (hint : Integrable (fun x => g (x + v)) (stdGaussian E)) :
    Integrable (fun x => Real.cosh ⟪x, v⟫ • g x) (stdGaussian E) ∧
      ∫ x, g (x + v) ∂stdGaussian E =
        Real.exp (-(‖v‖ ^ 2 / 2)) • ∫ x, Real.cosh ⟪x, v⟫ • g x ∂stdGaussian E := by
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  have hmp := e.measurePreserving_stdGaussian
  have he := e.toHomeomorph.measurableEmbedding
  let q : E → F := fun x => Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2) • g x
  have hq : ∫ x, g (x + v) ∂stdGaussian E = ∫ x, q x ∂stdGaussian E :=
    TauCeti.Probability.integral_comp_add_right_stdGaussian g v
  have hqi : Integrable q (stdGaussian E) := by
    have h := ((MeasurableEquiv.addRight v).measurableEmbedding.integrable_map_iff (g := g)).2 hint
    rw [MeasurableEquiv.coe_addRight,
      TauCeti.Probability.map_add_right_stdGaussian_eq_withDensity,
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, q]
  have hqn : ∫ x, q (-x) ∂stdGaussian E = ∫ x, q x ∂stdGaussian E := hmp.integral_comp he q
  have hqni : Integrable (fun x => q (-x)) (stdGaussian E) := (hmp.integrable_comp_emb he).2 hqi
  have hcosh (x : E) : Real.cosh ⟪x, v⟫ • g x =
      (Real.exp (‖v‖ ^ 2 / 2) / 2) • (q x + q (-x)) := by
    simp only [q, heven x, inner_neg_left, ← add_smul, smul_smul, Real.cosh_eq, sub_eq_add_neg,
      Real.exp_add, Real.exp_neg (‖v‖ ^ 2 / 2)]
    congr 1
    field_simp
  simp only [hcosh]
  refine ⟨(hqi.add hqni).smul _, ?_⟩
  have h1 : Real.exp (-(‖v‖ ^ 2 / 2)) * (Real.exp (‖v‖ ^ 2 / 2) / 2 * 2) = 1 := by
    rw [div_mul_cancel₀ _ two_ne_zero, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [integral_smul, integral_add hqi hqni, hqn, hq]
  simp only [← two_smul ℝ (∫ x, q x ∂stdGaussian E), smul_smul, h1, one_smul]

/-- **Translates of an even function.** The Gaussian mean of a nonnegative even function decreases
under a translation by `v` at most by the factor `exp (-‖v‖² / 2)`. -/
theorem exp_neg_mul_integral_le_integral_comp_add_right {g : E → ℝ} (hg : ∀ x, 0 ≤ g x)
    (heven : g.Even) (v : E) (hint : Integrable (fun x => g (x + v)) (stdGaussian E)) :
    Real.exp (-(‖v‖ ^ 2 / 2)) * ∫ x, g x ∂stdGaussian E ≤ ∫ x, g (x + v) ∂stdGaussian E := by
  obtain ⟨hi, h⟩ := integral_comp_add_right_stdGaussian_of_even heven v hint
  rw [h, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ hg) hi
    (ae_of_all _ fun x => ?_)) (Real.exp_pos _).le
  exact le_mul_of_one_le_left (hg x) (Real.one_le_cosh _)

/-- **The Gaussian measure of a translate of a symmetric set** `A` is at least
`exp (-‖v‖² / 2) γ A`. -/
theorem exp_neg_mul_measureReal_stdGaussian_le_vadd (hA : NullMeasurableSet A volume)
    (hs : -A = A) (v : E) :
    Real.exp (-(‖v‖ ^ 2 / 2)) * (stdGaussian E).real A ≤ (stdGaussian E).real (v +ᵥ A) := by
  have hac := TauCeti.Probability.stdGaussian_absolutelyContinuous_volume (E := E)
  have hA' := hA.mono_ac hac
  have hv : NullMeasurableSet (v +ᵥ A) (stdGaussian E) := (hA.vadd v).mono_ac hac
  have hpre (x : E) : A.indicator 1 (x + -v) = (v +ᵥ A).indicator (1 : E → ℝ) x :=
    indicator_eq_indicator (by rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]) rfl
  have h := exp_neg_mul_integral_le_integral_comp_add_right (g := A.indicator 1)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_eq_indicator (by rw [← mem_neg, hs]) rfl) (-v) (by
      simp only [hpre]
      exact (integrable_const 1).indicator₀ hv)
  simp only [hpre, norm_neg] at h
  simpa [integral_indicator₀ hA', integral_indicator₀ hv] using h

private theorem log_card_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : n * (Real.exp (-(2 * r)) * (2 / 3)) ≤ 1) : Real.log n ≤ 5 * r := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hn
    exact (Real.log_nonpos n.cast_nonneg h1).trans (by positivity)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : Real.log n - 2 * r + Real.log (2 / 3) ≤ 0 := by
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_one, Real.log_mul hn0.ne' (by positivity),
      Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at h1
    linarith
  have h2 := Real.log_le_log (by norm_num) hn'
  have h3 : 3 * Real.log 2 + 5 * Real.log (2 / 3) ≥ 0 := by
    have h4 : (0 : ℝ) ≤ Real.log (2 ^ 3 * (2 / 3) ^ 5) := Real.log_nonneg (by norm_num)
    rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h4
  linarith

/-- **Covering a ball by translates of a symmetric convex set.** Let `A` be a symmetric convex set
with standard Gaussian measure at least `2 / 3`, and let `K` be a subset of a ball of radius `R`.
Then `K` is covered by translates `y + ε A` with centers `y` in a finite set `F ⊆ K` with
`log #F ≤ 5 R² / ε²`. The bound does not depend on the dimension. -/
theorem exists_finset_subset_add_smul_log_card_le (hA : Convex ℝ A) (hs : -A = A)
    (hA' : 2 / 3 ≤ (stdGaussian E).real A) {c : E} {R ε : ℝ} (hK : K ⊆ closedBall c R)
    (hε : 0 < ε) :
    ∃ F : Finset E, ↑F ⊆ K ∧ K ⊆ ↑F + ε • A ∧ Real.log F.card ≤ 5 * (R ^ 2 / ε ^ 2) := by
  have hac := TauCeti.Probability.stdGaussian_absolutelyContinuous_volume (E := E)
  have hAm : NullMeasurableSet A volume := hA.nullMeasurableSet volume
  let V : E → Set E := fun x => ((2 / ε) • (x - c)) +ᵥ A
  have hV (x : E) (hx : x ∈ K) :
      Real.exp (-(2 * (R ^ 2 / ε ^ 2))) * (2 / 3) ≤ (stdGaussian E).real (V x) := by
    refine le_trans ?_ (exp_neg_mul_measureReal_stdGaussian_le_vadd hAm hs _)
    have hn : ‖x - c‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 (hK hx)) 2
    gcongr
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow]
    have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 / ε ^ 2)
    calc _ = 2 / ε ^ 2 * ‖x - c‖ ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨F, hFK, -, hF, hcard⟩ := exists_finset_pairwiseDisjoint_card_mul_le
    (μ := stdGaussian E) (V := V) (by positivity)
    (fun x _ => (hAm.vadd _).mono_ac hac) hV
  refine ⟨F, hFK, fun x hx => ?_, log_card_le (by positivity) (by simpa using hcard)⟩
  obtain ⟨y, hy, z, hzx, hzy⟩ := hF x hx
  obtain ⟨a, ha, rfl⟩ := mem_vadd_set.1 hzx
  obtain ⟨b, hb, hab⟩ := mem_vadd_set.1 hzy
  refine mem_add.2 ⟨y, hy, x - y, mem_smul_set.2 ⟨(2⁻¹ : ℝ) • b + (2⁻¹ : ℝ) • (-a),
    hA hb (by rwa [← mem_neg, hs]) (by norm_num) (by norm_num) (by norm_num), ?_⟩, by abel⟩
  have h : (2 / ε) • (x - y) = b - a := by
    rw [vadd_eq_add, vadd_eq_add] at hab
    rw [← sub_sub_sub_cancel_right x y c, smul_sub]
    exact (sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm b, hab, add_comm])).symm
  rw [← smul_add, ← sub_eq_add_neg, ← h]
  simp only [smul_smul]
  convert one_smul ℝ _ using 2
  field_simp

/-- The support function of a bounded set is integrable for the standard Gaussian measure. -/
theorem _root_.Bornology.IsBounded.integrable_realSupportFunction_stdGaussian
    (hT : Bornology.IsBounded T) : Integrable T.realSupportFunction (stdGaussian E) := by
  obtain ⟨R, hR⟩ := hT.subset_closedBall 0
  refine ((IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul (max R 0)).mono'
    (Set.continuous_realSupportFunction hT).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simpa using Set.abs_realSupportFunction_sub_le_of_subset_closedBall
    (hR.trans (closedBall_subset_closedBall (le_max_left R 0))) (le_max_right R 0) z 0

/-- The width of a bounded set in a standard Gaussian direction is integrable, and its mean is twice
the Gaussian width of the set. -/
theorem _root_.Bornology.IsBounded.integrable_and_integral_widthFunction_stdGaussian
    (hT : Bornology.IsBounded T) : Integrable T.widthFunction (stdGaussian E) ∧
      ∫ z, T.widthFunction z ∂stdGaussian E = 2 * T.gaussianWidth := by
  have hsi := hT.integrable_realSupportFunction_stdGaussian
  have he := (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving_stdGaussian
  have hemb := (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.measurableEmbedding
  have hneg : ∫ z, T.realSupportFunction (-z) ∂stdGaussian E = T.gaussianWidth :=
    (he.integral_comp hemb T.realSupportFunction).trans
      (Set.gaussianWidth_eq_integral_realSupportFunction T).symm
  have hsi' : Integrable (fun z => T.realSupportFunction (-z)) (stdGaussian E) :=
    (he.integrable_comp_emb hemb).2 hsi
  have h : T.widthFunction = fun z => T.realSupportFunction z + T.realSupportFunction (-z) :=
    funext fun z => Set.widthFunction_def T z
  rw [h]
  exact ⟨hsi.add hsi', by rw [integral_add hsi hsi', hneg,
    ← Set.gaussianWidth_eq_integral_realSupportFunction, two_mul]⟩

/-- By Markov's inequality, a linear function `⟪·, z⟫` with a standard Gaussian vector `z` varies on
`T` by at most `6` times the Gaussian width with probability at least `2 / 3`. -/
private theorem two_thirds_le_measureReal (hT : Bornology.IsBounded T) {a : ℝ} (ha : 0 < a)
    (hwa : 6 * T.gaussianWidth ≤ a) :
    2 / 3 ≤ (stdGaussian E).real {z | ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, z⟫ ≤ a} := by
  have hc := Set.continuous_widthFunction hT
  obtain ⟨hi, hint⟩ := hT.integrable_and_integral_widthFunction_stdGaussian
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z => Set.widthFunction_nonneg hT z) hi a
  rw [hint] at hmk
  have hcompl : (stdGaussian E).real {z | a ≤ Set.widthFunction T z}ᶜ =
      1 - (stdGaussian E).real {z | a ≤ Set.widthFunction T z} :=
    probReal_compl_eq_one_sub (measurableSet_le measurable_const hc.measurable)
  have hsub : {z | a ≤ Set.widthFunction T z}ᶜ ⊆ {z | ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, z⟫ ≤ a} := by
    intro z hz s hs t ht
    rw [mem_compl_iff, mem_ofPred_eq, not_le,
      Set.widthFunction_eq_realSupportFunction_sub hT] at hz
    exact (Set.le_realSupportFunction (sub_mem_sub hs ht)
      ((hT.sub hT).image_inner z).bddAbove).trans hz.le
  refine le_trans ?_ (measureReal_mono hsub)
  rw [hcompl]
  have : (stdGaussian E).real {z | a ≤ Set.widthFunction T z} ≤ 1 / 3 := by
    rw [← mul_le_mul_iff_right₀ ha]
    linarith
  linarith

private theorem exists_finset_forall_inner_sub_le_of_le (hT : Bornology.IsBounded T) {a : ℝ}
    (ha : 0 < a) (hwa : 6 * T.gaussianWidth ≤ a) {c : E} {R ε : ℝ} (hK : K ⊆ closedBall c R)
    (hε : 0 < ε) :
    ∃ F : Finset E, ↑F ⊆ K ∧ (∀ x ∈ K, ∃ y ∈ F, ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, x - y⟫ ≤ ε) ∧
      Real.log F.card ≤ 5 * (R ^ 2 * a ^ 2 / ε ^ 2) := by
  have hconv : Convex ℝ {z : E | ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, z⟫ ≤ a} := by
    simp only [ofPred_forall]
    exact convex_iInter₂ fun s _ => convex_iInter₂ fun t _ =>
      convex_halfSpace_le (innerSL ℝ (s - t)).isBoundedLinearMap.toIsLinearMap a
  have hsymm : -{z : E | ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, z⟫ ≤ a} =
      {z | ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, z⟫ ≤ a} := by
    ext z
    simp only [mem_neg, mem_ofPred_eq, inner_neg_right, ← inner_neg_left, neg_sub]
    exact ⟨fun h s hs t ht => h t ht s hs, fun h s hs t ht => h t ht s hs⟩
  obtain ⟨F, hFK, hF, hcard⟩ := exists_finset_subset_add_smul_log_card_le hconv hsymm
    (two_thirds_le_measureReal hT ha hwa) hK (div_pos hε ha)
  refine ⟨F, hFK, fun x hx => ?_, hcard.trans_eq (by field_simp)⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 (hF hx)
  obtain ⟨u, hu, rfl⟩ := mem_smul_set.1 hz
  refine ⟨y, hy, fun s hs t ht => ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_right]
  exact (mul_le_mul_of_nonneg_left (hu s hs t ht) (by positivity)).trans_eq (by field_simp)

/-- **The dual Sudakov inequality.** Let `T` be a bounded set with Gaussian width `w`, and let `K`
be a subset of a ball of radius `R`. Then there is a finite set `F ⊆ K` with
`log #F ≤ 180 R² w² / ε²` such that for every `x ∈ K` there is `y ∈ F` for which the linear function
`⟪·, x - y⟫` varies on `T` by at most `ε`. -/
theorem exists_finset_forall_inner_sub_le_log_card_le (hT : Bornology.IsBounded T) {c : E}
    {R ε : ℝ} (hK : K ⊆ closedBall c R) (hε : 0 < ε) :
    ∃ F : Finset E, ↑F ⊆ K ∧ (∀ x ∈ K, ∃ y ∈ F, ∀ s ∈ T, ∀ t ∈ T, ⟪s - t, x - y⟫ ≤ ε) ∧
      Real.log F.card ≤ 180 * (R ^ 2 * T.gaussianWidth ^ 2 / ε ^ 2) := by
  rcases (Set.gaussianWidth_nonneg hT).eq_or_lt with h0 | h0
  · obtain ⟨F, hFK, hF, hcard⟩ := exists_finset_forall_inner_sub_le_of_le hT
      (a := ε / (4 * (|R| + 1))) (by positivity) (by rw [← h0, mul_zero]; positivity) hK hε
    refine ⟨F, hFK, hF, ?_⟩
    have h1 : 5 * (R ^ 2 * (ε / (4 * (|R| + 1))) ^ 2 / ε ^ 2) ≤ 5 / 16 := by
      have h2 : R ^ 2 / (|R| + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), ← sq_abs R]
        exact pow_le_pow_left₀ (abs_nonneg R) (by linarith) 2
      calc _ = 5 / 16 * (R ^ 2 / (|R| + 1) ^ 2) := by field_simp; ring
        _ ≤ _ := by linarith
    have hle : F.card ≤ 1 := by
      by_contra! h2
      have h3 := Real.log_le_log two_pos (Nat.ofNat_le_cast.2 h2 : (2 : ℝ) ≤ F.card)
      linarith [Real.log_two_gt_d9]
    rw [← h0]
    simpa using Real.log_nonpos F.card.cast_nonneg (Nat.cast_le_one.2 hle)
  · obtain ⟨F, hFK, hF, hcard⟩ := exists_finset_forall_inner_sub_le_of_le hT
      (mul_pos (by norm_num) h0) le_rfl hK hε
    exact ⟨F, hFK, hF, hcard.trans_eq (by ring)⟩

/-- One step of the refinement of a net of `T` from the scale `√2 ε` to the scale `ε`. -/
private theorem exists_finset_net_refine (hT : Bornology.IsBounded T) {ε M : ℝ} (hε : 0 < ε)
    {F : Finset E} (hF : ∀ x ∈ T, ∃ y ∈ F, ‖x - y‖ ≤ √2 * ε)
    (hM : Real.log F.card ≤ M) :
    ∃ F' : Finset E, ↑F' ⊆ T ∧ (∀ x ∈ T, ∃ y ∈ F', ‖x - y‖ ≤ ε) ∧
      Real.log F'.card ≤ M + 360 * (T.gaussianWidth ^ 2 / ε ^ 2) := by
  classical
  choose G hGT hG hGcard using fun y : E => exists_finset_forall_inner_sub_le_log_card_le hT
    (K := T ∩ closedBall y (√2 * ε)) (inter_subset_right) (sq_pos_of_pos hε)
  obtain ⟨L, hL⟩ : ∃ L, L = 360 * (T.gaussianWidth ^ 2 / ε ^ 2) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ by positivity
  rw [← hL]
  have hGcard' (y : E) : ((G y).card : ℝ) ≤ Real.exp L := by
    refine (Real.le_exp_log _).trans (Real.exp_le_exp.2 ((hGcard y).trans_eq ?_))
    rw [mul_pow, Real.sq_sqrt zero_le_two, hL]
    field_simp
    ring
  refine ⟨F.biUnion G, ?_, fun x hx => ?_, ?_⟩
  · rw [Finset.coe_biUnion]
    exact iUnion₂_subset fun y _ => (hGT y).trans inter_subset_left
  · obtain ⟨y, hy, hxy⟩ := hF x hx
    obtain ⟨z, hz, hxz⟩ := hG y x ⟨hx, mem_closedBall_iff_norm.2 hxy⟩
    refine ⟨z, Finset.mem_biUnion.2 ⟨y, hy, hz⟩, ?_⟩
    have h := hxz x hx z (hGT y hz).1
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h
  · have hcard : ((F.biUnion G).card : ℝ) ≤ F.card * Real.exp L := by
      calc ((F.biUnion G).card : ℝ) ≤ ∑ y ∈ F, ((G y).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ _ := by simpa using Finset.sum_le_card_nsmul F _ _ fun y _ => hGcard' y
    rcases Nat.eq_zero_or_pos (F.biUnion G).card with h0 | h0
    · have : 0 ≤ Real.log F.card := Real.log_natCast_nonneg _
      rw [h0, Nat.cast_zero, Real.log_zero]
      linarith
    have hF0 : (F.card : ℝ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hcard
      exact (Nat.cast_pos.2 h0).not_ge hcard
    have h := Real.log_le_log (Nat.cast_pos.2 h0) hcard
    rw [Real.log_mul hF0 (Real.exp_ne_zero _), Real.log_exp] at h
    linarith

/-- **Sudakov's inequality from the dual Sudakov inequality.** A bounded set `T` with Gaussian width
`w` has, for every `ε > 0`, a finite `ε`-net `F ⊆ T` with `log #F ≤ 720 w² / ε²`, that is
`ε √(log #F) ≤ 27 w`. -/
theorem exists_finset_forall_norm_sub_le_log_card_le (hT : Bornology.IsBounded T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : Finset E, ↑F ⊆ T ∧ (∀ x ∈ T, ∃ y ∈ F, ‖x - y‖ ≤ ε) ∧
      Real.log F.card ≤ 720 * (T.gaussianWidth ^ 2 / ε ^ 2) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨∅, by simp⟩
  have key (n : ℕ) : ∀ ε : ℝ, 0 < ε → diam T ≤ √2 ^ n * ε →
      ∃ F : Finset E, ↑F ⊆ T ∧ (∀ x ∈ T, ∃ y ∈ F, ‖x - y‖ ≤ ε) ∧
        Real.log F.card ≤ 720 * (T.gaussianWidth ^ 2 / ε ^ 2) := by
    induction n with
    | zero =>
      intro ε hε h
      refine ⟨{t}, by simpa using ht, fun x hx => ⟨t, by simp, ?_⟩, by
        rw [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity⟩
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem hT hx ht).trans (by simpa using h)
    | succ n ih =>
      intro ε hε h
      obtain ⟨F, -, hF, hcard⟩ := ih (√2 * ε) (by positivity) (by rwa [← mul_assoc, ← pow_succ])
      obtain ⟨F', hFT', hF', hcard'⟩ := exists_finset_net_refine hT hε hF hcard
      refine ⟨F', hFT', hF', hcard'.trans_eq ?_⟩
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      field_simp
      ring
  have hlim := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_sqrt_two)
  obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop (diam T / ε)).exists
  exact key n ε hε ((div_le_iff₀ hε).1 hn)

end ProbabilityTheory
