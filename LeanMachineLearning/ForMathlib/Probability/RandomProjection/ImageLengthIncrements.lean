/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.GaussianTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Increments of the length of a random image

Let `X i`, `i ∈ κ`, be independent random vectors in a real inner product space `E`, with isotropic
sub-Gaussian linear forms: for every unit vector `u` the variable `⟪X i, u⟫` is sub-Gaussian with
parameter `c` and has second moment `1`. Let `N x = √(∑ i, ⟪X i, x⟫ ^ 2)` be the length of the image
of `x` under the random linear map with rows `X i`. It is close to `√|κ| ‖x‖`, and the centered
process `N x - 𝔼 N x` has sub-Gaussian increments for the norm of `E`. This makes chaining
available; see `LeanMachineLearning.ForMathlib.Probability.RandomProjection.MatrixDeviation`.

For unit vectors `u` and `v` a large increment `N u - N v` is bounded by `N (u - v)`. A small one is
the quotient of `N u ^ 2 - N v ^ 2` and `N u + N v`. The numerator is a sum of products of the
orthogonal linear forms `⟪X i, u - v⟫` and `⟪X i, u + v⟫`, and Bernstein's inequality applies to it.

## Main results

* `ProbabilityTheory.measureReal_mul_norm_sub_le_abs_sqrt_sub_sqrt_le`: the tail of `N u - N v`.
* `ProbabilityTheory.hasSubgaussianMGF_sqrt_sum_inner_sq_sub`: the increments are sub-Gaussian.
* `ProbabilityTheory.measureReal_mul_lt_abs_sqrt_sub_mul_norm_le` and
  `ProbabilityTheory.abs_integral_sqrt_sum_inner_sq_sub_le`: one vector.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), Section 9.1.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

private theorem log_seven_le : log 7 ≤ 2 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  rw [log_le_iff_le_exp (by norm_num), h]
  nlinarith [exp_one_gt_d9]

/-- For unit vectors `u` and `v`, and `r ≤ s`, the distance of `r u` and `s v` is at least
`r ‖u - v‖`. -/
private theorem mul_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    r * ‖u - v‖ ≤ ‖r • u - s • v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h : ⟪u, v⟫ ≤ 1 := by simpa [hu, hv] using real_inner_le_norm u v
  rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul]
  rw [norm_smul, hu, hv, inner_smul_left]
  rw [inner_smul_right, norm_of_nonneg hr, norm_of_nonneg (hr.trans hrs)]
  simp only [conj_trivial]
  nlinarith [mul_nonneg hr (sub_nonneg.2 hrs), sq_nonneg (s - r),
    mul_nonneg (mul_nonneg hr (sub_nonneg.2 hrs)) (sub_nonneg.2 h)]

/-- For `t² ≤ 2 d` and `c ≥ 1`, the two exponents in the bound for the small increments are at least
`t² / (540 c²)`. -/
private theorem small_deviation_exponents {c d t : ℝ} (hc : 1 ≤ c) (hd : 0 < d) (ht : 0 < t)
    (htd : t ^ 2 ≤ 2 * d) :
    (540 * c ^ 2)⁻¹ * t ^ 2 ≤ (t * √d / 4) ^ 2 / (32 * (d * c ^ 2) + 4 * c * (t * √d / 4)) ∧
      (540 * c ^ 2)⁻¹ * t ^ 2 ≤ (36 * c ^ 2)⁻¹ * (√d / 2) ^ 2 := by
  have h1 : t * √d ≤ 3 / 2 * d := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_sqrt hd.le]
    nlinarith
  constructor
  · rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), div_pow]
    rw [mul_pow, sq_sqrt hd.le]
    have h3 : c * (t * √d) ≤ c ^ 2 * (3 / 2 * d) :=
      mul_le_mul (by nlinarith) h1 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    have h5 : 0 ≤ t ^ 2 * (c ^ 2 * d) := by positivity
    linarith
  · rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_pow, sq_sqrt hd.le]
    nlinarith [mul_le_mul_of_nonneg_left htd (sq_nonneg c),
      mul_nonneg (sq_nonneg c) hd.le]

namespace ProbabilityTheory

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {X : κ → Ω → E} {c : ℝ≥0}

/-- Multiplication by `r` multiplies the standard deviation proxy by `|r|`. -/
theorem HasSubgaussianMGF.const_mul_sq {Y : Ω → ℝ} {a : ℝ≥0} (h : HasSubgaussianMGF Y (a ^ 2) μ)
    (r : ℝ) : HasSubgaussianMGF (fun ω ↦ r * Y ω) ((‖r‖₊ * a) ^ 2) μ := by
  convert h.const_mul r using 1
  ext
  rw [mul_pow, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
  rw [norm_eq_abs, sq_abs]
  rfl

/-- The reverse triangle inequality for the Euclidean norm. -/
private theorem abs_sqrt_sum_sq_sub_sqrt_sum_sq_le (a b : κ → ℝ) :
    |√(∑ i, a i ^ 2) - √(∑ i, b i ^ 2)| ≤ √(∑ i, (a i - b i) ^ 2) := by
  simpa [EuclideanSpace.norm_eq] using
    abs_norm_sub_norm_le (WithLp.toLp 2 a : EuclideanSpace ℝ κ) (WithLp.toLp 2 b)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The length of the image is homogeneous. -/
private theorem sqrt_sum_inner_smul_sq (Y : κ → E) (z : E) {r : ℝ} (hr : 0 ≤ r) :
    √(∑ i, ⟪Y i, r • z⟫ ^ 2) = r * √(∑ i, ⟪Y i, z⟫ ^ 2) := by
  simp only [inner_smul_right, mul_pow, ← Finset.mul_sum]
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hr]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The linear forms of a row, for any vector. -/
private theorem hasSubgaussianMGF_inner_of_isotropic {Y : Ω → E}
    (hsub : ∀ x, ‖x‖ = 1 → HasSubgaussianMGF (fun ω ↦ ⟪Y ω, x⟫) c μ)
    (hiso : ∀ x, ‖x‖ = 1 → ∫ ω, ⟪Y ω, x⟫ ^ 2 ∂μ = 1) [IsProbabilityMeasure μ] (x : E) :
    HasSubgaussianMGF (fun ω ↦ ⟪Y ω, x⟫) (‖x‖₊ ^ 2 * c) μ ∧ ∫ ω, ⟪Y ω, x⟫ ^ 2 ∂μ = ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := norm_smul_inv_norm hx
  have e (ω : Ω) : ⟪Y ω, x⟫ = ‖x‖ * ⟪Y ω, ‖x‖⁻¹ • x⟫ := by
    rw [inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  simp only [e]
  refine ⟨?_, by simp only [mul_pow, integral_const_mul, hiso _ hu, mul_one]⟩
  convert (hsub _ hu).const_mul ‖x‖ using 1
  rfl

variable (hX : iIndepFun X μ)
  (hsub : ∀ i x, ‖x‖ = 1 → HasSubgaussianMGF (fun ω ↦ ⟪X i ω, x⟫) c μ)
  (hiso : ∀ i x, ‖x‖ = 1 → ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ = 1)

include hX hsub hiso

/-- Bernstein's inequality for the rows, for a vector of any length. -/
private theorem measureReal_le_abs_sum_inner_sq_sub_le {x : E} {ρ : ℝ≥0} (hx : ‖x‖ ^ 2 ≤ ρ) {s : ℝ}
    (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |∑ i, ⟪X i ω, x⟫ ^ 2 - Fintype.card κ * ‖x‖ ^ 2|} ≤
      2 * exp (-(s ^ 2 / (32 * (Fintype.card κ * (ρ * c) ^ 2) + 4 * (ρ * c) * s))) := by
  have := hX.isProbabilityMeasure
  have h (i : κ) := hasSubgaussianMGF_inner_of_isotropic (hsub i) (hiso i) x
  have hind : iIndepFun (fun i ω ↦ ⟪X i ω, x⟫) μ :=
    hX.comp (fun _ y ↦ ⟪y, x⟫) fun _ ↦ (continuous_id.inner continuous_const).measurable
  have hρ : ‖x‖₊ ^ 2 * c ≤ ρ * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hx) c.coe_nonneg
  have key := HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le_exp hind
    (J := Finset.univ) (c := fun _ ↦ ρ * c) (b := ρ * c)
    (fun i _ ↦ (h i).1.mono hρ) (fun _ _ ↦ le_rfl) hs
  simpa only [(h _).2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    NNReal.coe_mul] using key

omit [Fintype κ] [OpensMeasurableSpace E] in
/-- A variance proxy for the linear forms `⟪X i, u⟫` of unit vectors with second moment `1` is at
least `1`. -/
theorem one_le_of_isotropic [Nonempty κ] {x : E} (hx : ‖x‖ = 1) : (1 : ℝ) ≤ c := by
  have := hX.isProbabilityMeasure
  exact (hiso (Classical.arbitrary κ) x hx).symm.trans_le (hsub _ x hx).integral_sq_le

/-- **The length of the image of a unit vector** is close to `√d`, for a matrix with `d` rows. -/
theorem measureReal_le_abs_sqrt_sum_inner_sq_sub_sqrt_le {x : E} (hx : ‖x‖ = 1) {t : ℝ}
    (ht : 0 < t) :
    μ.real {ω | t ≤ |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ)|} ≤
      2 * exp (-((36 * (c : ℝ) ^ 2)⁻¹ * t ^ 2)) := by
  have := hX.isProbabilityMeasure
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [ht.not_ge] using (exp_pos _).le
  have hc := one_le_of_isotropic hX hsub hiso hx
  set d : ℝ := (Fintype.card κ : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  have hs : 0 < max (t * √d) (t ^ 2) := lt_max_of_lt_right (by positivity)
  have key := measureReal_le_abs_sum_inner_sq_sub_le hX hsub hiso (x := x) (ρ := 1)
    (by simp [hx]) hs.le
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans (key.trans ?_)
  · have hS : 0 ≤ ∑ i, ⟪X i ω, x⟫ ^ 2 := by positivity
    have e : ∑ i, ⟪X i ω, x⟫ ^ 2 - d * ‖x‖ ^ 2 =
        (√(∑ i, ⟪X i ω, x⟫ ^ 2) - √d) * (√(∑ i, ⟪X i ω, x⟫ ^ 2) + √d) := by
      rw [hx, one_pow, mul_one]
      nlinarith [sq_sqrt hS, sq_sqrt hd.le]
    have h1 := sqrt_nonneg (∑ i, ⟪X i ω, x⟫ ^ 2)
    have h2 : |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √d| ≤ √(∑ i, ⟪X i ω, x⟫ ^ 2) + √d :=
      abs_le.2 ⟨by linarith [sqrt_nonneg d], by linarith [sqrt_nonneg d]⟩
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(∑ i, ⟪X i ω, x⟫ ^ 2) + √d)]
    refine max_le (mul_le_mul hω (by linarith) (sqrt_nonneg _) (abs_nonneg _)) ?_
    rw [sq]
    exact mul_le_mul hω (hω.trans h2) ht.le (abs_nonneg _)
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    generalize hsdef : max (t * √d) (t ^ 2) = s at hs
    have h1 : t ^ 2 * d ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (le_max_left (t * √d) (t ^ 2)) 2
      rwa [mul_pow, sq_sqrt hd.le, hsdef] at this
    have h2 : t ^ 2 * s ≤ s ^ 2 := by
      rw [sq s]
      exact mul_le_mul_of_nonneg_right (hsdef ▸ le_max_right _ _) hs.le
    have h3 : (c : ℝ) ≤ c ^ 2 := by nlinarith
    simp only [NNReal.coe_one, one_mul]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ (c : ℝ) ^ 2 * (s ^ 2 - t ^ 2 * d) := mul_nonneg (by positivity) (by linarith)
    have h5 : 0 ≤ (c : ℝ) ^ 2 * (s ^ 2 - t ^ 2 * s) := mul_nonneg (by positivity) (by linarith)
    have h6 : 0 ≤ ((c : ℝ) ^ 2 - c) * (t ^ 2 * s) := mul_nonneg (by linarith) (by positivity)
    linarith

/-- **Products of two orthogonal linear forms**, by polarization. -/
private theorem measureReal_le_abs_sum_inner_mul_inner_le {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ ≤ 1)
    (hpq : ⟪p, q⟫ = 0) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |∑ i, ⟪X i ω, p⟫ * ⟪X i ω, q⟫|} ≤
      4 * exp (-(r ^ 2 / (32 * (Fintype.card κ * (c : ℝ) ^ 2) + 4 * c * r))) := by
  have := hX.isProbabilityMeasure
  have h1 : ‖p + q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by rw [norm_add_sq_real, hp, hpq]; ring
  have h2 : ‖p - q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by rw [norm_sub_sq_real, hp, hpq]; ring
  have hq2 : 1 + ‖q‖ ^ 2 ≤ (2 : ℝ≥0) := by
    push_cast
    nlinarith [norm_nonneg q]
  have k1 := measureReal_le_abs_sum_inner_sq_sub_le hX hsub hiso (h1.trans_le hq2)
    (mul_nonneg zero_le_two hr)
  have k2 := measureReal_le_abs_sum_inner_sq_sub_le hX hsub hiso (h2.trans_le hq2)
    (mul_nonneg zero_le_two hr)
  have e : (2 * r) ^ 2 / (32 * (Fintype.card κ * ((2 : ℝ≥0) * c : ℝ) ^ 2) +
      4 * ((2 : ℝ≥0) * c) * (2 * r)) =
      r ^ 2 / (32 * (Fintype.card κ * (c : ℝ) ^ 2) + 4 * c * r) := by
    rw [← mul_div_mul_left _ (32 * (Fintype.card κ * (c : ℝ) ^ 2) + 4 * c * r) four_ne_zero]
    push_cast
    congr 1 <;> ring
  rw [e] at k1 k2
  refine (measureReal_mono (s₂ := {ω | 2 * r ≤ |∑ i, ⟪X i ω, p + q⟫ ^ 2 -
    Fintype.card κ * ‖p + q‖ ^ 2|} ∪ {ω | 2 * r ≤ |∑ i, ⟪X i ω, p - q⟫ ^ 2 -
      Fintype.card κ * ‖p - q‖ ^ 2|}) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add k1 k2).trans_eq (by ring)))
  have h3 : 4 * ∑ i, ⟪X i ω, p⟫ * ⟪X i ω, q⟫ =
      (∑ i, ⟪X i ω, p + q⟫ ^ 2 - Fintype.card κ * ‖p + q‖ ^ 2) -
        (∑ i, ⟪X i ω, p - q⟫ ^ 2 - Fintype.card κ * ‖p - q‖ ^ 2) := by
    rw [h1, h2, sub_sub_sub_cancel_right]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_right, inner_sub_right]
    ring
  simp only [Set.mem_ofPred_eq] at hω
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  have h4 := (abs_sub _ _).trans_lt (add_lt_add h.1 h.2)
  rw [← h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  linarith

/-- Large deviations of an increment: it is at most the length of the image of `u - v`. -/
private theorem measureReal_increment_le_of_le_sq [Nonempty κ] {u v : E} (hu : ‖u‖ = 1)
    (huv : u ≠ v) {t : ℝ} (ht : 0 < t) (htd : 2 * Fintype.card κ ≤ t ^ 2) :
    μ.real {ω | t * ‖u - v‖ ≤ |√(∑ i, ⟪X i ω, u⟫ ^ 2) - √(∑ i, ⟪X i ω, v⟫ ^ 2)|} ≤
      6 * exp (-((540 * (c : ℝ) ^ 2)⁻¹ * t ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hδ : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have hc := one_le_of_isotropic hX hsub hiso hu
  set d : ℝ := (Fintype.card κ : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set p := ‖u - v‖⁻¹ • (u - v)
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 huv)
  have huvp (y : E) : ⟪y, u - v⟫ = ‖u - v‖ * ⟪y, p⟫ := by
    rw [inner_smul_right, mul_inv_cancel_left₀ hδ.ne']
  have key := measureReal_le_abs_sum_inner_sq_sub_le hX hsub hiso (x := p) (ρ := 1)
    (by simp [hp]) (s := t ^ 2 / 2) (by positivity)
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans (key.trans ?_)
  · have h1 := hω.trans (abs_sqrt_sum_sq_sub_sqrt_sum_sq_le _ _)
    simp only [← inner_sub_right, huvp, mul_pow, ← Finset.mul_sum] at h1
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hδ.le, mul_comm t] at h1
    rw [mul_le_mul_iff_right₀ hδ, le_sqrt ht.le (by positivity)] at h1
    rw [hp]
    exact le_abs.2 (.inl (by linarith))
  · have h3 : (c : ℝ) ≤ c ^ 2 := by nlinarith
    refine mul_le_mul (by norm_num) (exp_le_exp.2 (neg_le_neg ?_)) (exp_pos _).le (by norm_num)
    simp only [NNReal.coe_one, one_mul]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 0 ≤ (c : ℝ) ^ 2 * t ^ 2 * (t ^ 2 - 2 * d) := mul_nonneg (by positivity)
      (by linarith)
    have h5 : 0 ≤ ((c : ℝ) ^ 2 - c) * (t ^ 2 * t ^ 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith [h4, h5, (by positivity : 0 ≤ (c : ℝ) ^ 2 * (t ^ 2 * t ^ 2))]

/-- Small deviations of an increment, from the factorization of the difference of the squares. -/
private theorem measureReal_increment_le_of_sq_le [Nonempty κ] {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : u ≠ v) {t : ℝ} (ht : 0 < t) (htd : t ^ 2 ≤ 2 * Fintype.card κ) :
    μ.real {ω | t * ‖u - v‖ ≤ |√(∑ i, ⟪X i ω, u⟫ ^ 2) - √(∑ i, ⟪X i ω, v⟫ ^ 2)|} ≤
      6 * exp (-((540 * (c : ℝ) ^ 2)⁻¹ * t ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hδ : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have hc := one_le_of_isotropic hX hsub hiso hu
  set d : ℝ := (Fintype.card κ : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  set p := ‖u - v‖⁻¹ • (u - v)
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 huv)
  have huvp (y : E) : ⟪y, u - v⟫ = ‖u - v‖ * ⟪y, p⟫ := by
    rw [inner_smul_right, mul_inv_cancel_left₀ hδ.ne']
  set q := (2 : ℝ)⁻¹ • (u + v)
  have hq : ‖q‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith [norm_add_le u v]
  have hpq : ⟪p, q⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, real_inner_comm, inner_add_left]
    rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [hu, hv, real_inner_comm u v]
    ring
  have k1 := measureReal_le_abs_sum_inner_mul_inner_le hX hsub hiso hp hq hpq
    (r := t * √d / 4) (by positivity)
  have k2 := measureReal_le_abs_sqrt_sum_inner_sq_sub_sqrt_le hX hsub hiso hu
    (t := √d / 2) (by positivity)
  refine (measureReal_mono (s₂ := {ω | t * √d / 4 ≤ |∑ i, ⟪X i ω, p⟫ * ⟪X i ω, q⟫|} ∪
    {ω | √d / 2 ≤ |√(∑ i, ⟪X i ω, u⟫ ^ 2) - √d|}) fun ω hω ↦ ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add k1 k2).trans ?_))
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
    set a := √(∑ i, ⟪X i ω, u⟫ ^ 2) with ha
    set b := √(∑ i, ⟪X i ω, v⟫ ^ 2) with hb
    have ha2 : √d / 2 < a := by linarith [(abs_lt.1 h.2).1]
    have hb0 : 0 ≤ b := sqrt_nonneg _
    have e : (a - b) * (a + b) = 2 * ‖u - v‖ * ∑ i, ⟪X i ω, p⟫ * ⟪X i ω, q⟫ := by
      have h1 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      rw [h1, ha, hb, sq_sqrt (by positivity)]
      rw [sq_sqrt (by positivity), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, ← mul_assoc ‖u - v‖, ← huvp, inner_smul_right]
      rw [inner_sub_right, inner_add_right]
      ring
    have h2 := congrArg abs e
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖u - v‖),
      abs_of_pos (by linarith [sqrt_nonneg d] : 0 < a + b)] at h2
    have h3 : t * ‖u - v‖ * (√d / 2) ≤ |a - b| * (a + b) :=
      mul_le_mul hω (by linarith) (by positivity) (abs_nonneg _)
    rw [h2] at h3
    nlinarith [mul_lt_mul_of_pos_left h.1 hδ]
  · obtain ⟨h2, h3⟩ := small_deviation_exponents hc hd ht htd
    have h4 := exp_le_exp.2 (neg_le_neg h2)
    have h5 := exp_le_exp.2 (neg_le_neg h3)
    linarith

/-- **The increments of the length of the image** of a unit vector have Gaussian tails. -/
theorem measureReal_mul_norm_sub_le_abs_sqrt_sub_sqrt_le {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t * ‖u - v‖ ≤ |√(∑ i, ⟪X i ω, u⟫ ^ 2) - √(∑ i, ⟪X i ω, v⟫ ^ 2)|} ≤
      6 * exp (-((540 * (c : ℝ) ^ 2)⁻¹ * t ^ 2)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa [(mul_pos ht (norm_pos_iff.2 (sub_ne_zero.2 huv))).not_ge] using (exp_pos _).le
  rcases le_total (2 * (Fintype.card κ : ℝ)) (t ^ 2) with htd | htd
  · exact measureReal_increment_le_of_le_sq hX hsub hiso hu huv ht htd
  · exact measureReal_increment_le_of_sq_le hX hsub hiso hu hv huv ht htd

omit [OpensMeasurableSpace E] in
/-- The length of the image of a vector is measurable. -/
private theorem aemeasurable_sqrt_sum_inner_sq (x : E) :
    AEMeasurable (fun ω ↦ √(∑ i, ⟪X i ω, x⟫ ^ 2)) μ :=
  have := hX.isProbabilityMeasure
  (Finset.aemeasurable_fun_sum _ fun i _ ↦
    (hasSubgaussianMGF_inner_of_isotropic (hsub i) (hiso i) x).1.aemeasurable.pow_const 2).sqrt

omit [OpensMeasurableSpace E] in
/-- The length of the image of a vector is integrable. -/
private theorem integrable_sqrt_sum_inner_sq (x : E) :
    Integrable (fun ω ↦ √(∑ i, ⟪X i ω, x⟫ ^ 2)) μ := by
  have := hX.isProbabilityMeasure
  refine ((memLp_two_iff_integrable_sq
    (aemeasurable_sqrt_sum_inner_sq hX hsub hiso x).aestronglyMeasurable).2 ?_).integrable
      one_le_two
  have h (ω : Ω) : √(∑ i, ⟪X i ω, x⟫ ^ 2) ^ 2 = ∑ i, ⟪X i ω, x⟫ ^ 2 := sq_sqrt (by positivity)
  simp only [h]
  exact integrable_finsetSum _ fun i _ ↦
    ((hasSubgaussianMGF_inner_of_isotropic (hsub i) (hiso i) x).1.memLp 2).integrable_sq

/-- The length of the image of a unit vector is sub-Gaussian after centering. -/
private theorem hasSubgaussianMGF_sqrt_sum_inner_sq_of_norm_eq_one {x : E}
    (hx : ‖x‖ = 1) (hc : c ≠ 0) :
    HasSubgaussianMGF (fun ω ↦ √(∑ i, ⟪X i ω, x⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x⟫ ^ 2) ∂μ)
        ((35 * c) ^ 2) μ ∧
      |∫ ω, √(∑ i, ⟪X i ω, x⟫ ^ 2) ∂μ - √(Fintype.card κ)| ≤ 12 * c := by
  have := hX.isProbabilityMeasure
  have hc0 : (0 : ℝ) < c := by positivity
  have hM := (aemeasurable_sqrt_sum_inner_sq hX hsub hiso x).sub_const √(Fintype.card κ)
  have hb : 0 < (36 * (c : ℝ) ^ 2)⁻¹ := by positivity
  have htail (t : ℝ) (ht : 0 < t) :=
    measureReal_le_abs_sqrt_sum_inner_sq_sub_sqrt_le hX hsub hiso hx ht
  have h := hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le hM hb htail
  obtain ⟨hi, hle⟩ := integrable_sq_and_integral_sq_le_of_measureReal_abs_ge_le hM hb htail
  have hL2 := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2 hi
  have hint := integrable_sqrt_sum_inner_sq hX hsub hiso x
  have hmean : ∫ ω, (√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ)) ∂μ =
      ∫ ω, √(∑ i, ⟪X i ω, x⟫ ^ 2) ∂μ - √(Fintype.card κ) := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have h3 : log (1 + 2) ≤ 2 := (log_le_log (by norm_num) (by norm_num)).trans log_seven_le
  constructor
  · simp only [hmean, sub_sub_sub_cancel_right] at h
    refine h.mono (Real.toNNReal_le_iff_le_coe.2 ?_)
    push_cast
    rw [div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (c : ℝ)), sq_nonneg (c : ℝ)]
  · rw [← hmean]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 := variance_nonneg (fun ω ↦ √(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ)) μ
    rw [variance_eq_sub hL2] at h4
    simp only [Pi.pow_apply] at h4
    rw [div_inv_eq_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (c : ℝ)), sq_nonneg (c : ℝ)]

/-- The increments between unit vectors are sub-Gaussian after centering. -/
private theorem hasSubgaussianMGF_sqrt_sub_sqrt_of_norm_eq_one {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : c ≠ 0) :
    HasSubgaussianMGF (fun ω ↦
      (√(∑ i, ⟪X i ω, u⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', u⟫ ^ 2) ∂μ) -
        (√(∑ i, ⟪X i ω, v⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', v⟫ ^ 2) ∂μ))
      ((136 * c * ‖u - v‖₊) ^ 2) μ := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne u v with rfl | huv
  · simp
  have hδ : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have hc0 : (0 : ℝ) < c := by positivity
  have hM (y : E) := aemeasurable_sqrt_sum_inner_sq hX hsub hiso y
  have hint (y : E) := integrable_sqrt_sum_inner_sq hX hsub hiso y
  have h := (hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le (C := 6)
    (((hM u).sub (hM v)).const_mul ‖u - v‖⁻¹) (b := (540 * (c : ℝ) ^ 2)⁻¹) (by positivity)
    fun t ht ↦ ?_).mono (c₂ := (136 * c) ^ 2) (Real.toNNReal_le_iff_le_coe.2 ?_)
  · convert h.const_mul_sq ‖u - v‖ using 1
    · ext ω
      simp only [Pi.sub_apply]
      rw [integral_const_mul, integral_sub (hint u) (hint v), ← mul_sub,
        mul_inv_cancel_left₀ hδ.ne']
      ring
    · rw [nnNorm_norm, mul_comm]
  · refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans
      (measureReal_mul_norm_sub_le_abs_sqrt_sub_sqrt_le hX hsub hiso hu hv huv ht)
    rwa [abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_eq_div, le_div_iff₀ hδ] at hω
  · have h7 : log (1 + 6) ≤ 2 := by norm_num [log_seven_le]
    push_cast
    rw [div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg (c : ℝ)), sq_nonneg (c : ℝ)]

/-- **The increments in the matrix deviation inequality** (Vershynin, *High-Dimensional
Probability*, Theorem 9.1.3). Let `X i`, `i ∈ κ`, be independent random vectors such that `⟪X i, u⟫`
is sub-Gaussian with parameter `c` and has second moment `1` for every unit vector `u`. Let `N x` be
the Euclidean length of `(⟪X i, x⟫)ᵢ`. Then `N x - N y`, minus its mean, is sub-Gaussian with the
standard deviation proxy `171 c ‖x - y‖`. -/
theorem hasSubgaussianMGF_sqrt_sum_inner_sq_sub (hc : c ≠ 0)
    (x y : E) :
    HasSubgaussianMGF (fun ω ↦
      (√(∑ i, ⟪X i ω, x⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x⟫ ^ 2) ∂μ) -
        (√(∑ i, ⟪X i ω, y⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', y⟫ ^ 2) ∂μ))
      ((171 * c * ‖x - y‖₊) ^ 2) μ := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · convert (this y x (le_of_not_ge hxy)).neg using 1
    · ext ω
      simp only [Pi.neg_apply, neg_sub]
    · rw [← nnNorm_neg, neg_sub]
  rcases eq_or_ne y 0 with rfl | hy
  · obtain rfl : x = 0 := norm_le_zero_iff.1 (hxy.trans_eq norm_zero)
    have := hX.isProbabilityMeasure
    simp
  have hv : ‖(‖y‖⁻¹ • y : E)‖ = 1 := norm_smul_inv_norm hy
  obtain ⟨u, hu, hxu⟩ : ∃ u : E, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨_, hv, by simp⟩
    · exact ⟨_, norm_smul_inv_norm hx, (smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x).symm⟩
  have hyv : y = ‖y‖ • (‖y‖⁻¹ • y) := (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) y).symm
  generalize ‖y‖⁻¹ • y = v at hv hyv
  have h1 := (hasSubgaussianMGF_sqrt_sub_sqrt_of_norm_eq_one hX hsub hiso hu hv hc).const_mul_sq
    ‖x‖
  have h2 := (hasSubgaussianMGF_sqrt_sum_inner_sq_of_norm_eq_one hX hsub hiso hv
    hc).1.const_mul_sq (‖x‖ - ‖y‖)
  have h3 : ‖x‖ * ‖u - v‖ ≤ ‖x - y‖ :=
    (mul_norm_sub_le hu hv (norm_nonneg x) hxy).trans_eq (by rw [← hxu, ← hyv])
  have h4 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  convert (h1.add h2).mono (c₂ := (171 * c * ‖x - y‖₊) ^ 2) ?_ using 1
  · ext ω
    rw [hxu, hyv]
    simp only [sqrt_sum_inner_smul_sq _ _ (norm_nonneg _), integral_const_mul, norm_smul, hu, hv,
      norm_norm, mul_one]
    ring
  · rw [NNReal.sqrt_sq, NNReal.sqrt_sq]
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [norm_norm, norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h3 c.coe_nonneg,
      mul_le_mul_of_nonneg_left h4 c.coe_nonneg]

/-- **The length of the image of one vector** differs from `√|κ| ‖x‖` by more than `t R` with
probability at most `2 exp (-t² / (36 c²))`, if `‖x‖ ≤ R`. -/
theorem measureReal_mul_lt_abs_sqrt_sub_mul_norm_le {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) {t : ℝ}
    (ht : 0 < t) :
    μ.real {ω | t * R < |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ) * ‖x‖|} ≤
      2 * exp (-((36 * (c : ℝ) ^ 2)⁻¹ * t ^ 2)) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero] at hx
    simpa [(mul_nonneg ht.le hx).not_gt] using (exp_pos _).le
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := norm_smul_inv_norm hx0
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans
    (measureReal_le_abs_sqrt_sum_inner_sq_sub_sqrt_le hX hsub hiso hu ht)
  have h := sqrt_sum_inner_smul_sq (fun i ↦ X i ω) (‖x‖⁻¹ • x) hn.le
  rw [smul_inv_smul₀ hn.ne'] at h
  rw [h, mul_comm √_, ← mul_sub, abs_mul] at hω
  rw [abs_of_pos hn, mul_comm t] at hω
  exact (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hx ht.le).trans hω.le) hn)

/-- The mean of the length of the image of `x` differs from `√|κ| ‖x‖` by at most `12 c ‖x‖`. -/
theorem abs_integral_sqrt_sum_inner_sq_sub_le (hc : c ≠ 0)
    (x : E) :
    |∫ ω, √(∑ i, ⟪X i ω, x⟫ ^ 2) ∂μ - √(Fintype.card κ) * ‖x‖| ≤ 12 * c * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := norm_smul_inv_norm hx0
  have h (ω : Ω) := sqrt_sum_inner_smul_sq (fun i ↦ X i ω) (‖x‖⁻¹ • x) hn.le
  simp only [smul_inv_smul₀ hn.ne'] at h
  simp only [h, integral_const_mul]
  rw [mul_comm √_, ← mul_sub, abs_mul]
  rw [abs_of_pos hn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hasSubgaussianMGF_sqrt_sum_inner_sq_of_norm_eq_one hX hsub
    hiso hu hc).2 hn.le

end ProbabilityTheory
