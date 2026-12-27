/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubgaussianVectorWidth
import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralCoveringExponent
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The combinatorial dimension and the expected supremum of a random sum

Let `F` be a class of functions with values in `[-1, 1]` on a finite sample `z` of `n` points, and
let `ξ` be a sub-Gaussian vector with variance proxy `1`, for example a vector of independent signs
or a standard Gaussian vector. The expected supremum of `∑ᵢ ξᵢ f(zᵢ)` over `f ∈ F` is controlled
from both sides by the combinatorial dimension:

* it is at most `2 n δ + 4800 √(n d)` if `F` shatters at scale `δ / 34` only sets of at most `d`
  points;
* it is at least `(ε / 2) ∑ 𝔼 |ξ x|` over a set which is shattered at scale `ε`, for all integrable
  centred weights.

The expected supremum does not change when `F` is replaced by its convex hull, so the two bounds
together compare the combinatorial dimension of a class with that of its convex hull.

## Main results

* `ProbabilityTheory.expectedSup_sum_mul_le_of_shatters_integral`: the upper bound as an entropy
  integral.
* `ProbabilityTheory.expectedSup_sum_mul_le_of_shatters`: the upper bound with one scale.
* `FunctionClass.Shatters.ofReal_sum_integral_abs_le_expectedSup`: the lower bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.13(d), (e).
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω X ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] {F : Set (X → ℝ)} {ξ : Ω → EuclideanSpace ℝ ι}

/-- The vector of values of a function on a sample, scaled by `(√n)⁻¹`. -/
local notation "sampleVec" => fun (z : ι → X) (g : X → ℝ) =>
  (WithLp.toLp 2 fun i => (√(Fintype.card ι))⁻¹ * g (z i) : EuclideanSpace ℝ ι)

private lemma norm_sampleVec_sub_sq (z : ι → X) (g h : X → ℝ) :
    ‖sampleVec z g - sampleVec z h‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, |g (z i) - h (z i)| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, ← mul_sub, mul_pow]
  rw [inv_pow, sq_sqrt (Nat.cast_nonneg _), sq_abs]

/-- The covering numbers of the sample vectors, from the dimension at a scale below `1`. -/
private lemma log_rpow_externalCoveringNumber_sampleVec_le [Nonempty ι] (hF : F.Nonempty)
    (z : ι → X) (hb : ∀ f ∈ F, ∀ i, |f (z i)| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {k : ℕ}
    (hd : ∀ I : Finset X, FunctionClass.Shatters F (ε / 34) I → #I ≤ k) :
    (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal
      ((fun g ↦ sampleVec z g) '' F) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
        ENNReal.ofReal √(0 + 60 * k * log (4 / ε)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨G, -, hcard, hcov⟩ := FunctionClass.exists_finset_cover_sample_of_shatters_card_le z
    le_rfl hε (by linarith only [hε1]) hb hd
  have hG0 : 0 < #G := by
    obtain ⟨f, hf⟩ := hF
    obtain ⟨g, hg, -⟩ := hcov f hf
    exact card_pos.2 ⟨g, hg⟩
  refine Metric.log_rpow_le_ofReal_sqrt (m := #G) ?_ hG0 (hcard.trans_eq (by ring))
  refine (Metric.IsCover.externalCoveringNumber_le_encard
    (C := ((G.image fun g ↦ sampleVec z g : Finset _) : Set (EuclideanSpace ℝ ι))) ?_).trans ?_
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hlt⟩ := hcov f hf
    refine ⟨sampleVec z g, mem_coe.2 (mem_image_of_mem _ hg), ?_⟩
    change edist _ _ ≤ (ε.toNNReal : ℝ≥0∞)
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ hε.le)
    rw [norm_sampleVec_sub_sq, inv_mul_le_iff₀ hn]
    simpa only [rpow_two] using hlt.le
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le

/-- Past radius `1` one point covers the sample vectors. -/
private lemma externalCoveringNumber_sampleVec_le_one [Nonempty ι] (z : ι → X)
    (hb : ∀ f ∈ F, ∀ i, |f (z i)| ≤ 1) {ε : ℝ} (hε : 1 ≤ ε) :
    Metric.externalCoveringNumber ε.toNNReal ((fun g ↦ sampleVec z g) '' F) ≤ (1 : ℕ) := by
  refine le_of_le_of_eq (Metric.IsCover.externalCoveringNumber_le_encard
    (C := {0}) fun v hv ↦ ⟨0, rfl, ?_⟩) (by simp)
  obtain ⟨f, hf, rfl⟩ := hv
  change edist _ 0 ≤ (ε.toNNReal : ℝ≥0∞)
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_sq_le_sq ?_ zero_le_one) hε)
  have h := norm_sampleVec_sub_sq z f 0
  simp only [Pi.zero_apply, mul_zero, sub_zero] at h
  have h0 : (WithLp.toLp 2 fun _ : ι ↦ (0 : ℝ)) = 0 := rfl
  rw [h0] at h
  rw [h, one_pow, inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_one]
  exact (sum_le_sum fun i _ ↦ pow_le_one₀ (abs_nonneg _) (hb f hf i)).trans_eq (by simp)

/-- **The expected supremum of a random sum from the combinatorial dimension** (van Handel, Problem
7.13(e), first bound): if `F` takes values in `[-1, 1]` on the sample `z` of `n` points and shatters
at scale `ε / 34` only sets of at most `d ε` points for `δ < ε < 1`, then
`𝔼 sup_{f ∈ F} ∑ᵢ ξᵢ f(zᵢ) ≤ 2 n δ + 400 √n ∫_δ^1 √(60 d(ε) log (4 / ε)) dε`. -/
theorem expectedSup_sum_mul_le_of_shatters_integral (hξ : IsSubgaussianVector ξ 1 μ) (z : ι → X)
    (hb : ∀ f ∈ F, ∀ i, |f (z i)| ≤ 1) (δ : ℝ≥0) {d : ℝ → ℕ} (hd : ∀ ε ∈ Set.Ioo (δ : ℝ) 1,
      ∀ I : Finset X, FunctionClass.Shatters F (ε / 34) I → #I ≤ d ε) :
    expectedSup (fun f ω ↦ ∑ i, ξ ω i * f (z i)) μ F ≤
      ENNReal.ofReal (2 * Fintype.card ι * δ) + ENNReal.ofReal (400 * √(Fintype.card ι)) *
        ∫⁻ ε in Set.Ioo (δ : ℝ) 1, ENNReal.ofReal √(0 + 60 * d ε * log (4 / ε)) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact (iSup₂_le fun G hG ↦ iSup_le fun h ↦ absurd (h hG.choose_spec) (Set.notMem_empty _)).trans
      zero_le
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine (iSup₂_le fun G hG ↦ iSup_le fun h ↦ ?_).trans zero_le
    simp
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set A : Set (EuclideanSpace ℝ ι) := (fun g ↦ sampleVec z g) '' F with hA
  have heq : expectedSup (fun f ω ↦ ∑ i, ξ ω i * f (z i)) μ F =
      ENNReal.ofReal √n * expectedSup (fun u ω ↦ ⟪u, ξ ω⟫) μ A := by
    rw [hA, expectedSup_image, ← expectedSup_const_mul (sqrt_nonneg n)]
    congr with f ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hn]
    field_simp
  have hint : ∫⁻ ε in Set.Ioi (δ : ℝ), (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal A :
      ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
        ∫⁻ ε in Set.Ioo (δ : ℝ) 1, ENNReal.ofReal √(0 + 60 * d ε * log (4 / ε)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono (Set.indicator_le' (fun ε hε ↦ ?_) fun _ _ ↦ zero_le)
    by_cases hε1 : ε < 1
    · rw [Set.indicator_of_mem (show ε ∈ Set.Ioo (δ : ℝ) 1 from ⟨hε, hε1⟩)]
      exact log_rpow_externalCoveringNumber_sampleVec_le hF z hb (δ.coe_nonneg.trans_lt hε) hε1
        (hd ε ⟨hε, hε1⟩)
    exact (Metric.log_rpow_le_ofReal_sqrt (m := 1) (L := 0)
      (externalCoveringNumber_sampleVec_le_one z hb (not_lt.1 hε1)) one_pos (by simp)).trans
      (by simp)
  have hmain := expectedSup_inner_le_of_isSubgaussianVector hξ A δ
  rw [heq]
  refine (mul_le_mul_right (hmain.trans
    (add_le_add_right (mul_le_mul_right hint _) _)) _).trans_eq ?_
  rw [mul_add, finrank_euclideanSpace, ← hn]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 400), ENNReal.ofReal_ofNat]
  congr 1
  · rw [show 2 * n * δ = √n * (2 * δ * √n) by
        linear_combination (-2 * δ) * mul_self_sqrt hn0.le,
      ENNReal.ofReal_mul (sqrt_nonneg _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul zero_le_two]
    simp
  · ring

/-- **The expected supremum of a random sum from the dimension at one scale** (van Handel, Problem
7.13(e), second bound; Problem 7.14(b) for signs): if `F` takes values in `[-1, 1]` on the sample
`z` of `n` points and shatters at scale `δ / 34` only sets of at most `d` points, then
`𝔼 sup_{f ∈ F} ∑ᵢ ξᵢ f(zᵢ) ≤ 2 n δ + 4800 √(n d)`. -/
theorem expectedSup_sum_mul_le_of_shatters (hξ : IsSubgaussianVector ξ 1 μ) (z : ι → X)
    (hb : ∀ f ∈ F, ∀ i, |f (z i)| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) {d : ℕ}
    (hd : ∀ I : Finset X, FunctionClass.Shatters F (δ / 34) I → #I ≤ d) :
    expectedSup (fun f ω ↦ ∑ i, ξ ω i * f (z i)) μ F ≤
      ENNReal.ofReal (2 * Fintype.card ι * δ + 4800 * √(Fintype.card ι * d)) := by
  lift δ to ℝ≥0 using hδ
  refine (expectedSup_sum_mul_le_of_shatters_integral hξ z hb δ (d := fun _ ↦ d)
    fun ε hε I hI ↦ hd I (hI.anti (by linarith only [hε.1]))).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add_right ?_ _
  refine (mul_le_mul_right ((lintegral_mono_set ((Set.Ioo_subset_Ioo_left δ.coe_nonneg).trans
    Set.Ioo_subset_Ioc_self)).trans (lintegral_sqrt_add_mul_log_div_le le_rfl (by positivity)
      one_pos (by norm_num))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [one_mul, div_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  have h : √(0 + 60 * d * (log 4 + 1)) ≤ 12 * √d := by
    rw [show (12 : ℝ) = √(12 ^ 2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    refine sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left (show log 4 + 1 ≤ 12 / 5 by
      linarith only [h4, log_two_lt_d9]) (show (0 : ℝ) ≤ 60 * d by positivity)
    linarith only [this]
  rw [sqrt_mul (Nat.cast_nonneg _)]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 400 * √(Fintype.card ι : ℝ) by positivity)
  linarith only [this]

end ProbabilityTheory

open ProbabilityTheory

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {F : Set (X → ℝ)}

/-- **A shattered set makes the expected supremum large** (van Handel, Problem 7.13(d)): if `F`
shatters `I` at scale `ε` and the weights `ξ x`, `x ∈ I`, are integrable with mean zero, then
`𝔼 sup_{f ∈ F} ∑_{x ∈ I} ξ x f x ≥ (ε / 2) ∑_{x ∈ I} 𝔼 |ξ x|`. No independence is needed. -/
theorem FunctionClass.Shatters.ofReal_sum_integral_abs_le_expectedSup {I : Finset X} {ε : ℝ}
    (hI : Shatters F ε I) {ξ : I → Ω → ℝ} (hξ : ∀ x, Integrable (ξ x) μ)
    (h0 : ∀ x, ∫ ω, ξ x ω ∂μ = 0) :
    ENNReal.ofReal (ε / 2 * ∑ x, ∫ ω, |ξ x ω| ∂μ) ≤
      expectedSup (fun f ω ↦ ∑ x : I, ξ x ω * f x) μ F := by
  classical
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  choose! φ hφF hφ₁ hφ₂ using hh
  have hne : (I.powerset.image φ).Nonempty := (powerset_nonempty I).image φ
  refine le_iSup₂_of_le _ hne (le_iSup_of_le (fun f hf ↦ ?_) (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨J, hJ, rfl⟩ := mem_image.1 (mem_coe.1 hf)
    exact hφF J (mem_powerset.1 hJ)
  have hlin (g : I → ℝ) : Integrable (fun ω ↦ ∑ x, ξ x ω * g x) μ :=
    integrable_finsetSum _ fun x _ ↦ (hξ x).mul_const _
  have habs : Integrable (fun ω ↦ ε / 2 * ∑ x, |ξ x ω|) μ :=
    (integrable_finsetSum _ fun x _ ↦ (hξ x).abs).const_mul _
  have hval : ∫ ω, (∑ x : I, ξ x ω * (h x + ε / 2) + ε / 2 * ∑ x, |ξ x ω|) ∂μ =
      ε / 2 * ∑ x, ∫ ω, |ξ x ω| ∂μ := by
    rw [integral_add (hlin _) habs, integral_const_mul,
      integral_finsetSum _ fun x _ ↦ (hξ x).mul_const _,
      integral_finsetSum _ fun x _ ↦ (hξ x).abs]
    simp only [integral_mul_const, h0, zero_mul, sum_const_zero, zero_add]
  rw [← hval]
  refine integral_mono ((hlin _).add habs)
    (integrable_finset_sup' hne fun f _ ↦ hlin fun x ↦ f x) fun ω ↦ ?_
  -- the function of the class which is small exactly where the weight is negative
  set J : Finset X := (univ.filter fun x : I ↦ ξ x ω < 0).map (Function.Embedding.subtype _)
  have hJ : J ⊆ I := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.property
  refine le_trans ?_ (le_sup' (fun f : X → ℝ ↦ ∑ x : I, ξ x ω * f x)
    (mem_image_of_mem φ (mem_powerset.2 hJ)))
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rcases lt_or_ge (ξ x ω) 0 with hneg | hpos
  · have h1 := hφ₁ J hJ x (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ x, hneg⟩))
    rw [abs_of_neg hneg]
    linarith only [mul_le_mul_of_nonpos_left h1 hneg.le]
  · have h1 := hφ₂ J hJ x x.property fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
      exact hpos.not_gt (Subtype.ext hyx ▸ (mem_filter.1 hy).2)
    rw [abs_of_nonneg hpos]
    linarith only [mul_le_mul_of_nonneg_left h1 hpos]
