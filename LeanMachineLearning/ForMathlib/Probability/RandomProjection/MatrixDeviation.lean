/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.DudleyEntropyIntegral
import LeanMachineLearning.ForMathlib.Probability.RandomProjection.ImageLengthIncrements
import LeanMachineLearning.ForMathlib.Probability.RandomProjection.SubGaussianRows
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralDivergence
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The matrix deviation inequality and random projections of arbitrary sets

Let `X i`, `i ∈ κ`, be independent random vectors in a real inner product space `E`, with isotropic
sub-Gaussian linear forms. The length of `(⟪X i, x⟫)ᵢ` is close to `√|κ| ‖x‖`, uniformly over a set
`T`, up to a multiple of the entropy integral `∫ √(log N(T, r)) dr` of `T`. As a consequence, the
random linear map `x ↦ (⟪X i, x⟫)ᵢ / √|κ|` nearly preserves the distances in a set `A`, finite or
not, if `|κ|` is large compared with the square of the entropy integral of the normalized
differences of `A`.

The space `E` may have infinite dimension, and the rows need not have the same law. Rows with
independent standard Gaussian or random sign entries are examples. For Gaussian entries
`LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianSetEmbedding` has the smaller
Gaussian width and better constants.

## Main results

* `ProbabilityTheory.measureReal_exists_lt_abs_sqrt_sum_inner_sq_sub_le`: the **matrix deviation
  inequality**.
* `ProbabilityTheory.one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le_of_lintegral`: the
  **Klartag–Mendelson theorem**.
* `ProbabilityTheory.one_sub_le_measureReal_forall_abs_average_mulVec_sq_sub_le_of_lintegral`: its
  case of a matrix with independent sub-Gaussian entries.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.15.
* B. Klartag and S. Mendelson, *Empirical processes and random projections*, J. Funct. Anal. **225**
  (2005).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press (2018), Section 9.1.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

/-- If `√s` is close to `√d`, then `s / d` is close to `1`. -/
private theorem abs_inv_mul_sub_one_le_of_abs_sqrt_sub_sqrt_le {s d ε : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (hε : ε ≤ 1) (h : 3 * |√s - √d| ≤ ε * √d) : |d⁻¹ * s - 1| ≤ ε := by
  have hd' : 0 < √d := sqrt_pos.2 hd
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 3 * |√s - √d|).trans h) hd'
  have e : d⁻¹ * s - 1 = (√s - √d) * (√s + √d) / d := by
    rw [eq_div_iff hd.ne', sub_mul, inv_mul_eq_div, div_mul_cancel₀ _ hd.ne']
    linarith [sq_sqrt hs, sq_sqrt hd.le, mul_self_sqrt hs, mul_self_sqrt hd.le]
  have h1 : √s + √d ≤ 3 * √d := by nlinarith [le_abs_self (√s - √d)]
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √s + √d)]
  calc |√s - √d| * (√s + √d) ≤ |√s - √d| * (3 * √d) := by gcongr
    _ ≤ ε * √d * √d := by nlinarith
    _ = ε * d := by rw [mul_assoc, mul_self_sqrt hd.le]

namespace ProbabilityTheory

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {X : κ → Ω → E} {c : ℝ≥0}

variable (hX : iIndepFun X μ)
  (hsub : ∀ i x, ‖x‖ = 1 → HasSubgaussianMGF (fun ω ↦ ⟪X i ω, x⟫) c μ)
  (hiso : ∀ i x, ‖x‖ = 1 → ∫ ω, ⟪X i ω, x⟫ ^ 2 ∂μ = 1)

include hX hsub hiso

/-- The chaining tail inequality for the centered lengths of the images of a countable set. The two
tails are the cases `σ = 1` and `σ = -1`. -/
private theorem measureReal_exists_lt_mul_sub_le (hc : c ≠ 0)
    {T : Set E} (hT : T.Countable) {x₀ : E} (hx₀ : x₀ ∈ T) {R I t : ℝ≥0} (hR : ∀ x ∈ T, ‖x‖ ≤ R)
    (hI : ∫⁻ ε in Set.Ioi (0 : ℝ),
      (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal T : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ I)
    (ht : 1 ≤ t) {σ : ℝ} (hσ : ‖σ‖₊ = 1) :
    μ.real {ω | ∃ x ∈ T, 171 * c * (60 * I + 30 * t * R) <
      σ * ((√(∑ i, ⟪X i ω, x⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x⟫ ^ 2) ∂μ) -
        (√(∑ i, ⟪X i ω, x₀⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x₀⟫ ^ 2) ∂μ))} ≤
      exp (-(t : ℝ) ^ 2) := by
  have := hX.isProbabilityMeasure
  have hc0 : (0 : ℝ) < c := by positivity
  set Y : E → Ω → ℝ := fun x ω ↦ σ * (171 * c : ℝ)⁻¹ *
    (√(∑ i, ⟪X i ω, x⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x⟫ ^ 2) ∂μ) with hY
  have hinc (a b : E) : HasSubgaussianMGF (fun ω ↦ Y a ω - Y b ω) (nnDist a b ^ 2) μ := by
    convert (hasSubgaussianMGF_sqrt_sum_inner_sq_sub hX hsub hiso hc a b).const_mul_sq
      (σ * (171 * c : ℝ)⁻¹) using 1
    · ext ω
      simp only [hY, mul_sub]
    · congr 1
      rw [nnNorm_mul, hσ, one_mul]
      ext
      rw [coe_nnDist, dist_eq_norm]
      push_cast
      rw [norm_of_nonneg (by positivity), inv_mul_cancel_left₀ (by positivity)]
  have hD (x : E) (hx : x ∈ T) : nnDist x x₀ ≤ 2 * R := by
    rw [← NNReal.coe_le_coe, coe_nnDist]
    push_cast
    linarith [dist_le_norm_add_norm x x₀, hR x hx, hR x₀ hx₀]
  have key := measure_exists_lintegral_coveringNumber_lt_sub_le hT hx₀ hD ht hinc
  refine ENNReal.toReal_le_of_le_ofReal (exp_pos _).le ((measure_mono ?_).trans key)
  rintro ω ⟨x, hx, hlt⟩
  refine ⟨x, hx, ?_⟩
  have h1 : (60 * I + 30 * t * R : ℝ) < Y x ω - Y x₀ ω := by
    have e : Y x ω - Y x₀ ω = (171 * c : ℝ)⁻¹ *
        (σ * ((√(∑ i, ⟪X i ω, x⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x⟫ ^ 2) ∂μ) -
          (√(∑ i, ⟪X i ω, x₀⟫ ^ 2) - ∫ ω', √(∑ i, ⟪X i ω', x₀⟫ ^ 2) ∂μ))) := by
      simp only [hY]
      ring
    rwa [e, inv_mul_eq_div, lt_div_iff₀' (by positivity)]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_right hI 60) _)
    (lt_of_eq_of_lt (b := ENNReal.ofReal (60 * I + 30 * t * R)) ?_
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h1))
  rw [show (60 * I + 30 * t * R : ℝ) = ((60 * I + 30 * t * R : ℝ≥0) : ℝ) by push_cast; ring,
    ENNReal.ofReal_coe_nnreal]
  push_cast
  ring

/-- The matrix deviation inequality for a nonempty countable set. -/
private theorem measureReal_exists_lt_abs_sub_le_of_countable (hc : c ≠ 0) {T : Set E}
    (hT : T.Countable) {x₀ : E} (hx₀ : x₀ ∈ T) {R I t : ℝ≥0} (hR : ∀ x ∈ T, ‖x‖ ≤ R)
    (hI : ∫⁻ ε in Set.Ioi (0 : ℝ),
      (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal T : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ I)
    (ht : 1 ≤ t) :
    μ.real {ω | ∃ x ∈ T, 10260 * c * (I + t * R) <
      |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ) * ‖x‖|} ≤ 4 * exp (-(t : ℝ) ^ 2) := by
  have := hX.isProbabilityMeasure
  have k1 := measureReal_exists_lt_mul_sub_le hX hsub hiso hc hT hx₀ hR hI ht (σ := 1) (by simp)
  have k2 := measureReal_exists_lt_mul_sub_le hX hsub hiso hc hT hx₀ hR hI ht (σ := -1) (by simp)
  have k3 := measureReal_mul_lt_abs_sqrt_sub_mul_norm_le hX hsub hiso (hR x₀ hx₀)
    (t := 6 * c * t) (by positivity)
  have e3 : (36 * (c : ℝ) ^ 2)⁻¹ * (6 * c * t) ^ 2 = (t : ℝ) ^ 2 := by
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
    field
  rw [e3] at k3
  refine le_trans ?_ ((add_le_add (add_le_add k1 k2) k3).trans_eq (by ring))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
  rintro ω ⟨x, hx, hlt⟩
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, one_mul,
    neg_one_mul] at h
  have h1 := h.1.1 x hx
  have h2 := h.1.2 x hx
  have h3 := abs_le.1 h.2
  have h4 := abs_le.1 (abs_integral_sqrt_sum_inner_sq_sub_le hX hsub hiso hc x)
  have h5 := abs_le.1 (abs_integral_sqrt_sum_inner_sq_sub_le hX hsub hiso hc x₀)
  have h6 : (12 * c * ‖x‖ : ℝ) ≤ 12 * (c * (t * R)) := by
    have : ‖x‖ ≤ t * R := (hR x hx).trans (le_mul_of_one_le_left R.coe_nonneg ht)
    nlinarith [mul_le_mul_of_nonneg_left this c.coe_nonneg]
  have h7 : (12 * c * ‖x₀‖ : ℝ) ≤ 12 * (c * (t * R)) := by
    have : ‖x₀‖ ≤ t * R := (hR x₀ hx₀).trans (le_mul_of_one_le_left R.coe_nonneg ht)
    nlinarith [mul_le_mul_of_nonneg_left this c.coe_nonneg]
  have h8 : (0 : ℝ) ≤ c * (t * R) := by positivity
  refine hlt.not_ge (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith

/-- **The matrix deviation inequality** (Vershynin, *High-Dimensional Probability*, Theorem 9.1.1).
Let `X i`, `i ∈ κ`, be independent random vectors such that `⟪X i, u⟫` is sub-Gaussian with
parameter `c` and has second moment `1` for every unit vector `u`. Let `T` be a set of vectors of
norm at most `R` with entropy integral at most `I`. For `t ≥ 1`, with probability at least
`1 - 4 exp (-t²)` the length of `(⟪X i, x⟫)ᵢ` differs from `√|κ| ‖x‖` by at most
`10260 c (I + t R)` for all `x ∈ T`. -/
theorem measureReal_exists_lt_abs_sqrt_sum_inner_sq_sub_le {T : Set E} {R I t : ℝ≥0}
    (hR : ∀ x ∈ T, ‖x‖ ≤ R)
    (hI : ∫⁻ ε in Set.Ioi (0 : ℝ),
      (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal T : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ I)
    (ht : 1 ≤ t) :
    μ.real {ω | ∃ x ∈ T, 10260 * c * (I + t * R) <
      |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ) * ‖x‖|} ≤ 4 * exp (-(t : ℝ) ^ 2) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 (x : E) (ω : Ω) : √(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ) * ‖x‖ = 0 := by
      rcases isEmpty_or_nonempty κ with hκ | hκ
      · simp
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := norm_smul_inv_norm hx
      exact absurd (one_le_of_isotropic hX hsub hiso hu) (by simp)
    simp only [h0]
    simpa using (exp_pos _).le
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using (exp_pos _).le
  have hsep : TopologicalSpace.IsSeparable T :=
    (Metric.totallyBounded_of_setLIntegral_sqrt_log_ne_top one_pos (ne_top_of_le_ne_top
      ENNReal.coe_ne_top ((lintegral_mono_set Set.Ioo_subset_Ioi_self).trans hI))).isSeparable
  obtain ⟨S, hST, hS, hTS⟩ := hsep.exists_countable_dense_subset
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := closure_nonempty_iff.1 (hne.mono hTS)
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 ?_) (measure_ne_top _ _)).trans
    (measureReal_exists_lt_abs_sub_le_of_countable hX hsub hiso hc hS hx₀
      (fun x hx ↦ hR x (hST hx)) ((lintegral_mono fun ε ↦ ENNReal.rpow_le_rpow
        (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENat.toENNReal_le.2
          (Metric.externalCoveringNumber_mono_set hST)))) (by norm_num)).trans hI) ht)
  rintro ω ⟨x, hx, hlt⟩
  have hopen : IsOpen {x : E | (10260 * c * (I + t * R) : ℝ) <
      |√(∑ i, ⟪X i ω, x⟫ ^ 2) - √(Fintype.card κ) * ‖x‖|} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff.1 (hTS hx) _ hopen hlt
  exact ⟨y, hyS, hy⟩

/-- **The Klartag–Mendelson theorem** (Boucheron, Lugosi and Massart, Theorem 13.15). Let `X i`,
`i ∈ κ`, be independent random vectors such that `⟪X i, u⟫` is sub-Gaussian with parameter `c` and
has second moment `1` for every unit vector `u`. Let `A` be any set, and let `I` bound the entropy
integral of the set of its normalized differences. If `30780 c (I + √(log (4 / δ))) ≤ ε √|κ|` and
`ε ≤ 1`, then with probability at least `1 - δ` the map `x ↦ (⟪X i, x⟫)ᵢ / √|κ|` changes all squared
distances of points of `A` by a factor between `1 - ε` and `1 + ε`. -/
theorem one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le_of_lintegral [Nonempty κ]
    (A : Set E) {I : ℝ≥0} (hI : ∫⁻ r in Set.Ioi (0 : ℝ), (ENNReal.log (Metric.externalCoveringNumber
      r.toNNReal ((fun p : E × E ↦ ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) '' A.offDiag) :
        ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ I) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (hd : 30780 * c * (I + √(log (4 / δ))) ≤ ε * √(Fintype.card κ)) :
    1 - δ ≤ μ.real {ω | ∀ a ∈ A, ∀ b ∈ A, |(Fintype.card κ : ℝ)⁻¹ * ∑ i, ⟪X i ω, a - b⟫ ^ 2 -
      ‖a - b‖ ^ 2| ≤ ε * ‖a - b‖ ^ 2} := by
  have := hX.isProbabilityMeasure
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.2 hδ1.le).trans measureReal_nonneg
  have hlog : 1 ≤ log (4 / δ) := by
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]
    nlinarith only [exp_one_lt_d9, exp_pos 1, hδ, hδ1]
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = √(log (4 / δ)) := ⟨⟨_, sqrt_nonneg _⟩, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [← NNReal.coe_le_coe, ht]
    exact one_le_sqrt.2 hlog
  have key := measureReal_exists_lt_abs_sqrt_sum_inner_sq_sub_le hX hsub hiso (R := 1) (T :=
    (fun p : E × E ↦ ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) '' A.offDiag) ?_ hI ht1
  · have hexp : 4 * exp (-(t : ℝ) ^ 2) = δ := by
      rw [ht, sq_sqrt (zero_le_one.trans hlog), exp_neg, exp_log (by positivity)]
      rw [inv_div, mul_div_cancel₀ _ four_ne_zero]
    rw [hexp, NNReal.coe_one, mul_one] at key
    rw [← ht] at hd
    refine le_trans ?_ (Measure.one_sub_measureReal_compl_le μ _)
    refine sub_le_sub_left ((measureReal_mono ?_ (measure_ne_top _ _)).trans key) 1
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨a, ha, b, hb, h⟩ := hω
    have hab : a ≠ b := by
      rintro rfl
      simp at h
    have hn : 0 < ‖a - b‖ := norm_sub_pos_iff.2 hab
    refine ⟨_, ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩, not_le.1 fun hle ↦ h.not_ge ?_⟩
    have hu : ‖(‖a - b‖⁻¹ • (a - b) : E)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hab)
    have e : ∑ i, ⟪X i ω, a - b⟫ ^ 2 = ‖a - b‖ ^ 2 * ∑ i, ⟪X i ω, ‖a - b‖⁻¹ • (a - b)⟫ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, ← mul_pow, mul_inv_cancel_left₀ hn.ne']
    have h1 := abs_inv_mul_sub_one_le_of_abs_sqrt_sub_sqrt_le (Finset.sum_nonneg fun i _ ↦
      sq_nonneg ⟪X i ω, ‖a - b‖⁻¹ • (a - b)⟫) (Nat.cast_pos.2 (Fintype.card_pos (α := κ))) hε
      (by
        rw [hu, mul_one] at hle
        exact (mul_le_mul_of_nonneg_left hle zero_le_three).trans (le_of_eq_of_le (by ring) hd))
    rw [e, mul_left_comm, ← mul_sub_one, abs_mul]
    rw [abs_of_nonneg (sq_nonneg _), mul_comm ε]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · rintro _ ⟨p, hp, rfl⟩
    exact (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 hp.2.2)).le

omit hX hsub hiso [MeasurableSpace E] [OpensMeasurableSpace E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
/-- **The Klartag–Mendelson theorem for a matrix with independent sub-Gaussian entries** (Boucheron,
Lugosi and Massart, Theorem 13.15). The entries have second moment `1` and are sub-Gaussian with
parameter `c`; they need not have the same law. For standard Gaussian entries and for random signs
`c = 1`. -/
theorem one_sub_le_measureReal_forall_abs_average_mulVec_sq_sub_le_of_lintegral [Nonempty κ]
    {n : Type*} [Fintype n] {M : Ω → Matrix κ n ℝ}
    (hM : iIndepFun (fun ij : κ × n ↦ fun ω ↦ M ω ij.1 ij.2) μ)
    (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ M ω i j) c μ) (hvar : ∀ i j, ∫ ω, M ω i j ^ 2 ∂μ = 1)
    (A : Set (EuclideanSpace ℝ n)) {I : ℝ≥0}
    (hI : ∫⁻ r in Set.Ioi (0 : ℝ), (ENNReal.log (Metric.externalCoveringNumber r.toNNReal
      ((fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦ ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) ''
        A.offDiag) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ I) {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (hd : 30780 * c * (I + √(log (4 / δ))) ≤ ε * √(Fintype.card κ)) :
    1 - δ ≤ μ.real {ω | ∀ a ∈ A, ∀ b ∈ A, |(Fintype.card κ : ℝ)⁻¹ * ∑ i, (M ω i ⬝ᵥ (a - b)) ^ 2 -
      ‖a - b‖ ^ 2| ≤ ε * ‖a - b‖ ^ 2} := by
  obtain ⟨h1, h2, h3⟩ := isotropic_rows_of_iIndepFun_entries hM hsub hvar
  simpa only [EuclideanSpace.real_inner_eq_dotProduct, WithLp.ofLp_sub] using
    one_sub_le_measureReal_forall_abs_average_inner_sq_sub_le_of_lintegral h1 h2 h3 A hI hε hδ hd

end ProbabilityTheory
