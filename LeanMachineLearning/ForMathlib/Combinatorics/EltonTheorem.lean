/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import TauCeti.Probability.Moments.SubGaussian.Vector
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringExamples
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialExpectedSup
import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedNorm
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherChaining
import TauCeti.Analysis.Normed.Module.Dual.Interpolation

/-!
# Elton's theorem

Let `x i`, `i ∈ ι`, be `n` vectors of norm at most `1` in a real normed space `E`. If the average
over the signs of `‖∑ ± x i‖` is at least `δ n`, then a subset `I` of at least `c δ² n` of the
vectors spans a copy of `ℓ₁`: `c δ ∑ |a i| ≤ ‖∑ a i • x i‖ ≤ ∑ |a i|`. Here `c` is a universal
constant.

The proof reads the lower bound as a statement about shattering: the vectors `x i`, `i ∈ I`, satisfy
it with constant `ε` if and only if the functions `i ↦ φ (x i)`, `‖φ‖ ≤ 1`, shatter `I` at scale
`2 ε`. The expected norm is an expected supremum over this class, so it is controlled by the
combinatorial dimension.

## Main results

* `FunctionClass.shatters_strongDual_iff`: the lower `ℓ₁` bound as shattering.
* `exists_finset_mul_sum_abs_le_norm_sum_smul_of_isSubgaussianVector`: Elton's theorem for a
  sub-Gaussian vector of weights.
* `exists_finset_mul_sum_abs_le_norm_sum_smul`: Elton's theorem for signs.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.14.
* J. Elton, *Sign-embeddings of `ℓ₁ⁿ`*, Trans. Amer. Math. Soc. 279 (1983).
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A lower `ℓ₁` bound is shattering** (van Handel, Problem 7.14(a)): the vectors `x i`, `i ∈ I`,
satisfy `ε ∑ |a i| ≤ ‖∑ a i • x i‖` for all coefficients if and only if the functions
`i ↦ φ (x i)`, `‖φ‖ ≤ 1`, shatter `I` at scale `2 ε`. The index type may be infinite. -/
theorem FunctionClass.shatters_strongDual_iff (x : ι → E) {I : Finset ι} {ε : ℝ} (hε : 0 ≤ ε) :
    Shatters ((fun (φ : StrongDual ℝ E) i ↦ φ (x i)) '' Metric.closedBall 0 1) (2 * ε) I ↔
      ∀ a : ι → ℝ, ε * ∑ i ∈ I, |a i| ≤ ‖∑ i ∈ I, a i • x i‖ := by
  classical
  let T : StrongDual ℝ E →ₗ[ℝ] ι → ℝ :=
    { toFun := fun φ i ↦ φ (x i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconv : Convex ℝ ((fun (φ : StrongDual ℝ E) i ↦ φ (x i)) '' Metric.closedBall 0 1) :=
    (convex_closedBall (0 : StrongDual ℝ E) 1).linear_image T
  rw [shatters_iff_of_convex_of_neg hconv ?_ (by positivity), mul_div_cancel_left₀ ε two_ne_zero]
  · refine ⟨fun h a ↦ ?_, fun h p hp ↦ ?_⟩
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hφa⟩ := h (fun i ↦ ε * SignType.sign (a i)) fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg hε]
        refine mul_le_of_le_one_right hε ?_
        rcases lt_trichotomy (a i) 0 with h | h | h <;> simp [h]
      have h1 := φ.le_of_opNorm_le (mem_closedBall_zero_iff.1 hφ) (∑ i ∈ I, a i • x i)
      rw [one_mul] at h1
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have h2 : φ (x i) = ε * SignType.sign (a i) := hφa i hi
      rw [map_smul, smul_eq_mul, h2]
      rw [mul_left_comm, self_mul_sign]
    · have key (a : I →₀ ℝ) : ‖Finsupp.linearCombination ℝ (fun i : I ↦ p i) a‖ ≤
          1 * ‖Finsupp.linearCombination ℝ (fun i : I ↦ x i) a‖ := by
        set b : ι → ℝ := fun i ↦ if hi : i ∈ I then a ⟨i, hi⟩ else 0
        have hb (i : I) : b i = a i := by simp [b]
        have hsum {V : Type _} [AddCommMonoid V] [Module ℝ V] (v : ι → V) :
            Finsupp.linearCombination ℝ (fun i : I ↦ v i) a = ∑ i ∈ I, b i • v i := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
            ← sum_coe_sort I]
          simp only [hb]
        rw [hsum p, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), one_mul]
        have hx : ∑ i : I, a i • x i = ∑ i ∈ I, b i • x i := by
          rw [← sum_coe_sort I]
          simp only [hb]
        rw [hx]
        refine ((norm_sum_le _ _).trans ?_).trans (h b)
        rw [mul_sum]
        refine sum_le_sum fun i hi ↦ ?_
        rw [smul_eq_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hp i hi) (abs_nonneg _)
      obtain ⟨φ, hφ, hφp⟩ := (exists_strongDual_norm_le_and_forall_apply_eq_iff (𝕜 := ℝ)
        (fun i : I ↦ x i) (fun i : I ↦ p i) zero_le_one).2 key
      exact ⟨_, ⟨φ, mem_closedBall_zero_iff.2 hφ, rfl⟩, fun i hi ↦ hφp ⟨i, hi⟩⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨-φ, by simpa using hφ, rfl⟩

variable [Fintype ι]

/-- **Elton's theorem for sub-Gaussian weights**: if `‖x i‖ ≤ 1` and `𝔼 ‖∑ ξᵢ x i‖ ≥ δ n` for a
sub-Gaussian vector `ξ` with variance proxy `1`, then some set `I` of at least `(δ / 9600)² n`
indices satisfies `(δ / 272) ∑ |a i| ≤ ‖∑ a i • x i‖ ≤ ∑ |a i|` for all coefficients. -/
theorem exists_finset_mul_sum_abs_le_norm_sum_smul_of_isSubgaussianVector {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → EuclideanSpace ℝ ι} (hξ : IsSubgaussianVector ξ 1 μ) {x : ι → E}
    (hx : ∀ i, ‖x i‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h : δ * Fintype.card ι ≤ ∫ ω, ‖∑ i, ξ ω i • x i‖ ∂μ) :
    ∃ I : Finset ι, (δ / 9600) ^ 2 * Fintype.card ι ≤ #I ∧
      ∀ a : ι → ℝ, δ / 272 * ∑ i ∈ I, |a i| ≤ ‖∑ i ∈ I, a i • x i‖ ∧
        ‖∑ i ∈ I, a i • x i‖ ≤ ∑ i ∈ I, |a i| := by
  classical
  set F : Set (ι → ℝ) := (fun (φ : StrongDual ℝ E) i ↦ φ (x i)) '' Metric.closedBall 0 1 with hF
  -- a shattered set of the largest size
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (univ.filter fun I : Finset ι ↦ FunctionClass.Shatters F (2 * (δ / 272)) I) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, (FunctionClass.shatters_strongDual_iff x (by positivity)).2
      fun a ↦ by simp⟩⟩
  refine ⟨I, ?_, fun a ↦ ⟨(FunctionClass.shatters_strongDual_iff x (by positivity)).1
    (mem_filter.1 hI).2 a, (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)⟩⟩
  swap
  · rw [norm_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
  have hint : Integrable (fun ω ↦ ∑ i, ξ ω i • x i) μ :=
    integrable_finsetSum _ fun i _ ↦ (hξ.hasSubgaussianMGF_eval i).integrable.smul_const _
  have hb : ∀ f ∈ F, ∀ i, |f (id i)| ≤ 1 := by
    rintro _ ⟨φ, hφ, rfl⟩ i
    exact ((φ.le_of_opNorm_le (mem_closedBall_zero_iff.1 hφ) (x i)).trans_eq (one_mul _)).trans
      (hx i)
  have hup := expectedSup_sum_mul_le_of_shatters hξ id hb (δ := δ / 4) (by positivity) (d := #I)
    fun J hJ ↦ hmax J (mem_filter.2 ⟨mem_univ _, hJ.anti (by linarith only)⟩)
  rw [hF, expectedSup_image] at hup
  have heq : expectedSup (fun (φ : StrongDual ℝ E) ω ↦ ∑ i, ξ ω i * φ (x (id i))) μ
      (Metric.closedBall 0 1) = ENNReal.ofReal (∫ ω, ‖∑ i, ξ ω i • x i‖ ∂μ) := by
    rw [← expectedSup_strongDual_closedBall hint]
    simp [map_sum]
  rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hup
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : δ / 9600 * Fintype.card ι ≤ √(Fintype.card ι * #I) := by linarith only [h, hup]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  refine le_of_mul_le_mul_left ?_ h0
  linarith only [h2]

/-- **Elton's theorem** (van Handel, Problem 7.14): if `‖x i‖ ≤ 1` and the average of `‖∑ ± x i‖`
over the `2 ^ n` sign vectors is at least `δ n`, then some set `I` of at least `(δ / 9600)² n`
indices satisfies `(δ / 272) ∑ |a i| ≤ ‖∑ a i • x i‖ ≤ ∑ |a i|` for all coefficients. -/
theorem exists_finset_mul_sum_abs_le_norm_sum_smul [DecidableEq ι] {x : ι → E}
    (hx : ∀ i, ‖x i‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (h : δ * Fintype.card ι ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ‖∑ i, labelSign (σ i) • x i‖) :
    ∃ I : Finset ι, (δ / 9600) ^ 2 * Fintype.card ι ≤ #I ∧
      ∀ a : ι → ℝ, δ / 272 * ∑ i ∈ I, |a i| ≤ ‖∑ i ∈ I, a i • x i‖ ∧
        ‖∑ i ∈ I, a i • x i‖ ≤ ∑ i ∈ I, |a i| := by
  refine exists_finset_mul_sum_abs_le_norm_sum_smul_of_isSubgaussianVector
    isSubgaussianVector_labelSign hx hδ (h.trans_eq ?_)
  rw [integral_pi_uniformOn_bool, smul_eq_mul]
