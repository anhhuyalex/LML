/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.SeparatelyConvex

/-!
# The operator norm of a matrix with independent columns

Let `Φ` be a linear function of independent vectors `x i` with `‖Φ x‖ ≤ L √(∑ i, ‖x i‖ ^ 2)`. The
norm `‖Φ x‖` is convex and Lipschitz, so its upper tail is sub-Gaussian if every `x i` has values in
a convex set of diameter at most `D`. No lower tail and no bound for `‖x i‖` itself are needed.

An example is the operator norm of `c ↦ ∑ i, c i • x i` from a Euclidean space. If the `x i` are
vectors in a Euclidean space, then this is the largest singular value of the matrix with the columns
`x i`.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_norm_linearMap_sub_integral_pi`: the norm of a linear function.
* `ProbabilityTheory.measureReal_integral_norm_sum_smulRight_add_le`: the operator norm.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.6. The form for a general linear function is not in the book.
-/

public section

open MeasureTheory Real Set Function
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **The norm of a linear function of independent vectors is sub-Gaussian from above.** Let the
vectors `x i` have values in convex sets of diameter at most `D`, and let `Φ` be linear with
`‖Φ x‖ ≤ L √(∑ i, ‖x i‖ ^ 2)`. Then `E exp (t (‖Φ x‖ - E ‖Φ x‖)) ≤ exp ((D L)² t² / 2)` for
`t ≥ 0`. -/
theorem hasSubgammaMGF_norm_linearMap_sub_integral_pi {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {P : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (P i)] {K : ∀ i, Set (E i)} {L D : ℝ≥0} {Φ : (∀ i, E i) →ₗ[ℝ] F}
    (hΦm : Measurable fun x ↦ ‖Φ x‖) (hΦ : ∀ x, ‖Φ x‖ ≤ L * √(∑ i, ‖x i‖ ^ 2))
    (hK : ∀ i, Convex ℝ (K i)) (hP : ∀ i, ∀ᵐ u ∂P i, u ∈ K i)
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) :
    TauCeti.HasSubgammaMGF (fun x ↦ ‖Φ x‖ - ∫ y, ‖Φ y‖ ∂Measure.pi P) ((D * L) ^ 2) 0
      (Measure.pi P) := by
  classical
  refine hasSubgammaMGF_sub_integral_pi_of_convexOn_update (K := K) (fun x _ i ↦ ?_) hΦm hP
    (fun x _ z _ ↦ ?_) hD
  · refine ⟨hK i, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h : update x i (a • u + b • v) = a • update x i u + b • update x i v := by
      rw [← update_smul, ← update_smul, ← update_add, ← add_smul, hab, one_smul]
    simp only [h, map_add, map_smul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul])
  · refine (norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact hΦ (x - z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator norm of `c ↦ ∑ i, c i • x i` is at most `√(∑ i, ‖x i‖ ^ 2)`. -/
theorem norm_sum_smulRight_proj_le (x : ι → E) :
    ‖∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (x i)‖ ≤
      √(∑ i, ‖x i‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun c ↦ ?_
  rw [_root_.sum_apply, EuclideanSpace.norm_eq, mul_comm, ← sqrt_mul (by positivity)]
  refine (norm_sum_le _ _).trans (le_sqrt_of_sq_le ?_)
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, norm_smul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **The largest singular value of a matrix with independent columns.** Let the independent vectors
`x i` have values in convex sets of diameter at most `D`, and let `Z` be the norm of the operator
`c ↦ ∑ i, c i • x i` from the Euclidean space. Then `P (Z ≥ E Z + t) ≤ exp (-t² / (2 D²))` for
`t ≥ 0`. -/
theorem measureReal_integral_norm_sum_smulRight_add_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : ι → Measure E} [∀ i, IsProbabilityMeasure (P i)]
    {K : ι → Set E} {D : ℝ≥0} (hK : ∀ i, Convex ℝ (K i)) (hP : ∀ i, ∀ᵐ u ∂P i, u ∈ K i)
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x |
      ∫ y, ‖∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (y i)‖
        ∂Measure.pi P + t ≤
      ‖∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (x i)‖} ≤
      exp (-(t ^ 2 / (2 * (D : ℝ) ^ 2))) := by
  let Φ : (ι → E) →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] E :=
    { toFun x := ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (x i)
      map_add' x y := by ext c; simp [Finset.sum_add_distrib]
      map_smul' a x := by ext c; simp [Finset.smul_sum, smul_comm a] }
  have hΦ (x : ι → E) : ‖Φ x‖ ≤ (1 : ℝ≥0) * √(∑ i, ‖x i‖ ^ 2) := by
    rw [NNReal.coe_one, one_mul]
    exact norm_sum_smulRight_proj_le x
  have hc : Continuous fun x ↦ ‖Φ x‖ := by
    refine continuous_norm.comp
      (AddMonoidHomClass.continuous_of_bound Φ √(Fintype.card ι) fun x ↦ (hΦ x).trans ?_)
    rw [NNReal.coe_one, one_mul]
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  have h := (hasSubgammaMGF_norm_linearMap_sub_integral_pi hc.measurable hΦ hK hP hD
    ).measureReal_ge_le ht
  refine ((measureReal_mono fun x hx ↦ ?_).trans h).trans_eq ?_
  · exact le_sub_iff_add_le'.2 hx
  · simp

end ProbabilityTheory
