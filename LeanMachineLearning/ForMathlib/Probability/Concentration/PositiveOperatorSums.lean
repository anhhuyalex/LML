/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.PositiveOperatorSuprema
public import LeanMachineLearning.ForMathlib.Probability.Concentration.SublinearSelfBounding

/-!
# Sums of independent positive operators

Let `X i` be independent positive operators of an inner product space, for example random positive
semidefinite matrices, with `‖X i‖ ≤ a`. The norm of their sum has a variance of at most `a` times
its mean, and it satisfies the moment bound of a Poisson variable. The same is true for the sum of
the `k` largest eigenvalues. So it is also true for the `k` largest eigenvalues of the Gram matrix
of independent bounded vectors.

## Main results

* `ProbabilityTheory.variance_norm_sum_le_and_mgf_le`: the norm of the sum. The space may have
  infinite dimension.
* `ProbabilityTheory.measureReal_norm_sum_le_exp_bennett`: Bennett's inequality for both tails of
  the norm.
* `ProbabilityTheory.variance_kyFanSum_sum_le_and_measureReal_le`: the largest eigenvalues of the
  sum.
* `ProbabilityTheory.variance_kyFanSum_gram_le_and_measureReal_le`: the largest eigenvalues of a
  Gram matrix.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 12.11, 12.12 and 13.32.
-/

public section

open MeasureTheory Set Real Module RCLike
open scoped InnerProductSpace

namespace ProbabilityTheory

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)}
  [∀ i, IsProbabilityMeasure (P i)] {a : ℝ}

/-- The Rayleigh quotient at `v`, as an additive function of the operator. -/
private noncomputable def rayleighHom (v : E) : (E →L[𝕜] E) →+ ℝ where
  toFun A := A.rayleighQuotient v
  map_zero' := ContinuousLinearMap.rayleighQuotient_zero_apply v
  map_add' A B := A.rayleighQuotient_add B

private theorem rayleighHom_nonneg (v : E) (A : E →L[𝕜] E)
    (hA : A ∈ AddSubmonoid.nonneg (E →L[𝕜] E)) : 0 ≤ rayleighHom v A :=
  div_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_left v)
    (sq_nonneg _)

/-- The norm of a positive operator as a supremum of additive functions. -/
private theorem isLUB_rayleighHom (A : E →L[𝕜] E) (hA : A ∈ AddSubmonoid.nonneg (E →L[𝕜] E)) :
    IsLUB (range fun v ↦ rayleighHom v A) ‖A‖ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).isLUB_rayleighQuotient

/-- **The norm of a sum of independent positive operators** (Boucheron, Lugosi and Massart, Exercise
12.11). Let the independent operators `X i` be positive with `‖X i‖ ≤ a`, and let `m` be the mean of
`Z = ‖∑ i, X i‖`. Then the variance of `Z` is at most `a m`, and
`𝔼 exp (s (Z - m)) ≤ exp ((m / a) (exp (a s) - a s - 1))` for every real `s`. -/
theorem variance_norm_sum_le_and_mgf_le (ha : 0 < a) {X : ∀ i, β i → E →L[𝕜] E}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, (X i y).IsPositive)
    (hXa : ∀ i, ∀ᵐ y ∂P i, ‖X i y‖ ≤ a) :
    Var[fun x ↦ ‖∑ i, X i (x i)‖; Measure.pi P] ≤ a * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P ∧
      ∀ s, mgf (fun x ↦ ‖∑ i, X i (x i)‖ - ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P)
        (Measure.pi P) s ≤
          exp ((∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) / a * (exp (a * s) - a * s - 1)) := by
  have hX' (i : ι) : ∀ᵐ y ∂P i, X i y ∈ AddSubmonoid.nonneg (E →L[𝕜] E) :=
    (hX i).mono fun y hy ↦ ContinuousLinearMap.nonneg_iff_isPositive.2 hy
  exact ⟨variance_le_mul_integral_of_isLUB (K := AddSubmonoid.nonneg (E →L[𝕜] E))
      isLUB_rayleighHom rayleighHom_nonneg continuous_norm ha hXm hX' hXa,
    fun s ↦ (integrable_exp_and_mgf_le_of_isLUB (K := AddSubmonoid.nonneg (E →L[𝕜] E))
      isLUB_rayleighHom rayleighHom_nonneg continuous_norm ha hXm hX' hXa s).2⟩

/-- **Bennett's inequality for the norm of a sum of independent positive operators** (Boucheron,
Lugosi and Massart, Exercise 13.32, there for matrices and `a = 1`), for both tails. Let the
independent operators `X i` be positive with `‖X i‖ ≤ a`, let `m` be the mean of `Z = ‖∑ i, X i‖`,
and let `h u = (1 + u) log (1 + u) - u`. For `r ≥ 0` the probabilities of `Z ≥ m + r` and of
`Z ≤ m - r` are at most `exp (-(m / a) h (r / m))` and `exp (-(m / a) h (-r / m))`. -/
theorem measureReal_norm_sum_le_exp_bennett (ha : 0 < a) {X : ∀ i, β i → E →L[𝕜] E}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, (X i y).IsPositive)
    (hXa : ∀ i, ∀ᵐ y ∂P i, ‖X i y‖ ≤ a) {m : ℝ}
    (hm : ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P = m) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | m + r ≤ ‖∑ i, X i (x i)‖} ≤ exp (-(m / a * bennettH (r / m))) ∧
      (Measure.pi P).real {x | ‖∑ i, X i (x i)‖ ≤ m - r} ≤ exp (-(m / a * bennettH (-(r / m)))) :=
  measureReal_le_exp_bennett_of_isLUB (K := AddSubmonoid.nonneg (E →L[𝕜] E))
    isLUB_rayleighHom rayleighHom_nonneg continuous_norm ha hXm
    (fun i ↦ (hX i).mono fun _ hy ↦ ContinuousLinearMap.nonneg_iff_isPositive.2 hy) hXa hm hr

/-- The sum `∑ i, ⟪v i, A (v i)⟫`, as an additive function of the operator `A`. -/
private noncomputable def traceHom {n : ℕ} (v : Fin n → E) : (E →L[𝕜] E) →+ ℝ where
  toFun A := ∑ i, re ⟪v i, A (v i)⟫_𝕜
  map_zero' := by simp
  map_add' A B := by simp [inner_add_right, Finset.sum_add_distrib]

private theorem traceHom_apply {n : ℕ} (v : Fin n → E) (A : E →L[𝕜] E) :
    traceHom v A = ∑ i, re ⟪v i, A (v i)⟫_𝕜 := rfl

/-- The sum of the `k` largest eigenvalues of a positive operator as a supremum of additive
functions. -/
private theorem isLUB_traceHom [FiniteDimensional 𝕜 E] (k : ℕ) (A : E →L[𝕜] E)
    (hA : A ∈ AddSubmonoid.nonneg (E →L[𝕜] E)) :
    IsLUB (range fun v : {v : Fin (min k (finrank 𝕜 E)) → E // Orthonormal 𝕜 v} ↦
      traceHom v.val A) ((A : E →ₗ[𝕜] E).kyFanSum k) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).toLinearMap.isLUB_sum_re_inner_kyFanSum k

private theorem rankOne_self_mem_nonneg (y : E) :
    InnerProductSpace.rankOne 𝕜 y y ∈ AddSubmonoid.nonneg (E →L[𝕜] E) :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (InnerProductSpace.isPositive_rankOne_self y)

private theorem continuous_rankOne_self :
    Continuous fun y : E ↦ InnerProductSpace.rankOne 𝕜 y y := by
  simp only [InnerProductSpace.rankOne_def]
  fun_prop

/-- Bessel's inequality as a bound for the eigenvalues of `y ⊗ y`. -/
private theorem kyFanSum_rankOne_self_le [FiniteDimensional 𝕜 E] (k : ℕ) (y : E) :
    (InnerProductSpace.rankOne 𝕜 y y : E →ₗ[𝕜] E).kyFanSum k ≤ ‖y‖ ^ 2 := by
  refine (isLUB_traceHom k _ (rankOne_self_mem_nonneg y)).2 ?_
  rintro _ ⟨v, rfl⟩
  refine le_trans (le_of_eq ?_) (v.property.sum_inner_products_le y (s := Finset.univ))
  simp only [traceHom_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm, inner_mul_symm_re_eq_norm]
  rw [norm_mul, norm_inner_symm y, sq]

/-- **The largest eigenvalues of a sum of independent positive operators** of a space of finite
dimension. Let the sum of the `k` largest eigenvalues of `X i` be at most `a`, let `Z` be the sum of
the `k` largest eigenvalues of `∑ i, X i`, and let `m` be the mean of `Z`. Then the variance of `Z`
is at most `a m`, and for `h u = (1 + u) log (1 + u) - u` the probabilities of `Z ≥ m + r` and of
`Z ≤ m - r` are at most `exp (-(m / a) h (r / m))` and `exp (-(m / a) h (-r / m))`. -/
theorem variance_kyFanSum_sum_le_and_measureReal_le [FiniteDimensional 𝕜 E] (ha : 0 < a) (k : ℕ)
    {X : ∀ i, β i → E →L[𝕜] E} (hXm : ∀ i, AEStronglyMeasurable (X i) (P i))
    (hX : ∀ i, ∀ᵐ y ∂P i, (X i y).IsPositive)
    (hXa : ∀ i, ∀ᵐ y ∂P i, (X i y : E →ₗ[𝕜] E).kyFanSum k ≤ a) {Z : (∀ i, β i) → ℝ}
    (hZ : ∀ x, Z x = (↑(∑ i, X i (x i)) : E →ₗ[𝕜] E).kyFanSum k) {m : ℝ}
    (hm : ∫ x, Z x ∂Measure.pi P = m) :
    Var[Z; Measure.pi P] ≤ a * m ∧ ∀ r, 0 ≤ r →
      (Measure.pi P).real {x | m + r ≤ Z x} ≤ exp (-(m / a * bennettH (r / m))) ∧
        (Measure.pi P).real {x | Z x ≤ m - r} ≤ exp (-(m / a * bennettH (-(r / m)))) := by
  have hℓ (v : {v : Fin (min k (finrank 𝕜 E)) → E // Orthonormal 𝕜 v}) (A : E →L[𝕜] E)
      (hA : A ∈ AddSubmonoid.nonneg (E →L[𝕜] E)) : 0 ≤ traceHom v.val A := by
    rw [traceHom_apply]
    exact Finset.sum_nonneg fun i _ ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right (v.val i)
  have hFc := (LinearMap.lipschitzWith_kyFanSum (𝕜 := 𝕜) (E := E) (F := E) k).continuous
  have hX' (i : ι) : ∀ᵐ y ∂P i, X i y ∈ AddSubmonoid.nonneg (E →L[𝕜] E) :=
    (hX i).mono fun y hy ↦ ContinuousLinearMap.nonneg_iff_isPositive.2 hy
  rw [funext hZ] at hm ⊢
  refine ⟨?_, fun r hr ↦
    measureReal_le_exp_bennett_of_isLUB (isLUB_traceHom k) hℓ hFc ha hXm hX' hXa hm hr⟩
  rw [← hm]
  exact variance_le_mul_integral_of_isLUB (isLUB_traceHom k) hℓ hFc ha hXm hX' hXa

/-- **The largest eigenvalues of a Gram matrix** (Boucheron, Lugosi and Massart, Exercise 12.12).
Let `Y i` be independent vectors of a space of finite dimension with `‖Y i‖ ^ 2 ≤ a`, let `Z` be the
sum of the `k` largest eigenvalues of their Gram matrix, and let `m` be the mean of `Z`. Then the
variance of `Z` is at most `a m`, and for `h u = (1 + u) log (1 + u) - u` the probabilities of
`Z ≥ m + r` and of `Z ≤ m - r` are at most `exp (-(m / a) h (r / m))` and
`exp (-(m / a) h (-r / m))`. The vectors need not have the same law. -/
theorem variance_kyFanSum_gram_le_and_measureReal_le [FiniteDimensional 𝕜 E] [DecidableEq ι]
    (ha : 0 < a) (k : ℕ) {Y : ∀ i, β i → E} (hYm : ∀ i, AEStronglyMeasurable (Y i) (P i))
    (hYa : ∀ i, ∀ᵐ y ∂P i, ‖Y i y‖ ^ 2 ≤ a) {Z : (∀ i, β i) → ℝ}
    (hZ : ∀ x, Z x = (Matrix.toEuclideanLin (Matrix.gram 𝕜 fun i ↦ Y i (x i))).kyFanSum k) {m : ℝ}
    (hm : ∫ x, Z x ∂Measure.pi P = m) :
    Var[Z; Measure.pi P] ≤ a * m ∧ ∀ r, 0 ≤ r →
      (Measure.pi P).real {x | m + r ≤ Z x} ≤ exp (-(m / a * bennettH (r / m))) ∧
        (Measure.pi P).real {x | Z x ≤ m - r} ≤ exp (-(m / a * bennettH (-(r / m)))) :=
  variance_kyFanSum_sum_le_and_measureReal_le ha k
    (X := fun i y ↦ InnerProductSpace.rankOne 𝕜 (Y i y) (Y i y))
    (fun i ↦ continuous_rankOne_self.comp_aestronglyMeasurable (hYm i))
    (fun _ ↦ .of_forall fun _ ↦ InnerProductSpace.isPositive_rankOne_self _)
    (fun i ↦ (hYa i).mono fun _ hy ↦ (kyFanSum_rankOne_self_le k _).trans hy)
    (fun x ↦ (hZ x).trans (Matrix.kyFanSum_gram _ k)) hm

end ProbabilityTheory
