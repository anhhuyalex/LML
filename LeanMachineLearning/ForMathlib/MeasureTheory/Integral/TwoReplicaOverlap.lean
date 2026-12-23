/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-replica overlap identities

For a probability measure `T` and bounded measurable functions `v i`, the overlap of two
independent copies `S(x, y) = ∑ i, v i x * v i y` satisfies
`∫ S = ∑ i, (∫ v i)²` and `∫ S² = ∑ i, ∑ j, (∫ v i * v j)²`.  Hence
`∑ i, ∑ j, (∫ v i v j)² - 2 c ∑ i, (∫ v i)² + c² ≥ 0` for every `c`: the integral of `(S - c)²`.

## Main results

* `MeasureTheory.integral_prod_sum_mul_eq_sum_sq_integral_of_bounded`
* `MeasureTheory.integral_prod_sq_sum_mul_sub_const`
* `MeasureTheory.sum_sum_sq_integral_mul_sub_nonneg`
* `MeasureTheory.integral_prod_sq_sum_mul_sub_const_le_add_card`
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {T : Measure α} [IsProbabilityMeasure T]
  {v : ι → α → ℝ} {R : ℝ}

/-- **Mean overlap of two independent replicas** of bounded measurable features:
`∫ ∑ i, v i x * v i y = ∑ i, (∫ v i)²`. This is
`integral_prod_sum_mul_eq_sum_sq_integral_of_integrable` with integrability from boundedness. -/
theorem integral_prod_sum_mul_eq_sum_sq_integral_of_bounded (hv : ∀ i, Measurable (v i))
    (hR : ∀ i x, |v i x| ≤ R) :
    ∫ p : α × α, ∑ i, v i p.1 * v i p.2 ∂T.prod T = ∑ i, (∫ x, v i x ∂T) ^ 2 :=
  integral_prod_sum_mul_eq_sum_sq_integral_of_integrable T Finset.univ v
    fun i _ => integrable_of_measurable_bound (hv i) (hR i)

/-- **Second moment of the overlap of two independent replicas** of square integrable features:
`∫ (∑ i, v i x * v i y)² = ∑ i, ∑ j, (∫ v i * v j)²`. It is the mean overlap of the products
`v i * v j`, since `(∑ i, a i)² = ∑ i, ∑ j, a i * a j`. -/
theorem integral_prod_sq_sum_mul_eq_sum_sum_sq_integral (hv : ∀ i, MemLp (v i) 2 T) :
    ∫ p : α × α, (∑ i, v i p.1 * v i p.2) ^ 2 ∂T.prod T =
      ∑ i, ∑ j, (∫ x, v i x * v j x ∂T) ^ 2 := by
  have hexp (p : α × α) : (∑ i, v i p.1 * v i p.2) ^ 2 =
      ∑ q : ι × ι, (v q.1 p.1 * v q.2 p.1) * (v q.1 p.2 * v q.2 p.2) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [hexp]
  rw [integral_prod_sum_mul_eq_sum_sq_integral_of_integrable T Finset.univ
    (fun q : ι × ι => fun x => v q.1 x * v q.2 x) fun q _ => (hv q.1).integrable_mul (hv q.2),
    Fintype.sum_prod_type]

/-- **The mean square distance of the overlap to a constant** for square integrable features:
`∫ (∑ i, v i x * v i y - c)² = ∑ i, ∑ j, (∫ v i * v j)² - 2 c ∑ i, (∫ v i)² + c²`. -/
theorem integral_prod_sq_sum_mul_sub_const (hv : ∀ i, MemLp (v i) 2 T) (c : ℝ) :
    ∫ p : α × α, (∑ i, v i p.1 * v i p.2 - c) ^ 2 ∂T.prod T =
      ∑ i, ∑ j, (∫ x, v i x * v j x ∂T) ^ 2 - 2 * c * ∑ i, (∫ x, v i x ∂T) ^ 2 + c ^ 2 := by
  have hv1 : ∀ i, Integrable (v i) T := fun i => (hv i).integrable one_le_two
  have hS : Integrable (fun p : α × α => ∑ i, v i p.1 * v i p.2) (T.prod T) :=
    integrable_finsetSum _ fun i _ => (hv1 i).mul_prod (hv1 i)
  have hS2 : Integrable (fun p : α × α => (∑ i, v i p.1 * v i p.2) ^ 2) (T.prod T) := by
    simp only [sq, Finset.sum_mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    exact (((hv i).integrable_mul (hv j)).mul_prod ((hv i).integrable_mul (hv j))).congr
      (ae_of_all _ fun p => mul_mul_mul_comm _ _ _ _)
  have hexp : ∀ p : α × α, (∑ i, v i p.1 * v i p.2 - c) ^ 2 =
      (∑ i, v i p.1 * v i p.2) ^ 2 - 2 * c * ∑ i, v i p.1 * v i p.2 + c ^ 2 := fun p => by ring
  simp only [hexp]
  have hsub : Integrable (fun p : α × α => (∑ i, v i p.1 * v i p.2) ^ 2 -
      2 * c * ∑ i, v i p.1 * v i p.2) (T.prod T) := hS2.sub (hS.const_mul _)
  rw [integral_add hsub (integrable_const _),
    integral_sub hS2 (hS.const_mul _), integral_const_mul,
    integral_prod_sq_sum_mul_eq_sum_sum_sq_integral hv,
    integral_prod_sum_mul_eq_sum_sq_integral_of_integrable T Finset.univ v fun i _ => hv1 i]
  simp

/-- **Positivity of the squared deviation of the overlap:**
`∑ i, ∑ j, (∫ v i * v j)² - 2 c ∑ i, (∫ v i)² + c² ≥ 0` for square integrable `v`. -/
theorem sum_sum_sq_integral_mul_sub_nonneg (hv : ∀ i, MemLp (v i) 2 T) (c : ℝ) :
    0 ≤ ∑ i, ∑ j, (∫ x, v i x * v j x ∂T) ^ 2 - 2 * c * ∑ i, (∫ x, v i x ∂T) ^ 2 + c ^ 2 := by
  rw [← integral_prod_sq_sum_mul_sub_const hv]
  exact integral_nonneg fun _ => sq_nonneg _

/-- **Comparison of two overlaps.** Let the features `v` and `w`, on two probability spaces, have
the same means and the same mixed second moments for `i ≠ j`, and let `∫ (v i)² ≤ 1`. Then the mean
square distance of the overlap of `v` to a constant is at most the one of the overlap of `w`, plus
the number of features. -/
theorem integral_prod_sq_sum_mul_sub_const_le_add_card {γ : Type*} [MeasurableSpace γ]
    {U : Measure γ} [IsProbabilityMeasure U] {w : ι → γ → ℝ} (hv : ∀ i, MemLp (v i) 2 T)
    (hw : ∀ i, MemLp (w i) 2 U) (h1 : ∀ i, ∫ x, v i x ∂T = ∫ y, w i y ∂U)
    (h2 : ∀ i j, i ≠ j → ∫ x, v i x * v j x ∂T = ∫ y, w i y * w j y ∂U)
    (h3 : ∀ i, ∫ x, v i x * v i x ∂T ≤ 1) (c : ℝ) :
    ∫ p : α × α, (∑ i, v i p.1 * v i p.2 - c) ^ 2 ∂T.prod T ≤
      ∫ p : γ × γ, (∑ i, w i p.1 * w i p.2 - c) ^ 2 ∂U.prod U + Fintype.card ι := by
  classical
  rw [integral_prod_sq_sum_mul_sub_const hv, integral_prod_sq_sum_mul_sub_const hw]
  simp only [h1]
  have hterm : ∀ i j, (∫ x, v i x * v j x ∂T) ^ 2 ≤
      (∫ y, w i y * w j y ∂U) ^ 2 + if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      have h0 : 0 ≤ ∫ x, v i x * v i x ∂T := integral_nonneg fun x => mul_self_nonneg _
      simpa using (pow_le_one₀ h0 (h3 i)).trans (le_add_of_nonneg_left (sq_nonneg _))
    · simp [hij, h2 i j hij]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith

end MeasureTheory
