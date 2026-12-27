/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Exponential moments of a uniform sign row

For `e` uniform on `{±1}^κ`, `E exp(∑_k e_k b_k) = ∏_k cosh b_k ≤ exp(∑_k b_k² / 2)`. We allow a set
`J` of coordinates to be frozen at values in `[-1, 1]`, which costs a factor `exp(∑_{k ∈ J} |b_k|)`;
this is the form needed when one sign is replaced by a parameter for approximate integration by
parts (Talagrand, (4.199)–(4.210)).

* `ProbabilityTheory.integral_pi_uniformOn_exp_sum_mul_le`.
* `ProbabilityTheory.prod_exp_abs_le_sum_exp_sum_units_mul`: `∏_r e^{|y_r|} ≤ ∑_σ e^{∑_r σ_r y_r}`,
  which turns exponential moments of absolute values into exponential moments of linear forms.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Absolute values by sign expansion.** `∏_r e^{|y_r|} ≤ ∑_{σ ∈ {±1}^R} e^{∑_r σ_r y_r}`, since
the right side is `∏_r (e^{y_r} + e^{-y_r})`. -/
theorem prod_exp_abs_le_sum_exp_sum_units_mul {R : Type*} [Fintype R] [DecidableEq R]
    (y : R → ℝ) :
    ∏ r, Real.exp |y r| ≤ ∑ σ : R → ℤˣ, Real.exp (∑ r, ((σ r : ℤ) : ℝ) * y r) := by
  simp only [Real.exp_sum]
  rw [hypercube_sum_prod_eq_prod_add (fun r (s : ℤˣ) => Real.exp (((s : ℤ) : ℝ) * y r))]
  refine Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le) fun r _ => ?_
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
  rcases abs_cases (y r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    linarith [Real.exp_pos (y r), Real.exp_pos (-y r)]

/-- **Exponential moment of a sign row with frozen coordinates.** Let `e` be uniform on
`{±1}^κ` and replace the coordinates in `J` by numbers `x_k ∈ [-1, 1]`. Then
`E exp(∑_k η_k b_k) ≤ exp(∑_{k ∈ J} |b_k| + ∑_k b_k² / 2)`: the coordinates factor, a frozen one
contributes `e^{x_k b_k} ≤ e^{|b_k|}` and a uniform one `cosh b_k ≤ e^{b_k² / 2}`. -/
theorem integral_pi_uniformOn_exp_sum_mul_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Finset κ)
    (x b : κ → ℝ) (hx : ∀ k ∈ J, |x k| ≤ 1) :
    ∫ e, Real.exp (∑ k, (if k ∈ J then x k else ((e k : ℤ) : ℝ)) * b k)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ≤
      Real.exp (∑ k ∈ J, |b k| + ∑ k, b k ^ 2 / 2) := by
  have key : ∀ k, ∫ s, Real.exp ((if k ∈ J then x k else ((s : ℤ) : ℝ)) * b k)
      ∂(uniformOn (Set.univ : Set ℤˣ)) ≤
        Real.exp ((if k ∈ J then |b k| else 0) + b k ^ 2 / 2) := fun k => by
    rw [integral_units_uniformOn_eq, smul_eq_mul, inv_mul_eq_div]
    by_cases hk : k ∈ J
    · simp only [hk, ↓reduceIte, add_self_div_two]
      refine Real.exp_le_exp.2 ?_
      calc x k * b k ≤ |x k * b k| := le_abs_self _
        _ = |x k| * |b k| := abs_mul _ _
        _ ≤ 1 * |b k| := mul_le_mul_of_nonneg_right (hx k hk) (abs_nonneg _)
        _ ≤ |b k| + b k ^ 2 / 2 := by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)
    · simp only [hk, ↓reduceIte, zero_add, Units.val_one, Int.cast_one, one_mul, Units.val_neg,
        Int.cast_neg, neg_mul]
      rw [← Real.cosh_eq]
      exact Real.cosh_le_exp_half_sq _
  have hR : Real.exp (∑ k ∈ J, |b k| + ∑ k, b k ^ 2 / 2) =
      ∏ k, Real.exp ((if k ∈ J then |b k| else 0) + b k ^ 2 / 2) := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR]
  simp only [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun k (s : ℤˣ) =>
    Real.exp ((if k ∈ J then x k else ((s : ℤ) : ℝ)) * b k))]
  exact Finset.prod_le_prod₀ (fun k _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun k _ => key k

end ProbabilityTheory
