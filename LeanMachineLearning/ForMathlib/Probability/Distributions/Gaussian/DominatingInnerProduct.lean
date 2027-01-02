/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.LatticeFieldTheory.Admissible

/-!
# The event that an independent Gaussian vector beats a vector at its own inner product

Let `x` and `y` be independent standard Gaussian vectors in dimension `N`. This file estimates the
event `x ⬝ᵥ x ≤ x ⬝ᵥ y`, its conditional probability given one of the two vectors, and the second
moments of these conditional probabilities.

* `ProbabilityTheory.measureReal_pi_gaussianReal_dotProduct_self_le_dotProduct_le`: for fixed `x`,
  the probability over `y` is at most `exp (-|x|² / 2)`;
* `ProbabilityTheory.measureReal_pi_gaussianReal_setOf_dotProduct_self_le_dotProduct_le`: for fixed
  `y`, the probability over `x` is at most `3 ^ (-N / 2) exp (|y|² / 6)`;
* `ProbabilityTheory.integral_sq_measureReal_dotProduct_self_le_dotProduct_le` and
  `ProbabilityTheory.integral_sq_measureReal_setOf_dotProduct_self_le_dotProduct_le`: the mean
  squares of both conditional probabilities are at most `3 ^ (-N / 2)`;
* `ProbabilityTheory.exists_mul_le_measureReal_dotProduct_self_le_dotProduct`: the probability of
  the event is at least `c (2 + s) ^ (-N / 2)`, for every `s > 0` and some `c > 0` that depends only
  on `s`.

These are Chernoff bounds at the parameter `1`. They are not taken from a source.
-/

public section

open MeasureTheory Real Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- For a fixed vector `x` and a standard Gaussian vector `y`, the inner product `x ⬝ᵥ y` is at
least `|x|²` with probability at most `exp (-|x|² / 2)`. -/
theorem measureReal_pi_gaussianReal_dotProduct_self_le_dotProduct_le (x : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | x ⬝ᵥ x ≤ x ⬝ᵥ y} ≤
      exp (-(1 / 2) * ∑ i, x i ^ 2) := by
  have h0 : 0 ≤ x ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsum : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
  have hmap : (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | x ⬝ᵥ x ≤ x ⬝ᵥ y} =
      (gaussianReal 0 (x ⬝ᵥ x).toNNReal).real (Set.Ici (x ⬝ᵥ x)) := by
    rw [← map_dotProduct_pi_gaussianReal x, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [hmap]
  refine (measureReal_Ici_gaussianReal_le _ h0).trans_eq ?_
  rw [Real.coe_toNNReal _ h0, ← hsum]
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · congr 1
    field_simp

/-- For a fixed vector `x` and a standard Gaussian vector `y`, the inner product `x ⬝ᵥ y` is at
least `|x|²` with probability at least `c exp (-(1 + s) |x|² / 2)`, where `c` depends only on
`s > 0`. -/
theorem exp_mul_exp_le_measureReal_pi_gaussianReal_dotProduct_self_le_dotProduct {s : ℝ}
    (hs : 0 < s) (x : ι → ℝ) :
    exp (-((1 + s⁻¹) / 2 + log (2 * π) / 2)) * exp (-((1 + s) / 2) * ∑ i, x i ^ 2) ≤
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | x ⬝ᵥ x ≤ x ⬝ᵥ y} := by
  have hsum : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
  set v := ∑ i, x i ^ 2
  have h0 : 0 ≤ v := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hlaw : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt h0, h0]
  have hmap : (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | x ⬝ᵥ x ≤ x ⬝ᵥ y} =
      (gaussianReal 0 1).real {g | v ≤ √v * g} := by
    have h1 := map_measureReal_apply (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
      (f := fun y : ι → ℝ => x ⬝ᵥ y) (by fun_prop) (measurableSet_Ici (a := v))
    rw [map_dotProduct_pi_gaussianReal, hsum, hlaw,
      map_measureReal_apply (by fun_prop) measurableSet_Ici] at h1
    rw [hsum]
    exact h1.symm
  have htail := neg_mul_max_sq_sub_le_log_measureReal_Ici hs (√v)
  rw [max_eq_left (sqrt_nonneg v), Real.sq_sqrt h0, le_log_iff_exp_le
    (measureReal_gaussianReal_Ici_pos _)] at htail
  rw [hmap, ← exp_add]
  refine (exp_le_exp.2 (by ring_nf; rfl)).trans (htail.trans (measureReal_mono fun g hg => ?_))
  calc v = √v * √v := (mul_self_sqrt h0).symm
    _ ≤ √v * g := mul_le_mul_of_nonneg_left hg (sqrt_nonneg v)

/-- For a fixed vector `y` and a standard Gaussian vector `x`, the inner product `x ⬝ᵥ y` is at
least `|x|²` with probability at most `3 ^ (-N / 2) exp (|y|² / 6)`. -/
theorem measureReal_pi_gaussianReal_setOf_dotProduct_self_le_dotProduct_le (y : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | x ⬝ᵥ x ≤ x ⬝ᵥ y} ≤
      (√3)⁻¹ ^ Fintype.card ι * exp (1 / 6 * ∑ i, y i ^ 2) := by
  have hint := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun i t => exp (-1 * t ^ 2 + y i * t))
    fun i => integrable_exp_mul_sq_add_mul_gaussianReal (by norm_num) (y i)
  have h := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x => Finset.prod_nonneg fun i _ => (exp_pos _).le) hint 1
  rw [one_mul, integral_fintype_prod_eq_prod (fun i t => exp (-1 * t ^ 2 + y i * t))] at h
  simp_rw [integral_exp_mul_sq_add_mul_gaussianReal (show (-1 : ℝ) < 1 / 2 by norm_num)] at h
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq ?_)
  · have hx' : x ⬝ᵥ x ≤ x ⬝ᵥ y := hx
    simp only [dotProduct] at hx'
    simp only [Set.mem_ofPred_eq, ← exp_sum, one_le_exp_iff]
    simp only [Finset.sum_add_distrib, neg_mul, one_mul, Finset.sum_neg_distrib, sq, mul_comm (y _)]
    linarith
  · rw [Finset.prod_mul_distrib, ← exp_sum, Finset.prod_const, Finset.card_univ, Finset.mul_sum]
    norm_num
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The mean square, over a standard Gaussian vector `x`, of the conditional probability that
`x ⬝ᵥ y ≥ |x|²` is at most `3 ^ (-N / 2)`. -/
theorem integral_sq_measureReal_dotProduct_self_le_dotProduct_le :
    ∫ x : ι → ℝ, (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | x ⬝ᵥ x ≤ x ⬝ᵥ y} ^ 2
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ (√3)⁻¹ ^ Fintype.card ι := by
  have hval :=
    TauCeti.LatticeFieldTheory.integral_exp_mul_sum_sq (V := ι) (ρ := gaussianReal 0 1) (-1)
  rw [integral_exp_mul_sq_gaussianReal (by norm_num)] at hval
  have hint : Integrable (fun x : ι → ℝ => exp (-1 * ∑ i, x i ^ 2))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hval]; norm_num)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hint
    (.of_forall fun x => ?_)).trans_eq (hval.trans (by norm_num))
  refine (pow_le_pow_left₀ measureReal_nonneg
    (measureReal_pi_gaussianReal_dotProduct_self_le_dotProduct_le x) 2).trans_eq ?_
  rw [← exp_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- The mean square, over a standard Gaussian vector `y`, of the conditional probability that
`x ⬝ᵥ y ≥ |x|²` is at most `3 ^ (-N / 2)`. -/
theorem integral_sq_measureReal_setOf_dotProduct_self_le_dotProduct_le :
    ∫ y : ι → ℝ, (Measure.pi fun _ : ι => gaussianReal 0 1).real {x | x ⬝ᵥ x ≤ x ⬝ᵥ y} ^ 2
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ (√3)⁻¹ ^ Fintype.card ι := by
  have hval :=
    TauCeti.LatticeFieldTheory.integral_exp_mul_sum_sq (V := ι) (ρ := gaussianReal 0 1) (1 / 3)
  rw [integral_exp_mul_sq_gaussianReal (by norm_num)] at hval
  have hint : Integrable (fun y : ι → ℝ => exp (1 / 3 * ∑ i, y i ^ 2))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hval]; norm_num)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hint.const_mul (3⁻¹ ^ Fintype.card ι)) (.of_forall fun y => ?_)).trans_eq ?_
  · refine (pow_le_pow_left₀ measureReal_nonneg
      (measureReal_pi_gaussianReal_setOf_dotProduct_self_le_dotProduct_le y) 2).trans_eq ?_
    rw [mul_pow, ← exp_nsmul, nsmul_eq_mul, pow_right_comm, inv_pow, sq_sqrt (by norm_num)]
    congr 2
    push_cast
    ring
  · rw [integral_const_mul, hval, ← mul_pow, show (1 : ℝ) - 2 * (1 / 3) = 3⁻¹ by norm_num,
      sqrt_inv, inv_inv]
    congr 1
    field_simp
    exact sq_sqrt (by norm_num)

/-- **Lower bound for the probability that `x ⬝ᵥ y ≥ |x|²`** for independent standard Gaussian
vectors `x`, `y` in dimension `N`: for every `s > 0` there is `c > 0` such that it is at least
`c (2 + s) ^ (-N / 2)` in every dimension. -/
theorem exists_mul_le_measureReal_dotProduct_self_le_dotProduct {s : ℝ} (hs : 0 < s) :
    ∃ c > 0, ∀ (ι : Type*) [Fintype ι], c * (√(2 + s))⁻¹ ^ Fintype.card ι ≤
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => gaussianReal 0 1)).real {z | z.1 ⬝ᵥ z.1 ≤ z.1 ⬝ᵥ z.2} := by
  refine ⟨exp (-((1 + s⁻¹) / 2 + log (2 * π) / 2)), exp_pos _, fun ι _ => ?_⟩
  have hval :=
    TauCeti.LatticeFieldTheory.integral_exp_mul_sum_sq (V := ι) (ρ := gaussianReal 0 1)
      (-((1 + s) / 2))
  rw [integral_exp_mul_sq_gaussianReal (by linarith),
    show 1 - 2 * -((1 + s) / 2) = 2 + s by ring] at hval
  have hint : Integrable (fun x : ι → ℝ => exp (-((1 + s) / 2) * ∑ i, x i ^ 2))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    .of_integral_ne_zero (by rw [hval]; positivity)
  have hS : MeasurableSet {z : (ι → ℝ) × (ι → ℝ) | z.1 ⬝ᵥ z.1 ≤ z.1 ⬝ᵥ z.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [← hval, ← integral_const_mul, ← integral_measureReal_prodMk_left hS (measure_ne_top _ _)]
  exact integral_mono (hint.const_mul _) (Measure.integrable_measure_prodMk_left hS
    (measure_ne_top _ _)) fun x =>
    exp_mul_exp_le_measureReal_pi_gaussianReal_dotProduct_self_le_dotProduct hs x

end ProbabilityTheory
