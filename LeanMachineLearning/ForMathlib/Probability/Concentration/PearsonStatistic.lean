/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Probability.Concentration.NormSumBousquet
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.NormSumConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaQuantile
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Concentration of Pearson's chi-square statistic

Let `y i`, `i ∈ ι`, be `n` independent variables with the law `ρ` on a finite set `J`, with
`p j = ρ {j} > 0`, and let `N j` be the number of `i` with `y i = j`. The square root `Z` of
Pearson's statistic `∑ j, (N j - n p j) ^ 2 / (n p j)` is the norm of a sum of independent centered
vectors, and the variance of every linear functional of norm at most `1` of this sum is at most `1`.
So Bousquet's inequality for norms shows that `Z` is at most `√(card J - 1)` plus a Gaussian
deviation, up to a term that is small if all `n p j` are large.

## Main results

* `ProbabilityTheory.integral_sqrt_pearson_le`: the mean of `Z` is at most `√(card J - 1)`.
* `ProbabilityTheory.hasSubgammaMGF_sqrt_pearson_sub_integral`: the exponential inequality.
* `ProbabilityTheory.measureReal_le_sqrt_pearson_le`: the tail bound.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.13.
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {ρ : Measure J} [IsProbabilityMeasure ρ]

/-- One observation as a centered vector. -/
private noncomputable def pearsonVector (ρ : Measure J) (n : ℝ) (y : J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j ↦ ((if y = j then 1 else 0) - ρ.real {j}) / √(n * ρ.real {j})

omit [MeasurableSingletonClass J] [IsProbabilityMeasure ρ] in
private theorem norm_sum_pearsonVector (y : ι → J) :
    ‖∑ i, pearsonVector ρ (Fintype.card ι) (y i)‖ =
      √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
        (Fintype.card ι * ρ.real {j})) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  have h0 : 0 ≤ Fintype.card ι * ρ.real {j} := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  simp only [pearsonVector, WithLp.ofLp_sum, Finset.sum_apply, ← sum_div, sum_sub_distrib,
    sum_const, norm_eq_abs, sq_abs, div_pow, sq_sqrt h0]
  simp

omit [DecidableEq J] in
/-- The mean of a function of one observation. -/
private theorem integral_eq_sum_real (g : J → ℝ) : ∫ y, g y ∂ρ = ∑ j, ρ.real {j} * g j := by
  rw [integral_fintype (.of_finite)]
  simp only [smul_eq_mul]

omit [DecidableEq J] in
private theorem sum_real_singleton : ∑ j, ρ.real {j} = 1 := by simp

variable {n : ℝ}

/-- The squared norm of one observation. -/
private theorem norm_pearsonVector_sq (hn : 0 < n) (hp : ∀ j, 0 < ρ.real {j}) (y : J) :
    ‖pearsonVector ρ n y‖ ^ 2 = ((ρ.real {y})⁻¹ - 1) / n := by
  have h (j : J) : (((if y = j then 1 else 0) - ρ.real {j}) / √(n * ρ.real {j})) ^ 2 =
      n⁻¹ * ((if y = j then (ρ.real {y})⁻¹ - 2 else 0) + ρ.real {j}) := by
    have := hp j
    rw [div_pow, sq_sqrt (by positivity)]
    split_ifs with hj
    · subst hj
      field_simp
      ring
    · field_simp
      ring
  simp only [EuclideanSpace.norm_sq_eq, pearsonVector, norm_eq_abs, sq_abs, h]
  rw [← mul_sum, sum_add_distrib, sum_real_singleton, sum_ite_eq univ y]
  simp only [mem_univ, ite_true]
  ring

omit [MeasurableSingletonClass J] [IsProbabilityMeasure ρ] in
/-- A functional of one observation is a function minus its mean. -/
private theorem apply_pearsonVector (φ : StrongDual ℝ (EuclideanSpace ℝ J)) (y : J) :
    φ (pearsonVector ρ n y) = φ (EuclideanSpace.single y 1) / √(n * ρ.real {y}) -
      ∑ j, ρ.real {j} * (φ (EuclideanSpace.single j 1) / √(n * ρ.real {j})) := by
  have h : pearsonVector ρ n y = (√(n * ρ.real {y}))⁻¹ • EuclideanSpace.single y 1 -
      ∑ j, (ρ.real {j} * (√(n * ρ.real {j}))⁻¹) • EuclideanSpace.single j 1 := by
    ext k
    simp only [pearsonVector, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rcases eq_or_ne y k with rfl | hk
    · simp only [ite_true]
      ring
    · simp only [hk, hk.symm, ite_false]
      ring
  rw [h, map_sub, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ ↦ by ring

/-- Every functional of norm at most `1` of one observation has a variance of at most `1 / n`. -/
private theorem integral_apply_pearsonVector_sq_le (hn : 0 < n) (hp : ∀ j, 0 < ρ.real {j})
    {φ : StrongDual ℝ (EuclideanSpace ℝ J)} (hφ : ‖φ‖ ≤ 1) :
    n * ∫ y, φ (pearsonVector ρ n y) ^ 2 ∂ρ ≤ 1 := by
  set g : J → ℝ := fun y ↦ φ (EuclideanSpace.single y 1) / √(n * ρ.real {y}) with hg
  have hvar : ∫ y, φ (pearsonVector ρ n y) ^ 2 ∂ρ = Var[g; ρ] := by
    rw [variance_eq_integral (measurable_of_finite g).aemeasurable, integral_eq_sum_real g]
    simp only [apply_pearsonVector, hg]
  have hle := variance_le_expectation_sq (μ := ρ) (measurable_of_finite g).aestronglyMeasurable
  have h2 : n * (ρ[g ^ 2]) = ∑ j, φ (EuclideanSpace.single j 1) ^ 2 := by
    rw [integral_eq_sum_real, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have := hp j
    rw [Pi.pow_apply, hg, div_pow, sq_sqrt (by positivity)]
    field_simp
  have h3 : ∑ j, φ (EuclideanSpace.single j 1) ^ 2 ≤ 1 := by
    set z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J)).symm φ
    have hz (j : J) : φ (EuclideanSpace.single j 1) = z j := by
      rw [← InnerProductSpace.toDual_symm_apply (y := φ), EuclideanSpace.inner_single_right]
      simp [z]
    have hz1 : ‖z‖ ≤ 1 := by simpa [z] using hφ
    calc ∑ j, φ (EuclideanSpace.single j 1) ^ 2 = ‖z‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, hz, norm_eq_abs, sq_abs]
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
  rw [hvar]
  exact (mul_le_mul_of_nonneg_left hle hn.le).trans (h2.trans_le h3)

omit [Fintype J] in
/-- One observation is centered. -/
private theorem integral_apply_pearsonVector [Finite J]
    (φ : StrongDual ℝ (EuclideanSpace ℝ J)) : ∫ y, φ (pearsonVector ρ n y) ∂ρ = 0 := by
  have := Fintype.ofFinite J
  simp only [apply_pearsonVector]
  rw [integral_sub .of_finite (integrable_const _), integral_eq_sum_real]
  simp

variable [Nonempty ι]

/-- **The mean of the square root of Pearson's statistic** for `n` observations of a law with
`card J` atoms is at most `√(card J - 1)`. -/
theorem integral_sqrt_pearson_le (hp : ∀ j, 0 < ρ.real {j}) :
    ∫ y : ι → J, √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
        (Fintype.card ι * ρ.real {j})) ∂Measure.pi (fun _ ↦ ρ) ≤ √(Fintype.card J - 1) := by
  have hn : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have hind : iIndepFun (fun i (y : ι → J) ↦ pearsonVector ρ (Fintype.card ι) (y i))
      (Measure.pi fun _ ↦ ρ) :=
    iIndepFun_pi (μ := fun _ : ι ↦ ρ) (X := fun _ ↦ pearsonVector ρ (Fintype.card ι))
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have h0 : ∫ y, pearsonVector ρ (Fintype.card ι) y ∂ρ = 0 :=
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ by
      rw [← φ.integral_comp_comm .of_finite, integral_apply_pearsonVector]
  have h := integral_norm_sum_le_sqrt_of_pairwise_indepFun (s := univ)
    (fun i _ j _ hij ↦ hind.indepFun hij) (fun i _ ↦ .of_discrete) fun i _ ↦ ?_
  · simp only [norm_sum_pearsonVector] at h
    refine h.trans (sqrt_le_sqrt (le_of_eq ?_))
    have h1 (i : ι) : ∫ y : ι → J, ‖pearsonVector ρ (Fintype.card ι) (y i)‖ ^ 2
        ∂Measure.pi (fun _ ↦ ρ) = (Fintype.card J - 1) / Fintype.card ι := by
      rw [integral_comp_eval (μ := fun _ : ι ↦ ρ) (i := i)
        (f := fun y ↦ ‖pearsonVector ρ (Fintype.card ι) y‖ ^ 2) .of_discrete]
      simp only [norm_pearsonVector_sq hn hp, integral_eq_sum_real, ← mul_div_assoc, mul_sub,
        mul_inv_cancel₀ (hp _).ne', mul_one, ← sum_div, sum_sub_distrib, sum_real_singleton]
      simp
    simp only [h1, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  · rw [integral_comp_eval (μ := fun _ : ι ↦ ρ) .of_discrete]
    exact h0

omit [Fintype J] [DecidableEq J] [MeasurableSingletonClass J] [IsProbabilityMeasure ρ]
  [Nonempty ι] in
private theorem real_singleton_pos_of_one_le {b : ℝ}
    (h : ∀ j, 1 ≤ b ^ 2 * (Fintype.card ι * ρ.real {j})) (j : J) : 0 < ρ.real {j} :=
  measureReal_nonneg.lt_of_ne' fun h0 ↦ by
    have := h j
    rw [h0, mul_zero, mul_zero] at this
    exact absurd this (by norm_num)

/-- **Pearson's statistic is sub-gamma.** Let `n p j ≥ 1 / b ^ 2` for all `j`. The square root of
Pearson's statistic minus its mean `m` is sub-gamma on the right with the variance factor
`1 + 2 b m` and the scale parameter `b / 3`. -/
theorem hasSubgammaMGF_sqrt_pearson_sub_integral {b : ℝ≥0} (hb : 0 < b)
    (hbp : ∀ j, 1 ≤ (b : ℝ) ^ 2 * (Fintype.card ι * ρ.real {j})) :
    HasSubgammaMGF (fun y : ι → J ↦
        √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
          (Fintype.card ι * ρ.real {j})) -
        ∫ y : ι → J, √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
          (Fintype.card ι * ρ.real {j})) ∂Measure.pi fun _ ↦ ρ)
      (1 + 2 * b * (∫ y : ι → J,
        √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
          (Fintype.card ι * ρ.real {j})) ∂Measure.pi fun _ ↦ ρ).toNNReal) (b / 3)
      (Measure.pi fun _ ↦ ρ) := by
  have hn : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have hp := real_singleton_pos_of_one_le hbp
  have h := hasSubgammaMGF_norm_sum_sub_integral (P := fun _ : ι ↦ ρ)
    (X := fun _ ↦ pearsonVector ρ (Fintype.card ι)) (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ integral_apply_pearsonVector) hb
    (fun _ ↦ ae_of_all _ fun y ↦ ?_) (v := 1) fun _ φ hφ ↦
      integral_apply_pearsonVector_sq_le hn hp hφ
  · simpa only [norm_sum_pearsonVector] using h
  · refine abs_le_of_sq_le_sq' ?_ b.coe_nonneg |>.2
    rw [norm_pearsonVector_sq hn hp, div_le_iff₀ hn, sub_le_iff_le_add,
      inv_le_iff_one_le_mul₀ (hp y)]
    linarith only [hbp y, hp y]

/-- **The tail of Pearson's statistic** (Boucheron, Lugosi and Massart, Theorem 12.13). Let
`n p j ≥ 1 / b ^ 2` for all `j`. For `ε > 0` and `t ≥ 0`, the square root of Pearson's statistic is
at least `(1 + ε) √(card J - 1) + √(2 t) + (1 / 3 + 1 / ε) b t` with probability at most
`exp (-t)`. -/
theorem measureReal_le_sqrt_pearson_le {b : ℝ≥0} (hb : 0 < b)
    (hbp : ∀ j, 1 ≤ (b : ℝ) ^ 2 * (Fintype.card ι * ρ.real {j})) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ ρ).real {y | (1 + ε) * √(Fintype.card J - 1) + √(2 * t) +
        (1 / 3 + ε⁻¹) * b * t ≤ √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
          (Fintype.card ι * ρ.real {j}))} ≤ exp (-t) := by
  have hp := real_singleton_pos_of_one_le hbp
  have h := hasSubgammaMGF_sqrt_pearson_sub_integral (ι := ι) (ρ := ρ) hb hbp
  have hm := integral_sqrt_pearson_le (ι := ι) (ρ := ρ) hp
  set m := ∫ y : ι → J, √(∑ j, ((#{i | y i = j} : ℝ) - Fintype.card ι * ρ.real {j}) ^ 2 /
    (Fintype.card ι * ρ.real {j})) ∂Measure.pi fun _ ↦ ρ
  have hm0 : 0 ≤ m := integral_nonneg fun y ↦ sqrt_nonneg _
  refine (measureReal_mono fun y hy ↦ ?_).trans
    (h.measureReal_ge_sqrt_add_le (.inl (by positivity)) ht)
  simp only [Set.mem_ofPred_eq] at hy ⊢
  push_cast [Real.coe_toNNReal _ hm0]
  have h1 : √(2 * (1 + 2 * b * m) * t) ≤ √(2 * t) + √(4 * (ε * m) * (ε⁻¹ * b * t)) := by
    have h4 : 0 ≤ 4 * (ε * m) * (ε⁻¹ * b * t) := by positivity
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : 4 * (ε * m) * (ε⁻¹ * b * t) = 4 * b * m * t := by field_simp
    rw [add_sq, sq_sqrt (by positivity), sq_sqrt h4, h5]
    linarith only [mul_nonneg (sqrt_nonneg (2 * t)) (sqrt_nonneg (4 * b * m * t))]
  have h2 : √(4 * (ε * m) * (ε⁻¹ * b * t)) ≤ ε * m + ε⁻¹ * b * t :=
    sqrt_le_iff.2 ⟨by positivity, by nlinarith only [sq_nonneg (ε * m - ε⁻¹ * b * t)]⟩
  have h3 : (1 + ε) * m ≤ (1 + ε) * √(Fintype.card J - 1) := by gcongr
  linarith only [h1, h2, h3, hy]

end ProbabilityTheory
