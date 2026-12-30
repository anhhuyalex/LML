/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionSecondVariation
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import Mathlib.Analysis.Convex.Deriv

/-!
# The increments of the second moments of the derivative in the Parisi recursion

Let `Φ p` be the second moment of the derivative at the level `p` of the Parisi recursion. This file
shows that `Φ (p + 1) - Φ p` is at most `L²` times the variance of the level `p`, if `L` bounds the
second derivatives of all functions of the recursion. The increment is the mean of a variance for a
tilted Gaussian measure. For a level with a small variance the Brascamp-Lieb inequality gives the
bound `s² L² / (1 - s² L)`. A subdivision of the level into many levels with the same weight removes
the denominator.

## Main results

* `ProbabilityTheory.memLp_and_variance_tilted_gaussianReal_comp_add_mul_le`: the variance of a
  Lipschitz function of a tilted Gaussian variable.
* `SpinGlasses.parisiRecursionMean_eq_of_sum_sq_eq`: the means over levels with one common weight
  depend on the total variance only.
* `SpinGlasses.parisiRecursionMean_sq_deriv_sub_sq_mem_Icc_of_forall`: the variance for one level.
* `SpinGlasses.parisiDerivSecondMoment_succ_sub_le`: the increments of `Φ`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology
open scoped NNReal

/-- **The variance of a Lipschitz function of a tilted Gaussian variable.** Let `V` have a second
derivative which is at most `L`, let `t ∈ [0, 1]` and `s ^ 2 * L < 1`. Then the Gaussian measure
with the additional density proportional to `exp (t V (z + s y))` is strongly log-concave, and the
variance of `g (z + s y)` is at most `s² K² / (1 - s² L)` for every `K`-Lipschitz function `g`. -/
theorem ProbabilityTheory.memLp_and_variance_tilted_gaussianReal_comp_add_mul_le {V g : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hV' : Differentiable ℝ (deriv V)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, deriv (deriv V) x ≤ L) {K : ℝ≥0} (hg : LipschitzWith K g) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 * L < 1) (z : ℝ) :
    MemLp (fun y => g (z + s * y)) 2 ((gaussianReal 0 1).tilted fun y => t * V (z + s * y)) ∧
      Var[fun y => g (z + s * y); (gaussianReal 0 1).tilted fun y => t * V (z + s * y)] ≤
        s ^ 2 * K ^ 2 / (1 - s ^ 2 * L) := by
  have h1 (y : ℝ) : HasDerivAt (fun y => t * V (z + s * y) - s ^ 2 * L / 2 * y ^ 2)
      (t * (deriv V (z + s * y) * s) - s ^ 2 * L * y) y := by
    have h := (((hV (z + s * y)).hasDerivAt.comp y
      (((hasDerivAt_id y).const_mul s).const_add z)).const_mul t).sub
        (((hasDerivAt_id y).pow 2).const_mul (s ^ 2 * L / 2))
    refine (h : HasDerivAt (fun y => t * V (z + s * y) - s ^ 2 * L / 2 * y ^ 2) _ y).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have h2 (y : ℝ) : HasDerivAt (fun y => t * (deriv V (z + s * y) * s) - s ^ 2 * L * y)
      (t * (deriv (deriv V) (z + s * y) * s * s) - s ^ 2 * L) y := by
    have h := ((((hV' (z + s * y)).hasDerivAt.comp y
      (((hasDerivAt_id y).const_mul s).const_add z)).mul_const s).const_mul t).sub
        ((hasDerivAt_id y).const_mul (s ^ 2 * L))
    refine (h : HasDerivAt (fun y => t * (deriv V (z + s * y) * s) - s ^ 2 * L * y) _
      y).congr_deriv ?_
    simp only [mul_one]
  have hconc : ConcaveOn ℝ Set.univ fun y : ℝ =>
      (t * V (z + s * y) - ‖y‖ ^ 2 / 2) + (1 - s ^ 2 * L) / 2 * ‖y‖ ^ 2 := by
    have e : (fun y : ℝ => (t * V (z + s * y) - ‖y‖ ^ 2 / 2) + (1 - s ^ 2 * L) / 2 * ‖y‖ ^ 2) =
        fun y => t * V (z + s * y) - s ^ 2 * L / 2 * y ^ 2 := funext fun y => by
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    have e1 : deriv (fun y => t * V (z + s * y) - s ^ 2 * L / 2 * y ^ 2) =
        fun y => t * (deriv V (z + s * y) * s) - s ^ 2 * L * y := funext fun y => (h1 y).deriv
    refine concaveOn_univ_of_deriv2_nonpos (fun y => (h1 y).differentiableAt)
      (by rw [e1]; exact fun y => (h2 y).differentiableAt) fun y => ?_
    rw [Function.iterate_succ_apply, Function.iterate_one, e1, (h2 y).deriv]
    have h3 : t * deriv (deriv V) (z + s * y) ≤ L :=
      (mul_le_mul_of_nonneg_left (hL _) ht.1).trans (mul_le_of_le_one_left hL0 ht.2)
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]
  have hlip : LipschitzWith (K * ‖s‖₊) fun y => g (z + s * y) :=
    hg.comp (.of_dist_le_mul fun x y => by
      simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul]
      exact (congrArg _ (by ring)).le)
  have h := hconc.memLp_and_variance_tilted_le (μ₀ := (volume : Measure ℝ)) (by linarith) hlip
  rw [← tilted_stdGaussian_eq_tilted_volume, TauCeti.Probability.stdGaussian_real] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp only [NNReal.coe_mul, coe_nnNorm, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

namespace SpinGlasses

variable {f A : ℝ → ℝ} {C D D₂ L T : ℝ}

/-- **Levels with equal weights are one level, for the averages along the chain.** -/
theorem parisiRecursionMean_of_forall_weight_eq (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {t : ℝ} :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p = t) → ∀ x,
      parisiRecursionMean f A r ζ δ x =
        ∫ y, A (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y) ∂(gaussianReal 0 1).tilted fun y =>
          t * f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)
  | 0, _, _, _, x => by
    have h := isProbabilityMeasure_tilted (μ := gaussianReal 0 1) (f := fun _ => t * f x)
      (integrable_const _)
    simp [parisiRecursionMean_zero]
  | r + 1, ζ, δ, hζ, x => by
    have hE (F : ℝ → ℝ) (g : ℝ → ℝ) : ∫ y, F y ∂(gaussianReal 0 1).tilted g =
        (∫ y, Real.exp (g y) * F y ∂gaussianReal 0 1) / ∫ y, Real.exp (g y) ∂gaussianReal 0 1 := by
      rw [integral_tilted, ← integral_div]
      exact integral_congr_ae (.of_forall fun y => by simp only [smul_eq_mul]; ring)
    have hi (x s : ℝ) := integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO t x s
    have hs : √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) ^ 2 =
        δ 0 ^ 2 + √(∑ p ∈ Finset.range r, δ (p + 1) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_range_succ', add_comm]
    have hζ' (p : ℕ) (hp : p < r) : ζ (p + 1) = t := hζ _ (Nat.succ_lt_succ hp)
    simp only [parisiRecursionMean_succ, hζ 0 r.succ_pos,
      parisiRecursion_of_forall_weight_eq hf hO (r := r) (fun p => δ (p + 1)) hζ',
      parisiRecursionMean_of_forall_weight_eq hf hO hA hC (r := r) (fun p => δ (p + 1)) hζ', hE,
      exp_mul_logMeanExp (hi _ _)]
    have h1 := (integrable_and_integral_comp_add_mul_prod_gaussianReal
      (F := fun y => Real.exp (t * f y)) (by fun_prop) hs (hi x _)).2
    have h2 := (integrable_and_integral_comp_add_mul_prod_gaussianReal
      (F := fun y => Real.exp (t * f y) * A y) (by fun_prop) hs
      ((hi x _).mul_bdd (c := C) (hA.comp (by fun_prop)).aestronglyMeasurable
        (.of_forall fun y => hC _))).2
    rw [← h1, ← h2]
    congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact mul_div_cancel₀ _ (integral_exp_pos (hi _ _)).ne'

/-- **The increment of the second moment for one level with a small variance.** If `|V''| ≤ L` and
`δ 0 ^ 2 * L < 1`, then the variance of `V'` for the tilted Gaussian measure of the level is at most
`δ₀² L² / (1 - δ₀² L)`. -/
theorem parisiRecursionMean_sq_deriv_sub_sq_mem_Icc {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hL : ∀ x, |deriv (deriv V) x| ≤ L) {ζ δ : ℕ → ℝ}
    (hζ : ζ 0 ∈ Set.Icc (0 : ℝ) 1) (hδ : δ 0 ^ 2 * L < 1) (z : ℝ) :
    parisiRecursionMean V (fun x => deriv V x ^ 2) 1 ζ δ z -
        parisiRecursionMean V (deriv V) 1 ζ δ z ^ 2 ∈
      Set.Icc 0 (δ 0 ^ 2 * L ^ 2 / (1 - δ 0 ^ 2 * L)) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hlip := hV'.lipschitzWith_of_abs_deriv_le hL
  obtain ⟨h1, h2⟩ := memLp_and_variance_tilted_gaussianReal_comp_add_mul_le hV hV' hL0
    (fun x => (le_abs_self _).trans (hL x)) hlip hζ hδ z
  rw [Real.coe_toNNReal L hL0] at h2
  simp only [parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero]
  have h := isProbabilityMeasure_tilted_parisiRecursion hV.continuous.measurable
    (hV.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs 0 ζ δ (ζ 0) z (δ 0)
  simp only [parisiRecursion_zero] at h
  have h3 := variance_eq_sub h1
  simp only [Pi.pow_apply] at h3
  rw [← h3]
  exact ⟨variance_nonneg _ _, h2⟩

/-- The averages along two chains with one common weight on all levels and with the same total
variance are equal. -/
theorem parisiRecursionMean_eq_of_sum_sq_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {r r' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {t : ℝ}
    (hζ : ∀ p < r, ζ p = t) (hζ' : ∀ p < r', ζ' p = t)
    (h : ∑ p ∈ Finset.range r, δ p ^ 2 = ∑ p ∈ Finset.range r', δ' p ^ 2) :
    parisiRecursionMean f A r ζ δ = parisiRecursionMean f A r' ζ' δ' := funext fun x => by
  rw [parisiRecursionMean_of_forall_weight_eq hf hO hA hC _ hζ,
    parisiRecursionMean_of_forall_weight_eq hf hO hA hC _ hζ', h]

/-- If the variance of the derivative at the level `p + 1` for the tilted Gaussian measure of the
level `p` is at most `c` for every starting point, then the second moments of the derivatives at
these two levels differ by at most `c`. -/
theorem parisiDerivSecondMoment_succ_sub_le_of_forall_mem_Icc (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) {r p : ℕ} (hp : p < r) (ζ δ : ℕ → ℝ) {c : ℝ}
    (h : ∀ z, parisiRecursionMean
        (parisiRecursion f (r - (p + 1)) (fun q => ζ (p + 1 + q)) fun q => δ (p + 1 + q))
        (fun z => deriv (parisiRecursion f (r - (p + 1)) (fun q => ζ (p + 1 + q))
          fun q => δ (p + 1 + q)) z ^ 2) 1 (fun q => ζ (p + q)) (fun q => δ (p + q)) z -
      parisiRecursionMean
        (parisiRecursion f (r - (p + 1)) (fun q => ζ (p + 1 + q)) fun q => δ (p + 1 + q))
        (deriv (parisiRecursion f (r - (p + 1)) (fun q => ζ (p + 1 + q))
          fun q => δ (p + 1 + q))) 1 (fun q => ζ (p + q)) (fun q => δ (p + q)) z ^ 2 ∈
      Set.Icc 0 c) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ (p + 1) x - parisiDerivSecondMoment f r ζ δ p x ≤ c := by
  have hm := measurable_parisiRecursion hf.continuous.measurable (r - (p + 1))
    (fun q => ζ (p + 1 + q)) fun q => δ (p + 1 + q)
  have hC := fun z => (abs_of_nonneg (h z).1).trans_le (h z).2
  rw [parisiDerivSecondMoment_succ_sub_eq hf hD hp ζ δ
    ((measurable_parisiRecursionMean hm ((measurable_deriv _).pow_const 2) _ _ _).sub
      ((measurable_parisiRecursionMean hm (measurable_deriv _) _ _ _).pow_const 2))
    hC (c := 1) (fun z => (one_mul _).symm), one_mul]
  exact (le_abs_self _).trans (abs_parisiRecursionMean_le _ hC _ _ _ _)

/-- The increments of the second moments for a chain with one common weight `t` and one common
standard deviation `e`, if `e ^ 2 * L < 1`. -/
private theorem parisiDerivSecondMoment_succ_sub_le_of_common_weight {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hD₂ : ∀ x, |deriv (deriv V) x| ≤ D₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {e : ℝ} {n j : ℕ} (hL : ∀ u, u ^ 2 ≤ n * e ^ 2 → ∀ x,
      |deriv (deriv (parisiRecursion V 1 (fun _ => t) fun _ => u)) x| ≤ L)
    (he : e ^ 2 * L < 1) (hj : j < n) (z : ℝ) :
    parisiDerivSecondMoment V n (fun _ => t) (fun _ => e) (j + 1) z -
        parisiDerivSecondMoment V n (fun _ => t) (fun _ => e) j z ≤
      e ^ 2 * L ^ 2 / (1 - e ^ 2 * L) := by
  obtain ⟨e1, e2, e3, -⟩ := parisiRecursion_derivative_bounds hV hD hV' hD₂ (n - (j + 1))
    (fun _ => t) fun _ => e
  have h2 (x : ℝ) : |deriv (deriv (parisiRecursion V (n - (j + 1)) (fun _ => t) fun _ => e)) x| ≤
      L := by
    rw [parisiRecursion_eq_of_sum_sq_eq (r' := 1) (ζ' := fun _ => t) (t := t)
      (δ' := fun _ => √(∑ p ∈ Finset.range (n - (j + 1)), e ^ 2)) hV.continuous.measurable
      (hV.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [Finset.sum_range_one, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)])]
    refine hL _ ?_ x
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (sq_nonneg e)
  have h3 := parisiRecursionMean_sq_deriv_sub_sq_mem_Icc e1 e2 e3 h2 (ζ := fun _ => t)
    (δ := fun _ => e) ht he
  exact parisiDerivSecondMoment_succ_sub_le_of_forall_mem_Icc hV hD hj (fun _ => t) (fun _ => e)
    h3 z

/-- The increment of the second moment for one level, by a subdivision of the level into `n`
levels with the same weight. The second derivative is bounded by `L` for all standard deviations of
the level whose square is at most `s ^ 2`. -/
private theorem parisiRecursionMean_sq_deriv_sub_sq_le_mul {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hD₂ : ∀ x, |deriv (deriv V) x| ≤ D₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} {s e : ℝ} (hL : ∀ u, u ^ 2 ≤ s ^ 2 → ∀ x,
      |deriv (deriv (parisiRecursion V 1 (fun _ => t) fun _ => u)) x| ≤ L)
    (hs : s ^ 2 = n * e ^ 2) (he : e ^ 2 * L < 1) (z : ℝ) :
    parisiRecursionMean V (fun x => deriv V x ^ 2) 1 (fun _ => t) (fun _ => s) z -
        parisiRecursionMean V (deriv V) 1 (fun _ => t) (fun _ => s) z ^ 2 ≤
      n * (e ^ 2 * L ^ 2 / (1 - e ^ 2 * L)) := by
  have hm := hV.continuous.measurable
  have hO := (hV.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hsum : ∑ p ∈ Finset.range 1, (fun _ : ℕ => s) p ^ 2 =
      ∑ p ∈ Finset.range n, (fun _ : ℕ => e) p ^ 2 := by simp [hs]
  have hsq (x : ℝ) : |deriv V x ^ 2| ≤ D ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  have h0 : parisiDerivSecondMoment V n (fun _ => t) (fun _ => e) 0 z =
      parisiRecursionMean V (deriv V) 1 (fun _ => t) (fun _ => s) z ^ 2 := by
    rw [parisiRecursionMean_eq_of_sum_sq_eq hm hO (measurable_deriv _) hD
      (fun _ _ => rfl) (fun _ _ => rfl) hsum]
    simp only [parisiDerivSecondMoment_def, parisiRecursionMean_zero, Nat.sub_zero,
      (deriv_parisiRecursion hV hD _ _ _).2.2]
  have h1 : parisiDerivSecondMoment V n (fun _ => t) (fun _ => e) n z =
      parisiRecursionMean V (fun x => deriv V x ^ 2) 1 (fun _ => t) (fun _ => s) z := by
    rw [parisiRecursionMean_eq_of_sum_sq_eq hm hO ((measurable_deriv _).pow_const 2) hsq
      (fun _ _ => rfl) (fun _ _ => rfl) hsum, parisiDerivSecondMoment_def, Nat.sub_self,
      parisiRecursion_zero]
  rw [← h0, ← h1, ← Finset.sum_range_sub (fun j =>
    parisiDerivSecondMoment V n (fun _ => t) (fun _ => e) j z)]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
    parisiDerivSecondMoment_succ_sub_le_of_common_weight hV hD hV' hD₂ ht (hs ▸ hL) he
      (Finset.mem_range.1 hj) z).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])

/-- **The variance of the derivative for one level.** If the functions after one level with the
weight `t` have a second derivative bounded by `L`, for all standard deviations `u` of this level
with `u ^ 2 ≤ s ^ 2`, then the variance of `V'` for the tilted Gaussian measure is at most `s² L²`.
-/
theorem parisiRecursionMean_sq_deriv_sub_sq_mem_Icc_of_forall {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hD : ∀ x, |deriv V x| ≤ D) (hV' : Differentiable ℝ (deriv V))
    (hD₂ : ∀ x, |deriv (deriv V) x| ≤ D₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hL : ∀ u, u ^ 2 ≤ s ^ 2 → ∀ x,
      |deriv (deriv (parisiRecursion V 1 (fun _ => t) fun _ => u)) x| ≤ L) (z : ℝ) :
    parisiRecursionMean V (fun x => deriv V x ^ 2) 1 (fun _ => t) (fun _ => s) z -
        parisiRecursionMean V (deriv V) 1 (fun _ => t) (fun _ => s) z ^ 2 ∈
      Set.Icc 0 (s ^ 2 * L ^ 2) := by
  refine ⟨sub_nonneg.2 (sq_parisiRecursionMean_le hV.continuous.measurable
    (hV.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs (measurable_deriv _) hD _ _ _ _), ?_⟩
  have h0 : Tendsto (fun n : ℕ => s ^ 2 / n * L) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (s ^ 2)).mul_const L
  have h1 : Tendsto (fun n : ℕ => s ^ 2 * L ^ 2 / (1 - s ^ 2 / n * L)) atTop
      (𝓝 (s ^ 2 * L ^ 2)) := by
    have h : Tendsto (fun n : ℕ => s ^ 2 * L ^ 2 / (1 - s ^ 2 / n * L)) atTop
      (𝓝 (s ^ 2 * L ^ 2 / (1 - 0))) := tendsto_const_nhds.div (h0.const_sub 1) (by norm_num)
    rwa [sub_zero, div_one] at h
  refine ge_of_tendsto h1 ?_
  filter_upwards [h0.eventually_lt_const one_pos, eventually_ne_atTop 0] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have he : √(s ^ 2 / n) ^ 2 = s ^ 2 / n := Real.sq_sqrt (by positivity)
  refine (parisiRecursionMean_sq_deriv_sub_sq_le_mul hV hD hV' hD₂ ht hL (e := √(s ^ 2 / n))
    (by rw [he, mul_div_cancel₀ _ hn']) (by rwa [he]) z).trans_eq ?_
  rw [he, ← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hn']

/-- **The increments of the second moments of the derivative.** Let `L` bound the second derivative
of every function of the recursion with terminal function `f`, weights in `[0, 1]` and a total
variance of at most `T`. For a recursion with a total variance of at most `T`, the second moments of
the derivatives at two consecutive levels differ by at most `L²` times the variance of the level. -/
theorem parisiDerivSecondMoment_succ_sub_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      ∑ p ∈ Finset.range r, δ p ^ 2 ≤ T → ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    {r p : ℕ} (hp : p < r) {ζ δ : ℕ → ℝ} (hζ : ∀ q < r, ζ q ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∑ p ∈ Finset.range r, δ p ^ 2 ≤ T) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ (p + 1) x - parisiDerivSecondMoment f r ζ δ p x ≤
      δ p ^ 2 * L ^ 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - (p + 1))
    (fun q => ζ (p + 1 + q)) fun q => δ (p + 1 + q)
  have hQ := parisiRecursionMean_sq_deriv_sub_sq_mem_Icc_of_forall e1 e2 e3 e4 (hζ p hp)
    (s := δ p) (fun s hs x => by
      have h := hL (1 + (r - (p + 1))) (fun q => ζ (p + q))
        (fun q => if q = 0 then s else δ (p + q)) (fun q hq => hζ _ (by omega)) (by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hp
          refine le_trans ?_ hT
          rw [show p + m + 1 = p + (m + 1) by omega, show 1 + (p + (m + 1) - (p + 1)) = m + 1 by
            omega]
          rw [Finset.sum_range_succ', Finset.sum_range_add, Finset.sum_range_succ' _ m]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, add_zero]
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range p) => sq_nonneg (δ j)]) x
      rw [parisiRecursion_add_levels] at h
      simp only [add_eq_zero, one_ne_zero, false_and, ite_false, ← add_assoc] at h
      rwa [parisiRecursion_congr _ (ζ' := fun _ => ζ p) (δ' := fun _ => s)
        (fun q hq => by simp [Nat.lt_one_iff.1 hq])
        (fun q hq => by simp [Nat.lt_one_iff.1 hq])] at h)
  refine parisiDerivSecondMoment_succ_sub_le_of_forall_mem_Icc hf hD hp ζ δ (fun z => ?_) x
  have h1 : ∀ q < 1, ζ (p + q) = ζ p := fun q hq => by rw [Nat.lt_one_iff.1 hq, add_zero]
  have h2 : ∀ q < 1, δ (p + q) = δ p := fun q hq => by rw [Nat.lt_one_iff.1 hq, add_zero]
  rw [parisiRecursionMean_congr _ _ h1 h2, parisiRecursionMean_congr _ _ h1 h2]
  exact hQ z

end SpinGlasses
