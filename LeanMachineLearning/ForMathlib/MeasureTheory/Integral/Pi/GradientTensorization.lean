/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Tensorization of an inequality with a gradient

Let `α` be a function of one variable and suppose that `α (E g) ≤ E √(α (g) ^ 2 + |∇ g| ^ 2)` for
the functions `g` of one random variable. Then the same inequality holds for the functions of
finitely many independent variables, with the Euclidean length of the gradient. The proof averages
one coordinate at a time and uses Minkowski's inequality. This is the induction in the proofs of
Bobkov's inequality on the cube and of the inequality of Tillich and Zémor.

The statement is for `ℝ≥0∞`-valued functions and lower Lebesgue integrals, for an arbitrary length
of the gradient and for the `ℓᵖ` norm with `1 ≤ p` instead of the Euclidean norm.

## Main results

* `MeasureTheory.apply_lmarginal_le`: the average over some of the coordinates.
* `MeasureTheory.apply_lintegral_pi_le`: the average over all coordinates.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 10.6.
-/

public section

open Function Finset
open scoped ENNReal

/-- The Euclidean norm of real numbers, computed with extended nonnegative numbers. -/
theorem ENNReal.rpow_two_add_sum_enorm_rpow_two {ι : Type*} {s : ℝ} (hs : 0 ≤ s) (T : Finset ι)
    (t : ι → ℝ) :
    (ENNReal.ofReal s ^ (2 : ℝ) + ∑ i ∈ T, ‖t i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal √(s ^ 2 + ∑ i ∈ T, t i ^ 2) := by
  have h (i : ι) : ‖t i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t i ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  have h2 : ENNReal.ofReal s ^ (2 : ℝ) + ∑ i ∈ T, ENNReal.ofReal (t i ^ 2) =
      ENNReal.ofReal (s ^ 2 + ∑ i ∈ T, t i ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
      ENNReal.ofReal_rpow_of_nonneg hs zero_le_two, Real.rpow_two,
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [h]
  have h0 : 0 ≤ s ^ 2 + ∑ i ∈ T, t i ^ 2 :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
  rw [h2, ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), Real.sqrt_eq_rpow]

namespace MeasureTheory

universe u v

variable {ι : Type u} [DecidableEq ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} {α : ℝ≥0∞ → ℝ≥0∞}
  {P : ∀ i, (X i → ℝ≥0∞) → Prop} {N : ∀ i, (X i → ℝ≥0∞) → X i → ℝ≥0∞} {f : (∀ i, X i) → ℝ≥0∞}

/-- Minkowski's inequality for the `ℓᵖ` norm of a pair of lower integrals. -/
private lemma lintegral_rpow_add_rpow_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {u v : Ω → ℝ≥0∞} (hu : AEMeasurable u ν) (hv : AEMeasurable v ν) (hp : 1 ≤ p) :
    ((∫⁻ ω, u ω ∂ν) ^ p + (∫⁻ ω, v ω ∂ν) ^ p) ^ (1 / p) ≤
      ∫⁻ ω, (u ω ^ p + v ω ^ p) ^ (1 / p) ∂ν := by
  simpa using TauCeti.sum_Lp_lintegral_le (μ := ν) univ (f := fun j : Bool => cond j u v)
    (fun j _ => by cases j <;> assumption) hp

/-- **Tensorization of an inequality with a gradient**, for the average over the coordinates in
`s`. See `MeasureTheory.apply_lintegral_pi_le` for the average over all coordinates. -/
theorem apply_lmarginal_le (hp : 1 ≤ p) (hα : Measurable α)
    (h1 : ∀ i (g : X i → ℝ≥0∞), Measurable g → P i g →
      α (∫⁻ y, g y ∂μ i) ≤ ∫⁻ y, (α (g y) ^ p + N i g y ^ p) ^ (1 / p) ∂μ i)
    (hN : ∀ i {Ω : Type (max u v)} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (F : Ω → X i → ℝ≥0∞), Measurable (uncurry F) → (∀ ω, P i (F ω)) →
      P i (fun y => ∫⁻ ω, F ω y ∂ν) ∧
        ∀ y, N i (fun y => ∫⁻ ω, F ω y ∂ν) y ≤ ∫⁻ ω, N i (F ω) y ∂ν)
    (hf : Measurable f) (hP : ∀ i x, P i fun y => f (update x i y))
    (hNf : ∀ i, Measurable fun x => N i (fun y => f (update x i y)) (x i))
    (s : Finset ι) (x : ∀ i, X i) :
    α ((∫⋯∫⁻_s, f ∂μ) x) ≤ (∫⋯∫⁻_s, fun x =>
      (α (f x) ^ p + ∑ i ∈ s, N i (fun y => f (update x i y)) (x i) ^ p) ^ (1 / p) ∂μ) x := by
  have hp0 : p ≠ 0 := by positivity
  induction s using Finset.induction_on generalizing x with
  | empty => simp [← ENNReal.rpow_mul, hp0]
  | insert i s hi ih =>
    have hA (s : Finset ι) : Measurable fun x =>
        (α (f x) ^ p + ∑ i ∈ s, N i (fun y => f (update x i y)) (x i) ^ p) ^ (1 / p) :=
      (((hα.comp hf).pow_const p).add
        (Finset.measurable_fun_sum s fun i _ => (hNf i).pow_const p)).pow_const _
    rw [lmarginal_insert _ hf hi, lmarginal_insert _ (hA _) hi]
    have hupd (y y' : X i) (z : ∀ j : s, X j) : updateFinset (update x i y') s z =
        update (updateFinset (update x i y) s z) i y' := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [updateFinset, hi]
      · simp [updateFinset, hj]
    have h (y : X i) : (fun y' => (∫⋯∫⁻_s, f ∂μ) (update x i y')) = fun y' =>
        ∫⁻ z, f (update (updateFinset (update x i y) s z) i y') ∂Measure.pi fun j : s => μ j :=
      funext fun y' => lintegral_congr fun z => congrArg f (hupd y y' z)
    have hNi (y : X i) := hN i (Measure.pi fun j : s => μ j)
      (fun z y' => f (update (updateFinset (update x i y) s z) i y'))
      (hf.comp (measurable_update'.comp
        ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd))) fun z => hP i _
    have hPi : P i fun y' => (∫⋯∫⁻_s, f ∂μ) (update x i y') := by
      rw [h (x i)]
      exact (hNi _).1
    refine (h1 i _ ((hf.lmarginal μ).comp (measurable_update x)) hPi).trans
      (lintegral_mono fun y => ?_)
    have hBi : N i (fun y => (∫⋯∫⁻_s, f ∂μ) (update x i y)) y ≤
        (∫⋯∫⁻_s, fun x => N i (fun y => f (update x i y)) (x i) ∂μ) (update x i y) := by
      rw [h y]
      exact ((hNi y).2 y).trans_eq (lintegral_congr fun z => by simp [updateFinset, hi])
    refine (ENNReal.rpow_le_rpow (add_le_add (ENNReal.rpow_le_rpow (ih _) (by positivity))
      (ENNReal.rpow_le_rpow hBi (by positivity))) (by positivity)).trans ?_
    refine (lintegral_rpow_add_rpow_le ((hA s).comp measurable_updateFinset).aemeasurable
      ((hNf i).comp measurable_updateFinset).aemeasurable hp).trans_eq ?_
    refine lintegral_congr fun z => ?_
    simp only [comp_apply]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0, ENNReal.rpow_one, sum_insert hi]
    congr 1
    ring

/-- **Tensorization of an inequality with a gradient** (Boucheron, Lugosi and Massart, Lemma 10.6).
Let `P i` be a class of functions of the coordinate `i`, and let `N i g` be the length of a gradient
of a function `g` of this class. Assume that averages of functions of the class are in the class,
and that the gradient of an average is at most the average of the gradients. If
`α (∫ g) ≤ ∫ (α g ^ p + N i g ^ p) ^ (1 / p)` for all functions `g` of one coordinate in the class,
then `α (∫ f) ≤ ∫ (α f ^ p + ∑ i, N i f ^ p) ^ (1 / p)` for all functions `f` of independent
coordinates that are in the class as functions of each coordinate. The book has `p = 2` and the
class of all functions on two points with values in `[0, 1]`. -/
theorem apply_lintegral_pi_le [Fintype ι] (hp : 1 ≤ p) (hα : Measurable α)
    (h1 : ∀ i (g : X i → ℝ≥0∞), Measurable g → P i g →
      α (∫⁻ y, g y ∂μ i) ≤ ∫⁻ y, (α (g y) ^ p + N i g y ^ p) ^ (1 / p) ∂μ i)
    (hN : ∀ i {Ω : Type (max u v)} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (F : Ω → X i → ℝ≥0∞), Measurable (uncurry F) → (∀ ω, P i (F ω)) →
      P i (fun y => ∫⁻ ω, F ω y ∂ν) ∧
        ∀ y, N i (fun y => ∫⁻ ω, F ω y ∂ν) y ≤ ∫⁻ ω, N i (F ω) y ∂ν)
    (hf : Measurable f) (hP : ∀ i x, P i fun y => f (update x i y))
    (hNf : ∀ i, Measurable fun x => N i (fun y => f (update x i y)) (x i)) :
    α (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x,
      (α (f x) ^ p + ∑ i, N i (fun y => f (update x i y)) (x i) ^ p) ^ (1 / p) ∂Measure.pi μ := by
  have x : ∀ i, X i := fun i => (μ i).nonempty_of_neZero.some
  simpa only [lmarginal_univ] using apply_lmarginal_le hp hα h1 hN hf hP hNf univ x

end MeasureTheory
