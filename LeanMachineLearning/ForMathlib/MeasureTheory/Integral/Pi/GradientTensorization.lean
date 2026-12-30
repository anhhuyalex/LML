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

namespace MeasureTheory

universe u v

variable {ι : Type u} [DecidableEq ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} {α : ℝ≥0∞ → ℝ≥0∞} {b : ℝ≥0∞}
  {N : ∀ i, (X i → ℝ≥0∞) → X i → ℝ≥0∞} {f : (∀ i, X i) → ℝ≥0∞}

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
    (h1 : ∀ i (g : X i → ℝ≥0∞), Measurable g → (∀ y, g y ≤ b) →
      α (∫⁻ y, g y ∂μ i) ≤ ∫⁻ y, (α (g y) ^ p + N i g y ^ p) ^ (1 / p) ∂μ i)
    (hN : ∀ i {Ω : Type (max u v)} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (F : Ω → X i → ℝ≥0∞), Measurable (uncurry F) → (∀ ω y, F ω y ≤ b) → ∀ y,
      N i (fun y => ∫⁻ ω, F ω y ∂ν) y ≤ ∫⁻ ω, N i (F ω) y ∂ν)
    (hf : Measurable f) (hfb : ∀ x, f x ≤ b)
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
    have hb (x : ∀ i, X i) : (∫⋯∫⁻_s, f ∂μ) x ≤ b :=
      (lintegral_mono fun z => hfb _).trans_eq (by simp)
    refine (h1 i _ ((hf.lmarginal μ).comp (measurable_update x)) fun y => hb _).trans
      (lintegral_mono fun y => ?_)
    have hupd (y' : X i) (z : ∀ j : s, X j) : updateFinset (update x i y') s z =
        update (updateFinset (update x i y) s z) i y' := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [updateFinset, hi]
      · simp [updateFinset, hj]
    have hBi : N i (fun y => (∫⋯∫⁻_s, f ∂μ) (update x i y)) y ≤
        (∫⋯∫⁻_s, fun x => N i (fun y => f (update x i y)) (x i) ∂μ) (update x i y) := by
      have h : (fun y' => (∫⋯∫⁻_s, f ∂μ) (update x i y')) = fun y' =>
          ∫⁻ z, f (update (updateFinset (update x i y) s z) i y') ∂Measure.pi fun j : s => μ j :=
        funext fun y' => lintegral_congr fun z => congrArg f (hupd y' z)
      rw [h]
      refine (hN i _ (fun z y' => f (update (updateFinset (update x i y) s z) i y'))
        ?_ (fun z y' => hfb _) y).trans_eq (lintegral_congr fun z => ?_)
      · exact hf.comp (measurable_update'.comp
          ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd))
      · simp [updateFinset, hi]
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
Let `N i g` be the length of a gradient of a function `g` of the coordinate `i`. Assume that the
gradient of an average is at most the average of the gradients. If
`α (∫ g) ≤ ∫ (α g ^ p + N i g ^ p) ^ (1 / p)` for all functions `g ≤ b` of one coordinate, then
`α (∫ f) ≤ ∫ (α f ^ p + ∑ i, N i f ^ p) ^ (1 / p)` for all functions `f ≤ b` of independent
coordinates. The book has `p = 2` and `b = 1`. -/
theorem apply_lintegral_pi_le [Fintype ι] (hp : 1 ≤ p) (hα : Measurable α)
    (h1 : ∀ i (g : X i → ℝ≥0∞), Measurable g → (∀ y, g y ≤ b) →
      α (∫⁻ y, g y ∂μ i) ≤ ∫⁻ y, (α (g y) ^ p + N i g y ^ p) ^ (1 / p) ∂μ i)
    (hN : ∀ i {Ω : Type (max u v)} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (F : Ω → X i → ℝ≥0∞), Measurable (uncurry F) → (∀ ω y, F ω y ≤ b) → ∀ y,
      N i (fun y => ∫⁻ ω, F ω y ∂ν) y ≤ ∫⁻ ω, N i (F ω) y ∂ν)
    (hf : Measurable f) (hfb : ∀ x, f x ≤ b)
    (hNf : ∀ i, Measurable fun x => N i (fun y => f (update x i y)) (x i)) :
    α (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x,
      (α (f x) ^ p + ∑ i, N i (fun y => f (update x i y)) (x i) ^ p) ^ (1 / p) ∂Measure.pi μ := by
  have x : ∀ i, X i := fun i => (μ i).nonempty_of_neZero.some
  simpa only [lmarginal_univ] using apply_lmarginal_le hp hα h1 hN hf hfb hNf univ x

end MeasureTheory
