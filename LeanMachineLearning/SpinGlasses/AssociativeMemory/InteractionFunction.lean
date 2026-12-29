/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SymmetricTruncatedSum
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Associative memories with an interaction function

Krotov and Hopfield replace the quadratic energy of the Hopfield model by a function `F`. The
patterns are the rows `ξ μ`, `μ ∈ κ`, of an array with sites `ι`. The neuron `i` of a configuration
`σ` takes the sign of the field
`∑ μ, (F (h μ + ξ μ i) - F (h μ - ξ μ i))` with `h μ = ∑ j ≠ i, ξ μ j σ j`.

This file bounds the probability that the update makes an error, for *every* measurable `F`. The
patterns have independent uniform signs, and the start is a pattern `ξ ν` in which some signs are
reversed. The term `μ = ν` is the signal. The other terms are the noise. Each of them is odd in
`ξ μ i`, so it is symmetric, and Bernstein's inequality with truncation applies
(`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_symmetric`). The exponential and the
polynomial interaction are treated in `ExponentialInteraction.lean` and
`PolynomialInteraction.lean`.

## Main definitions

* `SpinGlasses.interactionField`: the field that determines the update of a neuron.

## Main results

* `SpinGlasses.measureReal_pi_sum_interaction_ge_le`: the bound on the noise, for independent
  patterns whose laws are invariant under a change of sign of the coordinate `i`.
* `SpinGlasses.measureReal_exists_mul_interactionField_nonpos_le`: the probability that some neuron
  in a given set of pairs (pattern, site) is updated wrongly.

## References

* D. Krotov and J. J. Hopfield, *Dense associative memory for pattern recognition*, NeurIPS 2016.
* M. Demircigil, J. Heusel, M. Löwe, S. Upgang and F. Vermet, *On a model of associative memory
  with huge storage capacity*, J. Stat. Phys. 168 (2017), 288–299.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function TauCeti.Probability

namespace SpinGlasses

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The field at the site `i` of the associative memory with patterns `ξ μ` and interaction
function `F`: the sum over the patterns of `F (h + ξ μ i) - F (h - ξ μ i)`, where `h` is the overlap
of `ξ μ` and `σ` without the site `i`. The updated neuron is the sign of the field. -/
def interactionField (F : ℝ → ℝ) (ξ : κ → ι → ℝ) (σ : ι → ℝ) (i : ι) : ℝ :=
  ∑ μ, (F (∑ j ∈ univ.erase i, ξ μ j * σ j + ξ μ i) - F (∑ j ∈ univ.erase i, ξ μ j * σ j - ξ μ i))

theorem interactionField_def (F : ℝ → ℝ) (ξ : κ → ι → ℝ) (σ : ι → ℝ) (i : ι) :
    interactionField F ξ σ i = ∑ μ, (F (∑ j ∈ univ.erase i, ξ μ j * σ j + ξ μ i) -
      F (∑ j ∈ univ.erase i, ξ μ j * σ j - ξ μ i)) := rfl

/-- For `F x = x ^ 2` the field is four times the field of the Hopfield model without
self-interaction. -/
theorem interactionField_sq (ξ : κ → ι → ℝ) (σ : ι → ℝ) (i : ι) :
    interactionField (· ^ 2) ξ σ i = 4 * ∑ μ, ξ μ i * ∑ j ∈ univ.erase i, ξ μ j * σ j := by
  rw [interactionField_def, mul_sum]
  exact sum_congr rfl fun μ _ => by ring

/-- For a sign `a`, the odd difference `F (h + a) - F (h - a)` is `a (F (h + 1) - F (h - 1))`. -/
theorem sub_eq_mul_of_eq_one_or_eq_neg_one (F : ℝ → ℝ) (h : ℝ) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    F (h + a) - F (h - a) = a * (F (h + 1) - F (h - 1)) := by
  rcases ha with rfl | rfl
  · ring
  · rw [sub_neg_eq_add, ← sub_eq_add_neg]
    ring

/-- **The noise of an associative memory.** Let the patterns be independent, and let the law of each
pattern be invariant under a change of the sign of the coordinate `i`. Then the contribution of the
patterns in `s` to the field at `i`, times a sign `a`, satisfies Bernstein's inequality with a
truncation at the level `B`. -/
theorem measureReal_pi_sum_interaction_ge_le {F : ℝ → ℝ} (hF : Measurable F)
    (Q : κ → Measure (ι → ℝ)) [∀ μ, IsProbabilityMeasure (Q μ)] {i : ι}
    (hQ : ∀ μ, MeasurePreserving (fun x : ι → ℝ => update x i (-x i)) (Q μ) (Q μ)) (σ : ι → ℝ)
    {a : ℝ} (ha : a = 1 ∨ a = -1) (s : Finset κ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    (Measure.pi Q).real {ξ | ε ≤ ∑ μ ∈ s, a * (F (∑ j ∈ univ.erase i, ξ μ j * σ j + ξ μ i) -
        F (∑ j ∈ univ.erase i, ξ μ j * σ j - ξ μ i))} ≤
      ∑ μ ∈ s, (Q μ).real {x | B < |F (∑ j ∈ univ.erase i, x j * σ j + x i) -
        F (∑ j ∈ univ.erase i, x j * σ j - x i)|} +
      Real.exp (-ε ^ 2 / (2 * (∑ μ ∈ s, ∫ x, {y : ℝ | |y| ≤ B}.indicator (· ^ 2)
        (F (∑ j ∈ univ.erase i, x j * σ j + x i) - F (∑ j ∈ univ.erase i, x j * σ j - x i)) ∂Q μ +
          B * ε / 3))) := by
  set D : (ι → ℝ) → ℝ := fun x => F (∑ j ∈ univ.erase i, x j * σ j + x i) -
    F (∑ j ∈ univ.erase i, x j * σ j - x i) with hD
  have hDm : Measurable D := by fun_prop
  have hodd (x : ι → ℝ) : D (update x i (-x i)) = -D x := by
    have h : ∑ j ∈ univ.erase i, update x i (-x i) j * σ j = ∑ j ∈ univ.erase i, x j * σ j :=
      sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    simp only [hD, h, update_self, sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]
  have hsymm (μ : κ) : IdentDistrib (fun ξ : κ → ι → ℝ => a * D (ξ μ)) (fun ξ => -(a * D (ξ μ)))
      (Measure.pi Q) (Measure.pi Q) := by
    have h1 : IdentDistrib (fun x => D x) (fun x => -D x) (Q μ) (Q μ) := by
      refine ⟨hDm.aemeasurable, hDm.neg.aemeasurable, ?_⟩
      conv_lhs => rw [← (hQ μ).map_eq, Measure.map_map hDm (hQ μ).measurable]
      simp only [Function.comp_def, hodd]
    have h2 : IdentDistrib (fun ξ : κ → ι → ℝ => ξ μ) id (Measure.pi Q) (Q μ) :=
      ⟨(measurable_pi_apply μ).aemeasurable, aemeasurable_id, by
        rw [Measure.map_id]; exact (measurePreserving_eval Q μ).map_eq⟩
    have h3 := (h2.comp (u := fun x => a * D x) (by fun_prop)).trans
      ((h1.comp (measurable_const_mul a)).trans
        (h2.comp (u := fun x => a * -D x) (by fun_prop)).symm)
    simpa only [Function.comp_def, id_eq, mul_neg] using h3
  have h := (iIndepFun_pi (μ := Q) (X := fun _ x => a * D x)
    fun _ => (hDm.const_mul a).aemeasurable).measureReal_sum_ge_le_of_symmetric
      (s := s) (fun μ _ => hsymm μ) hB hε
  have ha' : |a| = 1 := by rcases ha with rfl | rfl <;> simp
  have hind (y : ℝ) : {y : ℝ | |y| ≤ B}.indicator (· ^ 2) (a * y) =
      {y : ℝ | |y| ≤ B}.indicator (· ^ 2) y := by
    simp only [Set.indicator, Set.mem_ofPred_eq, abs_mul, ha', one_mul, mul_pow, ← sq_abs a,
      one_pow]
  refine h.trans_eq ?_
  simp only [abs_mul, ha', one_mul, hind]
  congr 1
  · refine sum_congr rfl fun μ _ => ?_
    exact (measurePreserving_eval Q μ).measureReal_preimage
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hDm)).nullMeasurableSet
  · congr 5
    funext μ
    exact integral_comp_eval (μ := Q) (i := μ)
      (f := fun x => {y : ℝ | |y| ≤ B}.indicator (· ^ 2) (D x))
      (((measurable_id.pow_const 2).indicator
        (measurableSet_le (by fun_prop) measurable_const)).comp hDm).aestronglyMeasurable

/-- The law of the contribution of one sign pattern to the field, up to its sign, does not depend on
the configuration: it is the law of `F (S + 1) - F (S - 1)` for a sum `S` of independent signs. -/
private theorem integral_even_comp_interaction {F : ℝ → ℝ} (hF : Measurable F) {σ : ι → ℝ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (i : ι) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (heven : ∀ y,
    Φ (-y) = Φ y) :
    ∫ x, Φ (F (∑ j ∈ univ.erase i, x j * σ j + x i) - F (∑ j ∈ univ.erase i, x j * σ j - x i))
        ∂(Measure.pi fun _ : ι => rademacherMeasure) =
      ∫ x, Φ (F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1))
        ∂(Measure.pi fun _ : ι => rademacherMeasure) := by
  have h := measurePreserving_mul_pi_rademacherMeasure hσ
  have hm : Measurable fun x : ι → ℝ =>
      Φ (F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1)) := by fun_prop
  conv_rhs => rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with x hx
  rw [sub_eq_mul_of_eq_one_or_eq_neg_one F _ (hx i)]
  rcases hx i with h | h <;> simp only [h, one_mul, neg_one_mul, heven]

/-- The tail of the contribution of one sign pattern to the field does not depend on the
configuration. -/
private theorem measureReal_abs_interaction_gt {F : ℝ → ℝ} (hF : Measurable F) {σ : ι → ℝ}
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (i : ι) (B : ℝ) :
    (Measure.pi fun _ : ι => rademacherMeasure).real {x | B <
        |F (∑ j ∈ univ.erase i, x j * σ j + x i) - F (∑ j ∈ univ.erase i, x j * σ j - x i)|} =
      (Measure.pi fun _ : ι => rademacherMeasure).real {x | B <
        |F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1)|} := by
  have hS : MeasurableSet {y : ℝ | B < |y|} := measurableSet_lt measurable_const (by fun_prop)
  have h := integral_even_comp_interaction hF hσ i (Φ := {y : ℝ | B < |y|}.indicator 1)
    (measurable_one.indicator hS) fun y => by simp [Set.indicator]
  have e (f : (ι → ℝ) → ℝ) : (fun x => {y : ℝ | B < |y|}.indicator (1 : ℝ → ℝ) (f x)) =
      {x | B < |f x|}.indicator 1 := rfl
  rwa [e, e, integral_indicator_one (measurableSet_lt measurable_const (by fun_prop)),
    integral_indicator_one (measurableSet_lt measurable_const (by fun_prop))] at h

/-- If the neuron `i` is updated to a wrong value, then the noise of the patterns different from
`ν` is at least the signal. -/
private theorem le_sum_interaction_of_mul_interactionField_nonpos [DecidableEq κ] {F : ℝ → ℝ}
    {d x : ι → ℝ} (hx : ∀ j, x j = 1 ∨ x j = -1) (ν : κ) (i : ι) {s : ℝ}
    (hs : s ≤ F (∑ j ∈ univ.erase i, d j + 1) - F (∑ j ∈ univ.erase i, d j - 1)) {ξ : κ → ι → ℝ}
    (hξ : update ξ ν x ν i *
      interactionField F (update ξ ν x) (fun j => d j * update ξ ν x ν j) i ≤ 0) :
    s ≤ ∑ μ ∈ univ.erase ν, -x i * (F (∑ j ∈ univ.erase i, ξ μ j * (d j * x j) + ξ μ i) -
      F (∑ j ∈ univ.erase i, ξ μ j * (d j * x j) - ξ μ i)) := by
  have hsq (j : ι) : x j * x j = 1 := by rcases hx j with h | h <;> simp [h]
  simp only [update_self, interactionField_def, ← add_sum_erase univ _ (mem_univ ν),
    mul_add] at hξ
  have h2 : ∑ μ ∈ univ.erase ν, (F (∑ j ∈ univ.erase i, update ξ ν x μ j * (d j * x j) +
      update ξ ν x μ i) - F (∑ j ∈ univ.erase i, update ξ ν x μ j * (d j * x j) -
        update ξ ν x μ i)) = ∑ μ ∈ univ.erase ν, (F (∑ j ∈ univ.erase i, ξ μ j * (d j * x j) +
      ξ μ i) - F (∑ j ∈ univ.erase i, ξ μ j * (d j * x j) - ξ μ i)) :=
    sum_congr rfl fun μ hμ => by rw [update_of_ne (ne_of_mem_erase hμ)]
  have h1 : ∑ j ∈ univ.erase i, x j * (d j * x j) = ∑ j ∈ univ.erase i, d j :=
    sum_congr rfl fun j _ => by rw [mul_left_comm, hsq, mul_one]
  have h3 (a : ℝ) : x i * (x i * a) = a := by rw [← mul_assoc, hsq, one_mul]
  rw [h1, sub_eq_mul_of_eq_one_or_eq_neg_one F _ (hx i), h3, h2] at hξ
  rw [← mul_sum, neg_mul]
  linarith

/-- **One neuron.** The patterns have independent uniform signs. The start is the pattern `ξ ν`,
multiplied by fixed signs `d j`. If the signal is at least `s`, then the neuron `i` is updated to a
value different from `ξ ν i` with at most the probability of the bound. The numbers `τ` and `v`
bound the tail and the truncated second moment of `F (S + 1) - F (S - 1)`, where `S` is a sum of
`|ι| - 1` independent signs. -/
theorem measureReal_mul_interactionField_nonpos_le {F : ℝ → ℝ} (hF : Measurable F) {d : ι → ℝ}
    (hd : ∀ j, d j = 1 ∨ d j = -1) (ν : κ) (i : ι) {s B τ v : ℝ} (hs0 : 0 < s) (hB : 0 < B)
    (hs : s ≤ F (∑ j ∈ univ.erase i, d j + 1) - F (∑ j ∈ univ.erase i, d j - 1))
    (hτ : (Measure.pi fun _ : ι => rademacherMeasure).real {x | B <
      |F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1)|} ≤ τ)
    (hv : ∫ x, {y : ℝ | |y| ≤ B}.indicator (· ^ 2) (F (∑ j ∈ univ.erase i, x j + 1) -
      F (∑ j ∈ univ.erase i, x j - 1)) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤ v) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure).real
        {ξ | ξ ν i * interactionField F ξ (fun j => d j * ξ ν j) i ≤ 0} ≤
      Fintype.card κ * τ +
        Real.exp (-s ^ 2 / (2 * (Fintype.card κ * v + B * s / 3))) := by
  classical
  set R : Measure (ι → ℝ) := Measure.pi fun _ : ι => rademacherMeasure with hR
  refine (measureReal_pi_le_integral_of_ae_update_le (fun _ : κ => R) ν ?_ (integrable_const
    (Fintype.card κ * τ + Real.exp (-s ^ 2 / (2 * (Fintype.card κ * v + B * s / 3))))) ?_).trans_eq
      (by simp)
  · simp only [interactionField_def]
    exact measurableSet_le (by fun_prop) measurable_const
  filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure (ι := ι)] with x hx
  set σ : ι → ℝ := fun j => d j * x j with hσ
  have hσ1 (j : ι) : σ j = 1 ∨ σ j = -1 := by
    rcases hd j with h | h <;> rcases hx j with h' | h' <;> simp [hσ, h, h']
  refine (measureReal_mono fun ξ hξ =>
    le_sum_interaction_of_mul_interactionField_nonpos hx ν i hs hξ).trans
    ((measureReal_pi_sum_interaction_ge_le hF (fun _ : κ => R)
      (fun _ => measurePreserving_update_neg_pi_rademacherMeasure i) σ
      (by rcases hx i with h | h <;> simp [h]) _ hB.le hs0.le).trans ?_)
  have htail := (measureReal_abs_interaction_gt hF hσ1 i B).trans_le hτ
  have hmom := (integral_even_comp_interaction hF hσ1 i (Φ := {y : ℝ | |y| ≤ B}.indicator (· ^ 2))
    ((measurable_id.pow_const 2).indicator (measurableSet_le (by fun_prop) measurable_const))
    fun y => by simp [Set.indicator]).trans_le hv
  have hτ0 : 0 ≤ τ := measureReal_nonneg.trans hτ
  have hcard : ((univ.erase ν).card : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast card_le_card (erase_subset _ _)
  have hmom0 := integral_nonneg (μ := R) fun x : ι → ℝ => Set.indicator_nonneg
    (s := {y : ℝ | |y| ≤ B}) (f := (· ^ 2)) (fun y _ => sq_nonneg y)
      (F (∑ j ∈ univ.erase i, x j * σ j + x i) - F (∑ j ∈ univ.erase i, x j * σ j - x i))
  simp only [sum_const, nsmul_eq_mul]
  refine add_le_add (mul_le_mul hcard htail measureReal_nonneg (Nat.cast_nonneg _))
    (Real.exp_le_exp.2 ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  have hBs : 0 < B * s / 3 := by positivity
  refine div_le_div_of_nonneg_left (sq_nonneg s) (mul_pos two_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hmom0) hBs)) ?_
  linarith [mul_le_mul hcard hmom hmom0 (Nat.cast_nonneg _)]

/-- **Errors of one update of an associative memory, for every interaction function.** The patterns
`ξ` have independent uniform signs. For a random sign array `d`, independent of the patterns, the
start for the pattern `ν` is `d ν j * ξ ν j`. Let `A` be a finite set of pairs (pattern, site). If
the signal of every pair in `A` is at least `s`, then all these neurons are updated to the values of
the patterns, except with the probability of the bound. -/
theorem measureReal_exists_mul_interactionField_nonpos_le {F : ℝ → ℝ} (hF : Measurable F)
    {R : Measure (κ → ι → ℝ)} [IsProbabilityMeasure R]
    (hd : ∀ᵐ d ∂R, ∀ ν j, d ν j = 1 ∨ d ν j = -1) (A : Finset (κ × ι)) {s B τ v : ℝ}
    (hs0 : 0 < s) (hB : 0 < B)
    (hs : ∀ᵐ d ∂R, ∀ p ∈ A, s ≤ F (∑ j ∈ univ.erase p.2, d p.1 j + 1) -
      F (∑ j ∈ univ.erase p.2, d p.1 j - 1))
    (hτ : ∀ i, (Measure.pi fun _ : ι => rademacherMeasure).real {x | B <
      |F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1)|} ≤ τ)
    (hv : ∀ i, ∫ x, {y : ℝ | |y| ≤ B}.indicator (· ^ 2) (F (∑ j ∈ univ.erase i, x j + 1) -
      F (∑ j ∈ univ.erase i, x j - 1)) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤ v) :
    (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real
        {q | ∃ p ∈ A, q.2 p.1 p.2 *
          interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2 ≤ 0} ≤
      A.card * (Fintype.card κ * τ +
        Real.exp (-s ^ 2 / (2 * (Fintype.card κ * v + B * s / 3)))) := by
  set c := Fintype.card κ * τ + Real.exp (-s ^ 2 / (2 * (Fintype.card κ * v + B * s / 3)))
  set S : κ × ι → Set ((κ → ι → ℝ) × (κ → ι → ℝ)) := fun p => {q | q.2 p.1 p.2 *
    interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2 ≤ 0}
  have hS (p : κ × ι) : MeasurableSet (S p) := by
    simp only [S, interactionField_def]
    exact measurableSet_le (by fun_prop) measurable_const
  have hone (p : κ × ι) (hp : p ∈ A) :
      (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real (S p) ≤
        c := by
    have hτ0 : 0 ≤ τ := measureReal_nonneg.trans (hτ p.2)
    obtain ⟨E, hE0, hE⟩ : ∃ E, R.real E = 0 ∧ ∀ d ∉ E, (∀ ν j, d ν j = 1 ∨ d ν j = -1) ∧
        ∀ p ∈ A, s ≤ F (∑ j ∈ univ.erase p.2, d p.1 j + 1) -
          F (∑ j ∈ univ.erase p.2, d p.1 j - 1) :=
      ⟨_, by rw [measureReal_def, ae_iff.1 (hd.and hs), ENNReal.toReal_zero],
        fun d h => not_not.1 h⟩
    have h := measureReal_prod_le_add (μ := R)
      (ν := Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)
      (hS p).nullMeasurableSet E
      (show 0 ≤ c by positivity) fun d h =>
        measureReal_mul_interactionField_nonpos_le hF ((hE d h).1 p.1) p.1 p.2 hs0 hB
          ((hE d h).2 p hp) (hτ p.2) (hv p.2)
    rwa [hE0, zero_add] at h
  exact measureReal_le_card_mul_of_forall_exists A (fun _ h => h) hone

/-- If the product of the field with the pattern is positive, then the updated neuron, the sign of
the field, is the value of the pattern. So the events of this file contain the errors of the
update, whatever the convention for the sign of zero. -/
theorem measureReal_exists_sign_interactionField_ne_le (F : ℝ → ℝ) (R : Measure (κ → ι → ℝ))
    [IsProbabilityMeasure R] (A : Finset (κ × ι)) :
    (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real
        {q | ∃ p ∈ A, Real.sign (interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠
          q.2 p.1 p.2} ≤
      (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real
        {q | ∃ p ∈ A, q.2 p.1 p.2 *
          interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2 ≤ 0} := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have h : ∀ᵐ q ∂(R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)),
      ∀ ν j, q.2 ν j = 1 ∨ q.2 ν j = -1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.ae_forall_pi_of_ae _ ae_eq_one_or_eq_neg_one_pi_rademacherMeasure)
  filter_upwards [h] with q hq
  rintro ⟨p, hp, hne⟩
  refine ⟨p, hp, not_lt.1 fun hpos => hne ?_⟩
  rcases hq p.1 p.2 with h | h <;> rw [h] at hpos ⊢
  · exact Real.sign_of_pos (by linarith)
  · exact Real.sign_of_neg (by linarith)

end SpinGlasses
