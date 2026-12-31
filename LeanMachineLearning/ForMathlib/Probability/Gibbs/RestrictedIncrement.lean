/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelSetFreeEnergy
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The increment of the free energy on a set of configurations with large Gibbs weight

A system with the finite set `S` of configurations and the energy `H` gets a new coordinate in a
finite set `U` and a random energy `Q`. Often `Q` can be controlled only for the configurations with
a property `p`. This file shows that the increment of the mean free energy is, up to an error, at
least the increment for the system restricted to `p`. The error is a constant times the Gibbs weight
of the configurations without the property `p`.

The Gibbs weight `q` of `p` gives the error `log q`, which is not bounded. So one needs a rough
lower bound for the whole system. For this, it is enough that every configuration has one value of
the new coordinate for which the mean of `Q` is bounded below.

## Main results

* `ProbabilityTheory.integral_log_real_count_tilted_setOf`: the mean logarithm of the Gibbs weight
  of `p` is the difference of the free energies of the restricted and of the whole system.
* `ProbabilityTheory.integral_log_sum_exp_subtype_sub_le`: the comparison of the two increments.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {S U T : Type*} [Fintype S] [Fintype U] [MeasurableSpace T] {γ : Measure T}
  [IsProbabilityMeasure γ] {H : S → ℝ} {Q : T → S × U → ℝ} {C C' : ℝ}

/-- **The mean logarithm of a Gibbs weight.** For random integrable energies `E t s`, the mean
logarithm of the Gibbs weight of the configurations with the property `p` is the mean free energy of
these configurations minus the mean free energy of all configurations. -/
theorem integral_log_real_count_tilted_setOf {γ : Measure T} [IsFiniteMeasure γ]
    [MeasurableSpace S] [MeasurableSingletonClass S] {E : T → S → ℝ}
    (hE : ∀ s, Integrable (fun t => E t s) γ) (p : S → Prop) [DecidablePred p]
    [Nonempty {s // p s}] :
    ∫ t, Real.log ((Measure.count.tilted (E t)).real {s | p s}) ∂γ =
      ∫ t, Real.log (∑ s : {s // p s}, Real.exp (E t s)) ∂γ -
        ∫ t, Real.log (∑ s, Real.exp (E t s)) ∂γ := by
  have : Nonempty S := .map Subtype.val ‹Nonempty {s // p s}›
  rw [← integral_sub (integrable_log_sum_exp fun s : {s // p s} => hE s)
    (integrable_log_sum_exp hE)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  beta_reduce
  rw [real_count_tilted_setOf, Real.log_div (by positivity) (by positivity)]

/-- A rough lower bound for the increment: every configuration has one good value of the new
coordinate. -/
theorem neg_le_integral_log_sum_exp_add_sub [Nonempty S] (hQ : ∀ x, Integrable (fun t => Q t x) γ)
    (hC : ∀ σ, ∃ u, -C ≤ ∫ t, Q t (σ, u) ∂γ) :
    -C ≤ ∫ t, Real.log (∑ x : S × U, Real.exp (H x.1 + Q t x)) ∂γ -
      Real.log (∑ σ, Real.exp (H σ)) := by
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S)) (f := H) .of_finite
  choose u hu using hC
  have h1 := integral_integral_tilted_le_integral_log_sum_exp_sub (P := γ) (E := fun _ => H)
    (b := fun t σ => Q t (σ, u σ)) (fun _ => aemeasurable_const) (integrable_const _)
    fun σ => hQ _
  have h2 := integral_log_sum_exp_comp_le_of_injective (μ := γ) (H := fun t x => H x.1 + Q t x)
    (fun x => (integrable_const _).add (hQ x)) (ι := fun σ => (σ, u σ))
    fun a b h => congrArg Prod.fst h
  have h3 : ∫ t, ∫ σ, Q t (σ, u σ) ∂Measure.count.tilted H ∂γ =
      ∫ σ, ∫ t, Q t (σ, u σ) ∂γ ∂Measure.count.tilted H := by
    simp only [integral_count_tilted_smul, smul_eq_mul, ← integral_const_mul]
    exact integral_finsetSum _ fun σ _ => (hQ _).const_mul _
  have h4 : -C ≤ ∫ σ, ∫ t, Q t (σ, u σ) ∂γ ∂Measure.count.tilted H :=
    (by simp : -C = ∫ _, -C ∂Measure.count.tilted H).le.trans
      (integral_mono .of_finite .of_finite hu)
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- An upper bound for the increment from the exponential moments of the new energy. -/
theorem integral_log_sum_exp_add_sub_le_of_integral_exp_le [Nonempty U] (hC : 0 ≤ C')
    (hQ : ∀ x, Integrable (fun t => Q t x) γ) (hQ' : ∀ x, Integrable (fun t => Real.exp (Q t x)) γ)
    (h : ∀ x, ∫ t, Real.exp (Q t x) ∂γ ≤ Real.exp C') :
    ∫ t, Real.log (∑ x : S × U, Real.exp (H x.1 + Q t x)) ∂γ - Real.log (∑ σ, Real.exp (H σ)) ≤
      Real.log (Fintype.card U) + C' := by
  have hU : 0 ≤ Real.log (Fintype.card U) := Real.log_natCast_nonneg _
  rcases isEmpty_or_nonempty S with hS | hS
  · simpa using add_nonneg hU hC
  have hZ : 0 < ∑ σ, Real.exp (H σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hU' : (0 : ℝ) < Fintype.card U := Nat.cast_pos.2 Fintype.card_pos
  have hi (x : S × U) : Integrable (fun t => Real.exp (H x.1 + Q t x)) γ := by
    simpa only [Real.exp_add] using (hQ' x).const_mul _
  have h1 : ∫ t, ∑ x : S × U, Real.exp (H x.1 + Q t x) ∂γ ≤
      Fintype.card U * Real.exp C' * ∑ σ, Real.exp (H σ) := by
    rw [integral_finsetSum _ fun x _ => hi x]
    refine (Finset.sum_le_sum (g := fun x : S × U => Real.exp (H x.1) * Real.exp C')
      fun x _ => ?_).trans_eq ?_
    · simp only [Real.exp_add, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h x) (Real.exp_pos _).le
    · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
  have h2 := integral_log_le_log_of_integral_le (P := γ)
    (f := fun t => ∑ x : S × U, Real.exp (H x.1 + Q t x))
    (.of_forall fun t => Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty)
    (integrable_finsetSum _ fun x _ => hi x)
    (integrable_log_sum_exp fun x => (integrable_const (H x.1)).add (hQ x)) h1
  rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul hU'.ne' (Real.exp_ne_zero _),
    Real.log_exp] at h2
  linarith

/-- **The increment of the free energy is at least the increment on the configurations with the
property `p`,** up to a constant times the Gibbs weight of the other configurations. Every
configuration must have a value of the new coordinate for which the mean of `Q` is at least `-C`.
The exponential moments of `Q` must be bounded only for the configurations with the property
`p`. -/
theorem integral_log_sum_exp_subtype_sub_le [Nonempty S] [Nonempty U] [MeasurableSpace S]
    [MeasurableSingletonClass S] {p : S → Prop} [DecidablePred p] (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hQ : ∀ x, Integrable (fun t => Q t x) γ) (hQC : ∀ σ, ∃ u, -C ≤ ∫ t, Q t (σ, u) ∂γ)
    (hQe : ∀ σ, p σ → ∀ u, Integrable (fun t => Real.exp (Q t (σ, u))) γ)
    (hQC' : ∀ σ, p σ → ∀ u, ∫ t, Real.exp (Q t (σ, u)) ∂γ ≤ Real.exp C') :
    ∫ t, Real.log (∑ x : {σ // p σ} × U, Real.exp (H x.1 + Q t (x.1, x.2))) ∂γ -
        Real.log (∑ σ : {σ // p σ}, Real.exp (H σ)) -
          2 * (1 + C + Real.log (Fintype.card U) + C') *
            (Measure.count.tilted H).real {σ | ¬ p σ} ≤
      ∫ t, Real.log (∑ x : S × U, Real.exp (H x.1 + Q t x)) ∂γ -
        Real.log (∑ σ, Real.exp (H σ)) := by
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S)) (f := H) .of_finite
  have hU : 0 ≤ Real.log (Fintype.card U) := Real.log_natCast_nonneg _
  have h1 := neg_le_integral_log_sum_exp_add_sub (H := H) hQ hQC
  have h2 := integral_log_sum_exp_add_sub_le_of_integral_exp_le (H := fun σ : {σ // p σ} => H σ)
    (Q := fun t x => Q t (x.1, x.2)) (γ := γ) hC' (fun x => hQ _) (fun x => hQe _ x.1.property _)
    fun x => hQC' _ x.1.property _
  -- the Gibbs weight of `p`
  set q := (Measure.count.tilted H).real {σ | ¬ p σ} with hq
  have hZ : 0 < ∑ σ, Real.exp (H σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hq1 : (1 - q) = (∑ σ : {σ // p σ}, Real.exp (H σ)) / ∑ σ, Real.exp (H σ) := by
    rw [← real_count_tilted_setOf, hq, ← probReal_compl_eq_one_sub .of_discrete,
      Set.compl_ofPred]
    simp only [not_not]
  have hq0 : 0 ≤ q := measureReal_nonneg
  rcases le_or_gt q (1 / 2) with hq2 | hq2
  · have hZp : 0 < ∑ σ : {σ // p σ}, Real.exp (H σ) := by
      have : 0 < (1 - q) * ∑ σ, Real.exp (H σ) := mul_pos (by linarith) hZ
      rwa [hq1, div_mul_cancel₀ _ hZ.ne'] at this
    have : Nonempty {σ // p σ} := by
      by_contra h
      simp [not_nonempty_iff.1 h] at hZp
    have h3 := integral_log_sum_exp_comp_le_of_injective (μ := γ)
      (H := fun t (x : S × U) => H x.1 + Q t x) (fun x => (integrable_const _).add (hQ x))
      (ι := fun x : {σ // p σ} × U => (x.1.val, x.2))
      fun a b h => by simpa [Prod.ext_iff, Subtype.ext_iff] using h
    have h4 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - q)
    have h5 : (1 - q)⁻¹ ≤ 1 + 2 * q := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    rw [hq1, Real.log_div hZp.ne' hZ.ne', ← hq1] at h4
    have h6 : 0 ≤ (C + Real.log (Fintype.card U) + C') * q := by positivity
    linarith
  · have h6 : 0 ≤ (C + Real.log (Fintype.card U) + C') * (2 * q - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

end ProbabilityTheory
