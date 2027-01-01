/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the integrals of dominated test functions

Let the integrals of all bounded measurable functions converge along a family of finite measures.
Then the integrals of an unbounded measurable function `F` converge, if there is a function `g` with
`|F| ≤ g` whose integrals converge. So the convergence of the second moments gives the convergence
for all measurable functions of at most quadratic growth. There is no topology on the space, and the
functions need not be continuous.

## Main results

* `MeasureTheory.tendsto_integral_of_norm_le_of_forall_bounded`: the convergence.

## References

* No source found for this form. It is the theorem of de la Vallée Poussin and Vitali for setwise
  convergence of measures.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-- **Dominated test functions.** Let `∫ F ∂(η i) → ∫ F ∂ν` for every bounded measurable function
`F`, and let this also hold for a measurable function `g`, which is integrable with respect to all
measures. Then it holds for every measurable function `F` with `‖F‖ ≤ g`. -/
theorem tendsto_integral_of_norm_le_of_forall_bounded {X T : Type*} [MeasurableSpace X]
    {l : Filter T} {η : T → Measure X} {ν : Measure X}
    (h : ∀ F : X → ℝ, Measurable F → (∃ C, ∀ x, ‖F x‖ ≤ C) →
      Tendsto (fun i => ∫ x, F x ∂η i) l (𝓝 (∫ x, F x ∂ν)))
    {g : X → ℝ} (hgm : Measurable g) (hg : ∀ i, Integrable g (η i)) (hgν : Integrable g ν)
    (hlim : Tendsto (fun i => ∫ x, g x ∂η i) l (𝓝 (∫ x, g x ∂ν))) {F : X → ℝ}
    (hFm : Measurable F) (hF : ∀ x, ‖F x‖ ≤ g x) :
    Tendsto (fun i => ∫ x, F x ∂η i) l (𝓝 (∫ x, F x ∂ν)) := by
  have hs (R : ℝ) : MeasurableSet {x | g x ≤ R} := measurableSet_le hgm measurable_const
  -- the truncated functions
  have h1 (R : ℝ) {H : X → ℝ} (hHm : Measurable H) (hH : ∀ x, ‖H x‖ ≤ g x) :
      Tendsto (fun i => ∫ x in {x | g x ≤ R}, H x ∂η i) l (𝓝 (∫ x in {x | g x ≤ R}, H x ∂ν)) := by
    simp only [← integral_indicator (hs R)]
    refine h _ (hHm.indicator (hs R)) ⟨max R 0, fun x => ?_⟩
    by_cases hx : x ∈ {x | g x ≤ R}
    · rw [indicator_of_mem hx]
      exact ((hH x).trans hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  have h2 {H : X → ℝ} (hHi : Integrable H ν) :
      Tendsto (fun R : ℝ => ∫ x in {x | g x ≤ R}, H x ∂ν) atTop (𝓝 (∫ x, H x ∂ν)) := by
    have h3 : ⋃ R : ℝ, {x | g x ≤ R} = univ :=
      iUnion_eq_univ_iff.2 fun x => ⟨g x, mem_ofPred_eq ▸ le_refl (g x)⟩
    have h4 := tendsto_setIntegral_of_monotone (μ := ν) (f := H) hs
      (fun R R' hR x (hx : g x ≤ R) => hx.trans hR) hHi.integrableOn
    rwa [h3, setIntegral_univ] at h4
  have h3 {m : Measure X} (hm : Integrable g m) (R : ℝ) :
      ‖∫ x in {x | g x ≤ R}, F x ∂m - ∫ x, F x ∂m‖ ≤
        ∫ x, g x ∂m - ∫ x in {x | g x ≤ R}, g x ∂m := by
    have hFi : Integrable F m := hm.mono' hFm.aestronglyMeasurable (.of_forall hF)
    rw [← integral_add_compl (hs R) hFi, ← integral_add_compl (hs R) hm, sub_add_cancel_left]
    rw [add_sub_cancel_left, norm_neg]
    exact norm_integral_le_of_norm_le hm.integrableOn (.of_forall hF)
  have hFν : Integrable F ν := hgν.mono' hFm.aestronglyMeasurable (.of_forall hF)
  have hg0 (x : X) : ‖g x‖ ≤ g x := (Real.norm_of_nonneg ((norm_nonneg _).trans (hF x))).le
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_dist_of_tendsto_dist_of_forall_dist_le
    (p := (atTop : Filter ℝ)) (a := fun R i => ∫ x in {x | g x ≤ R}, F x ∂η i)
    (.of_forall fun R => tendsto_iff_dist_tendsto_zero.1 (h1 R hFm hF)) (fun ε hε => ?_) (h2 hFν))
  have h4 := (h2 hgν).const_sub (∫ x, g x ∂ν)
  rw [sub_self] at h4
  filter_upwards [h4.eventually_lt_const hε] with R hR
  filter_upwards [(hlim.sub (h1 R hgm hg0)).eventually_le_const hR] with i hi
  exact (dist_eq_norm _ _).trans_le ((h3 (hg i) R).trans hi)

end MeasureTheory
