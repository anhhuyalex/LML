/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of increments from convergence of derivatives

If the derivatives of a family of functions on an interval converge pointwise and are dominated by
an integrable function, then the increments of the functions over the interval converge to the
increment of the function whose derivative is the limit. No uniformity is needed.

## Main declarations

* `tendsto_sub_of_tendsto_hasDerivAt`: the convergence of the increments `F i b - F i a`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-- **Dominated convergence of derivatives gives convergence of increments**: if `F i` has
derivative `F' i` and `f` has derivative `f'` on the interval between `a` and `b`, the `F' i` are
dominated by an integrable `g` and tend pointwise to `f'`, then `F i b - F i a → f b - f a`.
The values may lie in any real Banach space. -/
theorem tendsto_sub_of_tendsto_hasDerivAt {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {l : Filter ι} [l.IsCountablyGenerated] {F F' : ι → ℝ → E} {f f' : ℝ → E}
    {g : ℝ → ℝ} {a b : ℝ} (hF : ∀ᶠ i in l, ∀ x ∈ uIcc a b, HasDerivAt (F i) (F' i x) x)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hg : IntervalIntegrable g volume a b)
    (hbound : ∀ᶠ i in l, ∀ x ∈ uIoc a b, ‖F' i x‖ ≤ g x)
    (hlim : ∀ x ∈ uIoc a b, Tendsto (fun i => F' i x) l (𝓝 (f' x))) :
    Tendsto (fun i => F i b - F i a) l (𝓝 (f b - f a)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- a dominated derivative is interval integrable
  have hint {G G' : ℝ → E} (hG : ∀ x ∈ uIcc a b, HasDerivAt G (G' x) x)
      (hG' : ∀ x ∈ uIoc a b, ‖G' x‖ ≤ g x) : IntervalIntegrable G' volume a b :=
    hg.mono_fun' ((stronglyMeasurable_deriv G).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx =>
          (hG x (uIoc_subset_uIcc hx)).deriv))
      (ae_restrict_of_forall_mem measurableSet_uIoc hG')
  have hf' : IntervalIntegrable f' volume a b := hint hf fun x hx =>
    le_of_tendsto (hlim x hx).norm (hbound.mono fun i hi => hi x hx)
  have key : Tendsto (fun i => ∫ x in a..b, F' i x) l (𝓝 (∫ x in a..b, f' x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence g ?_
      (hbound.mono fun i hi => .of_forall hi) hg (.of_forall hlim)
    filter_upwards [hF, hbound] with i hi hbi
    exact (hint hi hbi).def'.aestronglyMeasurable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hf'] at key
  refine key.congr' ?_
  filter_upwards [hF, hbound] with i hi hbi
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hi (hint hi hbi)
