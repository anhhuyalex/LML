/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Relabelling the coordinates of a product measure along an injection

Restricting `Measure.pi m` along an injective reindexing `f : α → ι` gives the product of the
measures `m ∘ f`. Mathlib has the statement for infinite products,
`MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj`, from which this one is deduced. (The
marginal of an infinite product on finitely many coordinates is
`measurePreserving_restrict_infinitePi` in `ExchangeableMixture.lean`.)

The injection may be random: `measurePreserving_prodMk_comp_infinitePi` says that an i.i.d. family,
relabelled along a random injection that is independent of it, is again i.i.d. with the same law,
and is again independent of the injection.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {ι α T : Type*} [MeasurableSpace T]

/-- **Marginal of a finite product measure along an injection.** -/
theorem map_pi_comp_injective [Fintype ι] [Fintype α] (m : ι → Measure T)
    [∀ i, IsProbabilityMeasure (m i)] {f : α → ι} (hf : Function.Injective f) :
    (Measure.pi m).map (fun ω a => ω (f a)) = Measure.pi fun a : α => m (f a) := by
  rw [← infinitePi_eq_pi, ← infinitePi_eq_pi]
  exact map_infinitePi_infinitePi_of_inj (P := m) hf

/-- **An i.i.d. family relabelled by an independent random injection.**  Let `ω` have law `μ`, let
`w` be an i.i.d. family with one-coordinate law `τ`, independent of `ω`, and let `f ω` be almost
surely an injection of the index sets that depends on `ω` in a measurable way.  Then
`(ω, w ∘ f ω)` has the law of `(ω, w')`, where `w'` is an i.i.d. family of law `τ`, independent of
`ω`.  For a constant `f` this is `measurePreserving_comp_infinitePi`. -/
theorem measurePreserving_prodMk_comp_infinitePi {Ω ι κ T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (μ : Measure Ω) [SFinite μ] (τ : Measure T) [IsProbabilityMeasure τ] {f : Ω → ι → κ}
    (hf : Measurable f) (hinj : ∀ᵐ ω ∂μ, Function.Injective (f ω)) :
    MeasurePreserving (fun p : Ω × (κ → T) => (p.1, fun i => p.2 (f p.1 i)))
      (μ.prod (infinitePi fun _ : κ => τ)) (μ.prod (infinitePi fun _ : ι => τ)) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun ω (w : κ → T) i => w (f ω i))
    (measurable_pi_iff.2 fun i => ?_) ?_
  · exact Measurable.apply_countable_index (f := fun k (p : Ω × (κ → T)) => p.2 k)
      (fun k => by fun_prop) ((measurable_pi_apply i).comp (hf.comp measurable_fst))
  · filter_upwards [hinj] with ω hω
    exact map_infinitePi_infinitePi_of_inj (P := fun _ : κ => τ) hω

end MeasureTheory.Measure
