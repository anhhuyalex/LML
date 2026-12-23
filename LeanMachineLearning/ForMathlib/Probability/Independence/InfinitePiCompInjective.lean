/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Relabelling the coordinates of an i.i.d. family along a random injection

An i.i.d. family, relabelled along a random injection that is independent of it, is again i.i.d.
with the same law, and is again independent of the injection
(`MeasureTheory.Measure.measurePreserving_prodMk_comp_infinitePi`). For a fixed injection this is
Mathlib's `MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj`, and for finite products
`MeasureTheory.Measure.pi_map_comp_of_injective`.

If an independent random element is attached to every term of a random family, with a law that
depends on the term only, then the law of the result is determined by the law of the family and by
the laws of the attached elements
(`MeasureTheory.Measure.map_prod_infinitePi_eq_of_forall_map_eq`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

/-- **An i.i.d. family relabelled by an independent random injection.**  Let `ω` have law `μ`, let
`w` be an i.i.d. family with one-coordinate law `τ`, independent of `ω`, and let `f ω` be almost
surely an injection of the index sets that depends on `ω` in a measurable way.  Then
`(ω, w ∘ f ω)` has the law of `(ω, w')`, where `w'` is an i.i.d. family of law `τ`, independent of
`ω`.  For a constant `f` this is `TauCeti.measurePreserving_infinitePi_comp_of_injective`. -/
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

/-- A family together with a function of its terms and of the terms of a second family is
measurable. -/
theorem _root_.Measurable.prodMk_uncurry_apply {V E S W : Type*} [MeasurableSpace E]
    [MeasurableSpace S] [MeasurableSpace W] {Φ : E → S → W} (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun p : (V → E) × (V → S) => (p.1, fun n => Φ (p.1 n) (p.2 n)) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun n =>
    hΦ.comp (f := fun p : (V → E) × (V → S) => (p.1 n, p.2 n)) (by fun_prop))

/-- **Equal conditional laws.** Let `Y` and `Y'` be random families with the same law. Attach to
each term `e` of the family an independent random element with a law that depends on `e` only. If
these laws are equal for `Y` and `Y'`, then the families together with the attached elements have
the same law. -/
theorem map_prod_infinitePi_eq_of_forall_map_eq {𝒟 𝒟' V E S S' W : Type*}
    [MeasurableSpace 𝒟] [MeasurableSpace 𝒟'] [MeasurableSpace E] [MeasurableSpace S]
    [MeasurableSpace S'] [MeasurableSpace W] {𝔡 : Measure 𝒟} {𝔡' : Measure 𝒟'}
    {μ : Measure S} [IsProbabilityMeasure μ] {μ' : Measure S'} [IsProbabilityMeasure μ']
    {Y : 𝒟 → V → E} (hY : Measurable Y) {Y' : 𝒟' → V → E} (hY' : Measurable Y')
    {Φ : E → S → W} (hΦ : Measurable (Function.uncurry Φ)) {Ψ : E → S' → W}
    (hΨ : Measurable (Function.uncurry Ψ)) (h : 𝔡.map Y = 𝔡'.map Y')
    (hΦΨ : ∀ e, μ.map (Φ e) = μ'.map (Ψ e)) :
    (𝔡.prod (infinitePi fun _ : V => μ)).map
        (fun p => (Y p.1, fun n => Φ (Y p.1 n) (p.2 n))) =
      (𝔡'.prod (infinitePi fun _ : V => μ')).map
        (fun p => (Y' p.1, fun n => Ψ (Y' p.1 n) (p.2 n))) := by
  have hm := hΦ.prodMk_uncurry_apply (V := V)
  have hm' := hΨ.prodMk_uncurry_apply (V := V)
  have e1 := map_map (μ := 𝔡.prod (infinitePi fun _ : V => μ)) hm
    (hY.prodMap measurable_id)
  have e2 := map_map (μ := 𝔡'.prod (infinitePi fun _ : V => μ')) hm'
    (hY'.prodMap measurable_id)
  rw [← map_prod_map _ _ hY measurable_id, map_id] at e1
  rw [← map_prod_map _ _ hY' measurable_id, map_id, ← h] at e2
  refine e1.symm.trans (Eq.trans ?_ e2)
  ext A hA
  rw [map_apply hm hA, map_apply hm' hA,
    prod_apply (hm hA), prod_apply (hm' hA)]
  refine lintegral_congr fun y => ?_
  have hy : MeasurableSet (Prod.mk y ⁻¹' A : Set (V → W)) := measurable_prodMk_left hA
  have h1 := infinitePi_map_pi (fun _ : V => μ) (f := fun n => Φ (y n)) fun n =>
    hΦ.of_uncurry_left
  have h2 := infinitePi_map_pi (fun _ : V => μ') (f := fun n => Ψ (y n)) fun n =>
    hΨ.of_uncurry_left
  simp only [hΦΨ] at h1
  have h3 := congrArg (fun m => m (Prod.mk y ⁻¹' A)) (h1.trans h2.symm)
  have m1 : Measurable fun (w : V → S) n => Φ (y n) (w n) := measurable_pi_iff.2 fun n =>
    hΦ.of_uncurry_left.comp (measurable_pi_apply n)
  have m2 : Measurable fun (w : V → S') n => Ψ (y n) (w n) := measurable_pi_iff.2 fun n =>
    hΨ.of_uncurry_left.comp (measurable_pi_apply n)
  exact (map_apply m1 hy).symm.trans (h3.trans (map_apply m2 hy))

end MeasureTheory.Measure
