/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely

/-!
# Limits of the laws of arrays of a sample from a random measure

Let `G i ω` be random probability measures, and let `Φ i ω σ` be an array computed from the
randomness `ω` and from a sample `σ` of `G i ω`. In spin glasses `σ` is a sequence of replicas. If
the laws of the arrays converge weakly, then the averages of an observable that involves finitely
many replicas converge to the average of the observable in the limit.

## Main results

* `MeasureTheory.Measure.tendsto_integral_of_tendsto_bind_map_infinitePi`: the convergence of the
  averages.
* `MeasureTheory.Measure.exists_tendsto_ultrafilter_bind_map_infinitePi`: the laws of arrays with
  values in a compact set converge along every ultrafilter.
* `ProbabilityTheory.eventually_asymptoticallyLikely_eval_notMem`: if the mean mass of random sets
  tends to zero, then a replica is asymptotically not in these sets.
-/

@[expose] public section

open Filter Function ProbabilityTheory Topology

namespace MeasureTheory.Measure

/-- The law of an array computed from a sample of a random probability measure is a probability
measure. -/
theorem isProbabilityMeasure_bind_map_infinitePi {κ Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G)
    {Φ : Ω → (κ → X) → Y} (hΦ : Measurable (uncurry Φ)) :
    IsProbabilityMeasure (P.bind fun ω => (infinitePi fun _ : κ => G ω).map (Φ ω)) :=
  isProbabilityMeasure_bind (measurable_map_of_measurable_of_measurable_uncurry
    (measurable_infinitePi_const hG) hΦ).aemeasurable (ae_of_all _ fun _ =>
      (isProbabilityMeasure_map_iff (hΦ.comp measurable_prodMk_left).aemeasurable).2 inferInstance)

/-- The law of an array computed only from a sample of a random probability measure is a probability
measure. -/
theorem isProbabilityMeasure_map_bind_infinitePi {κ Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G)
    {Φ : (κ → X) → Y} (hΦ : Measurable Φ) :
    IsProbabilityMeasure ((P.bind fun ω => infinitePi fun _ : κ => G ω).map Φ) := by
  rw [map_bind (measurable_infinitePi_const hG).aemeasurable hΦ.aemeasurable]
  exact isProbabilityMeasure_bind_map_infinitePi hG (by fun_prop)

/-- If a statistic `g` of the array `Φ ω z` is a function `h` of the sample `z` alone, then the law
of the statistic is the law of `h` under the mixture of the laws of the samples. -/
theorem map_bind_map_eq_map_bind {Ω Z Y W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W] {P : Measure Ω} {κ : Ω → Measure Z}
    [∀ ω, IsFiniteMeasure (κ ω)] (hκ : Measurable κ) {Φ : Ω → Z → Y}
    (hΦ : Measurable (uncurry Φ)) {g : Y → W} (hg : Measurable g) {h : Z → W} (hh : Measurable h)
    (hgh : ∀ ω z, g (Φ ω z) = h z) :
    (P.bind fun ω => (κ ω).map (Φ ω)).map g = (P.bind κ).map h := by
  rw [map_bind (measurable_map_of_measurable_of_measurable_uncurry hκ hΦ).aemeasurable
    hg.aemeasurable, map_bind hκ.aemeasurable hh.aemeasurable]
  refine congrArg _ (funext fun ω => ?_)
  have hΦω : Measurable (Φ ω) := hΦ.comp measurable_prodMk_left
  rw [map_map hg hΦω]
  exact congrArg (fun k => (κ ω).map k) (funext (hgh ω))

/-- **Averages of observables of a sample from a random measure converge with the laws of the
arrays.** Let `Λ i` be the law of the array `Φ i ω σ`, where `σ` is a sample from the random
probability measure `G i ω`, and let `Λ i` converge weakly to `Λ'`. Let `g` be a continuous
observable of the array that depends only on `ω` and on the terms `σ (e j)`, through `F i`. If `F i`
is eventually at most `C` in absolute value, then `|g| ≤ C` almost surely under `Λ'`, and the
averages of `F i` converge to the mean of `g` under `Λ'`. -/
theorem tendsto_integral_of_tendsto_bind_map_infinitePi {ι κ Y : Type*} {l : Filter ι} [l.NeBot]
    {Ω X : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {G : ∀ i, Ω i → Measure (X i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i))
    {Φ : ∀ i, Ω i → (κ → X i) → Y} (hΦ : ∀ i, Measurable (uncurry (Φ i)))
    {Λ : ι → ProbabilityMeasure Y} {Λ' : ProbabilityMeasure Y}
    (hΛ : ∀ i, (Λ i : Measure Y) =
      (P i).bind fun ω => (infinitePi fun _ : κ => G i ω).map (Φ i ω))
    (hlim : Tendsto Λ l (𝓝 Λ')) {S : Type*} [Fintype S] {e : S → κ} (he : Injective e)
    {g : Y → ℝ} (hg : Continuous g) {F : ∀ i, Ω i → (S → X i) → ℝ}
    (hF : ∀ i, Measurable (uncurry (F i)))
    (hgF : ∀ i ω (σ : κ → X i), g (Φ i ω σ) = F i ω fun j => σ (e j)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ ω τ, |F i ω τ| ≤ C) :
    (∀ᵐ y ∂(Λ' : Measure Y), |g y| ≤ C) ∧
      Tendsto (fun i => ∫ ω, ∫ τ, F i ω τ ∂Measure.pi (fun _ : S => G i ω) ∂P i) l
        (𝓝 (∫ y, g y ∂(Λ' : Measure Y))) := by
  have h := ProbabilityMeasure.tendsto_integral_of_ae_abs_le hlim hg (K := C) <|
    hC.mono fun i hi => by
      rw [hΛ i]
      exact (ae_bind_map_iff (measurable_infinitePi_const (hG i)) (hΦ i)
        (measurableSet_le hg.abs.measurable measurable_const)).2 <| .of_forall
          fun ω => .of_forall fun σ => (congrArg _ (hgF i ω σ)).trans_le (hi _ _)
  refine ⟨h.1, h.2.congr' <| hC.mono fun i hi => ?_⟩
  dsimp only
  rw [hΛ i]
  exact integral_bind_map_infinitePi_comp (hG i) he (hΦ i) hg.measurable.stronglyMeasurable
    (hF i).stronglyMeasurable (hgF i) hi

/-- **The laws of bounded arrays converge along every ultrafilter.** If the arrays `Φ i ω σ`
eventually take their values in one compact set, their laws converge weakly along the ultrafilter.
-/
theorem exists_tendsto_ultrafilter_bind_map_infinitePi {ι κ Y : Type*} {U : Ultrafilter ι}
    {Ω X : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {P : ∀ i, Measure (Ω i)} {G : ∀ i, Ω i → Measure (X i)} [∀ i ω, IsProbabilityMeasure (G i ω)]
    (hG : ∀ i, Measurable (G i)) {Φ : ∀ i, Ω i → (κ → X i) → Y}
    (hΦ : ∀ i, Measurable (uncurry (Φ i))) {Λ : ι → ProbabilityMeasure Y}
    (hΛ : ∀ i, (Λ i : Measure Y) =
      (P i).bind fun ω => (infinitePi fun _ : κ => G i ω).map (Φ i ω))
    {K : Set Y} (hK : IsCompact K) (hmem : ∀ᶠ i in U, ∀ ω σ, Φ i ω σ ∈ K) :
    ∃ Λ' : ProbabilityMeasure Y, Tendsto Λ U (𝓝 Λ') :=
  ProbabilityMeasure.exists_tendsto_ultrafilter_of_measure_eq_one hK <| hmem.mono fun i hi =>
    (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <| by
      rw [hΛ i]
      exact (ae_bind_map_iff (measurable_infinitePi_const (hG i)) (hΦ i)
        hK.isClosed.measurableSet).2 (.of_forall fun ω => .of_forall (hi ω))

/-- If a random set has a small mean mass, then a point of a sample is asymptotically not in it. -/
theorem _root_.ProbabilityTheory.eventually_asymptoticallyLikely_eval_notMem {ι : Type*}
    {l : Filter ι} {S A : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    {μ : ∀ i, Measure (A i)} [∀ i, IsFiniteMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {B : ∀ i, Set (S i)}
    (hB : ∀ i, MeasurableSet (B i)) (h : Tendsto (fun i => ∫ a, (G i a).real (B i) ∂μ i) l (𝓝 0))
    {T : Type*} (k : T) :
    ∀ᶠ x in asymptoticallyLikely l fun i =>
      (μ i).bind fun a => Measure.infinitePi fun _ : T => G i a, x.2 k ∉ B x.1 := by
  refine eventually_asymptoticallyLikely_iff.2 ?_
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  refine h'.congr fun i => ?_
  have hinf := Measure.measurable_infinitePi_const (ι := T) (hG i)
  have hm : Measurable fun a => (G i a).real (B i) :=
    ((Measure.measurable_coe (hB i)).comp (hG i)).ennreal_toReal
  have hset : {σ : T → S i | ¬σ k ∉ B i} = (fun σ => σ k) ⁻¹' B i := by ext; simp
  rw [hset, Measure.bind_apply (hB i |>.preimage (by fun_prop)) hinf.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal
      (.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
      (ae_of_all _ fun a => measureReal_nonneg)]
  refine lintegral_congr fun a => ?_
  rw [ofReal_measureReal, ← Measure.map_apply (by fun_prop) (hB i),
    (measurePreserving_eval_infinitePi (fun _ : T => G i a) k).map_eq]

end MeasureTheory.Measure
