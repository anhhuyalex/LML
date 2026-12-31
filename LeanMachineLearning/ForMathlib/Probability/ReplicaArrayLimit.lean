/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.TendstoInDistributionConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
import TauCeti.MeasureTheory.Integral.Bind
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure

/-!
# Limits of the laws of arrays of a sample from a random measure

Let `G i ω` be random probability measures, and let `Φ i ω σ` be an array computed from the
randomness `ω` and from a sample `σ` of `G i ω`. In spin glasses `σ` is a sequence of replicas. If
the laws of the arrays converge weakly, then the averages of an observable that involves finitely
many replicas converge to the average of the observable in the limit.

## Main results

* `MeasureTheory.Measure.tendsto_integral_of_tendsto_bind_map_infinitePi`: the convergence of the
  averages.
* `MeasureTheory.Measure.tendsto_integral_integral_of_tendsto_bind_map_infinitePi`: the case of an
  observable of one replica.
* `MeasureTheory.Measure.tendsto_integral_integral_sq_sub_of_ae_eq`: an observable of one replica
  that is constant in the limit converges in mean square.
* `MeasureTheory.Measure.tendsto_integral_comp_pair_of_tendsto_integral_sq_sub`: continuous
  functions of an observable of two replicas that concentrates at a point.
* `MeasureTheory.Measure.tendsto_integral_integral_of_tendsto_integral_sq_sub`: the mean of an
  observable of one replica that concentrates at a point.
* `MeasureTheory.Measure.tendsto_integral_integral_sq_sub_of_abs_sub_le`: the concentration in mean
  square of an observable that is uniformly close to a concentrated observable.
* `MeasureTheory.Measure.exists_tendsto_ultrafilter_bind_map_infinitePi`: the laws of arrays with
  values in a compact set converge along every ultrafilter.
* `MeasureTheory.Measure.exists_subseq_tendsto_map_bind_infinitePi`: the version for sequences.
* `ProbabilityTheory.tendsto_integral_measureReal_le_abs_sub`: if a bounded observable concentrates
  in mean square, then the mean mass of the points far from the limit tends to zero.
* `ProbabilityTheory.eventually_asymptoticallyLikely_eval_notMem`: if the mean mass of random sets
  tends to zero, then a replica is asymptotically not in these sets.
* `ProbabilityTheory.tendsto_asymptoticallyLikely_eval_of_tendsto_integral_dist`: an observable that
  concentrates at a point converges to this point along the samples;
  `ProbabilityTheory.tendsto_asymptoticallyLikely_eval_of_tendsto_integral_sq_sub` is the version
  for the mean square.
* `MeasureTheory.Measure.map_uncurry_bind_map_prodMk`: the law of the array as an image of the joint
  law of the randomness and of the sample.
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

/-- The law of the array `Φ ω z`, where `z` is a sample from the random measure `κ ω`, is the image
under `Φ` of the joint law of `ω` and `z`. -/
theorem map_uncurry_bind_map_prodMk {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace Y] {P : Measure Ω} {κ : Ω → Measure Z} [∀ ω, IsFiniteMeasure (κ ω)]
    (hκ : Measurable κ) {Φ : Ω → Z → Y} (hΦ : Measurable (uncurry Φ)) :
    (P.bind fun ω => (κ ω).map (Prod.mk ω)).map (uncurry Φ) =
      P.bind fun ω => (κ ω).map (Φ ω) := by
  rw [map_bind (measurable_map_of_measurable_of_measurable_uncurry (Φ := Prod.mk) hκ
    measurable_id).aemeasurable hΦ.aemeasurable]
  exact congrArg _ (funext fun ω => map_map hΦ measurable_prodMk_left)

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

/-- **The case of one replica.** If a continuous observable `g` of the array depends only on `ω` and
on one replica, through `F i`, then its averages under the random measures converge to the mean of
`g` in the limit. -/
theorem tendsto_integral_integral_of_tendsto_bind_map_infinitePi {ι κ Y : Type*} {l : Filter ι}
    {Ω X : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {G : ∀ i, Ω i → Measure (X i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i))
    {Φ : ∀ i, Ω i → (κ → X i) → Y} (hΦ : ∀ i, Measurable (uncurry (Φ i)))
    {Λ : ι → ProbabilityMeasure Y} {Λ' : ProbabilityMeasure Y}
    (hΛ : ∀ i, (Λ i : Measure Y) =
      (P i).bind fun ω => (infinitePi fun _ : κ => G i ω).map (Φ i ω))
    (hlim : Tendsto Λ l (𝓝 Λ')) {g : Y → ℝ} (hg : Continuous g) (k : κ) {F : ∀ i, Ω i → X i → ℝ}
    (hF : ∀ i, Measurable (uncurry (F i))) (hgF : ∀ i ω (σ : κ → X i), g (Φ i ω σ) = F i ω (σ k))
    {C : ℝ} (hC : ∀ᶠ i in l, ∀ ω x, |F i ω x| ≤ C) :
    Tendsto (fun i => ∫ ω, ∫ x, F i ω x ∂G i ω ∂P i) l (𝓝 (∫ y, g y ∂(Λ' : Measure Y))) := by
  rcases eq_or_neBot l with rfl | _
  · exact tendsto_bot
  refine (tendsto_integral_of_tendsto_bind_map_infinitePi hG hΦ hΛ hlim (S := Unit)
    (e := fun _ => k) (injective_of_subsingleton _) hg (F := fun i ω ρ => F i ω (ρ ()))
    (fun i => (hF i).comp (by fun_prop : Measurable fun q : Ω i × (Unit → X i) => (q.1, q.2 ())))
    hgF (hC.mono fun i hi ω ρ => hi ω _)).2.congr fun i => ?_
  exact integral_congr_ae (ae_of_all _ fun ω => integral_pi_unique (ι := Unit) (G i ω) (F i ω))

/-- **An observable of one replica that is constant in the limit converges in mean square.** If the
continuous observable `g` of the array depends only on `ω` and on one replica, through `F i`, and if
`g` is almost surely the constant `c` in the limit, then the mean of `(F i - c) ^ 2` under the
random measures tends to `0`. -/
theorem tendsto_integral_integral_sq_sub_of_ae_eq {ι κ Y : Type*} {l : Filter ι}
    {Ω X : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {G : ∀ i, Ω i → Measure (X i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i))
    {Φ : ∀ i, Ω i → (κ → X i) → Y} (hΦ : ∀ i, Measurable (uncurry (Φ i)))
    {Λ : ι → ProbabilityMeasure Y} {Λ' : ProbabilityMeasure Y}
    (hΛ : ∀ i, (Λ i : Measure Y) =
      (P i).bind fun ω => (infinitePi fun _ : κ => G i ω).map (Φ i ω))
    (hlim : Tendsto Λ l (𝓝 Λ')) {g : Y → ℝ} (hg : Continuous g) (k : κ) {F : ∀ i, Ω i → X i → ℝ}
    (hF : ∀ i, Measurable (uncurry (F i))) (hgF : ∀ i ω (σ : κ → X i), g (Φ i ω σ) = F i ω (σ k))
    {C : ℝ} (hC : ∀ᶠ i in l, ∀ ω x, |F i ω x| ≤ C) {c : ℝ}
    (hc : ∀ᵐ y ∂(Λ' : Measure Y), g y = c) :
    Tendsto (fun i => ∫ ω, ∫ x, (F i ω x - c) ^ 2 ∂G i ω ∂P i) l (𝓝 0) := by
  have h := tendsto_integral_integral_of_tendsto_bind_map_infinitePi hG hΦ hΛ hlim
    (g := fun y => (g y - c) ^ 2) (by fun_prop) k (F := fun i ω x => (F i ω x - c) ^ 2)
    (fun i => ((hF i).sub_const c).pow_const 2) (fun i ω σ => by rw [hgF])
    (C := (C + |c|) ^ 2) (hC.mono fun i hi ω x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by grw [hi ω x])) 2)
  rwa [integral_eq_zero_of_ae (hc.mono fun y hy => by simp [hy])] at h

/-- **If an observable of two replicas concentrates, so do its continuous functions.** Let `D i` be
uniformly bounded observables of two replicas, which are independent samples from the random
probability measure `G i ω`. If the mean of `(D i - c) ^ 2` tends to `0`, then the mean of `g (D i)`
tends to `g c` for every continuous function `g`. -/
theorem tendsto_integral_comp_pair_of_tendsto_integral_sq_sub {ι E : Type*} {l : Filter ι}
    {Ω S : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (S i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {G : ∀ i, Ω i → Measure (S i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → S i → ℝ}
    (hD : ∀ i, Measurable (uncurry (D i))) {K : ℝ} (hK : ∀ i s s', |D i s s'| ≤ K) {g : ℝ → E}
    (hg : Continuous g) {c : ℝ}
    (h : Tendsto (fun i => ∫ ω, ∫ s, ∫ s', (D i s s' - c) ^ 2 ∂G i ω ∂G i ω ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ∫ s, ∫ s', g (D i s s') ∂G i ω ∂G i ω ∂P i) l (𝓝 (g c)) := by
  have := fun i => isProbabilityMeasure_bind (m := P i)
    (measurable_prod_family (hG i) (hG i)).aemeasurable (ae_of_all _ fun ω => inferInstance)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-K) K) hg.continuousOn
  have hgC (i : ι) (s : S i × S i) : ‖g (uncurry (D i) s)‖ ≤ C := hC _ (abs_le.1 (hK i _ _))
  have hgm (i : ι) : StronglyMeasurable fun s => g (uncurry (D i) s) :=
    hg.stronglyMeasurable.comp_measurable (hD i)
  have hDm (i : ι) := ((hD i).sub_const c).stronglyMeasurable
  have hDK (i : ι) (s : S i × S i) : ‖uncurry (D i) s - c‖ ≤ K + |c| :=
    (abs_sub _ _).trans (by grw [uncurry, hK i])
  have hsq (i : ι) := integral_bind_prod (P := P i) (hG i) (hG i) ((hDm i).pow 2)
    (C := (K + |c|) ^ 2) fun s => by
      rw [Pi.pow_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDK i s) 2
  simp only [Pi.pow_apply, uncurry_apply_pair] at hsq
  have h1 := tendsto_integral_abs_of_tendsto_integral_sq (.of_forall fun i =>
    .of_bound (hDm i).aestronglyMeasurable (K + |c|) (ae_of_all _ (hDK i))) (h.congr fun i =>
      (hsq i).symm)
  refine (tendsto_integral_comp_of_tendsto_integral_dist (.of_forall fun i =>
    (Integrable.of_bound (hDm i).aestronglyMeasurable (K + |c|) (ae_of_all _ (hDK i))).abs) h1
      hg.continuousAt (fun i => (hgm i).aestronglyMeasurable)
        (.of_forall fun i => ae_of_all _ (hgC i))).congr fun i => ?_
  exact integral_bind_prod (hG i) (hG i) (hgm i) (hgC i)

/-- If the observables `D i` of one replica are uniformly bounded and the mean of `(D i - c) ^ 2`
under the random probability measures `G i ω` tends to `0`, then the mean of `D i` tends to `c`. -/
theorem tendsto_integral_integral_of_tendsto_integral_sq_sub {ι : Type*} {l : Filter ι}
    {Ω S : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (S i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {G : ∀ i, Ω i → Measure (S i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → ℝ}
    (hD : ∀ i, Measurable (D i)) {K : ℝ} (hK : ∀ i s, |D i s| ≤ K) {c : ℝ}
    (h : Tendsto (fun i => ∫ ω, ∫ s, (D i s - c) ^ 2 ∂G i ω ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ∫ s, D i s ∂G i ω ∂P i) l (𝓝 c) := by
  have h1 := tendsto_integral_comp_pair_of_tendsto_integral_sq_sub hG (D := fun i s _ => D i s)
    (fun i => (hD i).comp measurable_fst) (fun i s _ => hK i s) continuous_id
    (by simpa only [integral_const, probReal_univ, one_smul] using h)
  simpa only [integral_const, probReal_univ, one_smul, id_eq] using h1

/-- **Observables that are uniformly close concentrate at the same point.** If the mean of
`(D' i - c) ^ 2` under the random probability measures `G i ω` tends to `0`, and if
`|D i - D' i| ≤ δ i` for numbers `δ i → 0`, then the mean of `(D i - c) ^ 2` tends to `0`. -/
theorem tendsto_integral_integral_sq_sub_of_abs_sub_le {ι : Type*} {l : Filter ι} {Ω S : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (S i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {G : ∀ i, Ω i → Measure (S i)}
    [∀ i ω, IsProbabilityMeasure (G i ω)] (hG : ∀ i, Measurable (G i)) {D D' : ∀ i, S i → ℝ}
    (hD : ∀ i, Measurable (D i)) (hD' : ∀ i, Measurable (D' i)) {K : ℝ} (hK : ∀ i s, |D i s| ≤ K)
    (hK' : ∀ i s, |D' i s| ≤ K) {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hle : ∀ i s, |D i s - D' i s| ≤ δ i) {c : ℝ}
    (h : Tendsto (fun i => ∫ ω, ∫ s, (D' i s - c) ^ 2 ∂G i ω ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, ∫ s, (D i s - c) ^ 2 ∂G i ω ∂P i) l (𝓝 0) := by
  have hprob (i) : IsProbabilityMeasure ((P i).bind (G i)) :=
    isProbabilityMeasure_bind (hG i).aemeasurable (ae_of_all _ fun ω => inferInstance)
  have hint (i) {E : S i → ℝ} (hE : Measurable E) (hEK : ∀ s, |E s| ≤ K) :
      Integrable (fun s => (E s - c) ^ 2) ((P i).bind (G i)) :=
    .of_bound (by fun_prop) ((K + |c|) ^ 2) (ae_of_all _ fun s => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (by grw [hEK s])) 2)
  have e (i) {E : S i → ℝ} (hE : Measurable E) (hEK : ∀ s, |E s| ≤ K) :=
    Measure.integral_bind (hG i).aemeasurable (hint i hE hEK)
  replace h := h.congr fun i => (e i (hD' i) (hK' i)).symm
  refine Tendsto.congr (fun i => e i (hD i) (hK i)) ?_
  refine squeeze_zero (fun i => integral_nonneg fun s => sq_nonneg _) (fun i => ?_)
    (by simpa using (h.const_mul 2).add ((hδ.pow 2).const_mul 2))
  calc _ ≤ ∫ s, (2 * (D' i s - c) ^ 2 + 2 * δ i ^ 2) ∂(P i).bind (G i) := by
        refine integral_mono (hint i (hD i) (hK i))
          (((hint i (hD' i) (hK' i)).const_mul 2).add (integrable_const _)) fun s => ?_
        have h1 : (D i s - D' i s) ^ 2 ≤ δ i ^ 2 :=
          sq_le_sq' (abs_le.1 (hle i s)).1 (abs_le.1 (hle i s)).2
        dsimp only
        linarith [sq_nonneg ((D i s - D' i s) - (D' i s - c))]
    _ = _ := by
        rw [integral_add ((hint i (hD' i) (hK' i)).const_mul 2) (integrable_const _)]
        simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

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

/-- **The laws of arrays with values in a compact set have a convergent subsequence.** The array is
computed only from a sample of a random probability measure. This is
`exists_tendsto_ultrafilter_bind_map_infinitePi` for sequences, with the laws themselves as part of
the conclusion. -/
theorem exists_subseq_tendsto_map_bind_infinitePi {κ Y : Type*} {Ω S : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (S n)] [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [TopologicalSpace.SeparableSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Measure (S n)} [∀ n ω, IsProbabilityMeasure (G n ω)]
    (hG : ∀ n, Measurable (G n)) {Φ : ∀ n, (κ → S n) → Y} (hΦ : ∀ n, Measurable (Φ n)) {K : Set Y}
    (hK : IsCompact K) (hΦK : ∀ n σ, Φ n σ ∈ K) :
    ∃ (Λ : ℕ → ProbabilityMeasure Y) (φ : ℕ → ℕ) (Γ : ProbabilityMeasure Y),
      (∀ n, (Λ n : Measure Y) =
        ((P n).bind fun ω => infinitePi fun _ : κ => G n ω).map (Φ n)) ∧
      StrictMono φ ∧ Tendsto (fun j => Λ (φ j)) atTop (𝓝 Γ) := by
  let Λ (n) : ProbabilityMeasure Y :=
    ⟨((P n).bind fun ω => infinitePi fun _ : κ => G n ω).map (Φ n),
    isProbabilityMeasure_map_bind_infinitePi (hG n) (hΦ n)⟩
  obtain ⟨φ, Γ, hφ, -, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK Λ
    fun n => (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <|
      (ae_map_iff (hΦ n).aemeasurable hK.isClosed.measurableSet).2 (ae_of_all _ (hΦK n))
  exact ⟨Λ, φ, Γ, fun _ => rfl, hφ, hlim⟩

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

/-- **Markov's inequality for random measures, in the limit.** If the mean distance of the bounded
observable `D i` to `c` tends to zero, first under the random measure `G i a` and then in `a`, then
so does the mean mass of the points at which this distance is at least `ε`. -/
theorem _root_.ProbabilityTheory.tendsto_integral_measureReal_le_dist
    {ι E : Type*} {l : Filter ι} {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (A i)] [PseudoMetricSpace E] {μ : ∀ i, Measure (A i)}
    [∀ i, IsFiniteMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → E} {c : E}
    (hD : ∀ i, Measurable fun s => dist (D i s) c) {K : ℝ} (hK : ∀ i s, dist (D i s) c ≤ K)
    (h : Tendsto (fun i => ∫ a, ∫ s, dist (D i s) c ∂G i a ∂μ i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ∫ a, (G i a).real {s | ε ≤ dist (D i s) c} ∂μ i) l (𝓝 0) := by
  have (i : ι) : IsFiniteMeasure ((μ i).bind (G i)) :=
    ⟨by rw [Measure.bind_apply .univ (hG i).aemeasurable]; simp⟩
  have hint (i : ι) : Integrable (fun s => dist (D i s) c) ((μ i).bind (G i)) :=
    .of_bound (hD i).aestronglyMeasurable K (ae_of_all _ fun s => by simpa using hK i s)
  have hB (i : ι) : MeasurableSet {s | ε ≤ dist (D i s) c} :=
    measurableSet_le measurable_const (hD i)
  have h1 := tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall hint)
    (by simpa only [abs_dist, Measure.integral_bind (hG _).aemeasurable (hint _)] using h) hε
  refine h1.congr fun i => ?_
  have h2 : Integrable ({s | ε ≤ dist (D i s) c}.indicator (1 : S i → ℝ)) ((μ i).bind (G i)) :=
    (integrable_const (1 : ℝ)).indicator (hB i)
  simpa only [integral_indicator_one (hB i), abs_dist] using
    Measure.integral_bind (hG i).aemeasurable h2

/-- **Chebyshev's inequality for random measures, in the limit.** If the mean of `(D i - c)²` for
the bounded real observable `D i` tends to zero, first under the random measure `G i a` and then in
`a`, then so does the mean mass of the points with `ε ≤ |D i - c|`. -/
theorem _root_.ProbabilityTheory.tendsto_integral_measureReal_le_abs_sub
    {ι : Type*} {l : Filter ι} {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)} [∀ i, IsFiniteMeasure (μ i)]
    {G : ∀ i, A i → Measure (S i)} [∀ i a, IsProbabilityMeasure (G i a)]
    (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → ℝ} {c : ℝ} (hD : ∀ i, Measurable (D i)) {K : ℝ}
    (hK : ∀ i s, |D i s| ≤ K)
    (h : Tendsto (fun i => ∫ a, ∫ s, (D i s - c) ^ 2 ∂G i a ∂μ i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ∫ a, (G i a).real {s | ε ≤ |D i s - c|} ∂μ i) l (𝓝 0) := by
  have hdist (x : ℝ) : dist ((x - c) ^ 2) 0 = (x - c) ^ 2 := by rw [Real.dist_0_eq_abs, abs_sq]
  have hsq (x : ℝ) : ε ^ 2 ≤ (x - c) ^ 2 ↔ ε ≤ |x - c| := by
    rw [sq_le_sq, abs_of_pos hε]
  have h1 := tendsto_integral_measureReal_le_dist hG (D := fun i s => (D i s - c) ^ 2) (c := 0)
    (fun i => by simpa only [hdist] using ((hD i).sub_const c).pow_const 2) (K := (K + |c|) ^ 2)
    (fun i s => by
      rw [hdist, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by gcongr; exact hK i s)) 2)
    (by simpa only [hdist] using h) (pow_pos hε 2)
  simpa only [hdist, hsq] using h1

/-- **An observable that concentrates converges along the samples.** If the mean distance of the
bounded observable `D i` to `c` tends to zero, first under the random measure `G i a` and then in
`a`, then the values of `D i` at the points of a sample converge to `c` in probability. -/
theorem _root_.ProbabilityTheory.tendsto_asymptoticallyLikely_eval_of_tendsto_integral_dist
    {ι E : Type*} {l : Filter ι} {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (A i)] [PseudoMetricSpace E] {μ : ∀ i, Measure (A i)}
    [∀ i, IsFiniteMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → E} {c : E}
    (hD : ∀ i, Measurable fun s => dist (D i s) c) {K : ℝ} (hK : ∀ i s, dist (D i s) c ≤ K)
    (h : Tendsto (fun i => ∫ a, ∫ s, dist (D i s) c ∂G i a ∂μ i) l (𝓝 0)) {T : Type*} (k : T) :
    Tendsto (fun x : Σ i, T → S i => D x.1 (x.2 k)) (asymptoticallyLikely l fun i =>
      (μ i).bind fun a => Measure.infinitePi fun _ : T => G i a) (𝓝 c) := by
  exact Metric.tendsto_nhds.2 fun ε hε => (eventually_asymptoticallyLikely_eval_notMem hG
    (fun i => measurableSet_le measurable_const (hD i))
    (tendsto_integral_measureReal_le_dist hG hD hK h hε) k).mono
      fun x hx => not_le.1 fun hle => hx (Set.mem_ofPred_eq ▸ hle)

/-- **An observable that concentrates in mean square converges along the samples.** If the mean of
`(D i - c)²` for the bounded real observable `D i` tends to zero, first under the random measure
`G i a` and then in `a`, then the values of `D i` at the points of a sample converge to `c` in
probability. -/
theorem _root_.ProbabilityTheory.tendsto_asymptoticallyLikely_eval_of_tendsto_integral_sq_sub
    {ι : Type*} {l : Filter ι} {S A : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)} [∀ i, IsFiniteMeasure (μ i)]
    {G : ∀ i, A i → Measure (S i)} [∀ i a, IsProbabilityMeasure (G i a)]
    (hG : ∀ i, Measurable (G i)) {D : ∀ i, S i → ℝ} {c : ℝ} (hD : ∀ i, Measurable (D i)) {K : ℝ}
    (hK : ∀ i s, |D i s| ≤ K)
    (h : Tendsto (fun i => ∫ a, ∫ s, (D i s - c) ^ 2 ∂G i a ∂μ i) l (𝓝 0)) {T : Type*} (k : T) :
    Tendsto (fun x : Σ i, T → S i => D x.1 (x.2 k)) (asymptoticallyLikely l fun i =>
      (μ i).bind fun a => Measure.infinitePi fun _ : T => G i a) (𝓝 c) := by
  have hdist (x : ℝ) : dist ((x - c) ^ 2) 0 = (x - c) ^ 2 := by rw [Real.dist_0_eq_abs, abs_sq]
  have h1 := tendsto_asymptoticallyLikely_eval_of_tendsto_integral_dist hG
    (D := fun i s => (D i s - c) ^ 2) (c := 0)
    (fun i => by simpa only [hdist] using ((hD i).sub_const c).pow_const 2) (K := (K + |c|) ^ 2)
    (fun i s => by
      rw [hdist, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by gcongr; exact hK i s)) 2)
    (by simpa only [hdist] using h) k
  have h2 := h1.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at h2
  exact tendsto_iff_dist_tendsto_zero.2 h2

end MeasureTheory.Measure
