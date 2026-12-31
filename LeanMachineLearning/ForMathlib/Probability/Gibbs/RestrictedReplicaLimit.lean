/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfFiniteBlocks
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicas
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Removing unlikely configurations does not change the limit of the overlaps

Consider random Gibbs measures on finite sets, and samples `σ k` (replicas) from them. Suppose that
the mean Gibbs weight of some configurations tends to zero. If these configurations are removed, the
law of the array of the overlaps `q (σ k) (σ k')` has the same weak limit. In the application the
configurations with an atypical overlap with the teacher are removed.

## Main results

* `MeasureTheory.tendsto_integral_real_count_tilted_not_abs_le`: if an observable concentrates in
  mean square, the mean Gibbs weight of the configurations far from the limit tends to zero.
* `MeasureTheory.abs_le_of_tendsto_integral_sq_sub_count_tilted`: an observable cannot concentrate
  in a region with at most half of the Gibbs mass.
* `MeasureTheory.tendsto_integral_integral_pi_count_tilted_comp_sub`: the averages of an observable
  of finitely many replicas for the restricted systems.
* `MeasureTheory.exists_tendsto_map_pairArray_count_tilted_comp`: the limits of the laws of the
  arrays.
-/

@[expose] public section

open Filter Function ProbabilityTheory Topology

namespace MeasureTheory

section

variable {ι : Type*} {l : Filter ι} {S T Ω : ι → Type*} [∀ i, Finite (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)] [∀ i, Finite (T i)]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {H : ∀ i, Ω i → S i → ℝ}

/-- **An observable that concentrates is rarely far from the limit.** If the mean Gibbs average of
`(D i - m)²` tends to zero and `|m| < ρ`, then the mean Gibbs weight of the configurations with
`ρ < |D i|` tends to zero. The observables `D i` are uniformly bounded. -/
theorem tendsto_integral_real_count_tilted_not_abs_le [∀ i, Nonempty (S i)]
    (hH : ∀ i s, Measurable fun ω => H i ω s) {D : ∀ i, S i → ℝ} {K : ℝ} (hK : ∀ i s, |D i s| ≤ K)
    {m ρ : ℝ} (hm : |m| < ρ)
    (h : Tendsto (fun i => ∫ ω, ∫ s, (D i s - m) ^ 2 ∂Measure.count.tilted (H i ω) ∂P i) l
      (𝓝 0)) :
    Tendsto (fun i => ∫ ω, (Measure.count.tilted (H i ω)).real {s | ¬ |D i s| ≤ ρ} ∂P i) l
      (𝓝 0) := by
  have hprob (i) (ω : Ω i) : IsProbabilityMeasure (Measure.count.tilted (H i ω)) :=
    isProbabilityMeasure_tilted .of_finite
  refine squeeze_zero (fun i => integral_nonneg fun z => measureReal_nonneg) (fun i => ?_)
    (tendsto_integral_measureReal_le_abs_sub (fun i => measurable_count_tilted _ (hH i))
      (fun i => measurable_of_countable _) hK h (sub_pos.2 hm))
  exact integral_mono (integrable_real_count_tilted (fun s => (hH i s).aemeasurable) _)
    (integrable_real_count_tilted (fun s => (hH i s).aemeasurable) _) fun z =>
      measureReal_mono fun s hs => Set.mem_ofPred_eq ▸
        (sub_le_sub_right (not_le.1 hs).le _).trans (abs_sub_abs_le_abs_sub _ _)

/-- **The limit of an observable is not in a region of small mass.** If the mean Gibbs average of
`(D i - m)²` tends to zero and the configurations with `ρ < |D i - x₀|` have at most half of the
Gibbs mass, then `|m - x₀| ≤ ρ`. The observables `D i` are uniformly bounded. -/
theorem abs_le_of_tendsto_integral_sq_sub_count_tilted [l.NeBot] [∀ i, Nonempty (S i)]
    (hH : ∀ i s, Measurable fun ω => H i ω s) {D : ∀ i, S i → ℝ} {K : ℝ} (hK : ∀ i s, |D i s| ≤ K)
    {m x₀ ρ : ℝ} (h : Tendsto (fun i =>
      ∫ ω, ∫ s, (D i s - m) ^ 2 ∂Measure.count.tilted (H i ω) ∂P i) l (𝓝 0))
    (hρ : ∀ᶠ i in l, ∀ ω, (Measure.count.tilted (H i ω)).real {s | ρ < |D i s - x₀|} ≤ 1 / 2) :
    |m - x₀| ≤ ρ := by
  by_contra! hm
  have h0 := tendsto_integral_measureReal_le_abs_sub (fun i => measurable_count_tilted _ (hH i))
    (fun i => measurable_of_countable _) hK h (sub_pos.2 hm)
  obtain ⟨i, hi, hρi⟩ := ((h0.eventually_lt_const one_half_pos).and hρ).exists
  refine hi.not_ge ?_
  have hle (ω : Ω i) :
      1 / 2 ≤ (Measure.count.tilted (H i ω)).real {s | |m - x₀| - ρ ≤ |D i s - m|} := by
    have hcover : (Set.univ : Set (S i)) ⊆
        {s | ρ < |D i s - x₀|} ∪ {s | |m - x₀| - ρ ≤ |D i s - m|} := by
      refine fun s _ => or_iff_not_imp_left.2 fun hs => ?_
      have h1 := abs_sub_abs_le_abs_sub (m - x₀) (D i s - x₀)
      rw [sub_sub_sub_cancel_right, abs_sub_comm m (D i s)] at h1
      exact (sub_le_sub_left (not_lt.1 hs) _).trans h1
    have h1 := (measureReal_mono (μ := Measure.count.tilted (H i ω)) hcover).trans
      (measureReal_union_le _ _)
    rw [probReal_univ] at h1
    linarith [hρi ω]
  simpa using integral_mono (integrable_const (μ := P i) (1 / 2 : ℝ))
    (integrable_real_count_tilted (fun s => (hH i s).aemeasurable) _) hle

/-- **The averages of replicas of the restricted systems.** Let the injective maps
`e i : T i → S i` select configurations such that the mean Gibbs weight of the other configurations
tends to zero. Then the averages of a bounded observable `F i` of finitely many replicas have the
same limit in the systems on `S i` and on `T i`. -/
theorem tendsto_integral_integral_pi_count_tilted_comp_sub [∀ i, Nonempty (S i)]
    (hH : ∀ i s, Measurable fun ω => H i ω s) {e : ∀ i, T i → S i} (he : ∀ i, Injective (e i))
    (hmass : Tendsto (fun i => ∫ ω, (Measure.count.tilted (H i ω)).real (Set.range (e i))ᶜ ∂P i) l
      (𝓝 0)) (J : Type*) [Fintype J] {F : ∀ i, (J → S i) → ℝ} {K : ℝ} (hF : ∀ i σ, |F i σ| ≤ K) :
    Tendsto (fun i => ∫ ω, ∫ σ : J → T i, F i (e i ∘ σ)
        ∂(Measure.pi fun _ => Measure.count.tilted (H i ω ∘ e i)) ∂P i -
      ∫ ω, ∫ σ, F i σ ∂(Measure.pi fun _ => Measure.count.tilted (H i ω)) ∂P i) l (𝓝 0) :=
  squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le
    (abs_integral_integral_pi_count_tilted_comp_sub_le (fun s => (hH i s).aemeasurable) (he i)
      (hF i))) (by simpa using (hmass.const_mul (Fintype.card J : ℝ)).const_mul (2 * K))

/-- **The limit of the overlap arrays of a restricted system.** Let `H i ω` be random energies on
the finite sets `S i`, and let the injective maps `e i : T i → S i` select the remaining
configurations. Suppose that the mean Gibbs weight of the other configurations tends to zero. If the
laws `Λ i` of the arrays `q (σ k) (σ k')`, for samples `σ k` from the Gibbs measures of `H i`,
converge weakly to `Γ`, then so do the laws `Λr i` of the arrays for samples from the Gibbs measures
of the restricted energies `H i ∘ e i`. The function `q` has values in a compact set. -/
theorem exists_tendsto_map_pairArray_count_tilted_comp {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SecondCountableTopology X] [T2Space X] [∀ i, Nonempty (T i)]
    (hH : ∀ i s, Measurable fun ω => H i ω s) {e : ∀ i, T i → S i}
    (he : ∀ i, Injective (e i)) {q : ∀ i, S i → S i → X} {K : Set X} (hK : IsCompact K)
    (hq : ∀ i s s', q i s s' ∈ K)
    (hmass : Tendsto (fun i => ∫ ω, (Measure.count.tilted (H i ω)).real (Set.range (e i))ᶜ ∂P i) l
      (𝓝 0))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → X)} {Γ : ProbabilityMeasure (ℕ → ℕ → X)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → X)) = ((P i).bind fun ω => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted (H i ω)).map fun σ k k' => q i (σ k) (σ k'))
    (hlim : Tendsto Λ l (𝓝 Γ)) : ∃ Λr : ι → ProbabilityMeasure (ℕ → ℕ → X),
      (∀ i, (Λr i : Measure (ℕ → ℕ → X)) = ((P i).bind fun ω => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted (H i ω ∘ e i)).map fun σ k k' => q i (e i (σ k)) (e i (σ k'))) ∧
      Tendsto Λr l (𝓝 Γ) := by
  have hS (i) : Nonempty (S i) := (inferInstance : Nonempty (T i)).map (e i)
  have hqm (i) : Measurable fun (σ : ℕ → S i) k k' => q i (σ k) (σ k') :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' =>
      (measurable_of_countable fun p : S i × S i => q i p.1 p.2).comp
        (by fun_prop : Measurable fun σ : ℕ → S i => (σ k, σ k'))
  have hem (i) : Measurable fun (σ : ℕ → T i) k k' => q i (e i (σ k)) (e i (σ k')) :=
    (hqm i).comp (measurable_pi_iff.2 fun k =>
      (measurable_of_countable (e i)).comp (measurable_pi_apply k))
  have hprob (i) (E : T i → ℝ) : IsProbabilityMeasure (Measure.count.tilted E) :=
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨Λr, hΛr⟩ : ∃ Λr : ι → ProbabilityMeasure (ℕ → ℕ → X), ∀ i,
      (Λr i : Measure (ℕ → ℕ → X)) = ((P i).bind fun ω => Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted (H i ω ∘ e i)).map fun σ k k' => q i (e i (σ k)) (e i (σ k')) :=
    ⟨fun i => ⟨_, Measure.isProbabilityMeasure_map_bind_infinitePi (P := P i)
      (measurable_count_tilted (fun ω => H i ω ∘ e i) fun t => hH i (e i t)) (hem i)⟩,
        fun _ => rfl⟩
  refine ⟨Λr, hΛr, ?_⟩
  have hKc : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => K) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK
  refine ProbabilityMeasure.tendsto_of_forall_tendsto_integral_block hKc (.of_forall fun i =>
    (mem_ae_iff_prob_eq_one hKc.isClosed.measurableSet).1 ?_) fun n F => ?_
  · rw [hΛr i]
    exact (ae_map_iff (hem i).aemeasurable hKc.isClosed.measurableSet).2
      (ae_of_all _ fun σ k _ k' _ => hq i _ _)
  -- the averages of a function of a block are averages of finitely many replicas
  have hF : Continuous fun R : ℕ → ℕ → X => F fun k k' => R k k' :=
    F.continuous.comp (by fun_prop)
  have h2 : Tendsto (fun i => ∫ R, F (fun k k' => R k k') ∂(Λ i : Measure (ℕ → ℕ → X))) l
      (𝓝 (∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → X)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
    (F.compContinuous ⟨fun R k k' => R k k', by fun_prop⟩)
  have h3 := tendsto_integral_integral_pi_count_tilted_comp_sub hH he hmass (Fin n)
    (F := fun i (σ : Fin n → S i) => F fun k k' => q i (σ k) (σ k')) fun i σ =>
      F.norm_coe_le_norm _
  simp only [comp_apply] at h3
  refine (by simpa only [zero_add] using h3.add h2 : Tendsto _ l (𝓝 (∫ R, F (fun k k' => R k k')
    ∂(Γ : Measure (ℕ → ℕ → X))))).congr fun i => ?_
  have h4 := Measure.integral_bind_infinitePi_count_tilted_comp (P := P i)
    (measurable_pi_iff.2 (hH i)).aemeasurable (S := Fin n) Fin.val_injective
      (fun σ => F fun k k' => q i (σ k) (σ k'))
  have h5 := Measure.integral_bind_infinitePi_count_tilted_comp (P := P i)
    (H := fun ω => H i ω ∘ e i)
    (measurable_pi_iff.2 fun t => hH i (e i t)).aemeasurable (S := Fin n) Fin.val_injective
      (fun σ => F fun k k' => q i (e i (σ k)) (e i (σ k')))
  have h6 := integral_map (μ := (P i).bind fun ω => Measure.infinitePi fun _ : ℕ =>
    Measure.count.tilted (H i ω)) (hqm i).aemeasurable hF.aestronglyMeasurable
  have h7 := integral_map (μ := (P i).bind fun ω => Measure.infinitePi fun _ : ℕ =>
    Measure.count.tilted (H i ω ∘ e i)) (hem i).aemeasurable hF.aestronglyMeasurable
  simp only [hΛ i, hΛr i, h6, h7, h4, h5, sub_add_cancel]

end

end MeasureTheory
