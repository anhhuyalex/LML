/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Continuity of replica averages

The average of an observable of finitely many replicas is a tilted average for the product measure,
with the energy summed over the replicas. Dominated convergence for tilted averages therefore gives
the convergence of replica averages. The energy of one replica needs an integrable majorant of its
exponential weight, and the observable may be unbounded.

## Main statements

* `MeasureTheory.tendsto_integral_pi_tilted_of_dominated`: convergence along any countably generated
  filter, for a σ-finite measure and observables with values in a normed space.
* `MeasureTheory.continuousOn_integral_pi_tilted_of_le`: continuity in a parameter, for a finite
  measure, energies bounded above and a bounded observable, which may depend on the parameter.
* `MeasureTheory.continuous_integral_count_tilted`,
  `MeasureTheory.continuous_integral_pi_count_tilted`: the case of a finite state space, without
  bounds and for any topological space of parameters.
-/

@[expose] public section

open Filter Topology Function

namespace MeasureTheory

variable {α ι V : Type*} [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure α}

/-- **Dominated convergence for replica averages.** Let the energies `f q` and the replica
observables `Y q` converge almost everywhere along a countably generated filter. If the weights
`exp (f q)` of one replica and the products `exp (∑ i, f q (σ i)) ‖Y q σ‖` have integrable
majorants, then the replica average of `Y q` for the energy `f q` converges to that of `Y₀` for
`f₀`. -/
theorem tendsto_integral_pi_tilted_of_dominated [SigmaFinite μ] {T : Type*} {l : Filter T}
    [l.IsCountablyGenerated] {f : T → α → ℝ} {Y : T → (ι → α) → V} {f₀ g : α → ℝ}
    {h : (ι → α) → ℝ} {Y₀ : (ι → α) → V}
    (hf : ∀ᶠ q in l, AEStronglyMeasurable (fun x => Real.exp (f q x)) μ)
    (hY : ∀ᶠ q in l, AEStronglyMeasurable (Y q) (Measure.pi fun _ : ι => μ))
    (hg : Integrable g μ) (hh : Integrable h (Measure.pi fun _ : ι => μ))
    (hfg : ∀ᶠ q in l, ∀ᵐ x ∂μ, Real.exp (f q x) ≤ g x)
    (hYh : ∀ᶠ q in l, ∀ᵐ σ ∂Measure.pi fun _ : ι => μ,
      Real.exp (∑ i, f q (σ i)) * ‖Y q σ‖ ≤ h σ)
    (hft : ∀ᵐ x ∂μ, Tendsto (fun q => f q x) l (𝓝 (f₀ x)))
    (hYt : ∀ᵐ σ ∂Measure.pi fun _ : ι => μ, Tendsto (fun q => Y q σ) l (𝓝 (Y₀ σ))) :
    Tendsto (fun q => ∫ σ, Y q σ ∂Measure.pi fun _ : ι => μ.tilted (f q)) l
      (𝓝 (∫ σ, Y₀ σ ∂Measure.pi fun _ : ι => μ.tilted f₀)) := by
  -- an almost sure property of one replica holds for all replicas
  have hae {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ σ ∂Measure.pi fun _ : ι => μ, ∀ i, p (σ i) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i).ae hp
  simp only [pi_tilted_eq_tilted_pi]
  refine tendsto_integral_tilted_of_dominated (g := fun σ => ∏ i, g (σ i)) (hf.mono fun q hq => ?_)
    hY (Integrable.fintype_prod fun _ => hg) hh (hfg.mono fun q hq => ?_) hYh
    ((hae hft).mono fun σ hσ => tendsto_finsetSum _ fun i _ => hσ i) hYt
  · simp only [Real.exp_sum]
    exact Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      hq.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i)
  · filter_upwards [hae hq] with σ hσ
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => hσ i

/-- **Continuity of a replica Gibbs average in a parameter.** If the energies `E t` are
measurable, continuous in `t ∈ s` at every point and uniformly bounded above for `t ∈ s`, the
replica average under `μ.tilted (E t)` of a bounded observable `Y t`, which is also continuous in
`t ∈ s` at every point, is continuous on `s`. No lower bound on the energies is needed. -/
theorem continuousOn_integral_pi_tilted_of_le [IsFiniteMeasure μ] {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {s : Set T} {E : T → α → ℝ} (hEm : ∀ t ∈ s, AEMeasurable (E t) μ)
    (hEc : ∀ a, ContinuousOn (fun t => E t a) s) {C : ℝ} (hEb : ∀ t ∈ s, ∀ a, E t a ≤ C)
    {Y : T → (ι → α) → V} (hY : ∀ t ∈ s, AEStronglyMeasurable (Y t) (Measure.pi fun _ : ι => μ))
    (hYc : ∀ σ, ContinuousOn (fun t => Y t σ) s) {K : ℝ} (hYb : ∀ t ∈ s, ∀ σ, ‖Y t σ‖ ≤ K) :
    ContinuousOn (fun t => ∫ σ, Y t σ ∂(Measure.pi fun _ : ι => μ.tilted (E t))) s := fun t ht =>
  tendsto_integral_pi_tilted_of_dominated (g := fun _ => Real.exp C)
    (h := fun _ => Real.exp (Fintype.card ι * C) * K)
    (eventually_mem_nhdsWithin.mono fun r hr => (hEm r hr).exp.aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono hY) (integrable_const _) (integrable_const _)
    (eventually_mem_nhdsWithin.mono fun r hr => ae_of_all _ fun a => Real.exp_le_exp.2 (hEb r hr a))
    (eventually_mem_nhdsWithin.mono fun r hr => ae_of_all _ fun σ => mul_le_mul
      (Real.exp_le_exp.2 ((Finset.sum_le_sum fun i _ => hEb r hr (σ i)).trans_eq (by simp)))
      (hYb r hr σ) (norm_nonneg _) (Real.exp_pos _).le)
    (ae_of_all _ fun a => hEc a t ht) (ae_of_all _ fun σ => hYc σ t ht)

/-- **A finite Gibbs average is continuous in a parameter** when the energy and the observable are,
since it is a finite sum. The parameter space may be any topological space. The state space may be
empty. For infinite state spaces see `tendsto_integral_tilted_of_dominated`. -/
theorem continuous_integral_count_tilted {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : Type*} [TopologicalSpace T] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {g : T → α → ℝ}
    (hg : ∀ a, Continuous fun p => g p a) {Θ : T → α → E} (hΘ : ∀ a, Continuous fun p => Θ p a) :
    Continuous fun p => ∫ a, Θ p a ∂Measure.count.tilted (g p) := by
  have := Fintype.ofFinite α
  simp_rw [integral_count_tilted_smul]
  exact continuous_finsetSum _ fun a _ => ((hg a).rexp.div
    (continuous_finsetSum _ fun b _ => (hg b).rexp) fun p =>
      (Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨a, Finset.mem_univ _⟩).ne').smul (hΘ a)

/-- **A finite replica average is continuous in a parameter** when the energy and the observable
are. The observable may take values in any real Banach space, and the state space may be
empty. -/
theorem continuous_integral_pi_count_tilted {α R E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Type*} [TopologicalSpace T] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype R] {g : T → α → ℝ}
    (hg : ∀ a, Continuous fun p => g p a)
    {Θ : T → (R → α) → E} (hΘ : ∀ σ, Continuous fun p => Θ p σ) :
    Continuous fun p => ∫ σ, Θ p σ ∂(Measure.pi fun _ : R => Measure.count.tilted (g p)) := by
  simp only [Measure.pi_tilted, Measure.pi_count]
  exact continuous_integral_count_tilted
    (fun σ => continuous_finsetSum _ fun i _ => hg (σ i)) hΘ

end MeasureTheory
