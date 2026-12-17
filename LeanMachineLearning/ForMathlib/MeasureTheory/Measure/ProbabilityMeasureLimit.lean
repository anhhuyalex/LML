/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Subsequential weak limits of probability measures on a compact set

On a separable metrizable space, a sequence of probability measures that all give mass `1` to a
fixed compact set `K` has a weakly convergent subsequence whose limit still gives mass `1` to `K`
(`ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one`).  The proof is Prokhorov's theorem,
in the form that the probability measures concentrated on `K` form a compact set.

A continuous map `T` that fixes every `μ n` also fixes the limit
(`ProbabilityMeasure.map_eq_of_tendsto`): symmetries pass to weak limits. A weak limit of product
laws is a product law (`ProbabilityMeasure.eq_prod_of_tendsto`): independence passes to weak limits.

On a countable product of countable discrete spaces, weak convergence is the convergence of the
probabilities of all patterns on finitely many coordinates
(`ProbabilityMeasure.tendsto_pi_iff_forall_tendsto_pattern`).
-/

@[expose] public section

open Filter Topology TopologicalSpace Set

namespace MeasureTheory.ProbabilityMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetrizableSpace E] [SeparableSpace E] [T2Space E]

/-- **Prokhorov, sequential form.**  A sequence of probability measures on a separable metrizable
space, all concentrated on a compact set `K`, has a weakly convergent subsequence, and the limit is
concentrated on `K`. -/
theorem exists_tendsto_subseq_of_measure_eq_one {K : Set E} (hK : IsCompact K)
    (μ : ℕ → ProbabilityMeasure E) (hμ : ∀ n, (μ n : Measure E) K = 1) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E), StrictMono φ ∧ (ν : Measure E) K = 1 ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hc (ρ : ProbabilityMeasure E) : ρ Kᶜ ≤ 0 ↔ (ρ : Measure E) K = 1 := by
    rw [nonpos_iff_eq_zero, null_iff_toMeasure_null,
      prob_compl_eq_zero_iff hK.isClosed.measurableSet]
  obtain ⟨ν, hν, φ, hφ, h⟩ := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) tendsto_const_nhds (fun _ => hK) (.inr monotone_const)).tendsto_subseq
      (x := μ) fun n _ => (hc _).2 (hμ n)
  exact ⟨φ, ν, hφ, (hc ν).1 (hν 0), h⟩

omit [SeparableSpace E] [T2Space E] in
/-- **Symmetries pass to weak limits:** if a continuous map `T` fixes `μ n` eventually and `μ n → ν`
weakly, then `T` fixes `ν`. -/
theorem map_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} {T : E → E} (hT : Continuous T) (hinv : ∀ᶠ n in l, (μ n).map T = μ n)
    (hlim : Tendsto μ l (𝓝 ν)) : ν.map T = ν :=
  tendsto_nhds_unique ((tendsto_map_of_tendsto_of_continuous μ ν hlim hT).congr' hinv) hlim

/-- **Independence passes to weak limits:** a weak limit of product laws is the product of its
marginals. -/
theorem eq_prod_of_tendsto {ι X Y : Type*} {l : Filter ι} [l.NeBot] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {p : ι → ProbabilityMeasure X} {q : ι → ProbabilityMeasure Y}
    {P : ProbabilityMeasure (X × Y)} (h : Tendsto (fun i => (p i).prod (q i)) l (𝓝 P)) :
    P = (P.map Prod.fst).prod (P.map Prod.snd) := by
  have := ProbabilityMeasure.t2Space (X × Y)
  have h1 := tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst
  have h2 := tendsto_map_of_tendsto_of_continuous _ _ h continuous_snd
  simp only [map_fst_prod, map_snd_prod] at h1 h2
  exact tendsto_nhds_unique h ((continuous_prod.tendsto _).comp (h1.prodMk_nhds h2))

/-- **Weak convergence on a product of discrete spaces.** Let `E i` be countable discrete spaces for
the countably many indices `i`. Probability measures on `Π i, E i` converge weakly if and only if
the probability of every pattern `x i = a i`, `i ∈ s`, on finitely many coordinates converges. -/
theorem tendsto_pi_iff_forall_tendsto_pattern {ι κ : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, Countable (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, DiscreteTopology (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)] {l : Filter κ}
    [l.IsCountablyGenerated] {μ : κ → ProbabilityMeasure (∀ i, E i)}
    {ν : ProbabilityMeasure (∀ i, E i)} :
    Tendsto μ l (𝓝 ν) ↔ ∀ (s : Finset ι) (a : ∀ i, E i),
      Tendsto (fun k => μ k {x | ∀ i ∈ s, x i = a i}) l (𝓝 (ν {x | ∀ i ∈ s, x i = a i})) := by
  classical
  have hs : ∀ (s : Finset ι) (a : ∀ i, E i), {x : ∀ i, E i | ∀ i ∈ s, x i = a i} =
      (s : Set ι).pi fun i => {a i} := fun s a => rfl
  have hopen : ∀ (s : Finset ι) (a : ∀ i, E i), IsOpen {x : ∀ i, E i | ∀ i ∈ s, x i = a i} :=
    fun s a => hs s a ▸ isOpen_set_pi s.finite_toSet fun i _ => isOpen_discrete _
  have hclosed : ∀ (s : Finset ι) (a : ∀ i, E i), IsClosed {x : ∀ i, E i | ∀ i ∈ s, x i = a i} :=
    fun s a => hs s a ▸ isClosed_set_pi fun i _ => isClosed_discrete _
  refine ⟨fun h s a => tendsto_measure_of_null_frontier_of_tendsto h ?_, fun h => ?_⟩
  · rw [IsClopen.frontier_eq ⟨hclosed s a, hopen s a⟩, coeFn_empty]
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (S := {A | ∃ (s : Finset ι) (a : ∀ i, E i), A = {x | ∀ i ∈ s, x i = a i}}) ?_ ?_ ?_ ?_
  · rintro _ ⟨s, a, rfl⟩ _ ⟨t, b, rfl⟩ ⟨y, hy, hy'⟩
    refine ⟨s ∪ t, y, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union] at hy hy' ⊢
    grind
  · rintro _ ⟨s, a, rfl⟩
    exact (hopen s a).measurableSet
  · intro u hu x hx
    obtain ⟨s, v, hv, hvu⟩ := isOpen_pi_iff.1 hu x hx
    exact ⟨_, ⟨s, x, rfl⟩, (hopen s x).mem_nhds fun _ _ => rfl,
      fun y hy => hvu fun i hi => by rw [hy i hi]; exact (hv i hi).2⟩
  · rintro _ ⟨s, a, rfl⟩
    exact h s a

end MeasureTheory.ProbabilityMeasure
