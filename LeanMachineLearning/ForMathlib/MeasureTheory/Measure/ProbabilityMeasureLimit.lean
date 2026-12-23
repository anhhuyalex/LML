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
in the form that the probability measures concentrated on `K` form a compact set
(`ProbabilityMeasure.isCompact_setOf_measure_eq_one`). They also converge weakly along every
ultrafilter (`ProbabilityMeasure.exists_tendsto_ultrafilter_of_measure_eq_one`).

A continuous map `T` that fixes every `μ n` also fixes the limit
(`ProbabilityMeasure.map_eq_of_tendsto`): symmetries pass to weak limits. If the law of `T` under
`μ n` is carried by a fixed finite set of points with converging masses, the law under the limit has
the limiting masses (`ProbabilityMeasure.map_eq_sum_dirac_of_tendsto`). A weak limit of product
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

omit [PseudoMetrizableSpace E] [SeparableSpace E] in
/-- **Prokhorov's theorem on a compact set.** The probability measures that are concentrated on a
compact set `K` form a compact set. -/
theorem isCompact_setOf_measure_eq_one {K : Set E} (hK : IsCompact K) :
    IsCompact {ν : ProbabilityMeasure E | (ν : Measure E) K = 1} := by
  have hc (ρ : ProbabilityMeasure E) : ρ Kᶜ ≤ 0 ↔ (ρ : Measure E) K = 1 := by
    rw [nonpos_iff_eq_zero, null_iff_toMeasure_null,
      prob_compl_eq_zero_iff hK.isClosed.measurableSet]
  simpa only [hc, forall_const] using
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ : ℕ => 0)
      tendsto_const_nhds (fun _ => hK) (.inr monotone_const)

/-- **Prokhorov, sequential form.**  A sequence of probability measures on a separable metrizable
space, all concentrated on a compact set `K`, has a weakly convergent subsequence, and the limit is
concentrated on `K`. -/
theorem exists_tendsto_subseq_of_measure_eq_one {K : Set E} (hK : IsCompact K)
    (μ : ℕ → ProbabilityMeasure E) (hμ : ∀ n, (μ n : Measure E) K = 1) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E), StrictMono φ ∧ (ν : Measure E) K = 1 ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨ν, hν, φ, hφ, h⟩ := (isCompact_setOf_measure_eq_one hK).tendsto_subseq hμ
  exact ⟨φ, ν, hφ, hν, h⟩

omit [PseudoMetrizableSpace E] [SeparableSpace E] in
/-- **Prokhorov, for ultrafilters.** Probability measures that are eventually concentrated on a
compact set converge weakly along every ultrafilter. -/
theorem exists_tendsto_ultrafilter_of_measure_eq_one {ι : Type*} {U : Ultrafilter ι} {K : Set E}
    (hK : IsCompact K) {μ : ι → ProbabilityMeasure E} (hμ : ∀ᶠ i in U, (μ i : Measure E) K = 1) :
    ∃ ν : ProbabilityMeasure E, Tendsto μ U (𝓝 ν) :=
  ((isCompact_setOf_measure_eq_one hK).ultrafilter_le_nhds (U.map μ)
    (le_principal_iff.2 hμ)).imp fun _ h => h.2

omit [SeparableSpace E] [T2Space E] in
/-- **Symmetries pass to weak limits:** if a continuous map `T` fixes `μ n` eventually and `μ n → ν`
weakly, then `T` fixes `ν`. -/
theorem map_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} {T : E → E} (hT : Continuous T) (hinv : ∀ᶠ n in l, (μ n).map T = μ n)
    (hlim : Tendsto μ l (𝓝 ν)) : ν.map T = ν :=
  tendsto_nhds_unique ((tendsto_map_of_tendsto_of_continuous μ ν hlim hT).congr' hinv) hlim

omit [PseudoMetrizableSpace E] [SeparableSpace E] [T2Space E] in
open scoped _root_.BoundedContinuousFunction in
/-- **Finitely supported laws pass to weak limits.** Let `μ i → ν` weakly and let `T` be a
continuous map into a space where bounded continuous functions determine finite measures. If,
eventually, the law of `T` under `μ i` gives the mass `w i k` to the point `c k`, `k ∈ s` (tested
against bounded continuous functions), and `w i k → w' k ≥ 0`, then the law of `T` under `ν` gives
the mass `w' k` to `c k`. -/
theorem map_eq_sum_dirac_of_tendsto {ι κ Y : Type*} {l : Filter ι} [l.NeBot]
    [TopologicalSpace Y] [MeasurableSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y]
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (hμ : Tendsto μ l (𝓝 ν))
    {T : E → Y} (hT : Continuous T) {s : Finset κ} {c : κ → Y} {w : ι → κ → ℝ} {w' : κ → ℝ}
    (hw : ∀ k ∈ s, Tendsto (fun i => w i k) l (𝓝 (w' k))) (hw' : ∀ k ∈ s, 0 ≤ w' k)
    (hint : ∀ᶠ i in l, ∀ φ : Y →ᵇ ℝ, ∫ x, φ (T x) ∂(μ i : Measure E) = ∑ k ∈ s, w i k * φ (c k)) :
    (ν : Measure E).map T = ∑ k ∈ s, ENNReal.ofReal (w' k) • Measure.dirac (c k) := by
  have : IsFiniteMeasure (∑ k ∈ s, ENNReal.ofReal (w' k) • Measure.dirac (c k)) :=
    ⟨by simp [ENNReal.sum_lt_top]⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hT.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_finsetSum_measure fun k _ =>
      (φ.integrable (Measure.dirac (c k))).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac' _ _ φ.continuous.stronglyMeasurable,
    smul_eq_mul]
  refine tendsto_nhds_unique (tendsto_iff_forall_integral_tendsto.1 hμ
    (φ.compContinuous ⟨T, hT⟩)) ((tendsto_finsetSum _ fun k hk => (hw k hk).mul_const _).congr'
      (hint.mono fun i hi => (hi φ).symm)) |>.trans (Finset.sum_congr rfl fun k hk => ?_)
  rw [ENNReal.toReal_ofReal (hw' k hk)]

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
