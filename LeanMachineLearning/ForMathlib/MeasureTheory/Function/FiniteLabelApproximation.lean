/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TailSetIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Approximation of a random function by finitely many functions

Let `F θ` be a random integrable function, which depends measurably on `θ`. If every `F θ` can be
approximated in `L¹(μ)` by functions of a set `𝒮`, then there are finitely many functions
`ψ 0, …, ψ K` in `𝒮` and a measurable label `τ θ ≤ K` such that the mean over `θ` of the distance of
`F θ` and `ψ (τ θ)` in `L¹(μ)` is small. The label is the first index of a dense sequence that is
close enough, if this index is at most `K`.

## Main results

* `MeasureTheory.exists_seq_forall_exists_integral_norm_sub_lt`: a set of integrable functions
  contains a sequence that is dense in it with respect to the distance of `L¹(μ)`.
* `MeasureTheory.exists_measurable_label_integral_integral_norm_sub_le`: the approximation.
* `MeasureTheory.exists_contDiff_norm_le_integral_norm_sub_lt`: one bounded function is a limit in
  `L¹(μ)` of smooth functions with compact support and the same bound.
* `MeasureTheory.exists_measurable_label_contDiff_integral_integral_norm_sub_le`: a bounded random
  function is approximated by finitely many smooth functions with compact support.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-- A nonempty set of integrable functions contains a sequence that is dense in it with respect to
the distance of `L¹(μ)`, if this space is separable. -/
theorem exists_seq_forall_exists_integral_norm_sub_lt [SecondCountableTopology (Lp E 1 μ)]
    {𝒮 : Set (X → E)} (h𝒮 : 𝒮.Nonempty) (hi : ∀ g ∈ 𝒮, Integrable g μ) :
    ∃ ψ : ℕ → X → E, (∀ n, ψ n ∈ 𝒮) ∧ ∀ g ∈ 𝒮, ∀ ε > 0, ∃ n, ∫ x, ‖g x - ψ n x‖ ∂μ < ε := by
  have := h𝒮.to_subtype
  let u (g : 𝒮) : Lp E 1 μ := (hi g g.property).toL1 g
  let : TopologicalSpace 𝒮 := .induced u inferInstance
  have := (Topology.IsInducing.induced u).secondCountableTopology
  refine ⟨fun n => TopologicalSpace.denseSeq 𝒮 n, fun n => (TopologicalSpace.denseSeq 𝒮 n).property,
    fun g hg ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq 𝒮).exists_mem_open
    ((Metric.isOpen_ball (x := u ⟨g, hg⟩) (ε := ε)).preimage continuous_induced_dom)
    ⟨⟨g, hg⟩, Metric.mem_ball_self hε⟩
  refine ⟨n, ?_⟩
  have h : dist (u ⟨g, hg⟩) (u (TopologicalSpace.denseSeq 𝒮 n)) < ε := by
    rw [dist_comm]; exact hn
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_eq_integral_norm] at h
  refine (integral_congr_ae ?_).trans_lt h
  filter_upwards [Integrable.coeFn_toL1
    ((hi g hg).sub (hi _ (TopologicalSpace.denseSeq 𝒮 n).property))] with x hx
  rw [hx, Pi.sub_apply]

/-- **Approximation of a random function by finitely many functions.** Let `F` be jointly measurable
and integrable, and let every `F θ` be a limit in `L¹(μ)` of functions of the sequence `ψ`. For
every `ε > 0` there is a measurable label `τ`, with finitely many values, such that the mean over
`θ` of the distance of `F θ` and `ψ (τ θ)` in `L¹(μ)` is at most `ε`. -/
theorem exists_measurable_label_integral_integral_norm_sub_le {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] [SFinite μ] {F : Θ → X → E}
    (hF : StronglyMeasurable (uncurry F)) (hFi : Integrable (uncurry F) (ν.prod μ))
    {ψ : ℕ → X → E} (hψ : ∀ n, StronglyMeasurable (ψ n)) (hψi : ∀ n, Integrable (ψ n) μ)
    (h : ∀ θ, ∀ ε > 0, ∃ n, ∫ x, ‖F θ x - ψ n x‖ ∂μ < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (τ : Θ → Fin (K + 1)), Measurable τ ∧
      ∫ θ, ∫ x, ‖F θ x - ψ (τ θ) x‖ ∂μ ∂ν ≤ ε := by
  classical
  let d (n : ℕ) (θ : Θ) : ℝ := ∫ x, ‖F θ x - ψ n x‖ ∂μ
  have hd (n : ℕ) : Measurable (d n) :=
    ((hF.sub ((hψ n).comp_measurable measurable_snd)).norm.integral_prod_right').measurable
  have hd0 (n : ℕ) (θ : Θ) : 0 ≤ d n θ := integral_nonneg fun _ => norm_nonneg _
  have hdi : Integrable (d 0) ν :=
    (hFi.sub ((hψi 0).comp_snd ν)).norm.integral_prod_left
  have hex (θ : Θ) : ∃ n, d n θ < ε / 2 := h θ _ (half_pos hε)
  let m (θ : Θ) : ℕ := Nat.find (hex θ)
  have hm : Measurable m := measurable_find hex fun n => measurableSet_lt (hd n) measurable_const
  -- the part of the types with a large first index
  have hlim := hdi.tendsto_integral_indicator_lt_atTop fun K : ℕ =>
    measurableSet_lt measurable_const hm
  obtain ⟨K, hK⟩ := (hlim.eventually_le_const (half_pos hε)).exists
  let τ (θ : Θ) : Fin (K + 1) := if m θ ≤ K then Fin.ofNat (K + 1) (m θ) else 0
  have hτ : Measurable τ := Measurable.ite (measurableSet_le hm measurable_const)
    ((measurable_of_countable (Fin.ofNat (K + 1))).comp hm) measurable_const
  have hle (θ : Θ) : d (τ θ) θ ≤ ε / 2 + ({θ | K < m θ}.indicator (d 0)) θ := by
    by_cases hθ : m θ ≤ K
    · rw [Set.indicator_of_notMem (not_lt.2 hθ), add_zero]
      simp only [τ, hθ, ite_true, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hθ)]
      exact (Nat.find_spec (hex θ)).le
    · rw [Set.indicator_of_mem (not_le.1 hθ)]
      simp only [τ, hθ, ite_false, Fin.val_zero]
      linarith
  have hi := (integrable_const (μ := ν) (ε / 2)).add
    (hdi.indicator (measurableSet_lt measurable_const hm : MeasurableSet {θ | K < m θ}))
  refine ⟨K, τ, hτ, (integral_mono_of_nonneg (ae_of_all _ fun θ => hd0 _ _) hi
    (ae_of_all _ hle)).trans ?_⟩
  refine (integral_add (integrable_const _) (hdi.indicator
    (measurableSet_lt measurable_const hm))).trans_le ?_
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-! ### Smooth functions -/

section Smooth

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {lam : Measure V} [lam.IsAddHaarMeasure] {μ : Measure V} [IsFiniteMeasure μ] {B ε : ℝ}

/-- **A bounded function is a limit in `L¹(μ)` of smooth functions with compact support and the same
bound,** if the finite measure `μ` is absolutely continuous. -/
theorem exists_contDiff_norm_le_integral_norm_sub_lt (hμ : μ ≪ lam) {f : V → F}
    (hf : StronglyMeasurable f) (hB : ∀ x, ‖f x‖ ≤ B) (hε : 0 < ε) :
    ∃ ψ : V → F, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ‖ψ x‖ ≤ B) ∧
      ∫ x, ‖f x - ψ x‖ ∂μ < ε := by
  have hfl : LocallyIntegrable f lam := (locallyIntegrable_const B).mono hf.aestronglyMeasurable
    (ae_of_all _ fun x => (hB x).trans (le_abs_self B))
  obtain ⟨g, hg, hgc, hgb, hlim⟩ := hfl.exists_seq_contDiff_tendsto_ae
  have hgB (n : ℕ) (x : V) : ‖g n x‖ ≤ B := hgb n x B fun y _ => hB y
  have h : Tendsto (fun n => ∫ x, ‖f x - g n x‖ ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖f x - g n x‖) (f := fun _ => (0 : ℝ)) (fun _ => B + B)
      (fun n => (hf.aestronglyMeasurable.sub (hg n).continuous.aestronglyMeasurable).norm)
      (integrable_const _) (fun n => ae_of_all _ fun x => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hB x) (hgB n x)))
      (Eventually.mono (hμ.ae_le hlim) fun x hx => by simpa using (hx.const_sub (f x)).norm)
    rwa [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨g n, hg n, hgc n, hgB n, hn⟩

/-- **Approximation of a bounded random function by finitely many smooth functions.** Let `f θ` be a
random function with the bound `B`, which is jointly measurable, and let `μ` be a finite absolutely
continuous measure. For every `ε > 0` there are finitely many smooth functions `ψ k` with compact
support and the bound `B`, and a measurable label `τ`, such that the mean over `θ` of the distance
of `f θ` and `ψ (τ θ)` in `L¹(μ)` is at most `ε`. -/
theorem exists_measurable_label_contDiff_integral_integral_norm_sub_le
    [SecondCountableTopology F] {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] (hμ : μ ≪ lam) {f : Θ → V → F} (hf : StronglyMeasurable (uncurry f))
    (hB : ∀ θ x, ‖f θ x‖ ≤ B) (hε : 0 < ε) :
    ∃ (K : ℕ) (τ : Θ → Fin (K + 1)) (ψ : Fin (K + 1) → V → F), Measurable τ ∧
      (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧ (∀ k x, ‖ψ k x‖ ≤ B) ∧
        ∫ θ, ∫ x, ‖f θ x - ψ (τ θ) x‖ ∂μ ∂ν ≤ ε := by
  obtain ⟨θ₀⟩ := ν.nonempty_of_neZero
  let 𝒮 : Set (V → F) := {ψ | ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, ‖ψ x‖ ≤ B}
  have h𝒮 : 𝒮.Nonempty := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun x => by
    simpa using (norm_nonneg _).trans (hB θ₀ x)⟩
  have hi {ψ : V → F} (hψ : ψ ∈ 𝒮) : Integrable ψ μ :=
    .of_bound hψ.1.continuous.aestronglyMeasurable B (ae_of_all _ hψ.2.2)
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨ψ, hψ, hdense⟩ := exists_seq_forall_exists_integral_norm_sub_lt (μ := μ) h𝒮 fun _ => hi
  have happ (θ : Θ) (δ : ℝ) (hδ : δ > 0) : ∃ n, ∫ x, ‖f θ x - ψ n x‖ ∂μ < δ := by
    have hm : StronglyMeasurable (f θ) := hf.comp_measurable measurable_prodMk_left
    obtain ⟨g, hg1, hg2, hg3, hg⟩ := exists_contDiff_norm_le_integral_norm_sub_lt hμ hm (hB θ)
      (half_pos hδ)
    obtain ⟨n, hn⟩ := hdense g ⟨hg1, hg2, hg3⟩ _ (half_pos hδ)
    have h1 : Integrable (f θ) μ := .of_bound hm.aestronglyMeasurable B (ae_of_all _ (hB θ))
    have h2 := hi (show g ∈ 𝒮 from ⟨hg1, hg2, hg3⟩)
    refine ⟨n, (integral_mono (h1.sub (hi (hψ n))).norm ((h1.sub h2).norm.add
      (h2.sub (hi (hψ n))).norm) fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt ?_⟩
    rw [integral_add' (h1.sub h2).norm (h2.sub (hi (hψ n))).norm]
    simp only [Pi.sub_apply]
    linarith
  obtain ⟨K, τ, hτ, hle⟩ := exists_measurable_label_integral_integral_norm_sub_le (ν := ν) hf
    (.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun p => hB p.1 p.2))
    (fun n => (hψ n).1.continuous.stronglyMeasurable) (fun n => hi (hψ n)) happ hε
  exact ⟨K, τ, fun k => ψ k, hτ, fun k => (hψ k).1, fun k => (hψ k).2.1, fun k => (hψ k).2.2, hle⟩

end Smooth
end MeasureTheory
