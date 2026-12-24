/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TailSetIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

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
-/

@[expose] public section

open Filter Function Topology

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

end MeasureTheory
