/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LaplaceLogLimit
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature

/-!
# Ratio limit for Laplace integrals and Boltzmann measures

Let `(X, μ)` be a topological measure space, `f : X → ℝ` measurable, and `g : X → E` valued in a
real normed space `E`. If `x₀` lies in the support of `μ`, `f` and `g` are continuous at `x₀`,
`f ≤ f x₀` almost everywhere, `f` is well-separated at `x₀` (every neighbourhood `U` of `x₀` has a
uniform gap `δ > 0` with `f ≤ f x₀ - δ` a.e. outside `U`), and both `exp (β₀ f)` and
`exp (β₀ f) • g` are integrable for some `β₀`, then the tilted average of `g` converges to `g x₀`:
`∫ g d(μ.tilted (β f)) → g x₀`, and equivalently
`(∫ exp (β f) • g dμ) / (∫ exp (β f) dμ) → g x₀` as `β → ∞`.

In particular, on a compact set `K` with a continuous function `f` having a unique maximizer `x₀`,
the well-separation property holds automatically, giving the classical Laplace ratio limit (1.13) on
compact intervals `[a, b]` (Krzakala--Zdeborova, Chapter 1, Section 1.2.2) without differentiability
of `f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

section CompactSeparation

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x₀ : X}

/-- On a compact set `K`, a continuous function `f` with a unique maximizer `x₀` is uniformly
separated below `f x₀` outside every neighbourhood `U` of `x₀`. -/
theorem exists_pos_forall_le_sub_of_isCompact {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hmax : IsMaxOn f K x₀)
    (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∀ x ∈ K, x ∉ U → f x ≤ f x₀ - δ := by
  obtain ⟨V, hVU, hVopen, hx₀V⟩ := mem_nhds_iff.1 hU
  set C : Set X := K \ V
  have hC : IsCompact C := hK.inter_right hVopen.isClosed_compl
  by_cases hne : C.Nonempty
  · obtain ⟨y, hy, hymax⟩ := hC.exists_isMaxOn hne (hf.mono sdiff_subset)
    have hlt : f y < f x₀ := lt_of_le_of_ne (hmax hy.1) fun heq =>
      hy.2 (huniq y hy.1 heq ▸ hx₀V)
    refine ⟨f x₀ - f y, sub_pos.2 hlt, fun x hxK hxU => ?_⟩
    have hxC : x ∈ C := ⟨hxK, fun hxV => hxU (hVU hxV)⟩
    have hxy : f x ≤ f y := hymax hxC
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun x hxK hxU => ?_⟩
    exfalso
    have hxC : x ∈ C := ⟨hxK, fun hxV => hxU (hVU hxV)⟩
    rw [hne] at hxC
    exact hxC

/-- Measure-theoretic version of `exists_pos_forall_le_sub_of_isCompact` for a measure
concentrated on a compact set `K`. -/
theorem exists_pos_ae_le_sub_of_isCompact {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {f : X → ℝ} {x₀ : X} {K : Set X} (hμK : ∀ᵐ x ∂μ, x ∈ K)
    (hK : IsCompact K) (hf : ContinuousOn f K) (hmax : IsMaxOn f K x₀)
    (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_sub_of_isCompact hK hf hmax huniq hU
  exact ⟨δ, hδ, hμK.mono fun x hxK hxU => h x hxK hxU⟩

end CompactSeparation

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {f : X → ℝ} {x₀ : X} {β₀ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : X → E}

omit [CompleteSpace E] in
/-- A point of continuity of `f` which is well separated from the rest (`f ≤ f x₀ - δ` a.e. off
every neighbourhood of `x₀`) is an almost everywhere maximum. -/
theorem ae_le_of_continuousAt_of_ae_separated (hf_cont : ContinuousAt f x₀)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ) :
    ∀ᵐ x ∂μ, f x ≤ f x₀ := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂μ, f x < f x₀ + 1 / (n + 1) := fun n => by
    have hpos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨δ, hδ, hae⟩ := hsep {x | f x < f x₀ + 1 / (n + 1)}
      (hf_cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hpos)))
    filter_upwards [hae] with x hx
    by_contra hc
    have := hx hc
    linarith [not_lt.1 (show ¬ f x < f x₀ + 1 / (n + 1) from hc)]
  filter_upwards [ae_all_iff.2 h] with x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

/-- **Laplace concentration of a Boltzmann measure at a well-separated maximizer.** Let `f` be
measurable, continuous at `x₀ ∈ μ.support`, well-separated outside every
neighbourhood of `x₀`, and `exp (β₀ f)` and `exp (β₀ f) • g` integrable for some `β₀`. If `g` is
continuous at `x₀`, then `∫ g d(μ.tilted (β f)) → g x₀` as `β → ∞`. -/
theorem tendsto_integral_tilted_mul_atTop (hfm : Measurable f)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ) :
    Tendsto (fun β : ℝ => ∫ x, g x ∂(μ.tilted fun x => β * f x)) atTop (𝓝 (g x₀)) := by
  have hexp (β : ℝ) (x : X) : β * f x = -(β * -f x) := by ring
  simp only [hexp β₀] at hint_f hint_g
  simp_rw [hexp]
  refine tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le (e₀ := -f x₀) hfm.neg
    ((ae_le_of_continuousAt_of_ae_separated hf_cont hsep).mono fun x hx => neg_le_neg hx) hint_f
    (fun ε hε => (Measure.mem_support_iff_forall x₀).1 hx₀ _
      (hf_cont.neg.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))) hint_g fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := hsep _ (hg_cont.eventually (Metric.closedBall_mem_nhds (g x₀) hε))
  refine ⟨δ, hδ, h.mono fun x hx hxδ => ?_⟩
  by_contra hc
  linarith only [hxδ, hx fun hm => hc (mem_closedBall_iff_norm.1 hm)]

/-- **Ratio form of Laplace's method** on a general topological measure space, for a vector-valued
observable `g : X → E`: `(∫ exp (β f) • g dμ) / (∫ exp (β f) dμ) → g x₀` as `β → ∞`. -/
theorem tendsto_integral_exp_mul_smul_div_integral_exp_mul_atTop (hfm : Measurable f)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ) :
    Tendsto (fun β : ℝ =>
        (∫ x, Real.exp (β * f x) ∂μ)⁻¹ • ∫ x, Real.exp (β * f x) • g x ∂μ)
      atTop (𝓝 (g x₀)) := by
  refine (tendsto_integral_tilted_mul_atTop hfm hf_cont hg_cont hx₀ hsep hint_f
    hint_g).congr' ?_
  filter_upwards [eventually_ge_atTop β₀] with β _
  rw [integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul, integral_smul]

/-- **Ratio form of Laplace's method (1.13) for a real observable** as `β → ∞`:
`(∫ g exp (β f) dμ) / (∫ exp (β f) dμ) → g x₀`. -/
theorem tendsto_integral_mul_exp_div_integral_exp_atTop {g : X → ℝ} (hfm : Measurable f)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => g x * Real.exp (β₀ * f x)) μ) :
    Tendsto (fun β : ℝ => (∫ x, g x * Real.exp (β * f x) ∂μ) / ∫ x, Real.exp (β * f x) ∂μ)
      atTop (𝓝 (g x₀)) := by
  have hint_g' : Integrable (fun x => Real.exp (β₀ * f x) • g x) μ := by
    simpa [smul_eq_mul, mul_comm] using hint_g
  refine (tendsto_integral_exp_mul_smul_div_integral_exp_mul_atTop hfm hf_cont hg_cont
    hx₀ hsep hint_f hint_g').congr fun β => ?_
  simp only [smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp_rw [mul_comm]

/-- **Ratio form (1.13) along `n : ℕ`** on a general topological measure space. -/
theorem tendsto_integral_mul_exp_natCast_div_integral_exp_atTop {g : X → ℝ} (hfm : Measurable f)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) (hx₀ : x₀ ∈ μ.support)
    (hsep : ∀ U ∈ 𝓝 x₀, ∃ δ > 0, ∀ᵐ x ∂μ, x ∉ U → f x ≤ f x₀ - δ)
    (hint_f : Integrable (fun x => Real.exp (β₀ * f x)) μ)
    (hint_g : Integrable (fun x => g x * Real.exp (β₀ * f x)) μ) :
    Tendsto (fun n : ℕ =>
        (∫ x, g x * Real.exp (n * f x) ∂μ) / ∫ x, Real.exp (n * f x) ∂μ)
      atTop (𝓝 (g x₀)) :=
  (tendsto_integral_mul_exp_div_integral_exp_atTop hfm hf_cont hg_cont hx₀ hsep hint_f
    hint_g).comp tendsto_natCast_atTop_atTop

/-- **Compact-domain specialization of the Laplace ratio limit (1.13)** for a finite measure `μ`
concentrated on a compact set `K`: if `f` is continuous on `K`, `x₀ ∈ K ∩ μ.support` is the unique
maximizer of `f` on `K`, `K ∈ 𝓝 x₀` (so `ContinuousOn f K` gives `ContinuousAt f x₀`), `g` is
continuous at `x₀` and `μ`-integrable, then `(∫ g exp (β f) dμ) / (∫ exp (β f) dμ) → g x₀`. -/
theorem tendsto_integral_mul_exp_div_of_isCompact [IsFiniteMeasure μ] {g : X → ℝ}
    {K : Set X} (hμK : ∀ᵐ x ∂μ, x ∈ K) (hK : IsCompact K) (hfm : Measurable f)
    (hf : ContinuousOn f K) (hKN : K ∈ 𝓝 x₀) (hx₀ : x₀ ∈ μ.support)
    (hmax : IsMaxOn f K x₀) (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀)
    (hg_int : Integrable g μ) (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun β : ℝ => (∫ x, g x * Real.exp (β * f x) ∂μ) / ∫ x, Real.exp (β * f x) ∂μ)
      atTop (𝓝 (g x₀)) :=
  tendsto_integral_mul_exp_div_integral_exp_atTop (β₀ := 0) hfm
    (hf.continuousAt hKN) hg_cont hx₀
    (fun _ hU => exists_pos_ae_le_sub_of_isCompact hμK hK hf hmax huniq hU)
    (by simp)
    (by simpa using hg_int)

end MeasureTheory
