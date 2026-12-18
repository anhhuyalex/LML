/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The mean logarithm of a series of nonnegative functions

A free energy `𝔼 log ∑ₐ f a` over a countable set is the limit of the free energies of the finite
subsets. The finite sums are between one positive term `f a₀` and the whole series, and
`log x ≤ x - 1`, so it is enough that the series of the means converges and that `log f a₀` is
integrable. Inequalities for free energies can therefore be proved for finite sets and extended to
countable ones. `Real.abs_log_sum_le_abs_log_of_hasSum_one` is the pointwise bound behind this for
probability weights.
-/

@[expose] public section

open Filter Topology Finset

/-- **The logarithm of a partial sum of probability weights** is between the logarithm of one
of its terms and `0`: if `w i > 0` and `∑ w = 1`, then `|log ∑_{i ∈ L} w i| ≤ |log w a|` for
`a ∈ L`. -/
theorem Real.abs_log_sum_le_abs_log_of_hasSum_one {ι : Type*} {w : ι → ℝ} (hpos : ∀ i, 0 < w i)
    (hsum : HasSum w 1) {L : Finset ι} {a : ι} (ha : a ∈ L) :
    |Real.log (∑ i ∈ L, w i)| ≤ |Real.log (w a)| := by
  have h2 : ∑ i ∈ L, w i ≤ 1 := hsum.tsum_eq ▸ hsum.summable.sum_le_tsum L fun i _ => (hpos i).le
  have hlog_le : Real.log (∑ i ∈ L, w i) ≤ 0 :=
    Real.log_nonpos (Finset.sum_nonneg fun i _ => (hpos i).le) h2
  have hlog_ge : Real.log (w a) ≤ Real.log (∑ i ∈ L, w i) :=
    Real.log_le_log (hpos a) (Finset.single_le_sum (fun i _ => (hpos i).le) ha)
  rw [abs_of_nonpos hlog_le]
  linarith [neg_abs_le (Real.log (w a))]

namespace MeasureTheory

/-- **The mean logarithm of a series is the limit over the finite partial sums.**  Let `f a` be
nonnegative integrable functions with a convergent series of integrals, indexed by a countable set.
If one of them is positive and has an integrable logarithm, then `log ∑' a, f a` is integrable, and
its integral is the limit of the integrals of `log ∑ a ∈ F, f a` over the finite sets `F`. -/
theorem integrable_log_tsum_and_tendsto_integral_log_sum {A Ω : Type*} [Countable A]
    [MeasurableSpace Ω] {P : Measure Ω} {f : A → Ω → ℝ} (h0 : ∀ a, 0 ≤ᵐ[P] f a)
    (hf : ∀ a, Integrable (f a) P) (hs : Summable fun a => ∫ ω, f a ω ∂P) {a₀ : A}
    (ha₀ : ∀ᵐ ω ∂P, 0 < f a₀ ω) (hlog : Integrable (fun ω => Real.log (f a₀ ω)) P) :
    Integrable (fun ω => Real.log (∑' a, f a ω)) P ∧
      Tendsto (fun F : Finset A => ∫ ω, Real.log (∑ a ∈ F, f a ω) ∂P) atTop
        (𝓝 (∫ ω, Real.log (∑' a, f a ω) ∂P)) := by
  have h0' : ∀ᵐ ω ∂P, ∀ a, 0 ≤ f a ω := ae_all_iff.2 h0
  obtain ⟨hsum, hint⟩ := ae_summable_and_integrable_tsum_of_ae_nonneg h0 hf hs
  have hmem : ∀ᶠ F : Finset A in atTop, a₀ ∈ F :=
    (eventually_ge_atTop {a₀}).mono fun F hF => singleton_subset_iff.1 hF
  have hle : ∀ᵐ ω ∂P, ∀ F : Finset A, a₀ ∈ F →
      ‖Real.log (∑ a ∈ F, f a ω)‖ ≤ |Real.log (f a₀ ω)| + ∑' a, f a ω := by
    filter_upwards [h0', ha₀, hsum] with ω hω hpos hsω F hF
    have h1 : f a₀ ω ≤ ∑ a ∈ F, f a ω := single_le_sum (fun a _ => hω a) hF
    have h2 : ∑ a ∈ F, f a ω ≤ ∑' a, f a ω := hsω.sum_le_tsum F fun a _ => hω a
    have h3 := Real.log_le_log hpos h1
    have h4 := Real.log_le_sub_one_of_pos (hpos.trans_le h1)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (f a₀ ω)), abs_nonneg (Real.log (f a₀ ω))]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun F : Finset A => Real.log (∑ a ∈ F, f a ω)) atTop
      (𝓝 (Real.log (∑' a, f a ω))) := by
    filter_upwards [h0', ha₀, hsum] with ω hω hpos hsω
    exact hsω.hasSum.log (hsω.tsum_pos hω a₀ hpos).ne'
  have hm : ∀ F : Finset A, AEStronglyMeasurable (fun ω => Real.log (∑ a ∈ F, f a ω)) P :=
    fun F => (Real.measurable_log.comp_aemeasurable
      (F.aemeasurable_fun_sum fun a _ => (hf a).aemeasurable)).aestronglyMeasurable
  have hb := hlog.abs.add hint
  refine ⟨hb.mono' (Real.measurable_log.comp_aemeasurable hint.aemeasurable).aestronglyMeasurable
    ?_, tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
      (hmem.mono fun F hF => hle.mono fun ω h => h F hF) hb hlim⟩
  filter_upwards [hle, hlim] with ω h1 h2
  exact le_of_tendsto h2.norm (hmem.mono fun F hF => h1 F hF)

/-- **`L¹` convergence of `log ∑_{a ∈ F} f a` to `log ∑' a, f a`.** Under the same hypotheses as
`integrable_log_tsum_and_tendsto_integral_log_sum`, the finite partial-sum log-partitions converge
to the full log-partition function in `L¹(P)`. -/
theorem tendsto_integral_abs_log_sum_sub_log_tsum {A Ω : Type*} [Countable A]
    [MeasurableSpace Ω] {P : Measure Ω} {f : A → Ω → ℝ} (h0 : ∀ a, 0 ≤ᵐ[P] f a)
    (hf : ∀ a, Integrable (f a) P) (hs : Summable fun a => ∫ ω, f a ω ∂P) {a₀ : A}
    (ha₀ : ∀ᵐ ω ∂P, 0 < f a₀ ω) (hlog : Integrable (fun ω => Real.log (f a₀ ω)) P) :
    Tendsto (fun F : Finset A =>
        ∫ ω, |Real.log (∑ a ∈ F, f a ω) - Real.log (∑' a, f a ω)| ∂P) atTop (𝓝 0) := by
  have h0' : ∀ᵐ ω ∂P, ∀ a, 0 ≤ f a ω := ae_all_iff.2 h0
  obtain ⟨hsum, hint⟩ := ae_summable_and_integrable_tsum_of_ae_nonneg h0 hf hs
  have hlog_tsum := (integrable_log_tsum_and_tendsto_integral_log_sum h0 hf hs ha₀ hlog).1
  have hmem : ∀ᶠ F : Finset A in atTop, a₀ ∈ F :=
    (eventually_ge_atTop {a₀}).mono fun F hF => singleton_subset_iff.1 hF
  have hle : ∀ᵐ ω ∂P, ∀ F : Finset A, a₀ ∈ F →
      ‖|Real.log (∑ a ∈ F, f a ω) - Real.log (∑' a, f a ω)|‖ ≤
        |Real.log (f a₀ ω)| + ∑' a, f a ω + |Real.log (∑' a, f a ω)| := by
    filter_upwards [h0', ha₀, hsum] with ω hω hpos hsω F hF
    have h1 : f a₀ ω ≤ ∑ a ∈ F, f a ω := single_le_sum (fun a _ => hω a) hF
    have h2 : ∑ a ∈ F, f a ω ≤ ∑' a, f a ω := hsω.sum_le_tsum F fun a _ => hω a
    have h3 := Real.log_le_log hpos h1
    have h4 := Real.log_le_sub_one_of_pos (hpos.trans_le h1)
    have hF_abs : |Real.log (∑ a ∈ F, f a ω)| ≤ |Real.log (f a₀ ω)| + ∑' a, f a ω := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (Real.log (f a₀ ω)), abs_nonneg (Real.log (f a₀ ω))]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add_left hF_abs _)
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun F : Finset A => |Real.log (∑ a ∈ F, f a ω) - Real.log (∑' a, f a ω)|)
      atTop (𝓝 0) := by
    filter_upwards [h0', ha₀, hsum] with ω hω hpos hsω
    have h1 := hsω.hasSum.log (hsω.tsum_pos hω a₀ hpos).ne'
    simpa [sub_self] using (h1.sub_const (Real.log (∑' a, f a ω))).abs
  have hm : ∀ F : Finset A,
      AEStronglyMeasurable (fun ω => |Real.log (∑ a ∈ F, f a ω) - Real.log (∑' a, f a ω)|) P :=
    fun F => (((Real.measurable_log.comp_aemeasurable
      (F.aemeasurable_fun_sum fun a _ => (hf a).aemeasurable)).aestronglyMeasurable.sub
      hlog_tsum.aestronglyMeasurable).norm)
  have hb : Integrable (fun ω => |Real.log (f a₀ ω)| + ∑' a, f a ω +
      |Real.log (∑' a, f a ω)|) P := (hlog.abs.add hint).add hlog_tsum.abs
  simpa using tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
    (hmem.mono fun F hF => hle.mono fun ω h => h F hF) hb hlim

end MeasureTheory
