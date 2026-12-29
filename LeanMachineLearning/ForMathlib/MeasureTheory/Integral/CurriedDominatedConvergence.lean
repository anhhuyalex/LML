/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Curry
import LeanMachineLearning.ForMathlib.Topology.Order.IteratedLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for iterated limits

Let `F i n → k` almost everywhere, first for `n → ∞` and then for `i` along a countably generated
filter `l`. That is the limit along the curried filter `l.curry atTop`; the limits for a fixed `i`
need not exist. The filter `l.curry atTop` is not countably generated in general, so the usual
theorem on dominated convergence does not apply. This file proves that the integrals converge along
the same filter if the functions have a common integrable bound.

The proof applies the reverse Fatou lemma for `n → ∞` and dominated convergence to the upper limits.

## Main results

* `MeasureTheory.tendsto_lintegral_curry_zero`: functions with values in `[0, ∞]` and the limit `0`.
* `MeasureTheory.tendsto_integral_curry_of_dominated_convergence`: the theorem for the Bochner
  integral.
* `MeasureTheory.aemeasurable_of_tendsto_curry`: an iterated limit of measurable real functions is
  measurable.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}
  [l.IsCountablyGenerated]

/-- **An iterated limit of real functions is measurable,** also if the inner limits do not exist. -/
theorem aemeasurable_of_tendsto_curry [l.NeBot] {F : ι → ℕ → Ω → ℝ} {k : Ω → ℝ}
    (hF : ∀ i n, AEMeasurable (F i n) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun q : ι × ℕ => F q.1 q.2 ω) (l.curry atTop) (𝓝 (k ω))) :
    AEMeasurable k μ :=
  aemeasurable_of_tendsto_metrizable_ae l (fun i => AEMeasurable.limsup (hF i))
    (h.mono fun _ h => h.limsup_curry)

/-- **Dominated convergence to zero for iterated limits,** for functions with values in
`[0, ∞]`. -/
theorem tendsto_lintegral_curry_zero {g : ι → ℕ → Ω → ℝ≥0∞} (hg : ∀ i n, AEMeasurable (g i n) μ)
    (bound : Ω → ℝ≥0∞) (hfin : ∫⁻ ω, bound ω ∂μ ≠ ∞) (hle : ∀ i n, g i n ≤ᵐ[μ] bound)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun q : ι × ℕ => g q.1 q.2 ω) (l.curry atTop) (𝓝 0)) :
    Tendsto (fun q : ι × ℕ => ∫⁻ ω, g q.1 q.2 ω ∂μ) (l.curry atTop) (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫⁻ ω, limsup (fun n => g i n ω) atTop ∂μ) l (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence' bound
      (.of_forall fun i => .limsup (hg i)) (.of_forall fun i => ?_) hfin (h.mono fun ω h => ?_)
    · filter_upwards [ae_all_iff.2 (hle i)] with ω h
      exact limsup_le_of_le (by isBoundedDefault) (.of_forall h)
    · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      filter_upwards [eventually_curry_iff.1 (ENNReal.tendsto_nhds_zero.1 h ε hε)] with i hi
      exact limsup_le_of_le (by isBoundedDefault) hi
  have h2 (i : ι) : limsup (fun n => ∫⁻ ω, g i n ω ∂μ) atTop ≤
      ∫⁻ ω, limsup (fun n => g i n ω) atTop ∂μ := by
    have e : ∀ᵐ ω ∂μ, ∀ n, g i n ω = (hg i n).mk _ ω := ae_all_iff.2 fun n => (hg i n).ae_eq_mk
    simp only [fun n => lintegral_congr_ae (hg i n).ae_eq_mk]
    exact (limsup_lintegral_le bound (fun n => (hg i n).measurable_mk) (fun n =>
      (hg i n).ae_eq_mk.symm.le.trans (hle i n)) hfin).trans_eq
        (lintegral_congr_ae (e.mono fun ω h => by simp only [h]))
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [h1.eventually_lt_const hε] with i hi
  exact (eventually_lt_of_limsup_lt ((h2 i).trans_lt hi)).mono fun _ => le_of_lt

/-- **Dominated convergence for iterated limits.** Let `F i n → k` almost everywhere, first for
`n → ∞` and then for `i` along `l`, and let the norms have a common integrable bound. Then the
integrals converge in the same sense. The limits of `F i n` for a fixed `i` need not exist. -/
theorem tendsto_integral_curry_of_dominated_convergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ι → ℕ → Ω → E} {k : Ω → E} (bound : Ω → ℝ)
    (hF : ∀ i n, AEStronglyMeasurable (F i n) μ) (hk : AEStronglyMeasurable k μ)
    (hb : Integrable bound μ) (hle : ∀ i n, ∀ᵐ ω ∂μ, ‖F i n ω‖ ≤ bound ω)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun q : ι × ℕ => F q.1 q.2 ω) (l.curry atTop) (𝓝 (k ω))) :
    Tendsto (fun q : ι × ℕ => ∫ ω, F q.1 q.2 ω ∂μ) (l.curry atTop) (𝓝 (∫ ω, k ω ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_def.2 fun s _ => mem_curry_iff.2 eventually_bot
  obtain ⟨x, hx⟩ := l.exists_seq_tendsto
  have hkb : ∀ᵐ ω ∂μ, ‖k ω‖ ≤ bound ω := by
    filter_upwards [h, ae_all_iff.2 fun m => ae_all_iff.2 (hle (x m))] with ω h1 h2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := (hx.eventually (eventually_curry_iff.1
      (h1.norm.eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
    obtain ⟨n, hn⟩ := hm.exists
    linarith [h2 m n]
  have hki : Integrable k μ := hb.mono' hk hkb
  have hFi (i : ι) (n : ℕ) : Integrable (F i n) μ := hb.mono' (hF i n) (hle i n)
  have h0 := tendsto_lintegral_curry_zero (l := l) (g := fun i n ω => .ofReal ‖F i n ω - k ω‖)
    (fun i n => ((hF i n).sub hk).norm.aemeasurable.ennreal_ofReal)
    (fun ω => .ofReal (bound ω + bound ω)) (hb.add hb).lintegral_lt_top.ne
    (fun i n => ?_) (h.mono fun ω h => by
      simpa using ENNReal.tendsto_ofReal (h.sub_const (k ω)).norm)
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0))
    rw [← integral_sub (hFi _ _) hki]
    exact norm_integral_le_lintegral_norm _
  · filter_upwards [hle i n, hkb] with ω h1 h2
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add h1 h2))

end MeasureTheory
