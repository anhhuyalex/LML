/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Basic
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw

/-!
# Logarithmic Sobolev constants of laws with a rare state

The chain that redraws from a law `π` on a finite set at every step has spectral gap `1`, whatever
`π` is. Its logarithmic Sobolev constant is bounded by the two-point constant of the mass of any
state. So this constant tends to `0` along laws with a state of vanishing positive mass, for
example for a coin whose probability of heads tends to `0`. Hence logarithmic Sobolev inequalities
are strictly stronger than Poincaré inequalities and modified logarithmic Sobolev inequalities,
which hold with a constant that does not depend on `π`.

## Main results

* `Real.tendsto_twoPointConstant_nhdsGT_zero`: the two-point constant tends to `0` at `0`.
* `ProbabilityTheory.Kernel.tendsto_logSobolevConstant_const`: the logarithmic Sobolev constants
  tend to `0`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Remark 8.16.
-/

open Filter MeasureTheory
open scoped Topology

public section

/-- The two-point constant `(1 - 2 p) / log ((1 - p) / p)` tends to `0` as `p` decreases to `0`. -/
theorem Real.tendsto_twoPointConstant_nhdsGT_zero :
    Tendsto Real.twoPointConstant (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hnum : Tendsto (fun p : ℝ => 1 - 2 * p) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hid.const_mul 2).const_sub 1
  have hden : Tendsto (fun p : ℝ => Real.log ((1 - p) / p)) (𝓝[>] 0) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    simp only [div_eq_mul_inv]
    exact Tendsto.pos_mul_atTop one_pos (by simpa using hid.const_sub 1) tendsto_inv_nhdsGT_zero
  refine (hnum.div_atTop hden).congr' ?_
  filter_upwards [hid.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with p hp
  exact (Real.twoPointConstant_of_ne hp.ne).symm

/-- **The logarithmic Sobolev constant degenerates for a rare state.** Let `π i` be laws on finite
sets, with states `x i` whose masses are positive and tend to `0`. Then the logarithmic Sobolev
constants of the chains that redraw from `π i` tend to `0`. -/
theorem ProbabilityTheory.Kernel.tendsto_logSobolevConstant_const {ι : Type*} {l : Filter ι}
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] {π : ∀ i, Measure (S i)}
    [∀ i, IsProbabilityMeasure (π i)] {x : ∀ i, S i} (hx : ∀ᶠ i in l, (π i).real {x i} ≠ 0)
    (hlim : Tendsto (fun i => (π i).real {x i}) l (𝓝 0)) :
    Tendsto (fun i => (Kernel.const (S i) (π i)).logSobolevConstant (π i)) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun i => logSobolevConstant_nonneg _ _)
    (hx.mono fun i hi => logSobolevConstant_const_le (π i) hi)
    (Real.tendsto_twoPointConstant_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩))
  exact hx.mono fun i hi => measureReal_nonneg.lt_of_ne' hi
