/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.GartnerEllis
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Gärtner–Ellis lower bound for finite sums of Gibbs weights

For finite sets of states `K i`, energies `E i` and a real observable `X i`, a differentiable limit
`P t` of the scaled log-partition functions of the energies `E i + a i t X i` gives an exponential
lower bound on the weight of the states whose observable lies in an open set.

## Main results

* `ProbabilityTheory.eventually_exp_le_sum_exp_filter_of_tendsto_log_sum_exp`

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Theorem 2.3.6.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- **Gärtner–Ellis lower bound for Gibbs weights.** Let
`(a i)⁻¹ log ∑ₖ exp (E i k + a i t X i k) → P t` for every `t`, with `P` differentiable and
`a i → ∞`. If `c < c' ≤ P t - t x` for every `t` and `x` lies in the open set `G`, then eventually
`exp (a i c) ≤ ∑_{k : X i k ∈ G} exp (E i k)`. -/
theorem eventually_exp_le_sum_exp_filter_of_tendsto_log_sum_exp {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} (ha : Tendsto a l atTop) {K : ι → Type*} [∀ i, Fintype (K i)]
    [∀ i, Nonempty (K i)] (E X : ∀ i, K i → ℝ) {P : ℝ → ℝ} (hd : Differentiable ℝ P)
    (hP : ∀ t, Tendsto (fun i => (a i)⁻¹ * Real.log (∑ k, Real.exp (E i k + a i * t * X i k)))
      l (𝓝 (P t)))
    {G : Set ℝ} (hG : IsOpen G) [DecidablePred (· ∈ G)] {x c c' : ℝ} (hx : x ∈ G) (hc : c < c')
    (h : ∀ t, c' ≤ P t - t * x) :
    ∀ᶠ i in l, Real.exp (a i * c) ≤ ∑ k with X i k ∈ G, Real.exp (E i k) := by
  -- the weights as a measure on `ℝ`
  set ν : ι → Measure ℝ := fun i =>
    ∑ k, ENNReal.ofReal (Real.exp (E i k)) • Measure.dirac (X i k) with hν
  have hint (i : ι) (f : ℝ → ℝ) (k : K i) (_ : k ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (Real.exp (E i k)) • Measure.dirac (X i k)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hcgf (i : ι) (s : ℝ) :
      cgf id (ν i) s = Real.log (∑ k, Real.exp (E i k + s * X i k)) := by
    simp [cgf, mgf, hν, integral_finsetSum_measure (hint i _), Real.exp_add,
      Real.exp_nonneg]
  have hG' (i : ι) : ν i G = ENNReal.ofReal (∑ k with X i k ∈ G, Real.exp (E i k)) := by
    simp [hν, hG.measurableSet, indicator_apply, Finset.sum_filter,
      ENNReal.ofReal_sum_of_nonneg, apply_ite ENNReal.ofReal, ite_nonneg, Real.exp_nonneg]
  have hrate : ⨆ t : ℝ, ((t * x - P t : ℝ) : EReal) < ((-c : ℝ) : EReal) :=
    (iSup_le fun t => EReal.coe_le_coe_iff.2 (by linarith [h t])).trans_lt
      (EReal.coe_lt_coe_iff.2 (neg_lt_neg hc))
  have hne (i : ι) : ν i ≠ 0 := fun h0 => by
    have h1 : ∀ k, Real.exp (E i k) ≤ 0 := by simpa [hν] using congr($h0 univ)
    exact (h1 (Classical.arbitrary _)).not_gt (Real.exp_pos _)
  filter_upwards [eventually_exp_le_measure_isOpen_of_differentiable_cgf (ν := ν) ha
    (.of_forall hne) (fun t => .of_forall fun i => integrable_finsetSum_measure.2 (hint i _))
    (by simpa only [hcgf] using hP) hd hG hx hrate] with i hi
  rw [hG', mul_neg, neg_neg] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).1 hi

end ProbabilityTheory
