/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.Topology.LipschitzSubsequence
public import TauCeti.Analysis.Convex.Function.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Convergence of free energies along a subsequence, for all coefficients at once

Let `X i` and `b i` be random functions on finite sets, and let `n i > 0`. Suppose that the mean
free energies of `X i` and the observables `b i` are of the order `n i`. Then the mean free energies
of `X i + x b i`, divided by `n i`, converge along a subsequence for every `x`. One subsequence
serves for all `x`. The limit `p` is convex, so it is differentiable at all but countably many
points.

Where `p` is differentiable, `b i / n i` is close to `p' x` for the Gibbs measure with the
coefficient `x` (`ProbabilityTheory.tendsto_integral_integral_abs_div_sub_of_hasDerivAt`). A change
of `X i` that is small compared with `n i` does not change `p`. So the same `x` can be used for all
small perturbations of the energy.

## Main results

* `ProbabilityTheory.exists_convexOn_tendsto_integral_log_sum_exp_div`: the limit `p` along an
  ultrafilter.
* `ProbabilityTheory.exists_subseq_convexOn_tendsto_integral_log_sum_exp_div`: the limit `p` along
  a subsequence.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7, where the limit
  is given by the Parisi formula.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {X b : ∀ i, Ω i → α i → ℝ} {n : ι → ℝ}

/-- **The limit of the free energies along an ultrafilter.** If the mean free energy at `0` and the
functions `b i` are of the order `n i`, then the mean free energies of `X i + x b i`, divided by
`n i`, converge along an ultrafilter for every `x`, and the limit is convex in `x`. -/
theorem exists_convexOn_tendsto_integral_log_sum_exp_div [∀ i, Nonempty (α i)] {U : Ultrafilter ι}
    (hX : ∀ᶠ i in U, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in U, ∀ a, AEMeasurable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in U, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hn : ∀ᶠ i in U, 0 < n i) {C K : ℝ} (hbC : ∀ᶠ i in U, ∀ ω a, |b i ω a| ≤ C * n i)
    (hK : ∀ᶠ i in U, |∫ ω, Real.log (∑ a, Real.exp (X i ω a)) ∂P i| ≤ K * n i) :
    ∃ p : ℝ → ℝ, ConvexOn ℝ Set.univ p ∧ ∀ x, Tendsto (fun i =>
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i) U (𝓝 (p x)) := by
  have hbi : ∀ᶠ i in U, ∀ a, Integrable (fun ω => b i ω a) (P i) := by
    filter_upwards [hb, hbC] with i hb hbC a
    exact .of_bound (hb a).aestronglyMeasurable (C * n i) (ae_of_all _ fun ω => hbC ω a)
  have hlim (x : ℝ) : ∃ y, Tendsto (fun i =>
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i) U (𝓝 y) := by
    suffices h : ∀ᶠ i in U, (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i ∈
        Set.Icc (-(K + |x| * C)) (K + |x| * C) by
      obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map _) (le_principal_iff.2 h)
      exact ⟨y, hy⟩
    filter_upwards [hX, hbi, hZ, hn, hbC, hK] with i hX hb hZ hn hbC hK
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have h := abs_integral_log_sum_exp_add_mul_sub_le hX (fun a => (hb a).aemeasurable) hZ hbC x 0
    simp only [zero_mul, add_zero, sub_zero] at h
    linarith [abs_sub_abs_le_abs_sub (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i)
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a)) ∂P i)]
  choose p hp using hlim
  refine ⟨p, TauCeti.convexOn_of_tendsto (l := (U : Filter ι)) ?_ fun x _ => hp x, hp⟩
  refine Eventually.frequently ?_
  filter_upwards [hX, hbi, hZ, hn] with i hX hb hZ hn
  simp only [div_eq_inv_mul]
  exact (convexOn_integral_log_sum_exp_add_mul hX hb hZ).smul (inv_nonneg.2 hn.le)

/-- **The limit of the free energies along a subsequence.** If the mean free energy at `0` and the
functions `b k` are of the order `n k`, then along a subsequence the mean free energies of
`X k + x b k`, divided by `n k`, converge for every `x`. One subsequence serves for all `x`, and the
limit is convex in `x`. -/
theorem exists_subseq_convexOn_tendsto_integral_log_sum_exp_div {α : ℕ → Type*}
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {X b : ∀ k, Ω k → α k → ℝ}
    {n : ℕ → ℝ} (hX : ∀ k a, AEMeasurable (fun ω => X k ω a) (P k))
    (hb : ∀ k a, AEMeasurable (fun ω => b k ω a) (P k))
    (hZ : ∀ k, Integrable (fun ω => Real.log (∑ a, Real.exp (X k ω a))) (P k))
    (hn : ∀ k, 0 < n k) {C K : ℝ} (hbC : ∀ k ω a, |b k ω a| ≤ C * n k)
    (hK : ∀ k, |∫ ω, Real.log (∑ a, Real.exp (X k ω a)) ∂P k| ≤ K * n k) :
    ∃ (k : ℕ → ℕ) (p : ℝ → ℝ), StrictMono k ∧ ConvexOn ℝ Set.univ p ∧ ∀ x, Tendsto (fun j =>
      (∫ ω, Real.log (∑ a, Real.exp (X (k j) ω a + x * b (k j) ω a)) ∂P (k j)) / n (k j)) atTop
        (𝓝 (p x)) := by
  have hC : 0 ≤ C := by
    obtain ⟨a⟩ := ‹∀ k, Nonempty (α k)› 0
    obtain ⟨ω⟩ := (P 0).nonempty_of_neZero
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hbC 0 ω a)) (hn 0)
  have hlip (k : ℕ) : LipschitzWith C.toNNReal fun x =>
      (∫ ω, Real.log (∑ a, Real.exp (X k ω a + x * b k ω a)) ∂P k) / n k := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, Real.coe_toNNReal C hC, ← sub_div, abs_div, abs_of_pos (hn k)]
    rw [div_le_iff₀ (hn k), mul_right_comm]
    exact abs_integral_log_sum_exp_add_mul_sub_le (hX k) (hb k) (hZ k) (hbC k) x y
  obtain ⟨k, hk, p, -, hp⟩ := LipschitzWith.exists_subseq_tendstoLocallyUniformly hlip (x₀ := 0)
    (y₀ := 0) (C := K) fun k => by
      simpa [abs_div, abs_of_pos (hn k)] using (div_le_iff₀ (hn k)).2 (hK k)
  replace hp (x : ℝ) := (tendstoLocallyUniformlyOn_univ.2 hp).tendsto_at (Set.mem_univ x)
  refine ⟨k, p, hk, TauCeti.convexOn_of_tendsto (l := atTop) (.of_forall fun j => ?_)
    fun x _ => hp x, hp⟩
  simp only [div_eq_inv_mul]
  exact (convexOn_integral_log_sum_exp_add_mul (hX _) (fun a => .of_bound
    (hb _ a).aestronglyMeasurable _ (ae_of_all _ fun ω => hbC _ ω a)) (hZ _)).smul
      (inv_nonneg.2 (hn _).le)

end ProbabilityTheory
