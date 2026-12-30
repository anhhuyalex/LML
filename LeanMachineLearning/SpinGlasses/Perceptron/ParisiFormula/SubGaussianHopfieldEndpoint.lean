/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpSlope
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfield
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# The Hopfield model with sub-Gaussian patterns up to the endpoint `v b = 1`

Let the entries of the patterns be independent with variance `1` and sub-Gaussian with the parameter
`v`, for example random signs with `v = 1`. For `v b < 1` the free energy per spin of the Hopfield
model has the same limit as for Gaussian patterns (`GaussianHopfield.lean`). At `v b = 1` the
exponential moments that this proof needs can be infinite. This file proves the limit for
`v b ≤ 1` and every load `α > 0`.

The proof compares two temperatures, for every matrix of patterns. The energy is `b H` with `H ≥ 0`,
so for `0 < s ≤ b` the free energy `F` satisfies
`0 ≤ F b - F s ≤ ((b - s) / s) (N log 2 + F s)`. This needs no bound for `H`. So the free energy
per spin is continuous in `b` uniformly in `N`, and the limits for `s < b` determine the limit at
`b`.

For random signs the bound `b ≤ 1` cannot be improved for small loads: for every `b > 1` the limit
is a different number if `α` is small (`HopfieldSignPatternGap.lean`).

## Main results

* `SpinGlasses.perceptronFreeEnergy_half_mul_sq_sub_mem_Icc`: the comparison of two temperatures.
* `SpinGlasses.tendsto_perceptronParisiValue_half_mul_sq_nhdsLT`: the limit for Gaussian patterns is
  continuous from the left in `b`, for `b ≤ 1`.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`: the limit
  for `v b ≤ 1`, in `L¹` and in mean.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher`: random signs, `b ≤ 1`.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618, for Gaussian patterns. No source was found for the theorems in this file.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

/-- **Two temperatures of the Hopfield model:** for every matrix `x` of patterns and `0 < s ≤ t`,
the free energy at the inverse temperature `t` exceeds the one at `s` by a number between `0` and
`(t - s) / s` times `N log 2` plus the free energy at `s`. -/
theorem perceptronFreeEnergy_half_mul_sq_sub_mem_Icc {N M : ℕ} (x : Fin M → Fin N → ℝ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    perceptronFreeEnergy (fun y => t / 2 * y ^ 2) x -
        perceptronFreeEnergy (fun y => s / 2 * y ^ 2) x ∈
      Icc 0 ((t - s) / s * (N * Real.log 2 + perceptronFreeEnergy (fun y => s / 2 * y ^ 2) x)) := by
  have h := Finset.univ.log_sum_exp_mul_sub_mem_Icc
    (H := fun σ : Fin N → ℤˣ => 1 / (2 * (N : ℝ)) * ∑ a, (∑ i, ((σ i : ℤ) : ℝ) * x a i) ^ 2)
    (fun σ _ => by positivity) hs hst
  have e (r : ℝ) : perceptronFreeEnergy (fun y => r / 2 * y ^ 2) x =
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (r * (1 / (2 * (N : ℝ)) *
        ∑ a, (∑ i, ((σ i : ℤ) : ℝ) * x a i) ^ 2))) - N * Real.log 2 := by
    rw [perceptronFreeEnergy_half_mul_sq, Real.log_mul (by positivity)
      (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne']
    simp only [Real.log_inv, Real.log_pow, neg_add_eq_sub, ← mul_assoc, mul_one_div]
  rw [e, e, sub_sub_sub_cancel_right, add_sub_cancel]
  exact h

variable {α b P : ℝ} {q : ℝ → ℝ} {M : ℕ → ℕ}

/-- **The limit for Gaussian patterns is continuous from the left in the inverse temperature:** let
`0 < b ≤ 1` and `α > 0`, and let `P` be the minimum of `α quadraticPathValue b q` plus the Ising
entropy over the monotone paths `q` with `quadraticPathDenom b q 0 > 0`. Then the variational values
at `s < b` converge to `P` as `s → b`. -/
theorem tendsto_perceptronParisiValue_half_mul_sq_nhdsLT (hb0 : 0 < b) (hb : b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    Tendsto (fun s => perceptronParisiValue (fun y => s / 2 * y ^ 2) α) (𝓝[<] b) (𝓝 P) := by
  have hM := tendsto_natFloor_mul_natCast_div hα.le
  have hPt := tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb0.le hα hq h0 hqP
    hP hM
  have key {s : ℝ} (hs : s ∈ Ioo 0 b) : P - perceptronParisiValue (fun y => s / 2 * y ^ 2) α ∈
      Icc 0 ((b - s) / s * (Real.log 2 + perceptronParisiValue (fun y => s / 2 * y ^ 2) α)) := by
    have hPs := tendsto_integral_perceptronFreeEnergy_half_mul_sq (hs.2.trans_le hb) hM
    have hi (r : ℝ) (N m : ℕ) := integrable_perceptronFreeEnergy_half_mul_sq (M := m) (N := N) r
    constructor
    · refine ge_of_tendsto (hPt.sub hPs) (.of_forall fun N => ?_)
      rw [← mul_sub, ← integral_sub (hi _ _ _) (hi _ _ _)]
      exact mul_nonneg (by positivity) (integral_nonneg fun x =>
        (perceptronFreeEnergy_half_mul_sq_sub_mem_Icc x hs.1 hs.2.le).1)
    · refine le_of_tendsto_of_tendsto (hPt.sub hPs) ((hPs.const_add (Real.log 2)).const_mul _)
        ((eventually_ne_atTop 0).mono fun N hN => ?_)
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      have h1 := integral_mono ((hi b N ⌊α * N⌋₊).sub (hi s N _))
        (((integrable_const _).add (hi s N _)).const_mul _) fun x =>
        (perceptronFreeEnergy_half_mul_sq_sub_mem_Icc x hs.1 hs.2.le).2
      simp only [Pi.sub_apply, Pi.add_apply] at h1
      rw [integral_sub (hi _ _ _) (hi _ _ _), integral_const_mul,
        integral_add (integrable_const _) (hi _ _ _)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 N.cast_nonneg)
      refine (mul_sub _ _ _).symm.trans_le (h2.trans_eq ?_)
      field_simp
  have hlim : Tendsto (fun s => P - (b - s) / s * (Real.log 2 + P)) (𝓝[<] b) (𝓝 P) := by
    have h : ContinuousAt (fun s => P - (b - s) / s * (Real.log 2 + P)) b := by
      have := hb0.ne'
      fun_prop (disch := assumption)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hb0] with s hs
    have h1 := (key hs).2
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right (sub_nonneg.1 (key hs).1) (Real.log 2))
      (div_nonneg (sub_nonneg.2 hs.2.le) hs.1.le)
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hb0] with s hs
    exact sub_nonneg.1 (key hs).1

variable {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {v : ℝ≥0}

/-- **The free energy of the Hopfield model with sub-Gaussian patterns for** `v b ≤ 1`. The entries
of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i` with
variance `1`, which is sub-Gaussian with the parameter `v`. Let `b ≥ 0`, `v b ≤ 1` and `M N / N → α`
with `α > 0`. Then the free energy per spin converges in `L¹` to the limit `P` for Gaussian
patterns: the minimum of `α quadraticPathValue b q` plus the Ising entropy over the monotone paths
`q` with `quadraticPathDenom b q 0 > 0`. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb0 : 0 ≤ b) (hb : v * b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  have hv : 1 ≤ (v : ℝ) := h2 1 0 0 ▸ (hμ 1 0 0).integral_sq_le
  have hb1 : b ≤ 1 := (le_mul_of_one_le_left hb0 hv).trans hb
  rcases hb.lt_or_eq with hb | hb
  · rw [← perceptronParisiValue_half_mul_sq_eq_of_isMinimizer hb0
      ((le_mul_of_one_le_left hb0 hv).trans_lt hb) hα hq h0 hqP hP]
    exact (tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF hμ h2 hb hM).1
  have hb0 : 0 < b := hb0.lt_of_ne' fun e => by simp [e] at hb
  have hPs := tendsto_perceptronParisiValue_half_mul_sq_nhdsLT hb0 hb1 hα hq h0 hqP hP
  simp only [← Real.norm_eq_abs]
  refine tendsto_integral_norm_sub_of_forall_exists fun ε hε => ?_
  have hsmall : Tendsto (fun s => (b - s) / s * (Real.log 2 +
      (perceptronParisiValue (fun y => s / 2 * y ^ 2) α + 1))) (𝓝[<] b) (𝓝 0) := by
    have h : ContinuousAt (fun s => (b - s) / s) b := by
      have := hb0.ne'
      fun_prop (disch := assumption)
    simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((hPs.add_const 1).const_add (Real.log 2))
  obtain ⟨s, hs, h1, h3⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hb0)).and
    ((hsmall.eventually_le_const hε).and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hPs).eventually_le_const hε))).exists
  have hvs : v * s < 1 := hb ▸ mul_lt_mul_of_pos_left hs.2 (one_pos.trans_le hv)
  obtain ⟨h4, h5⟩ := tendsto_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF hμ h2 hvs hM
  refine ⟨fun N x => (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => s / 2 * y ^ 2) x, _, h3, h4, ?_⟩
  filter_upwards [h5.eventually_le_const (lt_add_one _), eventually_ne_atTop 0] with N hN hN0
  have hi (r : ℝ) := integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
    (μ := fun a : Fin (M N) => μ N a) (fun a i => ((hμ N a i).memLp 2).integrable_sq) r
  refine ⟨(hi s).const_mul _, ((hi b).const_mul _).sub ((hi s).const_mul _), le_trans ?_ h1⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have h6 (x : Fin (M N) → Fin N → ℝ) := perceptronFreeEnergy_half_mul_sq_sub_mem_Icc x hs.1 hs.2.le
  calc _ ≤ ∫ x, (b - s) / s * (Real.log 2 + (N : ℝ)⁻¹ *
        perceptronFreeEnergy (fun y => s / 2 * y ^ 2) x)
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) := by
        refine integral_mono (((hi b).const_mul _).sub ((hi s).const_mul _)).norm
          (((integrable_const _).add ((hi s).const_mul _)).const_mul _) fun x => ?_
        have h7 := mul_le_mul_of_nonneg_left (h6 x).2 (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))
        dsimp only
        rw [← mul_sub, Real.norm_of_nonneg (mul_nonneg (by positivity) (h6 x).1)]
        refine h7.trans_eq ?_
        field_simp
    _ ≤ _ := by
        rw [integral_const_mul, integral_add (integrable_const _) ((hi s).const_mul _)]
        simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hN _)
          (div_nonneg (sub_nonneg.2 hs.2.le) hs.1.le)

/-- **The mean free energy per spin with sub-Gaussian patterns,** under the assumptions of
`tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb0 : 0 ≤ b) (hb : v * b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 P) := by
  simp only [← integral_const_mul]
  exact tendsto_integral_of_tendsto_integral_norm_sub
    (.of_forall fun N => (integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
      (fun a i => ((hμ N a i).memLp 2).integrable_sq) b).const_mul _)
    (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF hμ h2 hb0 hb hα hq
      h0 hqP hP hM)

/-- **The Hopfield model with random signs for** `b ≤ 1`: for patterns with independent uniform
signs and `M N / N → α` with `α > 0`, the mean free energy per spin converges to the limit `P` for
Gaussian patterns. This includes the endpoint `b = 1`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
        TauCeti.Probability.rademacherMeasure)) atTop (𝓝 P) :=
  tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF (v := 1)
    (μ := fun _ _ _ => TauCeti.Probability.rademacherMeasure)
    (fun _ _ _ => TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure)
    (fun _ _ _ => by simp [TauCeti.Probability.integral_pow_rademacherMeasure]) hb0
    (by simpa using hb) hα hq h0 hqP hP hM

end SpinGlasses
