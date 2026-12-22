/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SeparableChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SignalConcentration

/-!
# Covering the reference measure of a separable Gaussian channel

If the reference measure is dominated by finitely many pieces (for example its restrictions to a
finite measurable cover), the expected log-partition function is at most the largest expected
log-partition function of a piece, up to a `log |κ|` term from the number of pieces and a
fluctuation term from the sub-Gaussian concentration of each piece.

## Main results

* `MeasureTheory.Measure.le_sum_restrict_of_ae_mem`: a measure is dominated by the sum of its
  restrictions to finitely many sets covering almost every point.
* `ProbabilityTheory.integral_separableLogZ_le_of_cover`: the cover bound for the expected
  log-partition function of a separable Gaussian channel with bounded features.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped NNReal

namespace MeasureTheory.Measure

/-- A measure is dominated by the sum of its restrictions to finitely many sets that cover almost
every point. -/
theorem le_sum_restrict_of_ae_mem {α κ : Type*} [MeasurableSpace α] [Fintype κ] {ν : Measure α}
    {S : κ → Set α} (h : ∀ᵐ x ∂ν, ∃ b, x ∈ S b) : ν ≤ ∑ b, ν.restrict (S b) := by
  have hle := restrict_iUnion_le (μ := ν) (s := S)
  rw [restrict_eq_self_of_ae_mem (h.mono fun x hx => Set.mem_iUnion.2 hx),
    Measure.sum_fintype] at hle
  exact hle

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {α K κ : Type*} [MeasurableSpace α] [Fintype K] [Fintype κ] [Nonempty κ]

/-- **Cover bound for a separable Gaussian channel.** If `ν ≤ ∑ b, G b` with finite nonzero pieces
whose expected log-partition functions are at most `B`, then that of `ν` is at most
`B + log |κ| / t + (∑ k, (A * C) ^ 2) * t` for every `t ∈ (0, 1]`, where `|a k| ≤ A` and the
features are bounded by `C`. -/
theorem integral_separableLogZ_le_of_cover {ν : Measure α} [IsFiniteMeasure ν] [NeZero ν]
    {G : κ → Measure α} [∀ b, IsFiniteMeasure (G b)] [∀ b, NeZero (G b)] (hcover : ν ≤ ∑ b, G b)
    {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {C A : ℝ} (hub : ∀ k x, |u k x| ≤ C)
    (a : K → ℝ) (ha : ∀ k, |a k| ≤ A) (ξ : α) {B : ℝ}
    (hB : ∀ b, ∫ z, separableLogZ (G b) a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) ≤ B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ z, separableLogZ ν a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) ≤
      B + (Real.log (Fintype.card κ) / t + (∑ _k : K, (A * C) ^ 2) * t) := by
  have hAC (k : K) (x : α) : |separableSignal a u x k| ≤ A * C := by
    rw [separableSignal_def, abs_mul]
    exact mul_le_mul (ha k) (hub k x) (abs_nonneg _) ((abs_nonneg _).trans (ha k))
  have hv (x : α) : (separableSignal a u x) ⬝ᵥ (separableSignal a u x) ≤ ∑ _k : K, (A * C) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← abs_mul_abs_self (separableSignal a u x k), ← sq]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAC k x) 2
  have hv0 : 0 ≤ ∑ _k : K, (A * C) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := integral_log_integral_exp_gaussianSignalEnergy_le_of_cover (ν := ν) (G := G)
    hcover (measurable_separableSignal hu a) hv (fun k => separableSignal a u ξ k) hB ht0 ht1
  simp only [separableLogZ_def]
  convert key using 3
  rw [Real.coe_toNNReal _ hv0]
  push_cast
  ring

end ProbabilityTheory
