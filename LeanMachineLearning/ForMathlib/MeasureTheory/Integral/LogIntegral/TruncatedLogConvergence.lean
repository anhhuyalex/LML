/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From a truncated logarithm in the mean to a random variable in probability

Let `Z i` be random variables and `a i > 0` numbers, for example the number of solutions of a random
system and its size. If `(a i)⁻¹ log (max (exp (-κ a i)) (Z i))` converges in mean to `ℓ > -κ`,
then `Z i` is between `exp (a i (ℓ - ε))` and `exp (a i (ℓ + ε))` with a probability that tends to
one. The truncation at `exp (-κ a i)` makes the logarithm integrable where `Z i` vanishes, and a
limit above `-κ` shows that it is not active.

## Main results

* `Real.mem_Ioo_exp_of_abs_inv_mul_log_max_sub_lt`: the bounds for one number.
* `MeasureTheory.tendsto_measureReal_notMem_Icc_exp`: the bounds in probability.
-/

@[expose] public section

open Filter Topology Set

/-- If `a⁻¹ log (max (exp (-κ a)) p)` differs from `ℓ` by less than `δ ≤ ℓ + κ`, then the truncation
is not active, and `p` is between `exp (a (ℓ - δ))` and `exp (a (ℓ + δ))`. -/
theorem Real.mem_Ioo_exp_of_abs_inv_mul_log_max_sub_lt {a κ ℓ δ p : ℝ} (ha : 0 < a)
    (hδ : δ ≤ ℓ + κ) (h : |a⁻¹ * Real.log (max (Real.exp (-(κ * a))) p) - ℓ| < δ) :
    p ∈ Ioo (Real.exp (a * (ℓ - δ))) (Real.exp (a * (ℓ + δ))) := by
  have hpos := (Real.exp_pos (-(κ * a))).trans_le (le_max_left _ p)
  rw [abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm, inv_mul_lt_iff₀ ha, lt_inv_mul_iff₀ ha,
    Real.log_lt_iff_lt_exp hpos, Real.lt_log_iff_exp_lt hpos] at h
  refine ⟨(lt_max_iff.1 h.2).resolve_left (Real.exp_le_exp.2 ?_).not_gt,
    (le_max_right _ _).trans_lt h.1⟩
  nlinarith

namespace MeasureTheory

/-- **From a truncated logarithm in the mean to bounds in probability.** If
`(a i)⁻¹ log (max (exp (-κ a i)) (Z i))` converges in mean to a number `ℓ > -κ`, then the
probability that `Z i` is not between `exp (a i (ℓ - ε))` and `exp (a i (ℓ + ε))` tends to zero. -/
theorem tendsto_measureReal_notMem_Icc_exp {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Z : ∀ i, Ω i → ℝ} {a : ι → ℝ} {κ ℓ ε : ℝ} (ha : ∀ᶠ i in l, 0 < a i) (hℓ : -κ < ℓ)
    (hε : 0 < ε)
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (max (Real.exp (-(κ * a i))) (Z i ω))) (P i))
    (h : Tendsto (fun i => ∫ ω, |(a i)⁻¹ * Real.log (max (Real.exp (-(κ * a i))) (Z i ω)) - ℓ| ∂P i)
      l (𝓝 0)) :
    Tendsto (fun i => (P i).real
      {ω | Z i ω ∉ Icc (Real.exp (a i * (ℓ - ε))) (Real.exp (a i * (ℓ + ε)))}) l (𝓝 0) := by
  have hδ : 0 < min ε (ℓ + κ) := lt_min hε (neg_lt_iff_pos_add.1 hℓ)
  refine squeeze_zero' (.of_forall fun i => measureReal_nonneg) (ha.mono fun i hi => ?_)
    (tendsto_measureReal_le_abs_of_tendsto_integral_abs
      (hZ.mono fun i hi => (hi.const_mul (a i)⁻¹).sub (integrable_const ℓ)) h hδ)
  refine measureReal_mono fun ω hω => ?_
  by_contra hlt
  have hZω := Real.mem_Ioo_exp_of_abs_inv_mul_log_max_sub_lt hi (min_le_right _ _) (not_le.1 hlt)
  refine hω ⟨(Real.exp_le_exp.2 ?_).trans hZω.1.le, hZω.2.le.trans (Real.exp_le_exp.2 ?_)⟩
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _) hi.le
  · exact mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _) hi.le

end MeasureTheory
