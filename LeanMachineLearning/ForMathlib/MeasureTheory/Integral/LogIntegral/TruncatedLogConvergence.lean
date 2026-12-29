/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
* `Real.abs_log_max_exp_sub_le`: the effect of the truncation level.
* `MeasureTheory.tendsto_integral_log_exp_neg_add`: the limit of a large penalty.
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

/-- The truncation level `b` changes `log (max (exp b) p)` by at most the change of `b`. -/
theorem Real.abs_log_max_exp_sub_le {b b' p : ℝ} (hb : b' ≤ b) :
    |Real.log (max (Real.exp b) p) - Real.log (max (Real.exp b') p)| ≤ b - b' := by
  have h0 (b : ℝ) : 0 < max (Real.exp b) p := lt_max_of_lt_left (Real.exp_pos b)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (h0 b')
    (max_le_max_right p (Real.exp_le_exp.2 hb)))), sub_le_iff_le_add, ← Real.log_exp (b - b'),
    ← Real.log_mul (Real.exp_pos _).ne' (h0 b').ne']
  refine Real.log_le_log (h0 b) (max_le ?_ ?_)
  · rw [← sub_add_cancel b b', Real.exp_add, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (h0 b').le
      (Real.one_le_exp (sub_nonneg.2 hb)))

namespace MeasureTheory

/-- **The limit of a large penalty.** For almost everywhere `0 < P ≤ 1` with `log P` integrable, the
integrals of `log (exp (-β) + (1 - exp (-β)) P)` converge to the integral of `log P` for
`β → ∞`. The measure is arbitrary. -/
theorem tendsto_integral_log_exp_neg_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → ℝ} (h0 : ∀ᵐ z ∂μ, 0 < P z) (h1 : ∀ᵐ z ∂μ, P z ≤ 1)
    (hi : Integrable (fun z => Real.log (P z)) μ) :
    Tendsto (fun β : ℝ => ∫ z, Real.log (Real.exp (-β) + (1 - Real.exp (-β)) * P z) ∂μ) atTop
      (𝓝 (∫ z, Real.log (P z) ∂μ)) := by
  have hP : AEMeasurable P μ := (Real.measurable_exp.comp_aemeasurable hi.aemeasurable).congr
    (h0.mono fun z hz => Real.exp_log hz)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖Real.log (P z)‖)
    (.of_forall fun β =>
      ((hP.const_mul _).const_add _).log.aestronglyMeasurable) ?_ hi.norm (h0.mono fun z h0 => ?_)
  · filter_upwards [eventually_ge_atTop 0] with β hβ
    filter_upwards [h0, h1] with z h0 h1
    have hb : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hβ)
    have hb0 := Real.exp_pos (-β)
    have h2 : P z ≤ Real.exp (-β) + (1 - Real.exp (-β)) * P z := by
      nlinarith [mul_nonneg hb0.le (sub_nonneg.2 h1)]
    have h3 : Real.exp (-β) + (1 - Real.exp (-β)) * P z ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h1)]
    rw [Real.norm_of_nonpos (Real.log_nonpos (h0.le.trans h2) h3),
      Real.norm_of_nonpos (Real.log_nonpos h0.le h1)]
    exact neg_le_neg (Real.log_le_log h0 h2)
  · have hb : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h := (hb.add ((hb.const_sub 1).mul_const (P z))).log (x := 0 + (1 - 0) * P z)
      (by simpa using h0.ne')
    simpa using h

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
