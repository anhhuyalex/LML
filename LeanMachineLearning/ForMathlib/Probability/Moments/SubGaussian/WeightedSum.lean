/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.BoundedCoordinateRows
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square

/-!
# Square-exponential moment of a weighted sum of bounded centred variables

For independent real random variables `X i` with values in `[-1, 1]` and mean zero, and real
weights `a i` with `∑ a i ^ 2 ≤ c`, `exp ((∑ X i a i)² / (4 c))` is integrable with mean at most
`√2` (`integrable_exp_sq_sum_mul_div_and_integral_le`). This is the form of Talagrand's (A.24)
used for one magnetization coordinate in Lemma 4.5.7 (signs `X i`, spins `a i`, `c = N`); it was
first written there (`SpinGlasses/Talagrand/Hopfield/MaxMagnetization.lean`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

/-- **Square-exponential moment of a weighted sum.** For independent `X i` with values in
`[-1, 1]` and mean zero, and weights with `∑ a i ^ 2 ≤ c`, the function
`exp ((∑ X i a i)² / (4 c))` is integrable and its mean is at most `√2`. (For `c = 0` all weights
vanish and the integrand is `1`.) -/
theorem integrable_exp_sq_sum_mul_div_and_integral_le [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (a : ι → ℝ) {c : ℝ} (ha : ∑ i, a i ^ 2 ≤ c) :
    Integrable (fun ω => Real.exp ((∑ i, X i ω * a i) ^ 2 / (4 * c))) P ∧
    ∫ ω, Real.exp ((∑ i, X i ω * a i) ^ 2 / (4 * c)) ∂P ≤ √2 := by
  have hsum0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  rcases (hsum0.trans ha).eq_or_lt with hc | hc
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1
        (le_antisymm (ha.trans_eq hc.symm) hsum0) i (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp only [ha0, mul_zero, Finset.sum_const_zero, ← hc]
    norm_num
  set x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => a i / √c
  have hx : ‖x‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
    simp only [x, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hc.le, ← Finset.sum_div]
    exact (div_le_one hc).2 ha
  have key := (hasSubgaussianMGF_inner_row_one hind hm hb h0 x
    hx).integrable_exp_sq_div_and_integral_le one_ne_zero
  have heq : ∀ ω, ⟪(WithLp.toLp 2 fun i => X i ω : EuclideanSpace ℝ ι), x⟫ ^ 2 /
      (4 * ((1 : ℝ≥0) : ℝ)) = (∑ i, X i ω * a i) ^ 2 / (4 * c) := fun ω => by
    simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, NNReal.coe_one]
    have hs : ∑ i, a i / √c * X i ω = (∑ i, X i ω * a i) / √c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, div_pow, Real.sq_sqrt hc.le]
    field_simp
  simp only [heq] at key
  exact key

end ProbabilityTheory
