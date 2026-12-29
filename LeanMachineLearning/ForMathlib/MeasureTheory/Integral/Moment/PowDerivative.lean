/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Binomial
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Derivatives of moments with respect to a parameter

Let `f t` be a family of random variables that is differentiable in the real parameter `t`.

## Main statements

* `MeasureTheory.hasDerivAt_integral_pow_of_dominated`: the derivative of `t ↦ 𝔼 (f t)^m` is
  `m 𝔼 (f' f^(m-1))`, if near `s` the family is bounded by a variable with a moment of order `2 m`
  and its derivative by a square integrable variable;
* `MeasureTheory.hasDerivAt_integral_sub_pow`: the derivative of the moment `t ↦ 𝔼 (f t - c t)^k`
  about a center that depends on `t`, from the derivatives of the moments about the fixed center
  `c s`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {s : ℝ}

/-- **Differentiation of a moment under the integral.** On a neighbourhood `U` of `s` let `f t ω` be
differentiable in `t` with derivative `f' t ω`, let `|f t| ≤ Y` with `Y ∈ L^(2m)`, and let
`|f' t| ≤ b` with `b ∈ L²`. Then the derivative of `t ↦ 𝔼 (f t)^m` at `s` is
`m 𝔼 (f' s (f s)^(m-1))`. -/
theorem hasDerivAt_integral_pow_of_dominated {f f' : ℝ → Ω → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 s)
    {b Y : Ω → ℝ} {m : ℕ} (hf : ∀ t ∈ U, AEStronglyMeasurable (f t) P)
    (hb : MemLp b 2 P) (hY : MemLp Y (2 * m : ℕ) P)
    (hfY : ∀ᵐ ω ∂P, ∀ t ∈ U, |f t ω| ≤ Y ω) (hf'b : ∀ᵐ ω ∂P, ∀ t ∈ U, |f' t ω| ≤ b ω)
    (hd : ∀ᵐ ω ∂P, ∀ t ∈ U, HasDerivAt (fun t => f t ω) (f' t ω) t) :
    HasDerivAt (fun t => ∫ ω, f t ω ^ m ∂P) (m * ∫ ω, f' s ω * f s ω ^ (m - 1) ∂P) s := by
  have hYm : MemLp Y (2 * (m - 1) : ℕ) P := hY.mono_exponent (by norm_cast; omega)
  have hs := mem_of_mem_nhds hU
  have hint : Integrable (fun ω => f s ω ^ m) P :=
    ((hY.mono_exponent (by norm_cast; omega)).mono' (hf s hs)
      (hfY.mono fun ω h => h s hs)).integrable_pow
  rw [← integral_const_mul]
  refine hasDerivAt_integral_of_dominated_loc_of_hasDerivAt
    (F' := fun t ω => m * (f' t ω * f t ω ^ (m - 1))) (bound := fun ω => m * (b ω * Y ω ^ (m - 1)))
    hU (eventually_of_mem hU fun t ht => (hf t ht).pow m) hint
    ?_ ((hb.integrable_mul_pow _ hYm).const_mul _) ?_
  · filter_upwards [hfY, hf'b] with ω h h' t ht
    have hnorm : ‖(m : ℝ) * (f' t ω * f t ω ^ (m - 1))‖ =
        m * (|f' t ω| * |f t ω| ^ (m - 1)) := by simp
    rw [hnorm]
    gcongr
    · exact (abs_nonneg _).trans (h' t ht)
    · exact h' t ht
    · exact h t ht
  · filter_upwards [hd] with ω h t ht
    exact ((h t ht).fun_pow m).congr_deriv (by ring)

omit [IsFiniteMeasure P] in
/-- **Derivative of a moment about a moving center.** Let `D m` be the derivative at `s` of the
moment `t ↦ 𝔼 (f t - c s)^m` about the fixed center `c s`. Then the derivative at `s` of
`t ↦ 𝔼 (f t - c t)^k` is `D k - k c'(s) 𝔼 (f s - c s)^(k-1)`. -/
theorem hasDerivAt_integral_sub_pow {f : ℝ → Ω → ℝ} {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' s)
    {k : ℕ} {D : ℕ → ℝ} (hint : ∀ᶠ t in 𝓝 s, ∀ m ≤ k, Integrable (fun ω => (f t ω - c s) ^ m) P)
    (hD : ∀ m ≤ k, HasDerivAt (fun t => ∫ ω, (f t ω - c s) ^ m ∂P) (D m) s) :
    HasDerivAt (fun t => ∫ ω, (f t ω - c t) ^ k ∂P)
      (D k - k * c' * ∫ ω, (f s ω - c s) ^ (k - 1) ∂P) s := by
  have hz : HasDerivAt (fun t => c s - c t) (-c') s := hc.const_sub _
  have hsum : (fun t => ∫ ω, (f t ω - c t) ^ k ∂P) =ᶠ[𝓝 s] fun t => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ((c s - c t) ^ i * ∫ ω, (f t ω - c s) ^ (k - i) ∂P) := by
    filter_upwards [hint] with t ht
    have he ω : (f t ω - c t) ^ k = ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((c s - c t) ^ i * (f t ω - c s) ^ (k - i)) := by
      rw [← sub_add_sub_cancel' (c s) (c t) (f t ω), add_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => ((ht _ (Nat.sub_le k i)).const_mul _).const_mul _]
    simp only [integral_const_mul]
  refine ((HasDerivAt.fun_sum fun i _ => ((hz.fun_pow i).mul
    (hD _ (Nat.sub_le k i))).const_mul (k.choose i : ℝ)).congr_of_eventuallyEq hsum).congr_deriv ?_
  simp only [sub_self]
  rw [Finset.sum_choose_mul_deriv_pow_zero k (-c') (fun m => ∫ ω, (f s ω - c s) ^ m ∂P) D]
  ring

end MeasureTheory
