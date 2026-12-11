/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The fundamental theorem of calculus for an averaged family

If `t ↦ Φ p t` is continuous on `[0, 1]` and differentiable on `(0, 1)` with derivative bounded by
a constant uniformly in `p`, then the average `A t = ∫ Φ p t ∂P` over a finite measure `P` is
continuous on `[0, 1]` and differentiable on `(0, 1)` with derivative `∫ deriv (Φ p) t ∂P`.
Consequently, if the averaged derivative is bounded by `C` then `|A 1 - A 0| ≤ C`.

## Main declarations

* `MeasureTheory.hasDerivAt_integral_of_uniform_deriv_bound`: differentiation under the integral
  with a uniform derivative bound.
* `MeasureTheory.abs_integral_sub_le_of_abs_integral_deriv_le`: the endpoint estimate.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Φ : Ω → ℝ → ℝ}

/-- **Differentiation under the integral with a uniform derivative bound.** If every `Φ p` is
differentiable on the open interval `(0, 1)`, `deriv (Φ p)` is bounded by `K` there, and each
`Φ · t` is integrable, then `A t = ∫ Φ p t ∂P` has derivative `∫ deriv (Φ p) t ∂P` at every
`t ∈ (0, 1)`. -/
theorem hasDerivAt_integral_of_uniform_deriv_bound {K : ℝ}
    (hint : ∀ t, Integrable (fun p => Φ p t) P)
    (hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t)
    (hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤ K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ p, Φ p s ∂P) (∫ p, deriv (Φ p) t ∂P) t := by
  have hmem : Ioo (0 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun s p => Φ p s)
    (F' := fun s p => deriv (Φ p) s) (x₀ := t) (s := Ioo (0 : ℝ) 1) hmem
    (Filter.Eventually.of_forall fun s => (hint s).aestronglyMeasurable) (hint t)
    (aestronglyMeasurable_of_hasDerivAt_param
      (ae_of_all _ fun p => (hdiff p t ht).hasDerivAt) fun s => (hint s).aestronglyMeasurable)
    (bound := fun _ => K) (ae_of_all _ fun p s hs => by
      rw [Real.norm_eq_abs]; exact hK p s hs)
    (integrable_const _) (ae_of_all _ fun p s hs => (hdiff p s hs).hasDerivAt)).2

/-- **Endpoint estimate for an averaged family.** Under the hypotheses of
`hasDerivAt_integral_of_uniform_deriv_bound` and continuity of every `Φ p` on `[0, 1]`, if the
averaged derivative satisfies `|∫ deriv (Φ p) t ∂P| ≤ C` for `t ∈ (0, 1)`, then
`|∫ Φ p 1 ∂P - ∫ Φ p 0 ∂P| ≤ C`. -/
theorem abs_integral_sub_le_of_abs_integral_deriv_le {K C : ℝ}
    (hint : ∀ t, Integrable (fun p => Φ p t) P)
    (hcont : ∀ p, ContinuousOn (Φ p) (Icc (0 : ℝ) 1))
    (hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t)
    (hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤ K)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |∫ p, deriv (Φ p) t ∂P| ≤ C) :
    |∫ p, Φ p 1 ∂P - ∫ p, Φ p 0 ∂P| ≤ C := by
  have hlip : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, |Φ p t - Φ p 0| ≤ K * |t - 0| := fun p t ht =>
    abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (hcont p)
      (fun s hs => ⟨_, (hdiff p s hs).hasDerivAt, hK p s hs⟩) ⟨le_rfl, zero_le_one⟩ ht
  have hAc : ContinuousOn (fun s => ∫ p, Φ p s ∂P) (Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun p => |Φ p 0| + K * 1)
      (fun s _ => (hint s).aestronglyMeasurable) (fun s hs => ae_of_all _ fun p => ?_)
      ((hint 0).abs.add (integrable_const _)) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs]
      have h1 := hlip p s hs
      have h2 : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
      have h3 : K * |s - 0| ≤ K * 1 := by
        refine mul_le_mul_of_nonneg_left h2 ?_
        have := hK p (1 / 2) ⟨by norm_num, by norm_num⟩
        exact (abs_nonneg _).trans this
      calc |Φ p s| = |Φ p 0 + (Φ p s - Φ p 0)| := by rw [add_sub_cancel]
        _ ≤ |Φ p 0| + |Φ p s - Φ p 0| := abs_add_le _ _
        _ ≤ |Φ p 0| + K * 1 := by linarith
    · exact hcont p
  have h := abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (C := C) hAc
    (fun t ht => ⟨_, hasDerivAt_integral_of_uniform_deriv_bound hint hdiff hK ht, hC t ht⟩)
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa using h

end MeasureTheory
