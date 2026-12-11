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

If `t ↦ Φ p t` takes values in a Banach space, is continuous on `[a, b]` and differentiable on a
neighbourhood of `t` (respectively on `(a, b)`) with derivative bounded in norm by a constant
uniformly in `p`, then the average `A t = ∫ Φ p t ∂P` over a finite measure `P` is
differentiable at `t` with derivative `∫ deriv (Φ p) t ∂P` (respectively continuous on `[a, b]`
and differentiable on `(a, b)`). Consequently, if the averaged derivative is bounded by `C` then
`‖A b - A a‖ ≤ C |b - a|`. The real statements on `(0, 1)` are corollaries.

## Main declarations

* `MeasureTheory.hasDerivAt_integral_of_norm_deriv_le`: differentiation under the integral
  with a uniform derivative bound on a neighbourhood, for values in a Banach space.
* `MeasureTheory.norm_integral_sub_le_of_norm_integral_deriv_le`: the endpoint estimate on a
  compact interval.
* `MeasureTheory.hasDerivAt_integral_of_uniform_deriv_bound`,
  `MeasureTheory.abs_integral_sub_le_of_abs_integral_deriv_le`: the real statements on `(0, 1)`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : Ω → ℝ → E}

/-- **Differentiation under the integral with a uniform derivative bound on a neighbourhood.**
If `Φ · r` is almost everywhere strongly measurable for every `r` and integrable at `t`, and
for almost every `p` the function `Φ p` is differentiable on a neighbourhood `s` of `t` with
`‖deriv (Φ p) r‖ ≤ K` there, then `A r = ∫ Φ p r ∂P` has derivative `∫ deriv (Φ p) t ∂P` at
`t`. The values may lie in any Banach space and the measure is finite. -/
theorem hasDerivAt_integral_of_norm_deriv_le {K : ℝ} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hmeas : ∀ r, AEStronglyMeasurable (fun p => Φ p r) P)
    (hint : Integrable (fun p => Φ p t) P)
    (hdiff : ∀ᵐ p ∂P, ∀ r ∈ s, DifferentiableAt ℝ (Φ p) r)
    (hK : ∀ᵐ p ∂P, ∀ r ∈ s, ‖deriv (Φ p) r‖ ≤ K) :
    HasDerivAt (fun r => ∫ p, Φ p r ∂P) (∫ p, deriv (Φ p) t ∂P) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun r p => Φ p r)
    (F' := fun r p => deriv (Φ p) r) (x₀ := t) (s := s) hs
    (Eventually.of_forall hmeas) hint
    (aestronglyMeasurable_of_hasDerivAt_param
      (hdiff.mono fun _ hp => (hp t (mem_of_mem_nhds hs)).hasDerivAt) hmeas)
    (bound := fun _ => K) (hK.mono fun _ hp r hr => hp r hr) (integrable_const _)
    (hdiff.mono fun _ hp r hr => (hp r hr).hasDerivAt)).2

/-- **Differentiation under the integral with a uniform derivative bound.** If every `Φ p` is
differentiable on the open interval `(0, 1)`, `deriv (Φ p)` is bounded by `K` there, and each
`Φ · t` is integrable, then `A t = ∫ Φ p t ∂P` has derivative `∫ deriv (Φ p) t ∂P` at every
`t ∈ (0, 1)`. -/
theorem hasDerivAt_integral_of_uniform_deriv_bound {Φ : Ω → ℝ → ℝ} {K : ℝ}
    (hint : ∀ t, Integrable (fun p => Φ p t) P)
    (hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t)
    (hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤ K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ p, Φ p s ∂P) (∫ p, deriv (Φ p) t ∂P) t :=
  hasDerivAt_integral_of_norm_deriv_le (Ioo_mem_nhds ht.1 ht.2)
    (fun s => (hint s).aestronglyMeasurable) (hint t) (ae_of_all _ hdiff) (ae_of_all _ hK)

/-- **Endpoint estimate for an averaged family on a compact interval.** Let `a < b`, let every
`Φ p` be continuous on `[a, b]` and differentiable on `(a, b)` with derivative of norm at most
`K`, and each `Φ · t` integrable. If the averaged derivative satisfies
`‖∫ deriv (Φ p) t ∂P‖ ≤ C` for `t ∈ (a, b)`, then `‖∫ Φ p b ∂P - ∫ Φ p a ∂P‖ ≤ C * |b - a|`. -/
theorem norm_integral_sub_le_of_norm_integral_deriv_le {a b K C : ℝ} (hab : a < b)
    (hint : ∀ t, Integrable (fun p => Φ p t) P)
    (hcont : ∀ p, ContinuousOn (Φ p) (Icc a b))
    (hdiff : ∀ p, ∀ t ∈ Ioo a b, DifferentiableAt ℝ (Φ p) t)
    (hK : ∀ p, ∀ t ∈ Ioo a b, ‖deriv (Φ p) t‖ ≤ K)
    (hC : ∀ t ∈ Ioo a b, ‖∫ p, deriv (Φ p) t ∂P‖ ≤ C) :
    ‖∫ p, Φ p b ∂P - ∫ p, Φ p a ∂P‖ ≤ C * |b - a| := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlip : ∀ p, ∀ t ∈ Icc a b, ‖Φ p t - Φ p a‖ ≤ K * |t - a| := fun p t ht =>
    norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (hcont p)
      (fun s hs => ⟨_, (hdiff p s hs).hasDerivAt, hK p s hs⟩) ⟨le_rfl, hab.le⟩ ht
  have hAc : ContinuousOn (fun s => ∫ p, Φ p s ∂P) (Icc a b) := by
    refine continuousOn_of_dominated (bound := fun p => ‖Φ p a‖ + K * (b - a))
      (fun s _ => (hint s).aestronglyMeasurable) (fun s hs => ae_of_all _ fun p => ?_)
      ((hint a).norm.add (integrable_const _)) (ae_of_all _ fun p => hcont p)
    have h1 := hlip p s hs
    have h2 : |s - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.2 hs.1)]; linarith [hs.2]
    have h3 : K * |s - a| ≤ K * (b - a) :=
      mul_le_mul_of_nonneg_left h2 ((norm_nonneg _).trans (hK p _ hmid))
    calc ‖Φ p s‖ = ‖Φ p a + (Φ p s - Φ p a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Φ p a‖ + ‖Φ p s - Φ p a‖ := norm_add_le _ _
      _ ≤ ‖Φ p a‖ + K * (b - a) := by linarith
  exact norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo (C := C) hAc
    (fun t ht => ⟨_, hasDerivAt_integral_of_norm_deriv_le (Ioo_mem_nhds ht.1 ht.2)
      (fun s => (hint s).aestronglyMeasurable) (hint t) (ae_of_all _ hdiff)
      (ae_of_all _ hK), hC t ht⟩)
    (x := a) (y := b) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩

/-- **Endpoint estimate for an averaged family.** Under the hypotheses of
`hasDerivAt_integral_of_uniform_deriv_bound` and continuity of every `Φ p` on `[0, 1]`, if the
averaged derivative satisfies `|∫ deriv (Φ p) t ∂P| ≤ C` for `t ∈ (0, 1)`, then
`|∫ Φ p 1 ∂P - ∫ Φ p 0 ∂P| ≤ C`. -/
theorem abs_integral_sub_le_of_abs_integral_deriv_le {Φ : Ω → ℝ → ℝ} {K C : ℝ}
    (hint : ∀ t, Integrable (fun p => Φ p t) P)
    (hcont : ∀ p, ContinuousOn (Φ p) (Icc (0 : ℝ) 1))
    (hdiff : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (Φ p) t)
    (hK : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1, |deriv (Φ p) t| ≤ K)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |∫ p, deriv (Φ p) t ∂P| ≤ C) :
    |∫ p, Φ p 1 ∂P - ∫ p, Φ p 0 ∂P| ≤ C := by
  simpa using norm_integral_sub_le_of_norm_integral_deriv_le zero_lt_one hint hcont hdiff hK hC

end MeasureTheory
