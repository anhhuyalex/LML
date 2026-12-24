/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# The first-order condition for a functional of probability measures

Let `F` be a real function of the probability measures on `X`. Suppose that at the measure `μ` it
has a tangent of the form `ν ↦ F μ + a (∫ Ψ dν - ∫ Ψ dμ)` with `a > 0`, that is, `F` lies above this
affine function, and the affine function is the first variation in the directions of the point
masses. This holds for convex functionals with the first variation `a Ψ`. Then `μ` minimizes `F` if
and only if `Ψ` is at least its mean `∫ Ψ dμ` at every point. In this case `Ψ` is equal to its mean
almost everywhere, and on the support of `μ` if `Ψ` is continuous.

## Main results

* `MeasureTheory.forall_le_iff_forall_integral_le_of_tangent`: the first-order condition.
* `MeasureTheory.ae_eq_integral_of_forall_integral_le`,
  `MeasureTheory.eq_integral_of_mem_support_of_forall_integral_le`: complementary slackness.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {F : Measure X → ℝ} {Ψ : X → ℝ} {a : ℝ} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- **The first-order condition for a functional of probability measures.** The functional `F` has
at `μ` the tangent `a (∫ Ψ dν - ∫ Ψ dμ)`, which is the first variation in the directions of the
point masses. Then `μ` minimizes `F` if and only if `Ψ` is at least its mean at every point. -/
theorem forall_le_iff_forall_integral_le_of_tangent (ha : 0 < a)
    (hΨ : ∀ (ν : Measure X) [IsProbabilityMeasure ν], Integrable Ψ ν)
    (htan : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      a * (∫ x, Ψ x ∂ν - ∫ x, Ψ x ∂μ) ≤ F ν - F μ)
    (hvar : ∀ x, Tendsto (fun e : ℝ =>
      (F (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • Measure.dirac x) - F μ) / e) (𝓝[>] 0)
        (𝓝 (a * (Ψ x - ∫ y, Ψ y ∂μ)))) :
    (∀ ν : ProbabilityMeasure X, F μ ≤ F ν) ↔ ∀ x, ∫ y, Ψ y ∂μ ≤ Ψ x := by
  refine ⟨fun h x => ?_, fun h ν => ?_⟩
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (ge_of_tendsto (hvar x) ?_) ha)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    exact div_nonneg (sub_nonneg.2 (h ⟨_, ⟨by
      simp [← ENNReal.ofReal_add (sub_nonneg.2 he.2.le) he.1.le]⟩⟩)) he.1.le
  · have h1 := integral_mono (integrable_const _) (hΨ (ν : Measure X)) h
    rw [integral_const, probReal_univ, one_smul] at h1
    exact sub_nonneg.1 ((mul_nonneg ha.le (sub_nonneg.2 h1)).trans (htan ν))

/-- A function that is at least its mean at every point is almost everywhere equal to its mean. -/
theorem ae_eq_integral_of_forall_integral_le (hΨ : Integrable Ψ μ)
    (h : ∀ x, ∫ y, Ψ y ∂μ ≤ Ψ x) : ∀ᵐ x ∂μ, Ψ x = ∫ y, Ψ y ∂μ := by
  filter_upwards [(integral_eq_zero_iff_of_nonneg (f := fun x => Ψ x - ∫ y, Ψ y ∂μ)
    (fun x => sub_nonneg.2 (h x)) (hΨ.sub (integrable_const _))).1 (by
      rw [integral_sub hΨ (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self])] with x hx
  exact sub_eq_zero.1 hx

/-- A continuous function that is at least its mean at every point is equal to its mean on the
support of the measure. -/
theorem eq_integral_of_mem_support_of_forall_integral_le [TopologicalSpace X]
    (hc : Continuous Ψ) (hΨ : Integrable Ψ μ)
    (h : ∀ x, ∫ y, Ψ y ∂μ ≤ Ψ x) {x : X} (hx : x ∈ μ.support) : Ψ x = ∫ y, Ψ y ∂μ :=
  Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const)
    (ae_eq_integral_of_forall_integral_le hΨ h) hx

end MeasureTheory
