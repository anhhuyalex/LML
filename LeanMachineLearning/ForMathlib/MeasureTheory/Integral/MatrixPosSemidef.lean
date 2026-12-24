/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance matrices are positive semidefinite

For the entrywise integral of positive semidefinite matrices use `TauCeti.posSemidef_integral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Matrix

/-- **The covariance matrix of square integrable functions is positive semidefinite.** -/
theorem posSemidef_covariance_of_memLp {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (g : ι → α → ℝ) (hg : ∀ u, MemLp (g u) 2 ν) :
    (Matrix.of fun u v => ∫ a, g u a * g v a ∂ν - (∫ a, g u a ∂ν) * ∫ a, g v a ∂ν).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hi : ∀ u, Integrable (g u) ν := fun u => (hg u).integrable one_le_two
  have hii : ∀ u v, Integrable (fun a => g u a * g v a) ν := fun u v =>
    (hg u).integrable_mul (hg v)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [mul_comm (∫ a, g v a ∂ν)]
    simp_rw [mul_comm (g v _)]
  · set f : α → ℝ := fun a => ∑ u, x u * g u a with hf
    have hfi : MemLp f 2 ν := memLp_finsetSum _ fun u _ => (hg u).const_mul _
    have h1 : ∫ a, f a ^ 2 ∂ν = ∑ u, ∑ v, x u * x v * ∫ a, g u a * g v a ∂ν := by
      have : ∀ a, f a ^ 2 = ∑ u, ∑ v, x u * x v * (g u a * g v a) := fun a => by
        rw [hf, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      simp_rw [this]
      rw [integral_finsetSum Finset.univ fun u _ => integrable_finsetSum _ fun v _ =>
        (hii u v).const_mul _]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finsetSum Finset.univ fun v _ => (hii u v).const_mul _]
      exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _
    have h2 : ∫ a, f a ∂ν = ∑ u, x u * ∫ a, g u a ∂ν := by
      rw [hf]
      rw [integral_finsetSum Finset.univ fun u _ => (hi u).const_mul _]
      exact Finset.sum_congr rfl fun u _ => integral_const_mul _ _
    have hvar := variance_nonneg f ν
    rw [variance_eq_sub hfi, h2] at hvar
    refine le_of_le_of_eq hvar ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    have h3 : (∑ u, x u * ∫ a, g u a ∂ν) ^ 2 =
        ∑ u, ∑ v, x u * x v * ((∫ a, g u a ∂ν) * ∫ a, g v a ∂ν) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have h1' : ∫ a, (f ^ 2) a ∂ν = ∑ u, ∑ v, x u * x v * ∫ a, g u a * g v a ∂ν := h1
    rw [h1', h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring

/-- **The covariance matrix of bounded measurable functions is positive semidefinite.** -/
theorem posSemidef_covariance_of_bounded {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (g : ι → α → ℝ) (hg : ∀ u, Measurable (g u))
    {B : ℝ} (hB : ∀ u a, |g u a| ≤ B) :
    (Matrix.of fun u v => ∫ a, g u a * g v a ∂ν - (∫ a, g u a ∂ν) * ∫ a, g v a ∂ν).PosSemidef :=
  posSemidef_covariance_of_memLp ν g fun u => MemLp.of_bound (hg u).aestronglyMeasurable B
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hB u a)

end Matrix
