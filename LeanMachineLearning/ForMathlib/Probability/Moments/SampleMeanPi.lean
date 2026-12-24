/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.Sample.Mean

/-!
# Mean square error of the empirical average of an independent sample

## Main results

* `ProbabilityTheory.integral_norm_sub_integral_sq_le`: the variance is at most the second moment.
* `ProbabilityTheory.integral_norm_sq_average_pi_sub_le`: for `f` square integrable under `ν` with
  values in a Hilbert space, the average of `f` over `n` independent samples from `ν` is within
  `(∫ ‖f‖² ∂ν) / n` of `∫ f ∂ν` in mean square.

This is Tau Ceti's `TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le` on a product space.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {M V : Type*} [MeasurableSpace M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- A square integrable variable has variance at most its second moment. -/
theorem integral_norm_sub_integral_sq_le {ν : Measure M} [IsProbabilityMeasure ν] {f : M → V}
    (hf : MemLp f 2 ν) : ∫ x, ‖f x - ∫ y, f y ∂ν‖ ^ 2 ∂ν ≤ ∫ x, ‖f x‖ ^ 2 ∂ν := by
  set m := ∫ y, f y ∂ν with hm
  have hf1 : Integrable f ν := hf.integrable one_le_two
  have h2 : Integrable (fun x => ‖f x‖ ^ 2) ν := hf.norm.integrable_sq
  have hin : Integrable (fun x => 2 * inner ℝ m (f x)) ν := (hf1.const_inner m).const_mul 2
  have he : ∫ x, ‖f x - m‖ ^ 2 ∂ν = (∫ x, ‖f x‖ ^ 2 ∂ν) - ‖m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, real_inner_comm m]
    rw [integral_add (h2.sub' hin) (integrable_const _), integral_sub h2 hin,
      integral_const_mul, integral_inner hf1, ← hm, real_inner_self_eq_norm_sq, integral_const,
      probReal_univ, one_smul]
    ring
  rw [he]
  exact sub_le_self _ (sq_nonneg _)

/-- The empirical average of `n` independent samples is within `(∫ ‖f‖²) / n` of the mean, in mean
square. -/
theorem integral_norm_sq_average_pi_sub_le {ν : Measure M} [IsProbabilityMeasure ν] {n : ℕ}
    [NeZero n] {f : M → V} (hf : MemLp f 2 ν) :
    ∫ X, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f (X i) - ∫ x, f x ∂ν‖ ^ 2 ∂Measure.pi (fun _ => ν) ≤
      (∫ x, ‖f x‖ ^ 2 ∂ν) / n := by
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n => ν) i
  have hindep : Pairwise fun i j : Fin n =>
      (fun X : Fin n → M => f (X i)) ⟂ᵢ[Measure.pi fun _ => ν] fun X => f (X j) :=
    fun i j hij => (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => f)
      fun _ => hf.aestronglyMeasurable.aemeasurable).indepFun hij
  have key := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
    (μ := Measure.pi fun _ : Fin n => ν) (X := fun (i : Fin n) (X : Fin n → M) => f (X i))
    (m := ∫ x, f x ∂ν) (γ := ∫ x, ‖f x‖ ^ 2 ∂ν) (fun i => hf.comp_measurePreserving (hmp i))
    (fun i => integral_comp_eval (i := i) hf.aestronglyMeasurable) hindep fun i => by
      exact (integral_comp_eval (μ := fun _ : Fin n => ν) (i := i)
        (f := fun x => ‖f x - ∫ y, f y ∂ν‖ ^ 2)
        ((hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)).trans_le
        (integral_norm_sub_integral_sq_le hf)
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin] using key

end ProbabilityTheory
