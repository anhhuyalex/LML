/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

/-!
# The cross-replica term of a field-independent observable is a replica pair average

`MeasureTheory.fieldCrossTerm` is the cross-replica part of a second field derivative of a Gibbs
average (`ReplicaFieldStein`). When the observable `F` does not depend on the field, its partials
vanish, and for a symmetric two-point kernel `U` the remaining terms are twice the
`MeasureTheory.replicaPairAverage` of the kernel `v ⊗ v · U` of the energy speed `v`
(Talagrand (2.24)--(2.25)): the ordered sum over distinct observed replicas is twice the sum over
the ordered pairs, the two fresh replicas are exchangeable, and the remaining term is the same.

## Main statement

* `MeasureTheory.fieldCrossTerm_zero_partials_eq_two_mul_replicaPairAverage`.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R]

/-- **The cross-replica term of a field-independent observable.** For a bounded measurable
observable `F` of the replicas, a bounded measurable one-replica speed `v` and a bounded jointly
measurable symmetric kernel `U`, the cross-replica term `fieldCrossTerm` with vanishing partials of
`F` is twice the replica pair average of the kernel `v ⊗ v · U`. -/
theorem fieldCrossTerm_zero_partials_eq_two_mul_replicaPairAverage (ν : Measure α)
    [IsProbabilityMeasure ν] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {v : α → ℝ} (hv : Measurable v) {Bv : ℝ} (hvb : ∀ a, |v a| ≤ Bv)
    {U : α → α → ℝ} (hU : Measurable (uncurry U)) {K : ℝ} (hUb : ∀ a b, |U a b| ≤ K)
    (hsymm : ∀ a b, U a b = U b a) :
    fieldCrossTerm ν F (fun _ _ => 0) (fun _ _ _ => 0) v U =
      2 * replicaPairAverage ν F (fun a b => v a * v b * U a b) := by
  have hFρ : Measurable fun τ : Option (Option R) → α => F fun r => τ (some (some r)) :=
    hF.comp (measurable_pi_iff.2 fun r => measurable_pi_apply _)
  have hWm : Measurable (uncurry fun a b => v a * v b * U a b) :=
    ((hv.comp measurable_fst).mul (hv.comp measurable_snd)).mul hU
  have hWb : ∀ a b, |v a * v b * U a b| ≤ Bv * Bv * K := fun a b => by
    have hB : 0 ≤ Bv := (abs_nonneg _).trans (hvb a)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hvb a) (hvb b) (abs_nonneg _) hB)
      (hUb a b) (abs_nonneg _) (mul_nonneg hB hB)
  have hint (i j : Option (Option R)) : Integrable (fun τ : Option (Option R) → α =>
      (F fun r => τ (some (some r))) * (v (τ i) * v (τ j) * U (τ i) (τ j)))
      (Measure.pi fun _ : Option (Option R) => ν) :=
    integrable_of_measurable_bound (M := C * (Bv * Bv * K))
      (hFρ.mul (hWm.comp (f := fun τ : Option (Option R) → α => (τ i, τ j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
          Measurable fun τ : Option (Option R) → α => v (τ i) * v (τ j) * U (τ i) (τ j)))
      fun τ => by
        rw [abs_mul]
        exact mul_le_mul (hFb _) (hWb _ _) (abs_nonneg _)
          ((abs_nonneg _).trans (hFb fun r => τ (some (some r))))
  have hoff (g : R → ℝ) (r : R) :
      ∑ r' ∈ univ.erase r, g r' = ∑ r', if r = r' then 0 else g r' := by
    rw [← Finset.sum_erase univ (f := fun r' => if r = r' then 0 else g r') (a := r) (by simp)]
    exact Finset.sum_congr rfl fun r' hr' => by simp [(Finset.ne_of_mem_erase hr').symm]
  have hP : Integrable (fun τ : Option (Option R) → α => (F fun r => τ (some (some r))) *
      replicaPairCombination (fun a b => v a * v b * U a b) τ)
      (Measure.pi fun _ : Option (Option R) => ν) :=
    integrable_of_measurable_bound (M := C * (2 * (Fintype.card R : ℝ) ^ 2 * (Bv * Bv * K)))
      (hFρ.mul (measurable_replicaPairCombination hWm)) fun τ => by
        rw [abs_mul]
        exact mul_le_mul (hFb _) (abs_replicaPairCombination_le hWb τ) (abs_nonneg _)
          ((abs_nonneg _).trans (hFb fun r => τ (some (some r))))
  have hS (j : Option (Option R)) : Integrable (fun τ : Option (Option R) → α =>
      (F fun r => τ (some (some r))) *
        ∑ r, v (τ (some (some r))) * v (τ j) * U (τ (some (some r))) (τ j))
      (Measure.pi fun _ : Option (Option R) => ν) := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun r _ => hint _ _
  have hswap : (∫ τ : Option (Option R) → α, (F fun r => τ (some (some r))) *
        ∑ r, v (τ (some (some r))) * v (τ (some none)) * U (τ (some (some r))) (τ (some none))
        ∂(Measure.pi fun _ : Option (Option R) => ν)) =
      ∫ τ : Option (Option R) → α, (F fun r => τ (some (some r))) *
        ∑ r, v (τ (some (some r))) * v (τ none) * U (τ (some (some r))) (τ none)
        ∂(Measure.pi fun _ : Option (Option R) => ν) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun r _ => hint _ _, integral_finsetSum _ fun r _ => hint _ _]
    exact Finset.sum_congr rfl fun r _ =>
      (integral_replica_swap_fresh ν F hF (K := fun a b => v a * v b * U a b) hWm r).symm
  rw [fieldCrossTerm, replicaPairAverage_eq]
  refine (integral_congr_ae (g := fun τ : Option (Option R) → α =>
    2 * ((F fun r => τ (some (some r))) *
      replicaPairCombination (fun a b => v a * v b * U a b) τ) +
    ((Fintype.card R : ℝ) + 1) * ((F fun r => τ (some (some r))) *
        ∑ r, v (τ (some (some r))) * v (τ (some none)) * U (τ (some (some r))) (τ (some none)) -
      (F fun r => τ (some (some r))) *
        ∑ r, v (τ (some (some r))) * v (τ none) * U (τ (some (some r))) (τ none)))
    (ae_of_all _ fun τ => ?_)).trans ?_
  · simp only [zero_mul, zero_add, replicaPairCombination_eq]
    generalize (F fun j => τ (some (some j))) = f
    have e1 : ∑ x, ∑ x₁ ∈ univ.erase x,
        f * v (τ (some (some x))) * v (τ (some (some x₁))) *
          U (τ (some (some x₁))) (τ (some (some x))) =
        f * (2 * ∑ p : R × R with p.1 < p.2, v (τ (some (some p.1))) * v (τ (some (some p.2))) *
          U (τ (some (some p.1))) (τ (some (some p.2)))) := by
      rw [← sum_sum_offDiag_eq_two_sum_lt (fun a b => v (τ (some (some a))) *
        v (τ (some (some b))) * U (τ (some (some a))) (τ (some (some b)))) fun a b => by
          rw [hsymm (τ (some (some a))) (τ (some (some b)))]; ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hoff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      split_ifs
      · simp
      · rw [hsymm (τ (some (some x₁))) (τ (some (some x)))]; ring
    have e2 : ∑ x, f * v (τ (some (some x))) * v (τ (some none)) *
          (U (τ (some none)) (τ (some (some x))) -
            (Fintype.card R : ℝ) * U (τ (some (some x))) (τ (some none))) =
        (1 - (Fintype.card R : ℝ)) * (f * ∑ x, v (τ (some (some x))) * v (τ (some none)) *
          U (τ (some (some x))) (τ (some none))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsymm (τ (some none)) (τ (some (some x)))]; ring
    have e3 : ∑ x, f * v (τ (some (some x))) * v (τ none) * U (τ none) (τ (some (some x))) =
        f * ∑ x, v (τ (some (some x))) * v (τ none) * U (τ (some (some x))) (τ none) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsymm (τ none) (τ (some (some x)))]; ring
    rw [e1, e2, e3, hsymm (τ none) (τ (some none))]
    ring
  · have hD : Integrable (fun τ : Option (Option R) → α =>
        (F fun r => τ (some (some r))) *
            ∑ r, v (τ (some (some r))) * v (τ (some none)) * U (τ (some (some r))) (τ (some none)) -
          (F fun r => τ (some (some r))) *
            ∑ r, v (τ (some (some r))) * v (τ none) * U (τ (some (some r))) (τ none))
        (Measure.pi fun _ : Option (Option R) => ν) := (hS _).sub (hS _)
    rw [integral_add (hP.const_mul 2) (hD.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub (hS _) (hS _), hswap]
    ring

end MeasureTheory
