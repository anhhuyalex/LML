/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound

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
  have hWm : Measurable (uncurry fun a b => v a * v b * U a b) :=
    ((hv.comp measurable_fst).mul (hv.comp measurable_snd)).mul hU
  have hint (i j : Option (Option R)) : Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * (v (τ i) * v (τ j) * U (τ i) (τ j)))
      (Measure.pi fun _ : Option (Option R) => ν) :=
    integrable_of_measurable_bound (M := C * (Bv * Bv * K))
      ((hF.comp (measurable_pi_iff.2 fun r => measurable_pi_apply _)).mul
        (hWm.comp (f := fun τ : Option (Option R) → α => (τ i, τ j)) (by fun_prop))) fun τ =>
      abs_mul_le_mul_of_abs_le (hFb _)
        (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (hvb _) (hvb _)) (hUb _ _))
  have hA (j : Option (Option R)) := integrable_finsetSum univ fun r _ => hint (some (some r)) j
  have hoff := integrable_finsetSum univ fun (r : R) _ => integrable_finsetSum (univ.erase r)
    fun r' _ => hint (some (some r)) (some (some r'))
  have herase (g : R → ℝ) (r : R) :
      ∑ r', (if r = r' then 0 else g r') = ∑ r' ∈ univ.erase r, g r' := by
    simp [sum_ite, filter_ne]
  rw [two_mul_replicaPairAverage_eq_sum_sum ν hF hWm
    (fun a b => by rw [hsymm, mul_comm (v a)]) fun i j _ => hint i j, fieldCrossTerm]
  simp only [herase, ← integral_finsetSum _ fun _ _ => hint _ _]
  rw [← integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hint _ _]
  simp only [← integral_const_mul]
  rw [← integral_add' hoff ((hA _).const_mul _),
    ← integral_sub' (hoff.add ((hA _).const_mul _)) ((hA _).const_mul _),
    ← integral_add' ((hoff.add ((hA _).const_mul _)).sub ((hA _).const_mul _))
      ((hint _ _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, zero_mul, zero_add]
  have e1 (r r' : R) := hsymm (τ (some (some r'))) (τ (some (some r)))
  simp only [hsymm (τ none), hsymm (τ (some none)) (τ (some (some _))), mul_sum]
  congr 1
  · congr 1
    · congr 1
      · exact sum_congr rfl fun r _ => sum_congr rfl fun r' _ => by rw [e1]; ring
      · exact sum_congr rfl fun r _ => by ring
    · exact sum_congr rfl fun r _ => by ring
  · ring

end MeasureTheory
