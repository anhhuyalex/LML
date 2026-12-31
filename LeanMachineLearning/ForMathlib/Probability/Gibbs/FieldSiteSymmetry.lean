/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Site symmetry of a Gibbs measure driven by a random field

Let `g : κ → ι → ℝ` be a matrix of independent entries with a common σ-finite law `ν` (a
standard Gaussian in all the applications) and let the energy of a spin
configuration `τ : ι → ℤˣ` be an arbitrary function `V` of the field vector
`k ↦ s * ∑ i, g k i * τ i`.  Relabelling the sites `ι` of all replicas by a permutation leaves the
disorder average of every replica observable unchanged: this is the site symmetry of the
perceptron (`perceptron_replica_site_perm`) and V-statistics models, stated once for an arbitrary
energy profile `V`.

* `integral_integral_pi_count_tilted_field_comp_perm`: the symmetry statement.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Site symmetry of a random-field Gibbs average.**  Relabelling the sites of all `R`
replicas by `pm : Equiv.Perm ι` does not change the disorder average, over a matrix with i.i.d.
`ν`-distributed entries, of the `R`-replica Gibbs average of any observable `Θ`, when the energy of
a configuration `τ` is an arbitrary function `V` of the field vector `k ↦ s * ∑ i, g k i * τ i`.
No hypothesis on `V`, `s` or `Θ` is needed, and `ν` is only assumed σ-finite. -/
theorem integral_integral_pi_count_tilted_field_comp_perm {κ ι R F : Type*} [Fintype κ]
    [Fintype ι] [Fintype R] [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure ℝ}
    [SigmaFinite ν] (s : ℝ)
    (V : (κ → ℝ) → ℝ) (pm : Equiv.Perm ι) (Θ : (R → ι → ℤˣ) → F) :
    ∫ g : κ → ι → ℝ, ∫ σ : R → ι → ℤˣ, Θ (fun r i => σ r (pm i))
        ∂(Measure.pi fun _ : R => (Measure.count : Measure (ι → ℤˣ)).tilted
          fun τ => V fun k => s * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν) =
      ∫ g : κ → ι → ℝ, ∫ σ : R → ι → ℤˣ, Θ σ
        ∂(Measure.pi fun _ : R => (Measure.count : Measure (ι → ℤˣ)).tilted
          fun τ => V fun k => s * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν) := by
  let e_spin : (ι → ℤˣ) ≃ (ι → ℤˣ) := Equiv.arrowCongr pm (Equiv.refl ℤˣ)
  let e_mat : (κ → ι → ℝ) ≃ᵐ (κ → ι → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.refl κ)
      (MeasurableEquiv.arrowCongr' pm.symm (MeasurableEquiv.refl ℝ))
  have hmp : MeasurePreserving ⇑e_mat (Measure.pi fun _ : κ => Measure.pi fun _ : ι =>
      ν) (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν) :=
    measurePreserving_replica_perm (R := κ) ν pm.symm
  have hE (g : κ → ι → ℝ) (τ : ι → ℤˣ) :
      (V fun k => s * ∑ i, g k i * (((e_spin τ) i : ℤ) : ℝ)) =
        V fun k => s * ∑ i, (e_mat g) k i * ((τ i : ℤ) : ℝ) := by
    refine congrArg V (funext fun k => congrArg (s * ·) ?_)
    have hm (i : ι) : (e_mat g) k i = g k (pm i) := rfl
    rw [← Equiv.sum_comp pm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e_spin, hm, Equiv.arrowCongr_apply]
  exact integral_integral_pi_count_tilted_comp_equiv e_mat hmp e_spin
    (fun g τ => V fun k => s * ∑ i, g k i * ((τ i : ℤ) : ℝ)) hE Θ

end MeasureTheory
