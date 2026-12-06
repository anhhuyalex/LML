/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Relabelling the sites of a replica Gibbs measure

Relabelling the sites of all replicas by a permutation `π` of the site set `M` moves the energy
by the same relabelling: the `R`-replica Gibbs average of `Θ ∘ (· ∘ π)` for the energy `E` is the
average of `Θ` for the energy `E ∘ (· ∘ π⁻¹)`.  This holds for an arbitrary spin law, with no
boundedness assumption.
-/

@[expose] public section

open MeasureTheory
namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Permuting the sites of every replica preserves the product of the σ-finite site laws. -/
theorem measurePreserving_replica_perm {R M : Type*} [Fintype R] [Fintype M] (μ : Measure α)
    [SigmaFinite μ] (π : Equiv.Perm M) :
    MeasurePreserving (MeasurableEquiv.arrowCongr' (Equiv.refl R)
      (MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl α)))
      (Measure.pi fun _ : R => Measure.pi fun _ : M => μ)
      (Measure.pi fun _ : R => Measure.pi fun _ : M => μ) :=
  measurePreserving_pi_pi_comp_perm (fun _ : R => μ) π.symm

/-- **Site relabelling of a replica Gibbs average.**  Relabelling the sites of all `R` replicas by
`π` is the same as relabelling the energy by `π⁻¹`. The site law only needs to be σ-finite and the
observable may take values in any real normed space. -/
theorem integral_pi_tilted_comp_perm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R M : Type*} [Fintype R] [Fintype M] (μ : Measure α) [SigmaFinite μ] (π : Equiv.Perm M)
    (E : (M → α) → ℝ) (Θ : (R → M → α) → V) :
    ∫ σ, Θ (fun r i => σ r (π i)) ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : M => μ).tilted E) =
      ∫ σ, Θ σ ∂(Measure.pi fun _ : R => (Measure.pi fun _ : M => μ).tilted
        (fun a => E (fun i => a (π.symm i)))) := by
  have hmp := measurePreserving_replica_perm (R := R) μ π.symm
  have keyR : ∀ G : (R → M → α) → ℝ, ∫ σ : R → M → α, G (fun r i => σ r (π i)) ∂(Measure.pi
      fun _ : R => Measure.pi fun _ : M => μ) = ∫ τ, G τ ∂(Measure.pi
      fun _ : R => Measure.pi fun _ : M => μ) := fun G => Eq.trans rfl (hmp.integral_comp' G)
  have keyV : ∀ G : (R → M → α) → V, ∫ σ : R → M → α, G (fun r i => σ r (π i)) ∂(Measure.pi
      fun _ : R => Measure.pi fun _ : M => μ) = ∫ τ, G τ ∂(Measure.pi
      fun _ : R => Measure.pi fun _ : M => μ) := fun G => Eq.trans rfl (hmp.integral_comp' G)
  simp only [pi_tilted_eq_tilted_pi, integral_tilted_eq_inv_smul]
  refine congrArg₂ (fun (c : ℝ) (v : V) => c⁻¹ • v) ?_ ?_
  · rw [← keyR fun τ => Real.exp (∑ r, E (fun i => τ r (π.symm i)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp
  · rw [← keyV fun τ => Real.exp (∑ r, E (fun i => τ r (π.symm i))) • Θ τ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp

end MeasureTheory
