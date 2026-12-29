/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Site symmetry for the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83) extended to the interpolating
Hamiltonian (5.86)--(5.87), `ν_s`. The sites `1, ..., N+1` are exchangeable for `ν_s` only once the
external-field Gaussians `z'_i` are averaged as well: the disorder `ω = ((g, z), z')` has i.i.d.
standard Gaussian coordinates, and relabelling the sites permutes the columns of `g` and the
entries of `z'`. The energy `interpEnergy` is a function of the field vector (which is invariant
under this simultaneous relabelling) and of the external field, so no separability of the energy
and no marginalization of `ξ` is needed. This is model-neutral, so it lives with the interpolating
system of `FieldInterpolation/` and is shared by Chapter 2 and Chapter 5.

* `SpinGlasses.interpEnergy_comp_perm`: the energy is invariant under the simultaneous relabelling
  of the sites of the state and of the columns of the disorder;
* `SpinGlasses.integral_integral_pi_interp_tilted_comp_perm`: the disorder average of every
  `R`-replica spin observable under `ν_s` is invariant under relabelling the sites (any
  measurable `V`, any `q, r, s`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset

namespace SpinGlasses

/-- **The interpolating energy is invariant under relabelling the sites.** Permuting by `pm` the
spins of the state, the columns of the Gaussian matrix `g` and the external-field Gaussians `z'`
simultaneously does not change `interpEnergy`: the fields `S_k` and the external field are sums
over the sites, and `z` is untouched. -/
theorem interpEnergy_comp_perm (N M : ℕ) (V : (Fin M → ℝ) → ℝ) (q r s : ℝ)
    (pm : Equiv.Perm (Fin (N + 1))) (ω : InterpDisorder N M) (x : InterpState N M) :
    interpEnergy N M V q r s
        (((fun k i => ω.1.1 k (pm i), ω.1.2), fun i => ω.2 (pm i)) : InterpDisorder N M)
        ((fun i => x.1 (pm i), x.2) : InterpState N M) =
      interpEnergy N M V q r s ω x := by
  simp only [interpEnergy_def]
  congr 1
  · refine congrArg V (funext fun k => ?_)
    simp only [interpField_def]
    rw [Equiv.sum_comp pm fun i => ω.1.1 k i * ((x.1 i : ℤ) : ℝ)]
  · exact Equiv.sum_comp pm fun i => ((x.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r


/-- **Site symmetry of the interpolating Gibbs law.** For every measurable `V` and all
`q, r, s`, relabelling the sites of all `R` replicas by `pm` does not change the disorder average
(over `ω = ((g, z), z')`) of the `R`-replica Gibbs average, for the Gibbs law of `interpEnergy` on
`interpBase`, of any spin observable `Θ`. Proof: `interpEnergy_comp_perm` and the transport lemma
`integral_integral_pi_tilted_comp_of_map_eq` for the measure-preserving maps `σ ↦ σ ∘ pm` of the
base law (counting measure times `γ^M`) and the permutation of the columns of `g` and of `z'`. -/
theorem integral_integral_pi_interp_tilted_comp_perm {R : Type*} [Fintype R] {N M : ℕ}
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (q r s : ℝ) (pm : Equiv.Perm (Fin (N + 1)))
    (Θ : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ τ : R → InterpState N M, Θ (fun l i => (τ l).1 (pm i))
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M =
      ∫ ω, ∫ τ : R → InterpState N M, Θ (fun l => (τ l).1)
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  have hΘ : Measurable Θ := measurable_of_finite Θ
  have hspin : Measurable fun (σ : Fin (N + 1) → ℤˣ) (i : Fin (N + 1)) => σ (pm i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hTξ : Measurable fun x : InterpState N M => ((fun i => x.1 (pm i), x.2) : InterpState N M) :=
    (hspin.comp measurable_fst).prodMk measurable_snd
  have hmat : MeasurePreserving (fun (g : Fin M → Fin (N + 1) → ℝ) k i => g k (pm i))
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    measurePreserving_pi_pi_comp_perm (fun _ : Fin M => gaussianReal 0 1) pm
  have hcol : MeasurePreserving (fun (z : Fin (N + 1) → ℝ) i => z (pm i))
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    measurePreserving_arrowCongr' (fun _ : Fin (N + 1) => gaussianReal 0 1)
      (fun _ : Fin (N + 1) => gaussianReal 0 1) pm.symm (MeasurableEquiv.refl ℝ)
      fun _ => MeasurePreserving.id _
  have hdis : MeasurePreserving (fun ω : InterpDisorder N M =>
      (((fun k i => ω.1.1 k (pm i), ω.1.2), fun i => ω.2 (pm i)) : InterpDisorder N M))
      (interpDisorderLaw N M) (interpDisorderLaw N M) :=
    (hmat.prod (MeasurePreserving.id _)).prod hcol
  have hspinmp : MeasurePreserving (fun (σ : Fin (N + 1) → ℤˣ) i => σ (pm i))
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) Measure.count :=
    (Equiv.arrowCongr pm.symm (Equiv.refl ℤˣ)).measurePreserving_count
  have hbase : MeasurePreserving (fun x : InterpState N M => ((fun i => x.1 (pm i), x.2) :
      InterpState N M)) (interpBase N M) (interpBase N M) :=
    hspinmp.prod (MeasurePreserving.id _)
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := R) (ρ := interpDisorderLaw N M)
    (ν := interpBase N M) (ρ₀ := interpDisorderLaw N M) (ν₀ := interpBase N M)
    hdis.measurable hTξ hdis.map_eq hbase.map_eq
    (h := fun _ τ => Θ fun l => (τ l).1) (γ := fun ω x => interpEnergy N M V q r s ω x)
    (hΘ.comp (measurable_pi_iff.2 fun l => measurable_fst.comp
      ((measurable_pi_apply l).comp measurable_snd)))
    (measurable_interpEnergy_uncurry N M hV q r s)
  simp only [interpEnergy_comp_perm] at h
  exact h

end SpinGlasses
