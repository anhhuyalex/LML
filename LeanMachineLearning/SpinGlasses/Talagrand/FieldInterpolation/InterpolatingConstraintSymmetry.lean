/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Constraint symmetry for the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5 (the constraints `k ≤ M` of (5.86)--(5.87) play
symmetric roles); used for Exercise 5.5.9. Relabelling the constraints permutes the rows of the
Gaussian matrix `g`, the Gaussians `z_k` and the Gaussians `ξ_k` of the state, so it preserves
the disorder law and the base law, and it permutes the interpolated fields `S_{k,s}`. When the
energy `V` of the fields is invariant under the relabelling (as the V-statistics energy
`pairFieldEnergy` is), the disorder average of every replica observable of the spins and the
fields under `ν_s` is unchanged when the fields are relabelled. This is the companion of the site
symmetry `integral_integral_pi_interp_tilted_comp_perm`.

## Main declarations

* `SpinGlasses.measurable_interpField_replica`, `SpinGlasses.measurable_interpPairProduct_uncurry`:
  joint measurability of the fields of one replica and of the pair product;
* `SpinGlasses.interpField_comp_constraintPerm`: relabelling the rows of the disorder and the
  Gaussians of the state relabels the fields;
* `SpinGlasses.integral_integral_pi_interp_tilted_comp_constraintPerm`: the constraint symmetry
  of `ν_s` for observables of the spins and the fields.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses

/-- The field `S_{k,s}` of replica `l` is jointly measurable in the disorder and the replicas. -/
theorem measurable_interpField_replica {R : Type*} (N M : ℕ) (q s : ℝ) (l : R) (k : Fin M) :
    Measurable fun p : InterpDisorder N M × (R → InterpState N M) =>
      interpField N M q s p.1 (p.2 l) k :=
  Measurable.comp (g := fun p : InterpDisorder N M × InterpState N M =>
    interpField N M q s p.1 p.2 k)
    (f := fun p : InterpDisorder N M × (R → InterpState N M) => (p.1, p.2 l))
    (measurable_interpField_uncurry N M q s k)
    (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))

/-- The pair product `T` of two replicas is jointly measurable in the disorder and the replicas,
for a measurable `w`. -/
theorem measurable_interpPairProduct_uncurry {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w))
    (N M : ℕ) (q s : ℝ) :
    Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      interpPairProduct N M w q s p.1 p.2 :=
  measurable_const.mul (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun c _ =>
      (hw.comp ((measurable_interpField_replica N M q s 0 a).prodMk
        (measurable_interpField_replica N M q s 0 b))).mul
      (hw.comp ((measurable_interpField_replica N M q s 1 a).prodMk
        (measurable_interpField_replica N M q s 1 c))))

/-- **The fields are equivariant under relabelling the constraints.** Permuting by `pm` the rows
of `g`, the Gaussians `z` and the Gaussians `ξ` of the state relabels the field vector. -/
theorem interpField_comp_constraintPerm (N M : ℕ) (q s : ℝ) (pm : Equiv.Perm (Fin M))
    (ω : InterpDisorder N M) (x : InterpState N M) (k : Fin M) :
    interpField N M q s
        (((fun k => ω.1.1 (pm k), fun k => ω.1.2 (pm k)), ω.2) : InterpDisorder N M)
        ((x.1, fun k => x.2 (pm k)) : InterpState N M) k =
      interpField N M q s ω x (pm k) := by
  simp only [interpField_def]

/-- **Constraint symmetry of the interpolating Gibbs law.** Let `V` be measurable and invariant
under the permutation `pm` of the constraints, `V (S ∘ pm) = V S`. For every
measurable observable `G` of the spins and the field vectors of `R` replicas, the
disorder average of the `R`-replica Gibbs average of `interpEnergy` does not change when the
field vectors are relabelled by `pm` (any `q, r, s`). Proof: `interpField_comp_constraintPerm`
and the transport lemma `integral_integral_pi_tilted_comp_of_map_eq` for the measure-preserving
relabellings of the rows of `g`, of `z` and of `ξ`. -/
theorem integral_integral_pi_interp_tilted_comp_constraintPerm {R : Type*} [Fintype R]
    {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (pm : Equiv.Perm (Fin M))
    (hVpm : ∀ S, V (S ∘ pm) = V S) (q r s : ℝ)
    {G : (R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) → ℝ} (hG : Measurable G) :
    ∫ ω, ∫ τ : R → InterpState N M,
        G (fun l => ((τ l).1, fun k => interpField N M q s ω (τ l) (pm k)))
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M =
      ∫ ω, ∫ τ : R → InterpState N M, G (fun l => ((τ l).1, interpField N M q s ω (τ l)))
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  have hrow {β : Type} [MeasurableSpace β] (μ : Measure β) [SigmaFinite μ] :
      MeasurePreserving (fun (h : Fin M → β) k => h (pm k)) (Measure.pi fun _ : Fin M => μ)
        (Measure.pi fun _ : Fin M => μ) :=
    measurePreserving_arrowCongr' (fun _ : Fin M => μ) (fun _ : Fin M => μ) pm.symm
      (MeasurableEquiv.refl β) fun _ => MeasurePreserving.id _
  have hdis : MeasurePreserving (fun ω : InterpDisorder N M =>
      (((fun k => ω.1.1 (pm k), fun k => ω.1.2 (pm k)), ω.2) : InterpDisorder N M))
      (interpDisorderLaw N M) (interpDisorderLaw N M) := by
    rw [interpDisorderLaw_def]
    have h₁ := hrow (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    have h₂ := hrow (gaussianReal 0 1)
    have h₃ := MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    exact (h₁.prod h₂).prod h₃
  have hbase : MeasurePreserving (fun x : InterpState N M =>
      ((x.1, fun k => x.2 (pm k)) : InterpState N M)) (interpBase N M) (interpBase N M) :=
    (MeasurePreserving.id (Measure.count : Measure (Fin (N + 1) → ℤˣ))).prod
      (hrow (gaussianReal 0 1))
  have hh : Measurable fun p : InterpDisorder N M × (R → InterpState N M) =>
      G (fun l => ((p.2 l).1, interpField N M q s p.1 (p.2 l))) :=
    Measurable.comp (g := G) (f := fun p : InterpDisorder N M × (R → InterpState N M) =>
      fun l => ((p.2 l).1, interpField N M q s p.1 (p.2 l))) hG
      (measurable_pi_iff.2 fun l => Measurable.prodMk
        (f := fun p : InterpDisorder N M × (R → InterpState N M) => (p.2 l).1)
        (g := fun p : InterpDisorder N M × (R → InterpState N M) =>
          interpField N M q s p.1 (p.2 l))
        (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))
        (measurable_pi_iff.2 fun k => measurable_interpField_replica N M q s l k))
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := R) (ρ := interpDisorderLaw N M)
    (ν := interpBase N M) (ρ₀ := interpDisorderLaw N M) (ν₀ := interpBase N M)
    hdis.measurable hbase.measurable hdis.map_eq hbase.map_eq
    (h := fun ω τ => G (fun l => ((τ l).1, interpField N M q s ω (τ l))))
    (γ := fun ω x => interpEnergy N M V q r s ω x) hh
    (measurable_interpEnergy_uncurry N M hV q r s)
  have hEn (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergy N M V q r s
          (((fun k => ω.1.1 (pm k), fun k => ω.1.2 (pm k)), ω.2) : InterpDisorder N M)
          ((x.1, fun k => x.2 (pm k)) : InterpState N M) =
        interpEnergy N M V q r s ω x := by
    simp only [interpEnergy_def]
    congr 1
    have hfield : (interpField N M q s
        (((fun k => ω.1.1 (pm k), fun k => ω.1.2 (pm k)), ω.2) : InterpDisorder N M)
        ((x.1, fun k => x.2 (pm k)) : InterpState N M)) = interpField N M q s ω x ∘ pm :=
      funext fun k => interpField_comp_constraintPerm N M q s pm ω x k
    rw [hfield, hVpm]
  simp only [hEn] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun τ =>
    congrArg G (funext fun l => Prod.ext rfl
      (funext fun k => (interpField_comp_constraintPerm N M q s pm ω (τ l) k).symm))))

end SpinGlasses
