/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Relabelling the sites of a replica Gibbs measure

Relabelling the sites of all replicas by a permutation `π` of the site set `M` moves the energy
by the same relabelling: the `R`-replica Gibbs average of `Θ ∘ (· ∘ π)` for the energy `E` is the
average of `Θ` for the energy `E ∘ (· ∘ π⁻¹)`.  This holds for an arbitrary spin law, with no
boundedness assumption.

For a finite configuration space with counting base measure, `integral_pi_count_tilted_equiv`
transports a replica Gibbs average along any equivalence of configurations, and
`integral_integral_pi_count_tilted_comp_equiv` is the resulting symmetry of a disorder-averaged
replica average: if a measure-preserving map `ψ` of the disorder and an equivalence `e` of
configurations satisfy `E ω (e x) = E (ψ ω) x`, relabelling all replicas by `e⁻¹` does not change
`𝔼 ⟨Θ⟩`.  The site symmetries of the SK and perceptron models are instances.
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

/-- An equivalence of finite configuration spaces maps the Gibbs measure of the energy `f ∘ e` to
the Gibbs measure of the energy `f`. -/
theorem map_count_tilted_equiv {β γ : Type*} [Finite β] [Finite γ] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ] (e : β ≃ γ)
    (f : γ → ℝ) : (Measure.count.tilted fun b => f (e b)).map e = Measure.count.tilted f := by
  let ψ : β ≃ᵐ γ :=
    { toEquiv := e
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  refine (map_tilted_measurableEquiv ψ e.measurePreserving_count).trans ?_
  congr 1
  funext c
  exact congrArg f (e.apply_symm_apply c)

/-- Reindexing the configuration space along an equivalence transports an `R`-replica Gibbs
average; the observable takes values in any real normed space. -/
theorem integral_pi_count_tilted_equiv {β γ R E : Type*} [Finite β] [Finite γ] [Fintype R]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : β ≃ γ)
    (f : γ → ℝ) (Ψ : (R → γ) → E) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted f) =
      ∫ σ : R → β, Ψ (fun r => e (σ r))
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun b => f (e b)) := by
  let ψ : β ≃ᵐ γ :=
    { toEquiv := e
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  rw [← map_count_tilted_equiv e f]
  exact integral_pi_map_equiv _ ψ Ψ

/-- **Symmetry of a disorder-averaged replica Gibbs average.**  If a measure-preserving
equivalence `ψ` of the disorder and an equivalence `e` of the finite configuration space satisfy
`E ω (e x) = E (ψ ω) x`, then relabelling every replica by `e⁻¹` leaves the disorder average of an
`R`-replica Gibbs average unchanged.  No integrability is needed: the inner average is
transported exactly, and the outer integral by `MeasurePreserving.integral_comp'`. -/
theorem integral_integral_pi_count_tilted_comp_equiv {Ω X R V : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype R]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Measure Ω} (ψ : Ω ≃ᵐ Ω)
    (hψ : MeasurePreserving ψ P P) (e : X ≃ X) (E : Ω → X → ℝ)
    (hE : ∀ ω x, E ω (e x) = E (ψ ω) x) (Θ : (R → X) → V) :
    ∫ ω, ∫ σ, Θ (fun r => e.symm (σ r)) ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))
        ∂P =
      ∫ ω, ∫ σ, Θ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω)) ∂P := by
  let ψ' : X ≃ᵐ X :=
    { toEquiv := e
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  exact integral_integral_pi_tilted_comp_equiv ψ.symm ψ' hψ.symm e.measurePreserving_count
    (fun ω x => by simpa [ψ'] using hE (ψ.symm ω) x) fun ω σ => by simp [ψ']

/-- **Replacing an average over coordinates by one coordinate.** Let `ν` be a functional that is
homogeneous and additive over the centred coordinates `(a i - q) ψ`. If all these coordinates have
the same value under `ν`, then so has their average: for `A = (card ι)⁻¹ ∑ i, a i`,
`ν((A - q) ψ) = ν((a i₀ - q) ψ)`. For `a i` the product of the spins of two replicas at the site
`i`, `A` is the overlap. -/
theorem functional_average_sub_mul_eq_coordinate {ι X : Type*} [Fintype ι] (i₀ : ι)
    (ν : (X → ℝ) → ℝ) (a : ι → X → ℝ) (q : ℝ) (ψ : X → ℝ)
    (hmul : ∀ (c : ℝ) (f : X → ℝ), ν (fun x => c * f x) = c * ν f)
    (hsum : ν (fun x => ∑ i, (a i x - q) * ψ x) = ∑ i, ν fun x => (a i x - q) * ψ x)
    (hsite : ∀ i, ν (fun x => (a i x - q) * ψ x) = ν fun x => (a i₀ x - q) * ψ x) :
    ν (fun x => ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i x - q) * ψ x) =
      ν fun x => (a i₀ x - q) * ψ x := by
  have : Nonempty ι := ⟨i₀⟩
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpt (x : X) : ((Fintype.card ι : ℝ)⁻¹ * ∑ i, a i x - q) * ψ x =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (a i x - q) * ψ x := by
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  have h := Finset.sum_eq_card_nsmul (s := Finset.univ) fun i _ => hsite i
  rw [Finset.card_univ, nsmul_eq_mul] at h
  simp_rw [hpt]
  rw [hmul, hsum, h, inv_mul_cancel_left₀ hc]

end MeasureTheory
