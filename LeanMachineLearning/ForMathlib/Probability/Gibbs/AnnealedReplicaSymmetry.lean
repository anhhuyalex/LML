/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

/-!
# Symmetries of the annealed law of the replicas

Let `H ω` be a random energy on a finite set `X`. Choose the disorder `ω` with the law `P` and then
independent replicas `σ i` from the Gibbs measure with the weights `exp (H ω x)`. The law of the
family `σ` is the annealed law `P.bind fun ω => infinitePi fun _ => count.tilted (H ω)`.

* `MeasureTheory.Measure.bind_infinitePi_count_tilted_eq_map_bind`: the annealed law is the mixture
  over the law of the energy.
* `MeasureTheory.Measure.integral_bind_infinitePi_count_tilted_comp`: averages of functions of
  finitely many replicas under the annealed law.
* `MeasureTheory.Measure.measurePreserving_comp_bind_infinitePi_count_tilted`: the annealed law
  does not change if the replicas are permuted.
* `MeasureTheory.Measure.measurePreserving_bind_infinitePi_count_tilted_of_identDistrib`: a
  bijection `T` of `X` that preserves the law of the energy preserves the annealed law. An example
  is a permutation of the sites in a mean-field spin system.

The energy only has to be almost everywhere measurable, because the annealed law is a function of
the law of the energy.
-/

@[expose] public section

open ProbabilityTheory Function

namespace MeasureTheory.Measure

variable {ι κ Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X] {H : Ω → X → ℝ}

omit [Nonempty X] in
/-- The Gibbs measure of an energy `h` on a finite set is a measurable function of `h`. -/
private theorem measurable_count_tilted_id :
    Measurable fun h : X → ℝ => (count : Measure X).tilted h :=
  measurable_count_tilted _ measurable_pi_apply

/-- **The annealed law of the replicas is a function of the law of the energy.** It is the mixture
over this law, so the energy can be replaced by a measurable version of it. -/
theorem bind_infinitePi_count_tilted_eq_map_bind (hH : AEMeasurable H P) :
    (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω)) =
      (P.map H).bind fun h => infinitePi fun _ : ι => (count : Measure X).tilted h := by
  have hp : ∀ h : X → ℝ, IsProbabilityMeasure ((count : Measure X).tilted h) := fun h =>
    isProbabilityMeasure_tilted .of_finite
  exact congrArg join (AEMeasurable.map_map_of_aemeasurable
    (measurable_infinitePi_const measurable_count_tilted_id).aemeasurable hH).symm

/-- The average of a function of finitely many replicas under the annealed law is the average over
the disorder of its Gibbs average. The energy only has to be almost everywhere measurable. -/
theorem integral_bind_infinitePi_count_tilted_comp [IsFiniteMeasure P] (hH : AEMeasurable H P)
    {S : Type*} [Fintype S]
    {e : S → ι} (he : Injective e) (g : (S → X) → ℝ) :
    ∫ σ, g (fun i => σ (e i))
        ∂(P.bind fun ω => infinitePi fun _ : ι => count.tilted (H ω)) =
      ∫ ω, ∫ σ, g σ ∂Measure.pi (fun _ : S => count.tilted (H ω)) ∂P := by
  have hp : ∀ h : X → ℝ, IsProbabilityMeasure ((count : Measure X).tilted h) := fun h =>
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ => ‖g σ‖
  rw [bind_infinitePi_count_tilted_eq_map_bind hH, integral_bind_infinitePi_comp
    measurable_count_tilted_id he .of_discrete hC]
  exact integral_map hH (measurable_integral_pi_count_tilted measurable_pi_apply
    (Θ := fun _ => g) fun _ => measurable_const).aestronglyMeasurable

/-- **The replicas are exchangeable:** for an injective map `f`, for example a permutation, the
family `σ (f i)` of replicas has the same annealed law as the family `σ i`. -/
theorem measurePreserving_comp_bind_infinitePi_count_tilted (hH : AEMeasurable H P) {f : ι → κ}
    (hf : Injective f) :
    MeasurePreserving (fun σ : κ → X => σ ∘ f)
      (P.bind fun ω => infinitePi fun _ : κ => (count : Measure X).tilted (H ω))
      (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω)) := by
  have hp : ∀ h : X → ℝ, IsProbabilityMeasure ((count : Measure X).tilted h) := fun h =>
    isProbabilityMeasure_tilted .of_finite
  rw [bind_infinitePi_count_tilted_eq_map_bind hH, bind_infinitePi_count_tilted_eq_map_bind hH]
  exact measurePreserving_comp_bind_infinitePi measurable_count_tilted_id hf

/-- **A symmetry of the law of the energy is a symmetry of the annealed law of the replicas.** If
the random functions `x ↦ H ω (T x)` and `H ω` have the same law, then the replicas `T (σ i)` have
the same annealed law as the replicas `σ i`. -/
theorem measurePreserving_bind_infinitePi_count_tilted_of_identDistrib (T : X ≃ X)
    (h : IdentDistrib (fun ω x => H ω (T x)) H P P) :
    MeasurePreserving (fun (σ : ι → X) i => T (σ i))
      (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω))
      (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω)) := by
  have hp : ∀ h : X → ℝ, IsProbabilityMeasure ((count : Measure X).tilted h) := fun h =>
    isProbabilityMeasure_tilted .of_finite
  have hT : Measurable T := .of_discrete
  have hm := measurable_count_tilted_id (X := X)
  refine ⟨by fun_prop, ?_⟩
  have e (h : X → ℝ) : ((count : Measure X).tilted h).map T =
      (count : Measure X).tilted (h ∘ T.symm) := by
    have h1 := map_tilted_comp_of_aemeasurable (μ := (count : Measure X)) hT.aemeasurable
      (e := h ∘ T.symm) Measurable.of_discrete.aemeasurable
    rwa [Function.comp_assoc, T.symm_comp_self, Function.comp_id,
      (measurePreserving_count_equiv T).map_eq] at h1
  have hS : Measurable fun f : X → ℝ => f ∘ T.symm := by fun_prop
  conv_lhs => rw [bind_infinitePi_count_tilted_eq_map_bind h.aemeasurable_snd, ← h.map_eq,
    ← bind_infinitePi_map hm hT]
  simp only [e]
  rw [bind_infinitePi_count_tilted_eq_map_bind (H := fun (f : X → ℝ) => f ∘ T.symm)
    hS.aemeasurable, AEMeasurable.map_map_of_aemeasurable hS.aemeasurable h.aemeasurable_fst,
    bind_infinitePi_count_tilted_eq_map_bind h.aemeasurable_snd]
  simp only [comp_def, T.apply_symm_apply]

end MeasureTheory.Measure
