/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import TauCeti.MeasureTheory.Measure.Count.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Symmetries of the annealed law of the replicas

Let `H ω` be a random energy on a finite set `X`. Choose the disorder `ω` with the law `P` and then
independent replicas `σ i` from the Gibbs measure with the weights `exp (H ω x)`. The law of the
family `σ` is the annealed law `P.bind fun ω => infinitePi fun _ => count.tilted (H ω)`.

* `MeasureTheory.Measure.bind_infinitePi_count_tilted_eq_map_bind`: the annealed law is the mixture
  over the law of the energy.
* `MeasureTheory.Measure.integral_bind_infinitePi_count_tilted_comp`: averages of functions of
  finitely many replicas under the annealed law.
* `MeasureTheory.Measure.integral_bind_infinitePi_count_tilted_pair_eq_sum`: the annealed law of a
  statistic of two replicas with finitely many values, from its tail probabilities.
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
  exact congrArg join (AEMeasurable.map_map_of_aemeasurable
    (measurable_infinitePi_const measurable_count_tilted_id).aemeasurable hH).symm

/-- The annealed law of the replicas is a probability measure. -/
theorem isProbabilityMeasure_bind_infinitePi_count_tilted [IsProbabilityMeasure P]
    (hH : AEMeasurable H P) :
    IsProbabilityMeasure
      (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω)) :=
  isProbabilityMeasure_bind
    ((measurable_infinitePi_const measurable_count_tilted_id).comp_aemeasurable hH)
    (ae_of_all _ fun _ => inferInstance)

/-- The average of a function of finitely many replicas under the annealed law is the average over
the disorder of its Gibbs average. The energy only has to be almost everywhere measurable. -/
theorem integral_bind_infinitePi_count_tilted_comp [IsFiniteMeasure P] (hH : AEMeasurable H P)
    {S : Type*} [Fintype S]
    {e : S → ι} (he : Injective e) (g : (S → X) → ℝ) :
    ∫ σ, g (fun i => σ (e i))
        ∂(P.bind fun ω => infinitePi fun _ : ι => count.tilted (H ω)) =
      ∫ ω, ∫ σ, g σ ∂Measure.pi (fun _ : S => count.tilted (H ω)) ∂P := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ => ‖g σ‖
  rw [bind_infinitePi_count_tilted_eq_map_bind hH, integral_bind_infinitePi_comp
    measurable_count_tilted_id he .of_discrete hC]
  exact integral_map hH (measurable_integral_pi_count_tilted measurable_pi_apply
    (Θ := fun _ => g) fun _ => measurable_const).aestronglyMeasurable

/-- **The annealed law of a finitely-valued pair statistic, from its tail probabilities.** Let
`t x y` take values in `{0, …, n - 1}`. The average of `f (t (σ 0) (σ 1))` for two replicas under
the annealed law is `∑_{k < n} (Q k - Q (k + 1)) f k`, where `Q k` is the annealed probability that
`t (σ 0) (σ 1) ≥ k`. -/
theorem integral_bind_infinitePi_count_tilted_pair_eq_sum [IsFiniteMeasure P]
    (hH : AEMeasurable H P) {n : ℕ} (t : X → X → Fin n) (f : ℕ → ℝ) :
    ∫ σ, f (t (σ 0) (σ 1)) ∂(P.bind fun ω => infinitePi fun _ : ℕ => count.tilted (H ω)) =
      ∑ k ∈ Finset.range n,
        (∫ ω, ∫ τ, (if k ≤ (t (τ 0) (τ 1) : ℕ) then (1 : ℝ) else 0)
            ∂Measure.pi (fun _ : Fin 2 => count.tilted (H ω)) ∂P -
          ∫ ω, ∫ τ, (if k + 1 ≤ (t (τ 0) (τ 1) : ℕ) then (1 : ℝ) else 0)
            ∂Measure.pi (fun _ : Fin 2 => count.tilted (H ω)) ∂P) * f k := by
  refine (integral_bind_infinitePi_count_tilted_comp hH Fin.val_injective
    (fun τ : Fin 2 → X => f (t (τ 0) (τ 1)))).trans ?_
  have hsum : ∀ m : Fin n, f m = ∑ k ∈ Finset.range n,
      ((if k ≤ (m : ℕ) then (1 : ℝ) else 0) - (if k + 1 ≤ (m : ℕ) then (1 : ℝ) else 0)) * f k :=
    fun m => by
    rw [Finset.sum_congr rfl fun k _ => show
      ((if k ≤ (m : ℕ) then (1 : ℝ) else 0) - (if k + 1 ≤ (m : ℕ) then (1 : ℝ) else 0)) * f k =
        if (m : ℕ) = k then f k else 0 by split_ifs <;> first | omega | ring,
      Finset.sum_ite_eq]
    simp [m.isLt]
  have hi : ∀ (ω : Ω) (Ψ : (Fin 2 → X) → ℝ),
      Integrable Ψ (Measure.pi fun _ : Fin 2 => count.tilted (H ω)) := fun _ _ => .of_finite
  have ho : ∀ Ψ : (Fin 2 → X) → ℝ,
      Integrable (fun ω => ∫ τ, Ψ τ ∂Measure.pi (fun _ : Fin 2 => count.tilted (H ω))) P :=
    fun Ψ => integrable_integral_pi_count_tilted_det (g := fun a ω => H ω a)
      (fun a => (measurable_pi_apply a).comp_aemeasurable hH) Ψ
  simp_rw [hsum, integral_finsetSum _ fun k _ => hi _ _]
  rw [integral_finsetSum _ fun k _ => ho _]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [integral_mul_const, integral_sub (hi _ _) (hi _ _)]
  rw [integral_sub (ho _) (ho _)]

/-- **The replicas are exchangeable:** for an injective map `f`, for example a permutation, the
family `σ (f i)` of replicas has the same annealed law as the family `σ i`. -/
theorem measurePreserving_comp_bind_infinitePi_count_tilted (hH : AEMeasurable H P) {f : ι → κ}
    (hf : Injective f) :
    MeasurePreserving (fun σ : κ → X => σ ∘ f)
      (P.bind fun ω => infinitePi fun _ : κ => (count : Measure X).tilted (H ω))
      (P.bind fun ω => infinitePi fun _ : ι => (count : Measure X).tilted (H ω)) := by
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
  have hT : Measurable T := .of_discrete
  have hm := measurable_count_tilted_id (X := X)
  refine ⟨by fun_prop, ?_⟩
  have e (h : X → ℝ) : ((count : Measure X).tilted h).map T =
      (count : Measure X).tilted (h ∘ T.symm) := by
    have h1 := map_tilted_comp_of_aemeasurable (μ := (count : Measure X)) hT.aemeasurable
      (e := h ∘ T.symm) Measurable.of_discrete.aemeasurable
    rwa [Function.comp_assoc, T.symm_comp_self, Function.comp_id,
      T.measurePreserving_count.map_eq] at h1
  have hS : Measurable fun f : X → ℝ => f ∘ T.symm := by fun_prop
  conv_lhs => rw [bind_infinitePi_count_tilted_eq_map_bind h.aemeasurable_snd, ← h.map_eq,
    ← bind_infinitePi_map hm hT]
  simp only [e]
  rw [bind_infinitePi_count_tilted_eq_map_bind (H := fun (f : X → ℝ) => f ∘ T.symm)
    hS.aemeasurable, AEMeasurable.map_map_of_aemeasurable hS.aemeasurable h.aemeasurable_fst,
    bind_infinitePi_count_tilted_eq_map_bind h.aemeasurable_snd]
  simp only [comp_def, T.apply_symm_apply]

end MeasureTheory.Measure
