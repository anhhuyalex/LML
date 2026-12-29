/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LastSpinExchangeability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherResidualField
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
import LeanMachineLearning.ForMathlib.Probability.IdentDistribProd
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The spins of a model with a teacher are exchangeable

Let all spins of the teacher be equal. Then the law of the energy of the residual fields does not
change if the spins are permuted. So the teacher and the replicas are random configurations with a
joint law that is invariant under permutations of the sites, and
`tendsto_integral_last_spin_mul_sub` applies to any two of them. For two replicas this says that the
product of the last spins can be replaced by the overlap. For the teacher and one replica it says
that the mean of the last spin is asymptotically the mean overlap with the teacher.

## Main results

* `SpinGlasses.map_replicas_with_teacher_comp_perm`: the symmetry of the joint law of the teacher
  and the replicas, for a random energy on a set of configurations.
* `SpinGlasses.overlap_comp_perm`: a permutation that preserves the teacher preserves the overlap.
* `SpinGlasses.identDistrib_residualEnergy_comp_perm`: the symmetry of the law of the energy of the
  residual fields.
* `SpinGlasses.tendsto_integral_last_spin_teacher_sub`: the mean of the last spin and the mean
  overlap with the teacher.
* `SpinGlasses.tendsto_integral_last_spin_replicas_sub`: the product of the last spins of two
  replicas and their overlap.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, Eq. (7.17), treats the
  case without a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped BoundedContinuousFunction Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The joint law of the teacher and the replicas is invariant under a permutation of the sites.**
Let `H` be a random energy on the configurations with the property `p`. Let `π` be a permutation of
the sites that preserves `p` and the teacher `τ`, and suppose that the random functions `H (σ ∘ π)`
and `H σ` have the same law. Then the joint law of `τ`, which has the index `none`, and of
independent samples from the Gibbs measure of `H` is invariant under `π`. -/
theorem map_replicas_with_teacher_comp_perm {E K : Type*} [Finite E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} {p : (Fin N → E) → Prop}
    [Nonempty (Subtype p)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Subtype p → ℝ} {τ : Fin N → E}
    {π : Equiv.Perm (Fin N)} (hτ : τ ∘ π = τ) (hp : ∀ σ, p (σ ∘ π) ↔ p σ)
    (h : IdentDistrib (fun ω σ => H ω ⟨σ.val ∘ π, (hp _).2 σ.property⟩) H P P)
    {Q : Measure (Option K → Fin N → E)}
    (hQ : Q = (P.bind fun ω => Measure.infinitePi fun _ : K => Measure.count.tilted (H ω)).map
      fun σ k => k.elim τ fun k => (σ k).val) :
    Q.map (fun σ k i => σ k (π i)) = Q := by
  have e := Measure.measurePreserving_bind_infinitePi_count_tilted_of_identDistrib (ι := K)
    ((π.symm.arrowCongr (.refl E)).subtypeEquiv fun σ => (hp σ).symm) h
  have hm : Measurable fun (σ : K → Subtype p) (k : Option K) => k.elim τ fun k => (σ k).val :=
    measurable_pi_iff.2 fun k => by cases k <;> simp only [Option.elim] <;> fun_prop
  subst hQ
  rw [Measure.map_map (by fun_prop) hm]
  conv_rhs => rw [← e.map_eq, Measure.map_map hm e.measurable]
  refine congrArg (Measure.map · _) (funext fun σ => funext fun k => ?_)
  cases k with
  | none => exact hτ
  | some k => rfl

section Limit

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {p : ∀ i, (Fin (N i + 1) → ℤˣ) → Prop}
  [∀ i, Nonempty (Subtype (p i))] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {H : ∀ i, Ω i → Subtype (p i) → ℝ}
  {τ : ∀ i, Fin (N i + 1) → ℤˣ}

/-- The replacement of the product of two last spins by the overlap, for the joint law of the
teacher and the replicas. -/
private theorem tendsto_integral_teacher_replicas_sub (hN : Tendsto N l atTop)
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), τ i ∘ π = τ i)
    (hp : ∀ i, ∀ (π : Equiv.Perm (Fin (N i + 1))) σ, p i (σ ∘ π) ↔ p i σ)
    (h : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)),
      IdentDistrib (fun ω σ => H i ω ⟨σ.val ∘ π, (hp i π _).2 σ.property⟩) (H i) (P i) (P i))
    (D E : ℝ →ᵇ ℝ) (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) (k k' : Option ℕ) :
    Tendsto (fun i => ∫ σ : ℕ → Subtype (p i),
        D overlap[N i, fun j : Fin (N i) => (k.elim (τ i) fun k => (σ k).val) j.castSucc,
          fun j : Fin (N i) => (k'.elim (τ i) fun k => (σ k).val) j.castSucc] *
          ((((k.elim (τ i) fun k => (σ k).val) (Fin.last (N i)) : ℤ) : ℝ) *
            (((k'.elim (τ i) fun k => (σ k).val) (Fin.last (N i)) : ℤ) : ℝ))
          ∂((P i).bind fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted (H i ω)) -
      ∫ σ : ℕ → Subtype (p i),
        E overlap[N i, fun j : Fin (N i) => (k.elim (τ i) fun k => (σ k).val) j.castSucc,
          fun j : Fin (N i) => (k'.elim (τ i) fun k => (σ k).val) j.castSucc]
          ∂((P i).bind fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted (H i ω)))
      l (𝓝 0) := by
  have hm (i) : Measurable fun (σ : ℕ → Subtype (p i)) (k : Option ℕ) =>
      k.elim (τ i) fun k => (σ k).val :=
    measurable_pi_iff.2 fun k => by cases k <;> simp only [Option.elim] <;> fun_prop
  have hprob (i) := Measure.isProbabilityMeasure_bind_infinitePi_count_tilted (ι := ℕ)
    (h i 1).aemeasurable_snd
  have hprob' (i) := (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 (hprob i)
  refine (tendsto_integral_last_spin_mul_sub hN (fun i π =>
    map_replicas_with_teacher_comp_perm (hτ i π) (hp i π) (h i π) rfl) D E hE k k').congr
      fun i => ?_
  rw [integral_map (hm i).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (hm i).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]

/-- **The mean of the last spin and the overlap with the teacher.** Consider Gibbs measures of
random energies `H i` on sets of configurations with `N i + 1` spins. Suppose that all permutations
of the sites preserve these sets, the teacher `τ i` and the law of `H i`. If `N i → ∞`, then the
difference of the mean product of the last spins of the teacher and of a sample, and of the mean
overlap of their first `N i` spins, tends to `0`. -/
theorem tendsto_integral_last_spin_teacher_sub (hN : Tendsto N l atTop)
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), τ i ∘ π = τ i)
    (hp : ∀ i, ∀ (π : Equiv.Perm (Fin (N i + 1))) σ, p i (σ ∘ π) ↔ p i σ)
    (h : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)),
      IdentDistrib (fun ω σ => H i ω ⟨σ.val ∘ π, (hp i π _).2 σ.property⟩) (H i) (P i) (P i)) :
    Tendsto (fun i => ∫ ω, ∫ σ, ((τ i (Fin.last (N i)) : ℤ) : ℝ) *
          ((σ.val (Fin.last (N i)) : ℤ) : ℝ) ∂Measure.count.tilted (H i ω) ∂P i -
        ∫ ω, ∫ σ, overlap[N i, fun j : Fin (N i) => τ i j.castSucc,
          fun j : Fin (N i) => σ.val j.castSucc] ∂Measure.count.tilted (H i ω) ∂P i) l (𝓝 0) := by
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_boundedContinuousFunction_eqOn
    (f := fun x => BoundedContinuousFunction.const ℝ (1 : ℝ) x * x) (by fun_prop)
  refine (tendsto_integral_teacher_replicas_sub hN hτ hp h _ E hE none (some 0)).congr fun i => ?_
  have key (g : Subtype (p i) → ℝ) : ∫ σ : ℕ → Subtype (p i), g (σ 0) ∂((P i).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted (H i ω)) =
        ∫ ω, ∫ σ, g σ ∂Measure.count.tilted (H i ω) ∂P i := by
    refine (Measure.integral_bind_infinitePi_count_tilted_comp (h i 1).aemeasurable_snd
      (S := Unit) (e := fun _ => 0) (injective_of_subsingleton _) fun σ => g (σ ())).trans ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (Subtype (p i))))
      (f := H i ω) .of_finite
    exact integral_pi_eval _ () g StronglyMeasurable.of_discrete.aestronglyMeasurable
  refine congrArg₂ (· - ·) ((key fun σ => 1 * (((τ i (Fin.last (N i)) : ℤ) : ℝ) *
    ((σ.val (Fin.last (N i)) : ℤ) : ℝ))).trans (by simp only [one_mul])) ((key fun σ =>
      E overlap[N i, fun j : Fin (N i) => τ i j.castSucc,
        fun j : Fin (N i) => σ.val j.castSucc]).trans ?_)
  simp only [hE (overlap_mem_Icc _ _), BoundedContinuousFunction.const_apply, one_mul]

/-- **Two replicas: the product of the last spins and the overlap**, under the assumptions of
`tendsto_integral_last_spin_teacher_sub`. For two samples of the same Gibbs measure, the difference
of the means of `D(R) z₁ z₂` and of `E(R)` tends to `0`. Here `z₁` and `z₂` are the last spins, `R`
is the overlap of the first `N i` spins, and `D` and `E` are bounded continuous functions with
`E x = D x * x` on `[-1, 1]`. -/
theorem tendsto_integral_last_spin_replicas_sub (hN : Tendsto N l atTop)
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), τ i ∘ π = τ i)
    (hp : ∀ i, ∀ (π : Equiv.Perm (Fin (N i + 1))) σ, p i (σ ∘ π) ↔ p i σ)
    (h : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)),
      IdentDistrib (fun ω σ => H i ω ⟨σ.val ∘ π, (hp i π _).2 σ.property⟩) (H i) (P i) (P i))
    (D E : ℝ →ᵇ ℝ) (hE : ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) :
    Tendsto (fun i => ∫ ω, ∫ σ : Fin 2 → Subtype (p i),
        D overlap[N i, fun j : Fin (N i) => (σ 0).val j.castSucc,
          fun j : Fin (N i) => (σ 1).val j.castSucc] *
          ((((σ 0).val (Fin.last (N i)) : ℤ) : ℝ) * (((σ 1).val (Fin.last (N i)) : ℤ) : ℝ))
          ∂(Measure.pi fun _ => Measure.count.tilted (H i ω)) ∂P i -
      ∫ ω, ∫ σ : Fin 2 → Subtype (p i),
        E overlap[N i, fun j : Fin (N i) => (σ 0).val j.castSucc,
          fun j : Fin (N i) => (σ 1).val j.castSucc]
          ∂(Measure.pi fun _ => Measure.count.tilted (H i ω)) ∂P i) l (𝓝 0) := by
  refine (tendsto_integral_teacher_replicas_sub hN hτ hp h D E hE (some 0) (some 1)).congr
    fun i => ?_
  have key := Measure.integral_bind_infinitePi_count_tilted_comp (h i 1).aemeasurable_snd
    (S := Fin 2) Fin.val_injective
  exact congrArg₂ (· - ·) (key fun σ => D overlap[N i, fun j : Fin (N i) => (σ 0).val j.castSucc,
    fun j : Fin (N i) => (σ 1).val j.castSucc] *
      ((((σ 0).val (Fin.last (N i)) : ℤ) : ℝ) * (((σ 1).val (Fin.last (N i)) : ℤ) : ℝ)))
    (key fun σ => E overlap[N i, fun j : Fin (N i) => (σ 0).val j.castSucc,
      fun j : Fin (N i) => (σ 1).val j.castSucc])

end Limit

/-- The overlap with a configuration `τ` that the permutation `π` of the sites preserves does not
change if `π` permutes the sites of the other configuration. -/
theorem overlap_comp_perm {N : ℕ} {τ : Fin N → ℤˣ} {π : Equiv.Perm (Fin N)} (hτ : τ ∘ π = τ)
    (σ : Fin N → ℤˣ) : overlap[N, τ, σ ∘ π] = overlap[N, τ, σ] := by
  have h1 := Equiv.sum_comp π fun i : Fin N => ((τ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)
  have h2 (i) : τ (π i) = τ i := congrFun hτ i
  simp only [h2] at h1
  exact congrArg _ h1

/-- **The law of the energy of the residual fields is invariant under the permutations of the sites
that preserve the teacher** `τ`: the random functions `σ ↦ E (σ ∘ π)` and `σ ↦ E σ` have the same
law, where `E σ` is the sum over the patterns of `f` of the residual field of `σ`. -/
theorem identDistrib_residualEnergy_comp_perm {Θ : Type*} [MeasurableSpace Θ] {N M : ℕ}
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) (ν : Measure Θ) [IsProbabilityMeasure ν]
    {τ : Fin N → ℤˣ} {π : Equiv.Perm (Fin N)} (hτ : τ ∘ π = τ) :
    IdentDistrib (fun (x : Fin M → Θ × (Fin N → ℝ)) (σ : Fin N → ℤˣ) =>
        ∑ a, f (x a).1 residualField[N, τ, overlap[N, τ, σ ∘ π], σ ∘ π, (x a).2])
      (fun (x : Fin M → Θ × (Fin N → ℝ)) (σ : Fin N → ℤˣ) =>
        ∑ a, f (x a).1 residualField[N, τ, overlap[N, τ, σ], σ, (x a).2])
      (Measure.pi fun _ => typedPatternLaw[ν, N]) (Measure.pi fun _ => typedPatternLaw[ν, N]) := by
  obtain ⟨c, hc, hcp⟩ := exists_measurePreserving_comp_perm_pi (gaussianReal 0 1) π.symm
  refine identDistrib_sum_comp_of_measurePreserving (K := Fin M)
    (X := fun _ => Θ × (Fin N → ℝ)) (P := fun _ => typedPatternLaw[ν, N])
    (c := fun _ => Prod.map id c) (f := fun _ (σ : Fin N → ℤˣ) (x : Θ × (Fin N → ℝ)) =>
      f x.1 residualField[N, τ, overlap[N, τ, σ], σ, x.2]) (T := (· ∘ π))
    (fun _ σ => hf.comp (g := uncurry f) (by fun_prop :
      Measurable fun x : Θ × (Fin N → ℝ) => (x.1, residualField[N, τ, overlap[N, τ, σ], σ, x.2])))
    (fun _ => (MeasurePreserving.id ν).prod hcp) fun _ σ x => ?_
  simp only [overlap_comp_perm hτ]
  have h2 (i) : τ (π i) = τ i := congrFun hτ i
  exact congrArg (f x.1) (Fintype.sum_equiv π _ _ fun i => by simp [hc, h2])

end SpinGlasses
