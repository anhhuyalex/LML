/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredCovariance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrementLimit
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RotationIncrement
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PairLaw
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Restored covariances for a finite family of activations

Let the pattern `b` of a perceptron have the activation `f (τ b)`, for a finite family `f`. For
every type `t` we consider the empirical covariances of the numbers `f' (S_b)` over the patterns
`b` of type `t` only. If the type `t` has a positive proportion of patterns, then these patterns
are the patterns of a perceptron with one activation, and all the other patterns are an additional
independent energy. So the theorem for one activation applies to every type, and the sum over the
types gives the covariances of all patterns. The covariances of a type with `o(N)` patterns tend to
`0`.

## Main results

* `SpinGlasses.map_typeArrays_eq`: the arrays of the patterns of one type have the law of the
  arrays of a perceptron with one activation and an additional energy.
* `SpinGlasses.exists_restored_covariance_of_type`: in the limit, the covariances of one type are a
  nondecreasing function of the overlap.
* `SpinGlasses.exists_good_parameters_forall_ghirlandaGuerra_types`: parameters of the perturbation
  such that the Ghirlanda–Guerra identities hold in the limit, for the full system and for the
  systems without two patterns of one type.
* `SpinGlasses.exists_good_parameters_forall_family_restored_covariance`: the theorem for all
  patterns.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 6.2 (one activation).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [DecidableEq Θ] {f : Θ → ℝ → ℝ}

/-- The indices `b` with `τ b = t` can be numbered by `Fin m`, if there are `m` of them. -/
theorem exists_sum_equiv_of_card_eq {M m : ℕ} {τ : Fin M → Θ} {t : Θ}
    (h : (Finset.univ.filter fun b => τ b = t).card = m) :
    ∃ φ : Fin m ⊕ {b // ¬ τ b = t} ≃ Fin M,
      (∀ k, τ (φ (Sum.inl k)) = t) ∧ ∀ b, φ (Sum.inr b) = b := by
  let e : {b // τ b = t} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])
  exact ⟨(Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.sumCompl fun b => τ b = t),
    fun k => by simpa using (e.symm k).property, fun b => by simp⟩

/-- The sampled arrays of the patterns `x`, separately for every type `t`: the overlaps, and for
every `t` the empirical covariances and the corrections of the patterns `b` with `τ b = t`. -/
scoped notation "typeArrays[" N ", " f ", " τ ", " x ", " σ "]" =>
  (((fun k k' => overlap[N, σ k, σ k']),
    fun t => ((fun k k' => ((N : ℕ) : ℝ)⁻¹ * ∑ b, ite (τ b = t)
        (deriv (f t) patternField[N, σ k, x b] * deriv (f t) patternField[N, σ k', x b]) 0),
      fun k => ((N : ℕ) : ℝ)⁻¹ * ∑ b, ite (τ b = t)
        (deriv (deriv (f t)) patternField[N, σ k, x b] -
          patternField[N, σ k, x b] * deriv (f t) patternField[N, σ k, x b]) 0)) :
    (ℕ → ℕ → ℝ) × (_ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))

/-- **The arrays of the patterns of one type.** Let `m` patterns have the type `t`. Then the
overlaps and the covariances of these patterns have the law of the arrays of a perceptron with `m`
patterns, the activation `f t`, and an independent additional energy, which is the energy of the
other patterns plus `H`. -/
theorem map_typeArrays_eq {N M m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun q => H q σ)
    (hf : ∀ θ, Measurable (f θ)) {τ : Fin M → Θ} {t : Θ} (φ : Fin m ⊕ {b // ¬ τ b = t} ≃ Fin M)
    (hφ : ∀ k, τ (φ (Sum.inl k)) = t) (hφ' : ∀ b, φ (Sum.inr b) = b) :
    ((patternLaw[M, N].prod Q).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, f (τ b) patternField[N, σ, ω.1 b] + H ω.2 σ).map
          fun σ => typeArrays[N, f, τ, ω.1, σ]).map
        (fun X : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) =>
          ((fun k k' => (X.1 k k', (X.2 t).1 k k'), (X.2 t).2) :
          (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[m, N].prod ((Measure.pi fun _ : {b // ¬ τ b = t} =>
        Measure.pi fun _ : Fin N => gaussianReal 0 1).prod Q)).bind fun ω =>
          (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
            ∑ b, f t patternField[N, σ, ω.1 b] +
              (∑ b : {b // ¬ τ b = t}, f (τ b) patternField[N, σ, ω.2.1 b] + H ω.2.2 σ)).map
            fun σ => patternArray[N, deriv (f t), deriv (deriv (f t)), ω.1, σ] := by
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  have hΨ := measurePreserving_pi_sum_split_prodAssoc φ
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) Q
  have hG : Measurable fun ω : (Fin M → Fin N → ℝ) × Ω => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, f (τ b) patternField[N, σ, ω.1 b] + H ω.2 σ :=
    Measure.measurable_infinitePi_const (measurable_count_tilted _ fun σ => by
      have := hH σ; fun_prop)
  have hG' : Measurable fun ω : (Fin m → Fin N → ℝ) × ({b // ¬ τ b = t} → Fin N → ℝ) × Ω =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, f t patternField[N, σ, ω.1 b] +
          (∑ b : {b // ¬ τ b = t}, f (τ b) patternField[N, σ, ω.2.1 b] + H ω.2.2 σ) :=
    Measure.measurable_infinitePi_const (measurable_count_tilted _ fun σ => by
      have := hH σ; fun_prop)
  rw [← hΨ.map_eq, Measure.bind_map hΨ.measurable.aemeasurable
    (Measure.measurable_map_of_measurable_of_measurable_uncurry hG' (by fun_prop)).aemeasurable,
    Measure.map_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry hG
      (by fun_prop)).aemeasurable (by fun_prop)]
  refine congrArg _ (funext fun ω => ?_)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hE (g : Θ → (Fin N → ℝ) → ℝ) : ∑ b, g (τ b) (ω.1 b) =
      ∑ k, g t (ω.1 (φ (Sum.inl k))) + ∑ b : {b // ¬ τ b = t}, g (τ b) (ω.1 b) := by
    rw [← φ.sum_comp, Fintype.sum_sum_type]
    simp only [hφ, hφ']
  have hS (g : (Fin N → ℝ) → ℝ) : ∑ b, (if τ b = t then g (ω.1 b) else 0) =
      ∑ k, g (ω.1 (φ (Sum.inl k))) := by
    rw [← φ.sum_comp, Fintype.sum_sum_type]
    simp only [hφ, hφ', ite_true]
    rw [Finset.sum_eq_zero fun b _ => ite_eq_right b.property, add_zero]
  have e₁ (σ : Fin N → ℤˣ) := hE fun θ x => f θ patternField[N, σ, x]
  have e₂ (σ σ' : Fin N → ℤˣ) := hS fun x =>
    deriv (f t) patternField[N, σ, x] * deriv (f t) patternField[N, σ', x]
  have e₃ (σ : Fin N → ℤˣ) := hS fun x => deriv (deriv (f t)) patternField[N, σ, x] -
    patternField[N, σ, x] * deriv (f t) patternField[N, σ, x]
  simp only [e₁, hφ', add_assoc]
  refine congrArg (fun g => Measure.map g _) (funext fun σ => ?_)
  simp only [comp_apply, e₂, e₃]

/-- **The overlaps of a perceptron with patterns in two groups.** The patterns of the second group
can be seen as an independent additional energy, or as patterns with their own activations. The
equivalence `φ` splits the patterns into the two groups. -/
theorem map_overlap_patterns_sum_eq {N : ℕ} {κ₁ κ₂ κ Ω : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype κ] (φ : κ₁ ⊕ κ₂ ≃ κ) [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun q => H q σ) {h : κ → ℝ → ℝ}
    (hh : ∀ b, Measurable (h b)) :
    (((Measure.pi fun _ : κ₁ => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      ((Measure.pi fun _ : κ₂ => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod Q)).bind
        fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ b, h (φ (Sum.inl b)) patternField[N, σ, ω.1 b] +
            (∑ b, h (φ (Sum.inr b)) patternField[N, σ, ω.2.1 b] + H ω.2.2 σ)).map
              (fun σ k k' => overlap[N, σ k, σ k']) =
      (((Measure.pi fun _ : κ => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod Q).bind
        fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ b, h b patternField[N, σ, ω.1 b] + H ω.2 σ).map
            fun σ k k' => overlap[N, σ k, σ k'] := by
  have hΨ := measurePreserving_pi_sum_split_prodAssoc φ
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) Q
  have hG : Measurable fun ω : (κ₁ → Fin N → ℝ) × (κ₂ → Fin N → ℝ) × Ω =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, h (φ (Sum.inl b)) patternField[N, σ, ω.1 b] +
          (∑ b, h (φ (Sum.inr b)) patternField[N, σ, ω.2.1 b] + H ω.2.2 σ) :=
    Measure.measurable_infinitePi_const (measurable_count_tilted _ fun σ => by
      have := hH σ; fun_prop)
  rw [← hΨ.map_eq, Measure.bind_map hΨ.measurable.aemeasurable hG.aemeasurable]
  simp only [← φ.sum_comp fun b => h b _, Fintype.sum_sum_type, add_assoc]

/-- The laws of overlap arrays converge along every ultrafilter. -/
theorem exists_tendsto_ultrafilter_overlapArray {ι : Type*} {U : Ultrafilter ι} {N : ι → ℕ}
    {R : ∀ i, Measure (ℕ → Fin (N i) → ℤˣ)} {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = (R i).map fun σ k k' => overlap[N i, σ k, σ k']) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), Tendsto Λ U (𝓝 Γ) := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine ProbabilityMeasure.exists_tendsto_ultrafilter_of_measure_eq_one hK (.of_forall fun i => ?_)
  refine (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 ?_
  rw [hΛ i]
  exact (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hK.isClosed.measurableSet).2
    (ae_of_all _ fun σ k _ k' _ => overlap_mem_Icc _ _)

/-- The topology of the arrays for finitely many types is compatible with their measurable
structure. (The instance search for the weak topology does not find this by itself.) -/
instance opensMeasurableSpace_typeArrays {Θ : Type*} [Finite Θ] :
    OpensMeasurableSpace ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ))) := inferInstance

/-- The mean over all `N` spins of a function of the patterns of one type is at most the number of
these patterns per spin times the bound of the function. -/
theorem abs_inv_mul_sum_ite_le {N M : ℕ} {τ : Fin M → Θ} {t : Θ} {g : Fin M → ℝ} {K : ℝ}
    (hg : ∀ b, |g b| ≤ K) :
    |(N : ℝ)⁻¹ * ∑ b, ite (τ b = t) (g b) 0| ≤
      ((Finset.univ.filter fun b => τ b = t).card : ℝ) / N * K := by
  rw [← Finset.sum_filter]
  exact (Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (by positivity) _ g
    fun b _ => hg b).trans_eq (by ring)

section Types

variable {ι : Type*} {U : Ultrafilter ι} {N M : ι → ℕ} {Ω : ι → Type}
  [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
  {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} {τ : ∀ i, Fin (M i) → Θ} {t : Θ}
  {J : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))}
  {J' : ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))}

omit [∀ i, IsProbabilityMeasure (Q i)] in
/-- **A type with few patterns has no covariance in the limit.** If the number of patterns of type
`t` is `o(N)`, the covariances and the corrections of these patterns tend to `0`. -/
theorem ae_typeArrays_eq_zero_of_tendsto [Finite Θ] (hH : ∀ i σ, Measurable fun q => H i q σ)
    (hf : ∀ θ, Measurable (f θ)) {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv (f t) x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv (f t)) x - x * deriv (f t) x| ≤ D₂)
    (hτ : Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) U (𝓝 0))
    (hJ : ∀ i, (J i : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, f (τ i b) patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ => typeArrays[N i, f, τ i, ω.1, σ])
    (hlim : Tendsto J U (𝓝 J')) :
    ∀ᵐ X ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))),
      ∀ k, (∀ k', (X.2 t).1 k k' = 0) ∧ (X.2 t).2 k = 0 := by
  have := Fintype.ofFinite Θ
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  have key {g : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) → ℝ} (hg : Continuous g) {K : ℝ}
      (hK : ∀ i (x : Fin (M i) → Fin (N i) → ℝ) (σ : ℕ → Fin (N i) → ℤˣ),
        |g typeArrays[N i, f, τ i, x, σ]| ≤
          ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i * K) :
      ∀ᵐ X ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))), g X = 0 := by
    refine ProbabilityMeasure.ae_eq_zero_of_tendsto_of_ae_abs_le hlim hg
      (by simpa using hτ.mul_const K) (.of_forall fun i => ?_)
    rw [hJ i]
    exact (Measure.ae_bind_map_iff (Measure.measurable_infinitePi_const
      (measurable_count_tilted _ fun σ => by have := hH i σ; fun_prop)) (by fun_prop)
      (measurableSet_le hg.abs.measurable measurable_const)).2
        (.of_forall fun ω => .of_forall fun σ => hK i ω.1 σ)
  refine ae_all_iff.2 fun k => .and (ae_all_iff.2 fun k' => ?_) ?_
  · refine key (g := fun X => (X.2 t).1 k k') (by fun_prop) (K := D₁ * D₁) fun i x σ =>
      abs_inv_mul_sum_ite_le fun b => ?_
    rw [abs_mul]
    exact mul_le_mul (hD₁ _) (hD₁ _) (abs_nonneg _) ((abs_nonneg _).trans (hD₁ 0))
  · exact key (g := fun X => (X.2 t).2 k) (by fun_prop) (K := D₂) fun i x σ =>
      abs_inv_mul_sum_ite_le fun b => hD₂ _

/-- The Gibbs measure of a perceptron with an additional energy is a measurable function of the
patterns and of the disorder of the additional energy. -/
theorem measurable_count_tilted_patterns_add {N m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {g : ℝ → ℝ}
    (hg : Measurable g) {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun q => H q σ) :
    Measurable fun ω : (Fin m → Fin N → ℝ) × Ω => Measure.count.tilted
      fun σ : Fin N → ℤˣ => ∑ b, g patternField[N, σ, ω.1 b] + H ω.2 σ :=
  measurable_count_tilted _ fun σ => by have := hH σ; fun_prop

/-- **The restored covariances of the patterns of one type.** Let the number of patterns of the type
`t` divided by `N` have a positive limit, and let the overlaps satisfy the Ghirlanda–Guerra
identities in the limit for the systems without two patterns of the type `t`. Then the covariance of
the patterns of the type `t` is a nondecreasing function of the overlap in the limit, and the
correction is a constant. -/
theorem exists_restored_covariance_of_type [Finite Θ] (hN : Tendsto N U atTop)
    (hH : ∀ i σ, Measurable fun q => H i q σ) (hf : ∀ θ, Measurable (f θ))
    (hft : ContDiff ℝ 2 (f t)) (hftc : HasCompactSupport (f t)) {α : ℝ}
    (hτ : Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) U (𝓝 α))
    (hα : α ≠ 0)
    (hGG : ∀ {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)},
      Tendsto Λ U (𝓝 Γ) → (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
        (((Measure.pi fun _ : Fin ((Finset.univ.filter fun b => τ i b = t).card - 2) ⊕
          {b // ¬ τ i b = t} => Measure.pi fun _ : Fin (N i) => gaussianReal 0 1).prod
            (Q i)).bind fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted
              fun σ : Fin (N i) → ℤˣ => ∑ b, Sum.elim (fun _ => f t)
                (fun b : {b // ¬ τ i b = t} => f (τ i b)) b
                patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
                  fun σ k k' => overlap[N i, σ k, σ k']) →
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hJ : ∀ i, (J i : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, f (τ i b) patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ => typeArrays[N i, f, τ i, ω.1, σ])
    (hlim : Tendsto J U (𝓝 J')) :
    ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x) ∧
      c + a 1 = ∫ x, x * a x
        ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map (fun X => X.1 0 1) ∧
      ∀ᵐ X ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))), ∀ k,
        (∀ k', k ≠ k' → (X.2 t).1 k k' = a (X.1 k k')) ∧ (X.2 t).1 k k = a 1 ∧
          (X.2 t).2 k = c := by
  have hd := measurable_deriv (f t)
  have hd' := measurable_deriv (deriv (f t))
  let n (i : ι) : ℕ := (Finset.univ.filter fun b => τ i b = t).card
  replace hτ : Tendsto (fun i => (n i : ℝ) / N i) U (𝓝 α) := hτ
  have hn2 : ∀ᶠ i in U, 2 ≤ n i :=
    (hN.atTop_of_tendsto_natCast_div (lt_of_le_of_ne (ge_of_tendsto' hτ fun i => by positivity)
      hα.symm) hτ).eventually_ge_atTop 2
  have hτ' : Tendsto (fun i => ((n i - 2 + 2 : ℕ) : ℝ) / N i) U (𝓝 α) :=
    hτ.congr' (hn2.mono fun i hi => by simp only [Nat.sub_add_cancel hi])
  -- the energy of the other patterns
  let Q' (i : ι) := (Measure.pi fun _ : {b // ¬ τ i b = t} =>
    Measure.pi fun _ : Fin (N i) => gaussianReal 0 1).prod (Q i)
  let H' (i : ι) (q : ({b // ¬ τ i b = t} → Fin (N i) → ℝ) × Ω i) (σ : Fin (N i) → ℤˣ) : ℝ :=
    ∑ b : {b // ¬ τ i b = t}, f (τ i b) patternField[N i, σ, q.1 b] + H i q.2 σ
  have hH' (i : ι) (σ : Fin (N i) → ℤˣ) : Measurable fun q => H' i q σ := by
    simp only [H']
    fun_prop (disch := exact hH i σ)
  have hG (m : ℕ) (i : ι) := measurable_count_tilted_patterns_add (m := m) (hf t) (hH' i)
  let Λ (i : ι) : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) :=
    ⟨_, Measure.isProbabilityMeasure_bind_map_infinitePi (κ := ℕ)
      (P := patternLaw[n i - 2 + 2, N i].prod (Q' i)) (hG _ i)
      (Φ := fun ω σ => patternArray[N i, deriv (f t), deriv (deriv (f t)), ω.1, σ]) (by fun_prop)⟩
  let Λo (i : ι) : ProbabilityMeasure (ℕ → ℕ → ℝ) :=
    ⟨((patternLaw[n i - 2, N i].prod (Q' i)).bind fun ω => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ b, f t patternField[N i, σ, ω.1 b] + H' i ω.2 σ).map
          fun σ k k' => overlap[N i, σ k, σ k'],
      Measure.isProbabilityMeasure_map_bind_infinitePi (hG _ i) (by fun_prop)⟩
  obtain ⟨Γ, hΓlim⟩ := exists_tendsto_ultrafilter_overlapArray (U := U) (Λ := Λo) fun i => rfl
  have hΓ := hGG hΓlim fun i => map_overlap_patterns_sum_eq
    (Equiv.refl (Fin (n i - 2) ⊕ {b // ¬ τ i b = t})) (Q := Q i) (hH i)
    (h := Sum.elim (fun _ => f t) fun b => f (τ i b.val)) (Sum.rec (fun _ => hf t) fun _ => hf _)
  let π : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) :=
    fun X => (fun k k' => (X.1 k k', (X.2 t).1 k k'), (X.2 t).2)
  have hπ : Continuous π := by fun_prop
  have hΛlim : Tendsto Λ U (𝓝 (J'.map π)) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hπ).congr'
      (hn2.mono fun i hi => ProbabilityMeasure.toMeasure_injective ?_)
    obtain ⟨φ, hφ, hφ'⟩ := exists_sum_equiv_of_card_eq (τ := τ i) (t := t) (m := n i - 2 + 2)
      (Nat.sub_add_cancel hi).symm
    rw [ProbabilityMeasure.toMeasure_map, hJ i]
    exact map_typeArrays_eq (hH i) hf φ hφ hφ'
  obtain ⟨D, hD⟩ := hftc.deriv.exists_bound_of_continuous (hft.continuous_deriv (by norm_num))
  obtain ⟨hR, a, c, ha, ha0, hac, haΛ⟩ := ae_restored_covariance_of_contDiff hN hτ' hH' hft hftc hD
    (Λ := Λ) (Λo := Λo) (fun i => rfl) (fun i => rfl) hΛlim hΓlim hΓ
  rw [ProbabilityMeasure.toMeasure_map] at hR haΛ
  refine ⟨a, c, ha, fun x => (ha0 x).1, ?_, ae_of_ae_map hπ.measurable.aemeasurable haΛ⟩
  rw [hac, ← hR, Measure.map_map (by fun_prop) hπ.measurable, Measure.map_map (by fun_prop)
    (by fun_prop)]
  rfl

end Types

omit [DecidableEq Θ] in
/-- **The sum of the covariances of finitely many types.** If the covariances and corrections of
every type are functions of the overlap as in `exists_restored_covariance_of_type`, then so are
their sums over the types. -/
theorem exists_sum_restored_covariance [Fintype Θ]
    {J' : ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1
      ((J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map Prod.fst))
    (h : ∀ t, ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x) ∧ c + a 1 = ∫ x, x * a x
      ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map (fun X => X.1 0 1) ∧
      ∀ᵐ X ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))), ∀ k,
        (∀ k', k ≠ k' → (X.2 t).1 k k' = a (X.1 k k')) ∧ (X.2 t).1 k k = a 1 ∧
          (X.2 t).2 k = c) :
    ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x) ∧ c + a 1 = ∫ x, x * a x
      ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map (fun X => X.1 0 1) ∧
      ∀ᵐ X ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))), ∀ k,
        (∀ k', k ≠ k' → ∑ t, (X.2 t).1 k k' = a (X.1 k k')) ∧ ∑ t, (X.2 t).1 k k = a 1 ∧
          ∑ t, (X.2 t).2 k = c := by
  choose a c ha ha0 hac hae using h
  have hm : Measurable fun X : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) => X.1 0 1 := by
    fun_prop
  have : IsProbabilityMeasure
      ((J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hR : ∀ᵐ x ∂(J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map
      (fun X => X.1 0 1), x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).2
      (ae_of_ae_map measurable_fst.aemeasurable hΓ.ae_apply_zero_one_mem_Icc)
  have : IsProbabilityMeasure ((J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map
      (fun X => X.1 0 1)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hi (t : Θ) : Integrable (fun x => x * a t x)
      ((J' : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))).map (fun X => X.1 0 1)) :=
    .of_bound (measurable_id.mul (ha t).measurable).aestronglyMeasurable (a t 1) <|
      hR.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 (ha0 t x))]
        exact (mul_le_of_le_one_left (ha0 t x) hx.2).trans (ha t hx.2)
  refine ⟨fun x => ∑ t, a t x, ∑ t, c t, fun x y hxy => Finset.sum_le_sum fun t _ => ha t hxy,
    fun x => Finset.sum_nonneg fun t _ => ha0 t x, ?_, ?_⟩
  · simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun t _ => hi t, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => hac t
  · filter_upwards [ae_all_iff.2 hae] with X hX k
    exact ⟨fun k' hk => Finset.sum_congr rfl fun t _ => (hX t k).1 k' hk,
      Finset.sum_congr rfl fun t _ => (hX t k).2.1, Finset.sum_congr rfl fun t _ => (hX t k).2.2⟩

/-- **Good parameters for the full system and for the systems without two patterns of one type.** -/
theorem exists_good_parameters_forall_ghirlandaGuerra_types [Finite Θ] {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) (hf : ∀ θ, Measurable (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) (τ : ∀ i, Fin (M i) → Θ) {s : ι → ℝ} (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) → ∀ {l' : Filter ι} [l'.NeBot]
        {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l →
        Tendsto Λ l' (𝓝 Γ) →
        ((∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) = ((patternLaw[M i, N i].prod tensorField[N i]).bind
            fun ω => Measure.infinitePi fun _ : ℕ => Measure.count.tilted
              fun σ : Fin (N i) → ℤˣ => ∑ b, f (τ i b) patternField[N i, σ, ω.1 b] +
                perturbation[N i, s i, y i, σ, ω.2]).map fun σ k k' => overlap[N i, σ k, σ k']) ∨
          ∃ t, ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
            (((Measure.pi fun _ : Fin ((Finset.univ.filter fun b => τ i b = t).card - 2) ⊕
              {b // ¬ τ i b = t} => Measure.pi fun _ : Fin (N i) => gaussianReal 0 1).prod
                tensorField[N i]).bind fun ω => Measure.infinitePi fun _ : ℕ =>
                  Measure.count.tilted fun σ : Fin (N i) → ℤˣ => ∑ b, Sum.elim (fun _ => f t)
                    (fun b : {b // ¬ τ i b = t} => f (τ i b)) b patternField[N i, σ, ω.1 b] +
                      perturbation[N i, s i, y i, σ, ω.2]).map
                        fun σ k k' => overlap[N i, σ k, σ k']) →
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) := by
  have := Fintype.ofFinite Θ
  have hfe (θ : Θ) : Integrable (fun y => Real.exp |f θ y|) (gaussianReal 0 1) :=
    .of_bound (by have := hf θ; fun_prop) (Real.exp B) <| .of_forall fun y => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (hB θ y)
  have hC (θ : Θ) : ∫ y, Real.exp |f θ y| ∂gaussianReal 0 1 ≤ Real.exp B :=
    (integral_mono (hfe θ) (integrable_const _) fun y => Real.exp_le_exp.2 (hB θ y)).trans_eq
      (by simp)
  have hN0 := hN.eventually_ne_atTop 0
  obtain ⟨S₀, hS₀, -, h₀, hG₀⟩ := exists_good_parameters_forall_ghirlandaGuerra_patterns hN0
    (κ := fun i => Fin (M i)) (f := fun i b => f (τ i b)) (fun i b => hf _) (fun i b => hfe _)
    (fun i b => hC _) hst (by simpa using hMs)
  have hcard (t : Θ) : Tendsto (fun i => (Fintype.card (Fin ((Finset.univ.filter
      fun b => τ i b = t).card - 2) ⊕ {b // ¬ τ i b = t}) : ℝ) / s i ^ 4) l (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hMs
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun b => τ i b = t
    rw [Finset.card_univ, Fintype.card_fin] at h
    have : Fintype.card (Fin ((Finset.univ.filter fun b => τ i b = t).card - 2) ⊕
        {b // ¬ τ i b = t}) ≤ M i := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype]
      omega
    gcongr
  choose S hS _ h₁ hG₁ using fun t : Θ => exists_good_parameters_forall_ghirlandaGuerra_patterns hN0
    (κ := fun i => Fin ((Finset.univ.filter fun b => τ i b = t).card - 2) ⊕ {b // ¬ τ i b = t})
    (f := fun i => Sum.elim (fun _ => f t) fun b => f (τ i b))
    (fun i b => by cases b <;> exact hf _) (fun i b => by cases b <;> exact hfe _)
    (fun i b => by cases b <;> exact hC _) hst (hcard t)
  have hμ : Tendsto (fun _ : ι => uniformParameters[ℕ].real Set.univ) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)))
  have hSm (i : ι) : MeasurableSet (⋂ t ∈ Finset.univ, S t i) :=
    Finset.univ.measurableSet_biInter fun t _ => hS t i
  refine ⟨fun i => (⋂ t ∈ Finset.univ, S t i) ∩ S₀ i, fun i => (hSm i).inter (hS₀ i),
    tendsto_measureReal_inter_of_tendsto_univ hμ hS₀
      (tendsto_measureReal_biInter_finset_of_tendsto_univ Finset.univ hμ (fun t _ => hS t)
        fun t _ => h₁ t) h₀, fun y hy l' _ Λ Γ hl hlim hΛ => ?_⟩
  rcases hΛ with hΛ | ⟨t, hΛ⟩
  · exact hG₀ y (hy.mono fun _ h => h.2) hl hlim hΛ
  · exact hG₁ t y (hy.mono fun _ h => Set.mem_iInter₂.1 h.1 t (Finset.mem_univ t)) hl hlim hΛ

/-- **The laws of the arrays of all types converge along every ultrafilter.** -/
theorem exists_tendsto_ultrafilter_typeArrays [Finite Θ] {ι : Type*} {U : Ultrafilter ι}
    {N M : ι → ℕ} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} (hH : ∀ i σ, Measurable fun q => H i q σ)
    (hf : ∀ θ, Measurable (f θ)) {D₁ D₂ : ℝ} (hD₁ : ∀ θ x, |deriv (f θ) x| ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D₂) {τ : ∀ i, Fin (M i) → Θ}
    {α : Θ → ℝ} (hτ : ∀ t, Tendsto (fun i =>
      ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) U (𝓝 (α t)))
    {J : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))}
    (hJ : ∀ i, (J i : Measure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, f (τ i b) patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ => typeArrays[N i, f, τ i, ω.1, σ]) :
    ∃ J' : ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ))),
      Tendsto J U (𝓝 J') := by
  have := Fintype.ofFinite Θ
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  have hK : IsCompact ((Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ => Icc (-1 : ℝ) 1) ×ˢ
      Set.univ.pi fun t : Θ => (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ =>
        Icc (-((α t + 1) * (D₁ * D₁))) ((α t + 1) * (D₁ * D₁))) ×ˢ
          Set.univ.pi fun _ : ℕ => Icc (-((α t + 1) * D₂)) ((α t + 1) * D₂)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod <|
      isCompact_univ_pi fun _ => (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  refine Measure.exists_tendsto_ultrafilter_bind_map_infinitePi
    (fun i => measurable_count_tilted _ fun σ => by have := hH i σ; fun_prop) (fun i => by fun_prop)
    hJ hK ?_
  filter_upwards [eventually_all.2 fun t => (hτ t).eventually_le_const (lt_add_one (α t))]
    with i hi ω σ
  refine ⟨fun k _ k' _ => overlap_mem_Icc _ _, fun t _ => ⟨fun k _ k' _ => abs_le.1 ?_,
    fun k _ => abs_le.1 ?_⟩⟩
  · refine (abs_inv_mul_sum_ite_le (K := D₁ * D₁) fun b => ?_).trans
      (mul_le_mul_of_nonneg_right (hi t) (mul_self_nonneg _))
    rw [abs_mul]
    exact mul_le_mul (hD₁ _ _) (hD₁ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hD₁ t 0))
  · exact (abs_inv_mul_sum_ite_le (K := D₂) fun b => hD₂ _ _).trans
      (mul_le_mul_of_nonneg_right (hi t) hD₂0)

/-- The sum of the arrays over the types is the array of all patterns. -/
theorem map_sum_typeArrays_eq [Fintype Θ] {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure ((Fin M → Fin N → ℝ) × Ω)}
    {G : (Fin M → Fin N → ℝ) × Ω → Measure (Fin N → ℤˣ)} [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : Measurable G) (τ : Fin M → Θ) :
    (P.bind fun ω => (Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ => typeArrays[N, f, τ, ω.1, σ]).map
        (fun X : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) =>
          ((fun k k' => (X.1 k k', ∑ t, (X.2 t).1 k k'), fun k => ∑ t, (X.2 t).2 k) :
            (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      P.bind fun ω => (Measure.infinitePi fun _ : ℕ => G ω).map
        fun σ => cavityArray[N, f, τ, ω.1, σ] := by
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  rw [Measure.map_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
    (Measure.measurable_infinitePi_const hG) (by fun_prop)).aemeasurable (by fun_prop)]
  refine congrArg _ (funext fun ω => ?_)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have h (g : Θ → Fin M → ℝ) : ∑ t, (N : ℝ)⁻¹ * ∑ b, ite (τ b = t) (g t b) 0 =
      (N : ℝ)⁻¹ * ∑ b, g (τ b) b := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp
  refine congrArg (fun g => Measure.map g _) (funext fun σ => ?_)
  refine Prod.ext (funext fun k => funext fun k' => Prod.ext rfl ?_) (funext fun k => ?_)
  · exact h fun t b => deriv (f t) patternField[N, σ k, ω.1 b] *
      deriv (f t) patternField[N, σ k', ω.1 b]
  · exact h fun t b => deriv (deriv (f t)) patternField[N, σ k, ω.1 b] -
      patternField[N, σ k, ω.1 b] * deriv (f t) patternField[N, σ k, ω.1 b]

/-- The set of the arrays where the covariance is the function `a` of the overlap and the
correction is the constant `c` is measurable. -/
theorem measurableSet_covariance_eq_overlap {a : ℝ → ℝ} (ha : Measurable a) (c : ℝ) :
    MeasurableSet {X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) | ∀ k,
      (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c} := by
  convert (measurable_fst (measurableSet_setOf_snd_eq_comp_fst ha (a 1))).inter
    (MeasurableSet.iInter fun k => measurableSet_eq_fun
      (f := fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => X.2 k) (g := fun _ => c)
      (by fun_prop) (by fun_prop)) using 1
  ext X
  simp [← and_assoc, forall_and]

/-- **Deterministic covariance and cavity correction for a finite family of activations.** Let the
pattern `b` of the `i`-th perceptron have the activation `f (τ i b)`, for a finite family `f` of
twice continuously differentiable functions with compact support. Let `N i → ∞`, and let the number
of the patterns of type `t` divided by `N i` converge to `α t` for every `t`; the value `0` is
allowed. For good parameters of the perturbation and along every ultrafilter, the laws of the arrays
of the overlaps, covariances and corrections converge, the overlaps satisfy the Ghirlanda–Guerra
identities in the limit, and there the covariance is a nondecreasing function `a` of the overlap,
the correction is a constant `c`, and `c + a 1 = ∫ x a(x) dμ` for the law `μ` of one overlap. -/
theorem exists_good_parameters_forall_family_restored_covariance [Finite Θ] {ι : Type*}
    {l : Filter ι} {N M : ι → ℕ} (hN : Tendsto N l atTop) (hf : ∀ θ, ContDiff ℝ 2 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ} {α : Θ → ℝ}
    (hτ : ∀ t, Tendsto (fun i =>
      ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) l (𝓝 (α t)))
    {s : ι → ℝ} (hst : Tendsto s l atTop) (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) → ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
        ∀ {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))},
        (∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
          (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
            (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
              ∑ b, f (τ i b) patternField[N i, σ, ω.1 b] + perturbation[N i, s i, y i, σ, ω.2]).map
                fun σ => cavityArray[N i, f, τ i, ω.1, σ]) →
        ∃ (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)))
          (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)) (a : ℝ → ℝ) (c : ℝ), Tendsto Λ U (𝓝 Λ') ∧
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
          (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
          Monotone a ∧ (∀ x, 0 ≤ a x) ∧
          c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
          ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
            (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have := Fintype.ofFinite Θ
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨R, D, hR, hD⟩ := HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le hfc hf
  obtain ⟨B, D₁, D₂, hB, hD₁, hD₂0, hD₂⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le le_rfl hf hR hD
  obtain ⟨S, hS, hS1, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_types hN hfm hB τ hst hMs
  refine ⟨S, hS, hS1, fun y hy U hU Λ hΛ => ?_⟩
  have hHm (i : ι) := measurable_perturbation (N := N i) (s i) (y i)
  have hG (i : ι) := measurable_count_tilted _
    (measurable_perturbedPerceptron_energy (N := N i) (fun b => hfm (τ i b)) (s i) (y i))
  let J (i : ι) : ProbabilityMeasure ((ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ))) :=
    ⟨_, Measure.isProbabilityMeasure_bind_map_infinitePi (κ := ℕ)
      (P := patternLaw[M i, N i].prod tensorField[N i]) (hG i)
      (Φ := fun ω σ => typeArrays[N i, f, τ i, ω.1, σ]) (by fun_prop)⟩
  obtain ⟨J', hlim⟩ := exists_tendsto_ultrafilter_typeArrays (U := U) hHm hfm hD₁ hD₂0 hD₂
    (fun t => (hτ t).mono_left hU) (J := J) fun i => rfl
  let T : (ℕ → ℕ → ℝ) × (Θ → (ℕ → ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) :=
    fun X => (fun k k' => (X.1 k k', ∑ t, (X.2 t).1 k k'), fun k => ∑ t, (X.2 t).2 k)
  have hT : Continuous T := by fun_prop
  have hΛJ (i : ι) : (J i).map T = Λ i := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, hΛ i]
    exact map_sum_typeArrays_eq (hG i) (τ i)
  have hΓ : IsGhirlandaGuerraOverlapLaw 1
      ((J'.map Prod.fst : ProbabilityMeasure (ℕ → ℕ → ℝ)) : Measure (ℕ → ℕ → ℝ)) :=
    hGG y hy hU (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      continuous_fst) (.inl fun i => by
        rw [ProbabilityMeasure.toMeasure_map]
        exact Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const (hG i))
          (by fun_prop) measurable_fst (by fun_prop) fun _ _ => rfl)
  obtain ⟨a, c, ha, ha0, hac, hae⟩ := exists_sum_restored_covariance (J' := J')
    (by rwa [ProbabilityMeasure.toMeasure_map] at hΓ) fun t => by
      by_cases ht : α t = 0
      · refine ⟨fun _ => 0, 0, monotone_const, fun _ => le_rfl, by simp, ?_⟩
        filter_upwards [ae_typeArrays_eq_zero_of_tendsto hHm hfm (hD₁ t) (hD₂ t)
          (ht ▸ (hτ t).mono_left hU) (fun i => rfl) hlim] with X hX k
        exact ⟨fun k' _ => (hX k).1 k', (hX k).1 k, (hX k).2⟩
      · exact exists_restored_covariance_of_type (hN.mono_left hU) hHm hfm (hf t) (hfc t)
          ((hτ t).mono_left hU) ht (fun hlim hΛ => hGG y hy hU hlim (.inr ⟨t, hΛ⟩))
          (fun i => rfl) hlim
  refine ⟨J'.map T, J'.map Prod.fst, a, c, ?_, hΓ, ?_, ha, ha0, ?_, ?_⟩
  · simpa only [hΛJ] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hT
  · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (by fun_prop) hT.measurable]
    rfl
  · rw [hac, ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hT.measurable.aemeasurable
      (measurableSet_covariance_eq_overlap ha.measurable c)).2 hae

end SpinGlasses
