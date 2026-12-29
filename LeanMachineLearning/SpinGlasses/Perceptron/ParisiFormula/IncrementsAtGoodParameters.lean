/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FamilyRestoredCovariance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.CompactSupportBound
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The increments of the free energy and the limiting overlap

The pattern `b` of an Ising perceptron with `M` patterns has the activation `f (τ b)`, where `f` is
a finite family of smooth functions with compact support. Let `M / N → α`, and let the proportion of
the patterns of type `t` converge to `ν {t}`, for a probability measure `ν` on the types. The model
is perturbed at good parameters. If the laws of the overlap arrays converge, the limit has the
Ghirlanda–Guerra identities. Let `p` be its quantile path. This file proves that the increment of
the mean free energy for one more spin, plus `α` times the increment for one more pattern whose type
has the law `ν`, converges to the variational functional `α ∫ V_{f θ}(p) dν(θ) + S(p)`.

The lower bound for the free energy uses only that the functional is at least its infimum. The
statement for the path `p` itself gives information on the limiting overlap when the increments are
close to the infimum. The case of one activation is the one of a family with one member.

## Main results

* `SpinGlasses.exists_good_parameters_forall_add_isingEntropy_le`: the increments and the functional
  at the limiting overlap path.
* `SpinGlasses.eventually_le_integral_min_familyIncrement`: the lower bound for the mean of the
  increments over the parameters, also if they are cut off from above.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Propositions 7.2 and 7.3 for one
  activation function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`, if the
pattern `a` has the activation `f (τ a)`. -/
scoped notation "familyEnergy[" N ", " f ", " τ ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f (τ a) patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The mean of `log ∑ exp` for the types `τ` of the patterns. -/
scoped notation "familyMeanLogZ[" N ", " M ", " f ", " τ ", " s ", " y "]" =>
  ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp familyEnergy[N, f, τ, s, y, σ, z])
    ∂(Measure.prod patternLaw[M, N] tensorField[N])

/-- The mean free energy of one more pattern whose type has the law `ν`, if the present patterns
have the types `τ`. -/
scoped notation "freshPatternMean[" N ", " M ", " ν ", " f ", " τ ", " s ", " y "]" =>
  ∫ z, ∫ x, Real.log (∫ σ, Real.exp (typedEnergy[N, f] σ x) ∂(Measure.tilted Measure.count
    fun σ : Fin N → ℤˣ => familyEnergy[N, f, τ, s, y, σ, z])) ∂typedPatternLaw[ν, N]
      ∂(Measure.prod patternLaw[M, N] tensorField[N])

/-- The increment of the mean free energy for one more spin, plus `α` times the increment for one
more pattern whose type has the law `ν`. -/
scoped notation "familyIncrement[" N ", " M ", " ν ", " f ", " τ ", " α ", " s ", " s' ", " y "]" =>
  familyMeanLogZ[N + 1, M, f, τ, s', y] - familyMeanLogZ[N, M, f, τ, s, y] - Real.log 2 +
    α * freshPatternMean[N, M, ν, f, τ, s, y]

/-- The law of the overlap array of replicas, for the types `τ` of the patterns. -/
scoped notation "familyOverlapLaw[" N ", " M ", " f ", " τ ", " s ", " y "]" =>
  Measure.map (fun σ k k' => overlap[N, σ k, σ k'])
    (Measure.bind (Measure.prod patternLaw[M, N] tensorField[N]) fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.tilted Measure.count
        fun σ : Fin N → ℤˣ => familyEnergy[N, f, τ, s, y, σ, z])

/-- The law of the overlap array is a probability measure, and the array is almost surely in the
compact set of the arrays with entries in `[-1, 1]`. -/
theorem isProbabilityMeasure_familyOverlapLaw_and_ae_mem (hf : ∀ θ, Measurable (f θ)) (N : ℕ)
    {M : ℕ} (τ : Fin M → Θ) (s : ℝ) (y : ℕ → ℝ) :
    IsProbabilityMeasure familyOverlapLaw[N, M, f, τ, s, y] ∧
      ∀ᵐ R ∂familyOverlapLaw[N, M, f, τ, s, y],
        R ∈ univ.pi fun _ : ℕ => univ.pi fun _ : ℕ => Icc (-1 : ℝ) 1 := by
  refine ⟨Measure.isProbabilityMeasure_map_bind_infinitePi (measurable_count_tilted _
    (measurable_perturbedPerceptron_energy (fun b => hf (τ b)) s y)) (by fun_prop), ?_⟩
  refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) ?_).2
    (ae_of_all _ fun σ k _ k' _ => overlap_mem_Icc _ _)
  exact .univ_pi fun _ => .univ_pi fun _ => measurableSet_Icc

/-- The mean of `log ∑ exp` is a measurable function of the parameters. -/
theorem measurable_familyMeanLogZ (hf : ∀ θ, Measurable (f θ)) (N : ℕ) {M : ℕ} (τ : Fin M → Θ)
    (s : ℝ) : Measurable fun y : ℕ → ℝ => familyMeanLogZ[N, M, f, τ, s, y] := by
  have hE (σ : Fin N → ℤˣ) : Measurable
      fun q : (ℕ → ℝ) × (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
        familyEnergy[N, f, τ, s, q.1, σ, q.2] :=
    Measurable.add (by fun_prop) (Measurable.tsum_dotProduct (by fun_prop) (by fun_prop))
  exact (Measurable.stronglyMeasurable (by fun_prop :
    Measurable fun q : (ℕ → ℝ) × (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp familyEnergy[N, f, τ, s, q.1, σ, q.2]))
    ).integral_prod_right'.measurable

/-- The mean of `log ∑ exp` is an integrable function of the parameters. -/
theorem integrable_familyMeanLogZ (hf : ∀ θ, Measurable (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) {M : ℕ} (τ : Fin M → Θ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y => familyMeanLogZ[N, M, f, τ, s, y]) uniformParameters[ℕ] :=
  (integrable_and_integral_perturbed_free_energy_le (P := patternLaw[M, N])
    (H := fun x σ => ∑ a, f (τ a) patternField[N, σ, x a]) (Nat.pos_of_ne_zero hN) hs fun σ =>
      integrable_finsetSum _ fun a _ => .of_bound
        ((hf (τ a)).comp (by fun_prop)).aestronglyMeasurable B (ae_of_all _ fun x => hB _ _)).1

variable [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The mean free energy of one more pattern is at most `sup |f|` in absolute value. -/
theorem abs_freshPatternMean_le {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) {N M : ℕ} (τ : Fin M → Θ)
    (s : ℝ) (y : ℕ → ℝ) : |freshPatternMean[N, M, ν, f, τ, s, y]| ≤ B :=
  abs_integral_integral_le_of_forall_abs_le _ (fun _ => typedPatternLaw[ν, N]) _ fun _ _ =>
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun _ => hB _ _)

variable [Finite Θ] [MeasurableSingletonClass Θ]

omit [IsProbabilityMeasure ν] in
/-- The mean free energy of one more pattern is a measurable function of the parameters. -/
theorem measurable_freshPatternMean (hf : ∀ θ, Measurable (f θ)) {N M : ℕ} (τ : Fin M → Θ)
    (s : ℝ) : Measurable fun y : ℕ → ℝ => freshPatternMean[N, M, ν, f, τ, s, y] := by
  have hE (σ : Fin N → ℤˣ) : Measurable
      fun q : (ℕ → ℝ) × (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
        familyEnergy[N, f, τ, s, q.1, σ, q.2] :=
    Measurable.add (by fun_prop) (Measurable.tsum_dotProduct (by fun_prop) (by fun_prop))
  have hm := measurable_log_integral_exp_of_measurable_measure (measurable_count_tilted _ hE)
    (u := fun (σ : Fin N → ℤˣ) (x : Θ × (Fin N → ℝ)) => typedEnergy[N, f] σ x)
    (measurable_from_prod_countable_right fun σ =>
      measurable_typedEnergy (measurable_from_prod_countable_right hf) σ)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := typedPatternLaw[ν, N])).integral_prod_right'.measurable

omit [IsProbabilityMeasure ν] in
/-- The sum of the increments is a measurable function of the types and the parameters. -/
theorem measurable_familyIncrement (hf : ∀ θ, Measurable (f θ)) (N M : ℕ) (α s s' : ℝ) :
    Measurable fun ω : (Fin M → Θ) × (ℕ → ℝ) =>
      familyIncrement[N, M, ν, f, ω.1, α, s, s', ω.2] := by
  refine measurable_from_prod_countable_right fun τ => ?_
  have h1 : Measurable fun y : ℕ → ℝ => familyMeanLogZ[N + 1, M, f, τ, s', y] := by
    simpa only [Nat.cast_add, Nat.cast_one] using measurable_familyMeanLogZ hf (N + 1) τ s'
  exact ((h1.sub (measurable_familyMeanLogZ hf N τ s)).sub_const _).add
    ((measurable_freshPatternMean hf τ s).const_mul α)

/-- The sum of the increments is an integrable function of the parameters. -/
theorem integrable_familyIncrement (hf : ∀ θ, Measurable (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {N : ℕ} (hN : N ≠ 0) {M : ℕ} (τ : Fin M → Θ) {s s' : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    Integrable (fun y => familyIncrement[N, M, ν, f, τ, α, s, s', y]) uniformParameters[ℕ] := by
  have h1 : Integrable (fun y => familyMeanLogZ[N + 1, M, f, τ, s', y]) uniformParameters[ℕ] := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      integrable_familyMeanLogZ hf hB (N := N + 1) N.succ_ne_zero τ hs'
  have h2 := integrable_familyMeanLogZ hf hB hN τ hs
  have h3 : Integrable (fun y => freshPatternMean[N, M, ν, f, τ, s, y]) uniformParameters[ℕ] :=
    .of_bound (measurable_freshPatternMean hf τ s).aestronglyMeasurable B
      (ae_of_all _ fun y => abs_freshPatternMean_le hB τ s y)
  fun_prop

omit [MeasurableSingletonClass Θ] in
/-- The sum of the increments has a lower bound that is uniform in the system sizes and in the types
of the patterns. -/
theorem exists_forall_neg_le_familyIncrement (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {r α : ℝ} (hr : 0 ≤ r) (hα : 0 ≤ α) :
    ∃ C, ∀ (N M : ℕ), N ≠ 0 → (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (s s' : ℝ), 0 ≤ s → 0 ≤ s' →
      |s' ^ 2 - s ^ 2| ≤ 1 → s ^ 2 / (N + 1) ≤ 1 → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
        -C ≤ familyIncrement[N, M, ν, f, τ, α, s, s', y] := by
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  obtain ⟨R, D, hR, hD⟩ :=
    HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le hfc hf
  obtain ⟨C, hC⟩ := exists_forall_neg_le_family_spin_increment hf hR hD hr
  refine ⟨C + Real.log 2 + α * B, fun N M hN hMN τ s s' hs hs' h1 h2 y hy => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left
    (neg_le_of_abs_le (abs_freshPatternMean_le (ν := ν) (N := N) hB τ s y)) hα
  linarith [hC N M hN hMN τ s s' hs hs' h1 h2 y hy]

/-- The limit of the increments along an ultrafilter, if the laws of all arrays converge and the
bounds hold for all indices. This is a step of `exists_good_parameters_forall_add_isingEntropy_le`,
after the choice of the good parameters. -/
private theorem exists_tendsto_familyIncrement_of_forall {ι : Type*} {U : Ultrafilter ι}
    {N M : ι → ℕ}
    (hN0 : ∀ i, N i ≠ 0) (hN : Tendsto N U atTop) {r : ℝ} (hr : ∀ i, (M i : ℝ) / N i ≤ r)
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ))
    {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) U (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) U (𝓝 0)) {y : ι → ℕ → ℝ}
    (hy : ∀ i q, |y i q| ≤ 2) {Λa : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛa : ∀ i, (Λa i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          familyEnergy[N i, f, τ i, s i, y i, σ, ω]).map
            fun σ => cavityArray[N i, f, τ i, ω.1, σ])
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))} (hlim : Tendsto Λa U (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {a : ℝ → ℝ} {c : ℝ}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛΓ : (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ)
    (ha : Monotone a) (ha0 : ∀ x, 0 ≤ a x)
    (hac : c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1))
    (haΛ : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
      (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) (α : ℝ) :
    ∃ S : ℝ, isingEntropy p = S ∧
      Tendsto (fun i => familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y i]) U
        (𝓝 (S + α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν)) := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  have hd (θ : Θ) := measurable_deriv (f θ)
  have hd' (θ : Θ) := measurable_deriv (deriv (f θ))
  have hG (i : ι) := measurable_count_tilted _
    (measurable_perturbedPerceptron_energy (N := N i) (fun b => hfm (τ i b)) (s i) (y i))
  obtain ⟨R, D, hR, hD⟩ :=
    HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le hfc hf
  obtain ⟨S₀, hS₀, h1⟩ := exists_tendsto_isingEntropy_eq_family_spin_increment hN0 hN hr hf hR hD
    hs hs' hss hsN hy hΛa hlim hΓ hΛΓ ha (ha0 0) hac haΛ hp
  have hΓ' : Λ'.map (fun X k k' => (X.1 k k').1) = Γ := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, hΛΓ]
  have h2 := tendsto_integral_log_integral_exp_typedField_comp_of_finite (ν := ν) hN0 hfm hB hG
    (fun _ σ => σ) (Λ := fun i => (Λa i).map fun X k k' => (X.1 k k').1) (fun i => by
      rw [ProbabilityMeasure.toMeasure_map, hΛa i]
      exact Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const (hG i))
        (by fun_prop) (by fun_prop) (by fun_prop) fun _ _ => rfl)
    (hΓ' ▸ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (by fun_prop)) hΓ hp
  exact ⟨S₀, hS₀, h1.add (h2.const_mul α)⟩

/-- `exists_tendsto_familyIncrement_of_forall` if the bounds hold only eventually: restriction to
the indices for which they hold. -/
private theorem exists_tendsto_familyIncrement_of_eventually {ι : Type*} {U : Ultrafilter ι}
    {N M : ι → ℕ} (hN : Tendsto N U atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) U (𝓝 α))
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ))
    {τ : ∀ i, Fin (M i) → Θ} {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) U (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) U (𝓝 0)) {y : ι → ℕ → ℝ}
    (hy : ∀ᶠ i in U, ∀ q, |y i q| ≤ 2)
    {Λa : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛa : ∀ i, (Λa i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          familyEnergy[N i, f, τ i, s i, y i, σ, ω]).map
            fun σ => cavityArray[N i, f, τ i, ω.1, σ])
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))} (hlim : Tendsto Λa U (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {a : ℝ → ℝ} {c : ℝ}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛΓ : (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ)
    (ha : Monotone a) (ha0 : ∀ x, 0 ≤ a x)
    (hac : c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1))
    (haΛ : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
      (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ S : ℝ, isingEntropy p = S ∧
      Tendsto (fun i => familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y i]) U
        (𝓝 (S + α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν)) := by
  let J := {i | N i ≠ 0 ∧ (M i : ℝ) / N i ≤ α + 1 ∧ ∀ q, |y i q| ≤ 2}
  have hJ : range ((↑) : J → ι) ∈ U := by
    rw [Subtype.range_coe]
    exact (hN.eventually_ne_atTop 0).and ((hα.eventually_le_const (lt_add_one α)).and hy)
  let V : Ultrafilter J := U.comap Subtype.val_injective hJ
  have hV : Filter.map ((↑) : J → ι) V = U := by
    rw [Ultrafilter.coe_comap]; exact map_comap_of_mem hJ
  have hV' : Tendsto ((↑) : J → ι) V U := hV.le
  obtain ⟨S₀, hS₀, h⟩ := exists_tendsto_familyIncrement_of_forall (ν := ν) (U := V)
    (N := fun i : J => N i) (M := fun i : J => M i) (τ := fun i : J => τ i) (s := fun i : J => s i)
    (s' := fun i : J => s' i) (y := fun i : J => y i) (Λa := fun i : J => Λa i)
    (fun i => i.property.1) (hN.comp hV') (fun i => i.property.2.1) hf hfc (fun i => hs i)
    (fun i => hs' i) (hss.comp hV') (hsN.comp hV') (fun i => i.property.2.2) (fun i => hΛa i)
    (hlim.comp hV') hΓ hΛΓ ha ha0 hac haΛ hp α
  exact ⟨S₀, hS₀, hV ▸ tendsto_map'_iff.2 h⟩

/-- **The increments of the free energy bound the functional at the limiting overlap path.**
Consider perceptrons with `N i → ∞` spins and `M i` patterns, `M i / N i → α`, whose pattern `b` has
the activation `f (τ i b)`. The number of the patterns of type `t` divided by `N i` converges to
`α ν {t}`. There are measurable sets `S i` of parameters of the perturbation whose probability tends
to `1`, such that the following holds for all parameters `y i` eventually in `S i`. If the laws of
the overlap arrays of the perturbed models converge to `Γ`, along any finer filter, then `Γ` has the
Ghirlanda–Guerra identities. If moreover the sum of the spin increment and of `α` times the pattern
increment is at most `c` for arbitrarily late `i`, then `α ∫ V_{f θ}(p) dν(θ) + S(p) ≤ c` at the
quantile path `p` of `Γ`. -/
theorem exists_good_parameters_forall_add_isingEntropy_le [DecidableEq Θ] {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ}
    (hτ : ∀ t, Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) l
      (𝓝 (α * ν.real {t}))) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hst : Tendsto s l atTop) (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ y : ι → ℕ → ℝ, (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Γ) →
          (∀ i, (Λ i).toMeasure = familyOverlapLaw[N i, M i, f, τ i, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
          ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ∀ c : ℝ,
            (∃ᶠ i in l', familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y i] ≤ c) →
              ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤ c := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨S, hS, hS1, hgood⟩ := exists_good_parameters_forall_family_restored_covariance hN
    (fun θ => (hf θ).of_le (by norm_num)) hfc hτ hst hMs
  have hbox : MeasurableSet {y : ℕ → ℝ | ∀ q, |y q| ≤ 2} := by
    rw [ofPred_forall]
    exact .iInter fun q => measurableSet_le (by fun_prop) measurable_const
  refine ⟨fun i => S i ∩ {y | ∀ q, |y q| ≤ 2}, fun i => (hS i).inter hbox, ?_,
    fun y hyS {l' _ Λ Γ} hl hlim hΛ => ?_⟩
  · refine hS1.congr fun i => measureReal_congr ?_
    exact (inter_ae_eq_left_of_ae_eq_univ (eventuallyEqSet_univ.2
      ae_forall_abs_le_two_uniformParameters)).symm
  have hG (i : ι) := measurable_count_tilted _
    (measurable_perturbedPerceptron_energy (N := N i) (fun b => hfm (τ i b)) (s i) (y i))
  obtain ⟨Λa, hΛa⟩ : ∃ Λa : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)),
      ∀ i, (Λa i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
        (patternLaw[M i, N i].prod tensorField[N i]).bind fun ω =>
          (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            familyEnergy[N i, f, τ i, s i, y i, σ, ω]).map
              fun σ => cavityArray[N i, f, τ i, ω.1, σ] :=
    ⟨fun i => ⟨_, Measure.isProbabilityMeasure_bind_map_infinitePi (κ := ℕ)
      (P := patternLaw[M i, N i].prod tensorField[N i]) (hG i)
      (Φ := fun ω σ => cavityArray[N i, f, τ i, ω.1, σ]) (by fun_prop)⟩, fun i => rfl⟩
  have key (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l') :
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ {p : ℝ → ℝ}, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ∃ S₀ : ℝ, isingEntropy p = S₀ ∧
        Tendsto (fun i => familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y i]) U
          (𝓝 (S₀ + α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν)) := by
    have hUl := hU.trans hl
    obtain ⟨Λ', Γ', a, c, hlim', hΓ, hΛΓ, ha, ha0, hac, haΛ⟩ :=
      hgood y (hyS.mono fun i hi => hi.1) U hUl hΛa
    obtain rfl : Γ' = Γ := tendsto_nhds_unique (f := Λ) (l := (U : Filter ι)) (by
      have hΓ' : Λ'.map (fun X k k' => (X.1 k k').1) = Γ' :=
        ProbabilityMeasure.toMeasure_injective <| by rw [ProbabilityMeasure.toMeasure_map, hΛΓ]
      refine hΓ' ▸ (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim'
        (by fun_prop)).congr fun i => ProbabilityMeasure.toMeasure_injective ?_
      rw [ProbabilityMeasure.toMeasure_map, hΛa i, hΛ i]
      exact Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const (hG i))
        (by fun_prop) (by fun_prop) (by fun_prop) fun _ _ => rfl) (hlim.mono_left hU)
    refine ⟨hΓ, fun {p} hp => ?_⟩
    exact exists_tendsto_familyIncrement_of_eventually (hN.mono_left hUl) (hα.mono_left hUl) hf hfc
      hs hs' (hss.mono_left hUl) (hsN.mono_left hUl) (hUl (hyS.mono fun i hi => hi.2)) hΛa hlim' hΓ
      hΛΓ ha ha0 hac haΛ hp
  refine ⟨(key (Ultrafilter.of l') (Ultrafilter.of_le l')).1, fun p hp c hc => ?_⟩
  have := frequently_iff_neBot.1 hc
  have hU := Ultrafilter.of_le
    (l' ⊓ 𝓟 {i | familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y i] ≤ c})
  obtain ⟨S₀, hS₀, h⟩ := (key _ (hU.trans inf_le_left)).2 hp
  rw [hS₀, ← EReal.coe_add, EReal.coe_le_coe_iff, add_comm]
  exact le_of_tendsto h (hU.trans inf_le_right (mem_principal_self _))

/-- **The lower bound for the mean increments of the free energy, for given types.** The increments
may be cut off at any level that is not below the variational value. -/
theorem eventually_le_integral_min_familyIncrement [DecidableEq Θ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {τ : ∀ i, Fin (M i) → Θ}
    (hτ : ∀ t, Tendsto (fun i => ((Finset.univ.filter fun b => τ i b = t).card : ℝ) / N i) l
      (𝓝 (α * ν.real {t}))) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {c : ℝ}
    (hc : randomPerceptronParisiValue ν f α ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, randomPerceptronParisiValue ν f α - ε ≤
      ∫ y, min familyIncrement[N i, M i, ν, f, τ i, α, s i, s' i, y] c ∂uniformParameters[ℕ] := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  obtain ⟨C, hC⟩ := exists_forall_neg_le_familyIncrement (ν := ν) hf hfc
    (add_nonneg hα0 zero_le_one) hα0
  refine eventually_sub_le_integral_of_forall_seq (m := min (-C) c)
    ((hN.eventually_ne_atTop 0).and ((hα.eventually_le_const (lt_add_one α)).and
      ((hss.abs.eventually_le_const (u := 1) (by simp)).and
        (hsN.eventually_le_const one_pos))))
    (fun i hi => (integrable_familyIncrement hfm hB hi.1 _ (hs i) (hs' i) α).inf
      (integrable_const c))
    (fun _ => ae_forall_abs_le_two_uniformParameters)
    (fun i hi y hy => min_le_min_right c
      (hC _ _ hi.1 hi.2.1 _ _ _ (hs _) (hs' _) hi.2.2.1 hi.2.2.2 y hy)) (fun n hn hq => ?_) hε
  obtain ⟨S, hS, hS1, hgood⟩ := exists_good_parameters_forall_add_isingEntropy_le (ν := ν)
    (hN.comp hn) (hα.comp hn) hf hfc (fun t => (hτ t).comp hn) (fun j => hs (n j))
    (fun j => hs' (n j)) (hst.comp hn) (hMs.comp hn) (hss.comp hn) (hsN.comp hn)
  refine ⟨S, hS, hS1, fun y _ hyS ε hε hcon => ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ), ∀ j, (Λ j).toMeasure =
      familyOverlapLaw[N (n j), M (n j), f, τ (n j), s (n j), y j] :=
    ⟨fun j => ⟨_, (isProbabilityMeasure_familyOverlapLaw_and_ae_mem hfm _ _ _ _).1⟩, fun j => rfl⟩
  have hU := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨Γ, hlim⟩ := exists_tendsto_ultrafilter_overlapArray (U := Ultrafilter.of atTop) hΛ
  obtain ⟨hΓ, h⟩ := hgood y hyS hU hlim hΛ
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  have h1 := ((IsIntegrableActivation.of_abs_le (ν := ν)
    (measurable_from_prod_countable_right hfm) hB).randomPerceptronParisiValue_le_add_isingEntropy
      hα0 hp.isMonotonePath).trans
      (h p hp (randomPerceptronParisiValue ν f α - ε) ((Eventually.filter_mono hU hcon).mono
        fun j hj => ((min_lt_iff.1 (not_le.1 hj)).resolve_right
          (not_lt.2 ((sub_le_self _ hε.le).trans hc))).le).frequently)
  linarith [EReal.coe_le_coe_iff.1 h1]

end SpinGlasses
