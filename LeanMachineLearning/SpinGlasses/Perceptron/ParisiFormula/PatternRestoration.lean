/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfFiniteBlocks
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TypedGaussianField
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCopies
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable

/-!
# Restoring finitely many patterns does not change a Ghirlanda–Guerra limit

This is step (b) of the proof of Proposition 6.2 of the paper. Compare the perturbed perceptron with
`M + m` patterns and the one with `M` patterns. The Gibbs measure of the first is the Gibbs measure
of the second, reweighted by `exp (∑ j, f (b(xⱼ)))`, where `b(x) = N^{-1/2} σ ⬝ᵥ x` is the
field of a fresh pattern. The fresh fields form a centred Gaussian
process with the covariance `1{i = j} R(σ, σ')`. By the restoration theorem
`exists_continuousMap_integral_tilted_pi_gaussian_eq_integral`, the averages of a test of finitely
many overlaps after this reweighting are a continuous function `Ψ` of the law of the overlap array
of the system with `M` patterns, and `Ψ Γ = ∫ F dΓ` at every Ghirlanda–Guerra law `Γ`. When the
overlap laws of the two systems converge and the omitted limit is a Ghirlanda–Guerra law, the limits
agree.

The proof uses only the covariance of the fields. So the statements are for general patterns: a
pattern is a random point `x` with a type `θ x` and a centred Gaussian field `g s x`, `s ∈ S`, that
is independent of the type and has the covariance `q` (`ProbabilityTheory.IsTypedGaussianField`).
The set `S` of configurations is finite, and the pattern has the energy `f (θ x) (g s x)`. The
functions `f t` have to be regular in the field, uniformly in `t`, but only measurable in the type
`t`. For the paper, `S = {±1}^N`, `q` is the overlap and the type is constant.

## Main results

* `SpinGlasses.tendsto_integral_integral_patterns_add`: if the overlap laws of the systems with
  `M` patterns converge to `Γ`, then the replica averages of the systems with `M + m` patterns, of a
  test of the overlaps and of the types and the fields of the last `m` patterns, converge to the
  restored mean `Ψ Γ` of the test (`SpinGlasses.IsRestoredMean`).
* `SpinGlasses.integral_eq_of_tendsto_overlapArray_patterns_add`: the limits of the two systems
  have the same averages of the bounded continuous functions of finitely many overlaps.
* `SpinGlasses.eq_of_tendsto_overlapArray_patterns_add`: the two limits are equal.
* `SpinGlasses.integral_integral_pi_patterns_add_le`: the average of a nonnegative function of
  finitely many replicas increases at most by a constant factor if `m` patterns are added.
* `SpinGlasses.tendsto_asymptoticallyLikely_patterns_add`: convergence in probability for finitely
  many replicas passes from the systems with `M` patterns to those with `M + m` patterns.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal

namespace SpinGlasses

/-- The Gibbs measure on the configurations `s` for the energy `∑ b, f (θ x_b) (g s x_b) + H z s`,
where `ω = (x, z)` consists of the patterns `x_b` and of an additional disorder `z`. The pattern
`x_b` has the type `θ x_b` and the field `g s x_b`. -/
scoped notation "typedGibbs[" f ", " θ ", " g ", " H ", " ω "]" =>
  Measure.tilted Measure.count fun s =>
    ∑ b, f (θ (Prod.fst ω b)) (g s (Prod.fst ω b)) + H (Prod.snd ω) s

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ}

/-- The Gibbs measure of the patterns depends measurably on the disorder. -/
theorem measurable_typedGibbs {I S X Ω : Type*} [Fintype I] [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω] {θ : X → Θ} {g : S → X → ℝ}
    {H : Ω → S → ℝ} (hf : Measurable (uncurry f)) (hθ : Measurable θ) (hg : ∀ s, Measurable (g s))
    (hH : ∀ s, Measurable fun z => H z s) :
    Measurable fun ω : (I → X) × Ω => typedGibbs[f, θ, g, H, ω] :=
  measurable_count_tilted _ fun s => (Finset.measurable_fun_sum _ fun b _ => hf.comp
    (by fun_prop : Measurable fun ω : (I → X) × Ω => (θ (ω.1 b), g s (ω.1 b)))).add
      ((hH s).comp measurable_snd)

/-- The average of a test under a random measure `G y` on a finite set, tilted by the energies of
given types `t` and fields `v`, is measurable in all variables. -/
private theorem stronglyMeasurable_restored_average {I R S Y : Type*} [Fintype I] [Fintype R]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Y]
    (hf : Measurable (uncurry f)) {G : Y → Measure S} [∀ y, IsProbabilityMeasure (G y)]
    (hG : Measurable G) (q : S → S → ℝ) {F : (I → Θ) → (R → R → ℝ) × (R → I → ℝ) → ℝ}
    (hF : Measurable (uncurry F)) :
    StronglyMeasurable fun p : Y × (I → Θ) × (I → S → ℝ) =>
      (∫ s, Real.exp (∑ j, f (p.2.1 j) (p.2.2 j s)) ∂G p.1)⁻¹ ^ Fintype.card R *
        ∫ σ : R → S, F p.2.1 (fun k k' => q (σ k) (σ k'), fun k j => p.2.2 j (σ k)) *
          ∏ k, Real.exp (∑ j, f (p.2.1 j) (p.2.2 j (σ k))) ∂Measure.pi (fun _ => G p.1) := by
  have hG' : Measurable fun p : Y × (I → Θ) × (I → S → ℝ) => G p.1 := hG.comp measurable_fst
  have hw (s : S) : Measurable fun p : Y × (I → Θ) × (I → S → ℝ) =>
      Real.exp (∑ j, f (p.2.1 j) (p.2.2 j s)) :=
    Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun j _ => hf.comp (by fun_prop :
      Measurable fun p : Y × (I → Θ) × (I → S → ℝ) => (p.2.1 j, p.2.2 j s)))
  refine (((StronglyMeasurable.integral_of_measurable hG' (measurable_from_prod_countable_left
    hw).stronglyMeasurable).measurable.inv.pow_const _).mul
      (StronglyMeasurable.integral_of_measurable (Measure.measurable_pi_family fun _ : R => hG')
        (measurable_from_prod_countable_left fun σ => ?_).stronglyMeasurable).measurable
          ).stronglyMeasurable
  exact (hF.comp (by fun_prop : Measurable fun p : Y × (I → Θ) × (I → S → ℝ) =>
    (p.2.1, ((fun k k' => q (σ k) (σ k')), fun k j => p.2.2 j (σ k))))).mul
      (Finset.measurable_fun_prod _ fun k _ => hw (σ k))

/-- **The restored mean for independent patterns with random types.** Let `G y` be a random
probability measure on a finite set, and let the patterns `x j`, `j ∈ I`, be independent of `y` and
of each other. If `Ψ` computes the restored mean of the bounded test `F`, then the value of `Ψ` at
the law of the array `q (σᵏ, σᵏ')` of a sample from `G` is the mean of `F` at the types and the
fields of the patterns, after tilting `G` by the energies of the patterns. -/
theorem IsRestoredMean.eq_integral_integral_pi {I : Type} {R : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I] [Fintype R]
    {F : (I → Θ) → (R → R → ℝ) × (R → I → ℝ) → ℝ} {Ψ : ProbabilityMeasure (ℕ → ℕ → ℝ) → ℝ}
    (hΨ : IsRestoredMean ν f F Ψ) (hf : Measurable (uncurry f)) (hF : Measurable (uncurry F))
    {K : ℝ} (hK : ∀ t p, |F t p| ≤ K) {S : Type} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : Measure X} {θ : X → Θ} {g : S → X → ℝ} {q : S → S → ℝ}
    (hg : IsTypedGaussianField κ ν θ g q) {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {G : Y → Measure S} [∀ y, IsProbabilityMeasure (G y)] (hG : Measurable G)
    {Λ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : (Λ : Measure (ℕ → ℕ → ℝ)) = (ρ.bind fun y => Measure.infinitePi fun _ : ℕ => G y).map
      fun σ k k' => q (σ k) (σ k')) :
    Ψ Λ = ∫ y, ∫ x, (∫ s, Real.exp (∑ j, f (θ (x j)) (g s (x j))) ∂G y)⁻¹ ^ Fintype.card R *
      ∫ σ : R → S, F (fun j => θ (x j)) (fun k k' => q (σ k) (σ k'), fun k j => g (σ k) (x j)) *
        ∏ k, Real.exp (∑ j, f (θ (x j)) (g (σ k) (x j))) ∂Measure.pi (fun _ => G y)
        ∂(Measure.pi fun _ : I => κ) ∂ρ := by
  have := hg.isProbabilityMeasure
  have := hg.isProbabilityMeasure_type
  have hgm := hg.measurable_field
  have hK0 : 0 ≤ K := (abs_nonneg _).trans <|
    hK (fun _ => (nonempty_of_isProbabilityMeasure ν).some) 0
  -- the types of the restored patterns are independent of their fields
  refine Eq.trans ?_ (hg.integral_integral_pi_eq_integral_prod
    (H := fun y t v => (∫ s, Real.exp (∑ j, f (t j) (v j s)) ∂G y)⁻¹ ^ Fintype.card R *
      ∫ σ : R → S, F t (fun k k' => q (σ k) (σ k'), fun k j => v j (σ k)) *
        ∏ k, Real.exp (∑ j, f (t j) (v j (σ k))) ∂Measure.pi (fun _ => G y))
    (stronglyMeasurable_restored_average hf hG q hF) fun y t v =>
      abs_inv_pow_mul_integral_pi_le (fun _ => (Real.exp_pos _).le) hK0 fun _ => hK _ _).symm
  exact hΨ S q (measurable_of_countable _) Y ρ G hG _ (Measure.pi fun _ : I => κ)
    (fun p (x : I → X) => g p.1 (x p.2)) (measurable_from_prod_countable_right fun p =>
      (hgm p.1).comp (measurable_pi_apply p.2))
    ((IsGaussianProcess.pi_eval fun _ : I => hg.isGaussianProcess).comp_right Prod.swap)
    (fun p => hg.integral_pi_eq_zero _ _) (fun s s' j j' => hg.integral_pi_mul_eq s s' j j') Λ hΛ

variable {ι : Type*} {l : Filter ι} {S X Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSpace (Ω i)] {κ : ∀ i, Measure (X i)} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ}
  {q : ∀ i, S i → S i → ℝ} {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
  {H : ∀ i, Ω i → S i → ℝ} {M : ι → ℕ} {m : ℕ}

/-- **Restored patterns in the limit.** Consider systems with `M i + m` independent patterns, whose
fields have the covariance `q i`, and any independent additional energy, and the systems without the
last `m` patterns. Suppose that the laws of the overlap arrays `q (σᵏ, σᵏ')` of the systems with
`M i` patterns converge to `Γ`. If `Ψ` computes the restored mean of the bounded test `F`, then the
replica averages of `F` at the overlaps and at the types and fields of the last `m` patterns, for
the systems with `M i + m` patterns, converge to `Ψ Γ`. -/
theorem tendsto_integral_integral_patterns_add
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hf : Measurable (uncurry f))
    (hH : ∀ i s, Measurable fun z => H i z s) {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    {R : Type*} [Fintype R] {F : (Fin m → Θ) → (R → R → ℝ) × (R → Fin m → ℝ) → ℝ}
    (hF : Measurable (uncurry F)) {K : ℝ} (hK : ∀ t p, |F t p| ≤ K)
    {Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)} (hΨ : IsRestoredMean ν f F Ψ) :
    Tendsto (fun i => ∫ ω, ∫ σ : R → S i, F (fun j => θ i (ω.1 (Fin.natAdd (M i) j)))
        (fun k k' => q i (σ k) (σ k'), fun k j => g i (σ k) (ω.1 (Fin.natAdd (M i) j)))
        ∂Measure.pi (fun _ => typedGibbs[f, θ i, g i, H i, ω])
        ∂((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i))) l (𝓝 (Ψ Γ)) := by
  refine ((Ψ.continuous.tendsto Γ).comp hlim).congr' (hΛ.mono fun i hi => ?_)
  have := (hg i).isProbabilityMeasure
  have hθ := (hg i).measurable_type
  have hgm := (hg i).measurable_field
  exact (hΨ.eq_integral_integral_pi hf hF hK (hg i)
    (measurable_typedGibbs hf hθ hgm (hH i)) hi).trans (integral_pi_count_tilted_sum_split_eq
      (κ₁ := Fin (M i)) finSumFinEquiv (κ i) (Q i) (u := fun s x => f (θ i x) (g i s x))
      (fun s => hf.comp (by fun_prop : Measurable fun x => (θ i x, g i s x))) (hH i)
      (Y := fun (ω : Fin m → X i) (σ : R → S i) => F (fun j => θ i (ω j))
        (fun k k' => q i (σ k) (σ k'), fun k j => g i (σ k) (ω j)))
      (fun σ => hF.comp (by fun_prop : Measurable fun ω : Fin m → X i => ((fun j => θ i (ω j)),
        ((fun k k' => q i (σ k) (σ k')), fun k j => g i (σ k) (ω j))))) fun _ _ => hK _ _).symm

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit
(OpenAI, Proposition 6.2, step (b)). Compare systems with `M i + m` and `M i` patterns and the same
independent additional energy, for example the perturbation. If the laws of the overlap arrays of
the system with `M i` patterns converge to a Ghirlanda–Guerra overlap law `Γ`, and those of the
system with `M i + m` patterns converge to `Γ'`, then all bounded continuous tests of finitely many
overlaps have the same averages under `Γ'` and `Γ`. The functions `f t` are bounded and Lipschitz,
uniformly in the type `t`. -/
theorem integral_eq_of_tendsto_overlapArray_patterns_add [l.NeBot]
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hf : Measurable (uncurry f))
    {L : ℝ≥0} (hfL : ∀ t, LipschitzWith L (f t)) {B : ℝ} (hB : ∀ t x, |f t x| ≤ B)
    (hH : ∀ i s, Measurable fun z => H i z s) {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hΛoeq : ∀ᶠ i in l, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ Q, |F Q| ≤ K) :
    ∫ R, F (fun k k' => R k k') ∂(Γ' : Measure (ℕ → ℕ → ℝ)) =
      ∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → ℝ)) := by
  have (i : ι) := (hg i).isProbabilityMeasure
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hg i₀).isProbabilityMeasure_type
  obtain ⟨Ψ, h1, h2⟩ := exists_continuousMap_integral_tilted_pi_gaussian_eq_integral
    (ι := Fin m) (ν := ν) hf hfL hB hF hK
  have hFc : Continuous fun R : ℕ → ℕ → ℝ => F fun k k' => R k k' := hF.comp (by fun_prop)
  refine tendsto_nhds_unique ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hΛ hFc (K := K)
    (.of_forall fun _ => .of_forall fun _ => hK _)).2) ?_
  rw [← h2 Γ hΓ]
  refine (tendsto_integral_integral_patterns_add hg hf hH
    (F := fun _ (p : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ)) => F p.1)
    hΛo hΛoeq (hF.measurable.comp measurable_snd.fst) (fun _ p => hK p.1) h1).congr'
      (hΛeq.mono fun i hi => ?_)
  have hqm : Measurable fun σ : ℕ → S i => fun k k' => q i (σ k) (σ k') :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' =>
      (measurable_of_countable fun p : S i × S i => q i p.1 p.2).comp
        (by fun_prop : Measurable fun σ : ℕ → S i => (σ k, σ k'))
  beta_reduce
  rw [hi, integral_map hqm.aemeasurable (f := fun R : ℕ → ℕ → ℝ => F fun k k' => R k k')
    hFc.aestronglyMeasurable]
  exact (Measure.integral_bind_infinitePi_comp
    (g := fun σ : Fin n → S i => F fun k k' => q i (σ k) (σ k'))
    (measurable_typedGibbs hf (hg i).measurable_type (hg i).measurable_field (hH i))
    Fin.val_injective (measurable_of_countable _).stronglyMeasurable
    fun σ => (Real.norm_eq_abs _).trans_le (hK _)).symm

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit. Under the hypotheses of
`integral_eq_of_tendsto_overlapArray_patterns_add`, the limit `Γ'` of the overlap laws of the
system with `M i + m` patterns is the Ghirlanda–Guerra limit `Γ` of the system with `M i`
patterns. -/
theorem eq_of_tendsto_overlapArray_patterns_add [l.NeBot]
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hf : Measurable (uncurry f))
    {L : ℝ≥0} (hfL : ∀ t, LipschitzWith L (f t)) {B : ℝ} (hB : ∀ t x, |f t x| ≤ B)
    (hH : ∀ i s, Measurable fun z => H i z s) {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hΛoeq : ∀ᶠ i in l, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k')) :
    Γ' = Γ :=
  ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_forall_integral_block_eq fun _ F =>
    integral_eq_of_tendsto_overlapArray_patterns_add hg hf hfL hB hH hΛ hΛo hΓ hΛeq hΛoeq
      F.continuous fun Q => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm Q)

/-! ### Likely events for finitely many replicas -/

/-- **Finitely many patterns with bounded energies change the mean of a nonnegative observable by a
bounded factor.** If `|f| ≤ B`, the mean of a nonnegative observable of the replicas `j ∈ J` is at
most `exp (2 |J| m B)` times larger with `M + m` patterns than with `M` patterns. -/
theorem integral_integral_pi_patterns_add_le {S X Ω : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
    {κ : Measure X} [IsProbabilityMeasure κ] {θ : X → Θ} {g : S → X → ℝ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {H : Ω → S → ℝ} (hf : Measurable (uncurry f)) (hθ : Measurable θ)
    (hg : ∀ s, Measurable (g s)) (hH : ∀ s, Measurable fun z => H z s) {B : ℝ}
    (hB : ∀ t x, |f t x| ≤ B) (M m : ℕ) {J : Type*} [Fintype J] {F : (J → S) → ℝ}
    (hF : ∀ τ, 0 ≤ F τ) :
    ∫ ω, ∫ τ, F τ ∂Measure.pi (fun _ => typedGibbs[f, θ, g, H, ω])
        ∂((Measure.pi fun _ : Fin (M + m) => κ).prod Q) ≤
      Real.exp (2 * Fintype.card J * (m * B)) *
        ∫ ω, ∫ τ, F τ ∂Measure.pi (fun _ => typedGibbs[f, θ, g, H, ω])
          ∂((Measure.pi fun _ : Fin M => κ).prod Q) := by
  obtain ⟨K, hK⟩ := Finite.exists_le F
  have hE (n : ℕ) (s : S) : Measurable fun ω : (Fin n → X) × Ω =>
      ∑ b, f (θ (ω.1 b)) (g s (ω.1 b)) + H ω.2 s :=
    (Finset.measurable_fun_sum _ fun b _ => hf.comp (by fun_prop :
      Measurable fun ω : (Fin n → X) × Ω => (θ (ω.1 b), g s (ω.1 b)))).add
        ((hH s).comp measurable_snd)
  -- the restriction to the first `M` patterns
  have hmp : MeasurePreserving (fun ω : (Fin (M + m) → X) × Ω => (fun b => ω.1 (Fin.castAdd m b),
      ω.2)) ((Measure.pi fun _ : Fin (M + m) => κ).prod Q)
        ((Measure.pi fun _ : Fin M => κ).prod Q) :=
    (measurePreserving_pi_comp_injective κ (Fin.castAdd_injective M m)).prod (.id Q)
  rw [← hmp.integral_comp_of_aestronglyMeasurable
    (measurable_integral_pi_tilted (measurable_from_prod_countable_left (hE M))
      ((measurable_of_finite F).comp measurable_snd)).aestronglyMeasurable]
  refine integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le_of_integrable_exp
    (E₀ := fun (ω : (Fin (M + m) → X) × Ω) s =>
      ∑ b, f (θ (ω.1 (Fin.castAdd m b))) (g s (ω.1 (Fin.castAdd m b))) + H ω.2 s)
    (measurable_from_prod_countable_left fun s => (hE M s).comp hmp.measurable)
    (measurable_from_prod_countable_left (hE (M + m))) (fun _ => .of_finite) (fun ω s => ?_)
    ((measurable_of_finite F).comp measurable_snd) (M := K) (fun _ _ => hF _) fun _ _ => hK _
  rw [Fin.sum_univ_add, add_sub_add_right_eq_sub, add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => hB _ _).trans_eq (by simp))

/-- **Finitely many patterns with bounded energies change the probabilities of replica events by a
bounded factor.** If `|f| ≤ B`, the probability that the replicas `σ (e j)`, `j ∈ J`, are in `D` is
at most `exp (2 |J| m B)` times larger with `M + m` patterns than with `M` patterns. -/
theorem measureReal_replicas_patterns_add_le {S X Ω : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
    {κ : Measure X} [IsProbabilityMeasure κ] {θ : X → Θ} {g : S → X → ℝ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {H : Ω → S → ℝ} (hf : Measurable (uncurry f)) (hθ : Measurable θ)
    (hg : ∀ s, Measurable (g s)) (hH : ∀ s, Measurable fun z => H z s) {B : ℝ}
    (hB : ∀ t x, |f t x| ≤ B) (M m : ℕ) {J : Type*} [Fintype J] {e : J → ℕ} (he : Injective e)
    (D : Set (J → S)) :
    (((Measure.pi fun _ : Fin (M + m) => κ).prod Q).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ, g, H, ω]).real
          {σ | (fun j => σ (e j)) ∈ D} ≤
      Real.exp (2 * Fintype.card J * (m * B)) *
        (((Measure.pi fun _ : Fin M => κ).prod Q).bind fun ω =>
          Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ, g, H, ω]).real
            {σ | (fun j => σ (e j)) ∈ D} := by
  have hD : MeasurableSet D := D.toFinite.measurableSet
  have hprob (n : ℕ) (ω : (Fin n → X) × Ω) : IsProbabilityMeasure typedGibbs[f, θ, g, H, ω] :=
    isProbabilityMeasure_tilted .of_finite
  -- the probability is the mean of a replica average
  have hreal (n : ℕ) : (((Measure.pi fun _ : Fin n => κ).prod Q).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ, g, H, ω]).real {σ | (fun j => σ (e j)) ∈ D} =
        ∫ ω, ∫ τ : J → S, D.indicator 1 τ ∂Measure.pi (fun _ => typedGibbs[f, θ, g, H, ω])
          ∂((Measure.pi fun _ : Fin n => κ).prod Q) := by
    refine (integral_indicator_one (hD.preimage (by fun_prop : Measurable fun σ : ℕ → S =>
      fun j => σ (e j)))).symm.trans ?_
    exact Measure.integral_bind_infinitePi_comp (measurable_typedGibbs hf hθ hg hH) he
      (stronglyMeasurable_one.indicator hD) (C := 1) fun τ => by
        simpa using norm_indicator_le_norm_self (1 : (J → S) → ℝ) τ
  rw [hreal, hreal]
  exact integral_integral_pi_patterns_add_le hf hθ hg hH hB M m fun _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Convergence in probability with finitely many more patterns.** Let the energies of the
patterns be bounded. If a function `F i` of finitely many replicas converges in probability in the
systems with `M i` patterns, then it has the same limit in the systems with `M i + m` patterns. -/
theorem tendsto_asymptoticallyLikely_patterns_add [∀ i, IsProbabilityMeasure (κ i)]
    (hf : Measurable (uncurry f)) (hθ : ∀ i, Measurable (θ i)) (hg : ∀ i s, Measurable (g i s))
    (hH : ∀ i s, Measurable fun z => H i z s) {B : ℝ} (hB : ∀ t x, |f t x| ≤ B) {J Y : Type*}
    [Finite J] {e : J → ℕ} (he : Injective e) {F : ∀ i, (J → S i) → Y} {L : Filter Y}
    (h : Tendsto (fun x : Σ i, ℕ → S i => F x.1 fun j => x.2 (e j))
      (asymptoticallyLikely l fun i =>
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]) L) :
    Tendsto (fun x : Σ i, ℕ → S i => F x.1 fun j => x.2 (e j)) (asymptoticallyLikely l fun i =>
      ((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]) L := by
  have := Fintype.ofFinite J
  have hprob (i) (n : ℕ) (ω : (Fin n → X i) × Ω i) :
      IsProbabilityMeasure typedGibbs[f, θ i, g i, H i, ω] :=
    isProbabilityMeasure_tilted .of_finite
  have hbind (i) (n : ℕ) : IsProbabilityMeasure
      (((Measure.pi fun _ : Fin n => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[f, θ i, g i, H i, ω]) :=
    isProbabilityMeasure_bind (Measure.measurable_infinitePi_const
      (measurable_typedGibbs hf (hθ i) (hg i) (hH i))).aemeasurable (.of_forall fun _ =>
        inferInstance)
  refine fun A hA => eventually_asymptoticallyLikely_iff_measureReal.2 ?_
  have h0 := eventually_asymptoticallyLikely_iff_measureReal.1 (h hA)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
    (by simpa only [mul_zero] using h0.const_mul (Real.exp (2 * Fintype.card J * (m * B))))
  exact measureReal_replicas_patterns_add_le hf (hθ i) (hg i) (hH i) hB (M i) m he
    {τ | F i τ ∉ A}

end SpinGlasses
