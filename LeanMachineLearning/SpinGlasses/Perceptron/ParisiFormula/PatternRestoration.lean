/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfFiniteBlocks
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentLinearForms
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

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

## Main results

* `SpinGlasses.integral_overlapArray_patterns_add_eq`: for every `N`, the replica averages of the
  system with `M + m` patterns are those of the system with `M` patterns, tilted by the fields of
  the last `m` patterns.
* `SpinGlasses.integral_eq_of_tendsto_overlapArray_patterns_add`: the limits of the two systems
  have the same averages of the bounded continuous functions of finitely many overlaps.
* `SpinGlasses.eq_of_tendsto_overlapArray_patterns_add`: the two limits are equal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ}

/-- **The overlap array of the perceptron with `M + m` patterns** is the overlap array of the
perceptron with `M` patterns, tilted by the fields of the last `m` patterns: the averages of a
bounded test of `n` replicas agree. -/
theorem integral_overlapArray_patterns_add_eq (hf : Measurable f) {N M : ℕ} (m : ℕ) (s : ℝ)
    (y : ℕ → ℝ) {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Measurable F) {K : ℝ}
    (hK : ∀ Q, |F Q| ≤ K) :
    ∫ R, F (fun k k' => R k k') ∂(perturbedPerceptronOverlapLaw[N, M + m, f, s, y]) =
      ∫ b, ∫ ω, (∫ σ, Real.exp (∑ j, f patternField[N, σ, ω j]) ∂Measure.count.tilted
          fun σ : Fin N → ℤˣ =>
            ∑ a, f patternField[N, σ, b.1 a] + perturbation[N, s, y, σ, b.2])⁻¹ ^ n *
        ∫ σ : Fin n → Fin N → ℤˣ, F (fun k k' => overlap[N, σ k, σ k']) *
          ∏ k, Real.exp (∑ j, f patternField[N, σ k, ω j]) ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ : Fin N → ℤˣ =>
            ∑ a, f patternField[N, σ, b.1 a] + perturbation[N, s, y, σ, b.2])
        ∂patternLaw[m, N] ∂(patternLaw[M, N].prod tensorField[N]) := by
  have hq : Measurable fun σ : ℕ → Fin N → ℤˣ => fun k k' => overlap[N, σ k, σ k'] :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' =>
      (measurable_of_countable fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => overlap[N, p.1, p.2]).comp
        (f := fun σ : ℕ → Fin N → ℤˣ => (σ k, σ k')) (by fun_prop)
  rw [integral_map hq.aemeasurable (f := fun R : ℕ → ℕ → ℝ => F fun k k' => R k k')
    (hF.comp (by fun_prop)).aestronglyMeasurable]
  rw [Measure.integral_bind_infinitePi_comp
    (g := fun σ : Fin n → Fin N → ℤˣ => F fun k k' => overlap[N, σ k, σ k'])
    (measurable_count_tilted _ fun σ => by fun_prop) Fin.val_injective
    (measurable_of_countable _).stronglyMeasurable fun σ => (Real.norm_eq_abs _).trans_le (hK _)]
  have hH : ∀ σ : Fin N → ℤˣ, Measurable fun t : (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
      perturbation[N, s, y, σ, t] := fun σ => measurable_tsum_dotProduct _
  have hu : ∀ σ : Fin N → ℤˣ, Measurable fun x : Fin N → ℝ => f patternField[N, σ, x] :=
    fun σ => hf.comp (by fun_prop)
  convert integral_pi_count_tilted_sum_split_eq finSumFinEquiv
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) tensorField[N] hu hH n
    (fun σ => F fun k k' => overlap[N, σ k, σ k']) using 2

/-- The covariance of the fields of two configurations in independent patterns: the overlap for the
same pattern, and `0` for distinct patterns. -/
theorem integral_patternField_mul_patternField_pi {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ σ' : Fin N → ℤˣ) (i j : κ) :
    ∫ x, patternField[N, σ, x i] * patternField[N, σ', x j]
      ∂(Measure.pi fun _ : κ => Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      if i = j then overlap[N, σ, σ'] else 0 := by
  rw [integral_dotProduct_mul_dotProduct_pi_pi, dotProduct, dotProduct, Finset.mul_sum,
    ← Real.sqrt_inv]
  refine if_congr Iff.rfl (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit
(OpenAI, Proposition 6.2, step (b)). Consider perceptrons with `N i` spins and with `M i + m` resp. `M i`
patterns, with the same perturbation. If the laws of the overlap arrays of the system with `M i`
patterns converge to a Ghirlanda–Guerra overlap law `Γ`, and those of the system with `M i + m`
patterns converge to `Γ'`, then all bounded continuous tests of finitely many overlaps have the
same averages under `Γ'` and `Γ`. The activation `f` is bounded and Lipschitz. -/
theorem integral_eq_of_tendsto_overlapArray_patterns_add {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (m : ℕ) {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i + m, f, s i, y i])
    (hΛoeq : ∀ i, (Λo i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i])
    {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ Q, |F Q| ≤ K) :
    ∫ R, F (fun k k' => R k k') ∂(Γ' : Measure (ℕ → ℕ → ℝ)) =
      ∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_continuousMap_integral_tilted_pi_gaussian_eq_integral
    (ι := Fin m) hf hB hF hK
  have hFc : Continuous fun R : ℕ → ℕ → ℝ => F fun k k' => R k k' := hF.comp (by fun_prop)
  refine tendsto_nhds_unique ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hΛ hFc (K := K)
    (.of_forall fun _ => .of_forall fun _ => hK _)).2) ?_
  rw [← h2 Γ hΓ]
  refine ((Ψ.continuous.tendsto Γ).comp hΛo).congr fun i => ?_
  rw [comp_apply, h1 (Fin (N i) → ℤˣ) (fun σ σ' => overlap[N i, σ, σ']) (measurable_of_countable _)
    _ (patternLaw[M i, N i].prod tensorField[N i]) _ (measurable_count_tilted _ fun σ => by
      have := hf.continuous; fun_prop) _ (Measure.pi fun _ : Fin m =>
        Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) (fun p x => patternField[N i, p.1, x p.2])
    (measurable_from_prod_countable_right fun p => by simp only [uncurry]; fun_prop)
    (isGaussianProcess_dotProduct_pi_pi _ _) (fun p => integral_dotProduct_pi_pi _ _)
    (fun σ σ' j j' => integral_patternField_mul_patternField_pi σ σ' j j') (Λo i) (hΛoeq i),
    hΛeq i, integral_overlapArray_patterns_add_eq hf.continuous.measurable m (s i) (y i)
      hF.measurable hK]

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit. Under the hypotheses of
`integral_eq_of_tendsto_overlapArray_patterns_add`, the limit `Γ'` of the overlap laws of the
system with `M i + m` patterns is the Ghirlanda–Guerra limit `Γ` of the system with `M i`
patterns. -/
theorem eq_of_tendsto_overlapArray_patterns_add {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (m : ℕ) {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i + m, f, s i, y i])
    (hΛoeq : ∀ i, (Λo i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) :
    Γ' = Γ :=
  ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_forall_integral_block_eq fun _ F =>
    integral_eq_of_tendsto_overlapArray_patterns_add m hf hB hΛ hΛo hΓ hΛeq hΛoeq F.continuous
      fun Q => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm Q)

/-- **Restoring two patterns does not change a Ghirlanda–Guerra limit** (the paper, proof of
Proposition 6.2, step (b)). Consider perceptrons with `N i` spins and with `M i + 2` resp. `M i`
patterns, with the same perturbation. If the laws of the overlap arrays of the system with `M i`
patterns converge to a Ghirlanda–Guerra overlap law `Γ`, and those of the system with `M i + 2`
patterns converge to `Γ'`, then all bounded continuous tests of finitely many overlaps have the
same averages under `Γ'` and `Γ`. The activation `f` is bounded and Lipschitz. -/
theorem integral_eq_of_tendsto_overlapArray_patterns_add_two {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i + 2, f, s i, y i])
    (hΛoeq : ∀ i, (Λo i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i])
    {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ Q, |F Q| ≤ K) :
    ∫ R, F (fun k k' => R k k') ∂(Γ' : Measure (ℕ → ℕ → ℝ)) =
      ∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → ℝ)) :=
  integral_eq_of_tendsto_overlapArray_patterns_add 2 hf hB hΛ hΛo hΓ hΛeq hΛoeq hF hK

/-- **Restoring two patterns does not change a Ghirlanda–Guerra limit**: under the hypotheses of
`integral_eq_of_tendsto_overlapArray_patterns_add_two`, the limit `Γ'` of the overlap laws of the
system with `M i + 2` patterns is the Ghirlanda–Guerra limit `Γ` of the system with `M i`
patterns. -/
theorem eq_of_tendsto_overlapArray_patterns_add_two {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ι → ℝ} {y : ι → ℕ → ℝ} {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i + 2, f, s i, y i])
    (hΛoeq : ∀ i, (Λo i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) :
    Γ' = Γ :=
  eq_of_tendsto_overlapArray_patterns_add 2 hf hB hΛ hΛo hΓ hΛeq hΛoeq

end SpinGlasses
