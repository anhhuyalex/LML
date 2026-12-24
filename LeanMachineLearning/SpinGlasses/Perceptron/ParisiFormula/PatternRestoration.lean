/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfFiniteBlocks
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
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

* `SpinGlasses.integral_integral_patterns_add_eq`: for every `N`, the replica averages of the system
  with `M + m` patterns, of a test of the overlaps and of the fields of the last `m` patterns, are
  those of the system with `M` patterns, tilted by the fields of `m` fresh patterns.
* `SpinGlasses.tendsto_integral_integral_patterns_add`: if the overlap laws of the systems with
  `M` patterns converge to `Γ`, these averages converge to the restored mean `Ψ Γ` of the test
  (`SpinGlasses.IsRestoredMean`).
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

/-- **The perceptron with `M + m` patterns is the one with `M` patterns, tilted by the fields of the
last `m` patterns.** The energy is `∑ a, f(b_a(σ)) + H(q, σ)` with independent standard Gaussian
patterns and `q` independent of them. The replica average of a bounded test of the overlaps and of
the fields of the last `m` patterns is the average of the same test for `m` fresh patterns under the
Gibbs measure with `M` patterns, reweighted by `exp (∑ j, f (b_j))`. -/
theorem integral_integral_patterns_add_eq (hf : Measurable f) {N M m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {H : Ω → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ σ, Measurable fun q => H q σ) {R : Type*} [Fintype R]
    {F : (R → R → ℝ) × (R → Fin m → ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ p, |F p| ≤ K) :
    ∫ b, ∫ σ : R → Fin N → ℤˣ, F (fun k k' => overlap[N, σ k, σ k'],
        fun k j => patternField[N, σ k, b.1 (Fin.natAdd M j)]) ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ => ∑ a, f patternField[N, σ, b.1 a] + H b.2 σ)
        ∂(patternLaw[M + m, N].prod Q) =
      ∫ b, ∫ ω, (∫ σ, Real.exp (∑ j, f patternField[N, σ, ω j]) ∂Measure.count.tilted
          fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, b.1 a] + H b.2 σ)⁻¹ ^ Fintype.card R *
        ∫ σ : R → Fin N → ℤˣ, F (fun k k' => overlap[N, σ k, σ k'],
            fun k j => patternField[N, σ k, ω j]) *
          ∏ k, Real.exp (∑ j, f patternField[N, σ k, ω j]) ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ => ∑ a, f patternField[N, σ, b.1 a] + H b.2 σ)
        ∂patternLaw[m, N] ∂(patternLaw[M, N].prod Q) :=
  integral_pi_count_tilted_sum_split_eq finSumFinEquiv
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) Q (u := fun σ x => f patternField[N, σ, x])
    (fun σ => hf.comp (by fun_prop)) hH
    (Y := fun ω σ =>
      F (fun k k' => overlap[N, σ k, σ k'], fun k j => patternField[N, σ k, ω j]))
    (fun σ => hF.comp (by fun_prop)) fun _ _ => hK _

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

/-- **Restored patterns in the limit.** Consider perceptrons with `N i` spins, `M i + m` patterns
and any independent additional energy, and the systems without the last `m` patterns. Suppose that
the laws of the overlap arrays of the systems with `M i` patterns converge to `Γ`. If `Ψ` computes
the restored mean of the bounded test `F`, then the replica averages of `F` at the overlaps and at
the fields of the last `m` patterns, for the systems with `M i + m` patterns, converge to `Ψ Γ`. -/
theorem tendsto_integral_integral_patterns_add {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {m : ℕ}
    (hf : Measurable f) {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ}
    (hH : ∀ i σ, Measurable fun q => H i q σ) {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) = ((patternLaw[M i, N i].prod (Q i)).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ a, f patternField[N i, σ, z.1 a] + H i z.2 σ).map
          fun σ k k' => overlap[N i, σ k, σ k'])
    {R : Type*} [Fintype R] {F : (R → R → ℝ) × (R → Fin m → ℝ) → ℝ} (hF : Measurable F) {K : ℝ}
    (hK : ∀ p, |F p| ≤ K) {Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
    (hΨ : IsRestoredMean f F Ψ) :
    Tendsto (fun i => ∫ b, ∫ σ : R → Fin (N i) → ℤˣ, F (fun k k' => overlap[N i, σ k, σ k'],
        fun k j => patternField[N i, σ k, b.1 (Fin.natAdd (M i) j)]) ∂Measure.pi (fun _ =>
          Measure.count.tilted fun σ => ∑ a, f patternField[N i, σ, b.1 a] + H i b.2 σ)
        ∂(patternLaw[M i + m, N i].prod (Q i))) l (𝓝 (Ψ Γ)) := by
  refine ((Ψ.continuous.tendsto Γ).comp hlim).congr' (hΛ.mono fun i hi => ?_)
  beta_reduce
  rw [comp_apply, integral_integral_patterns_add_eq hf (hH i) hF hK]
  exact hΨ (Fin (N i) → ℤˣ) (fun σ σ' => overlap[N i, σ, σ']) (measurable_of_countable _)
    _ (patternLaw[M i, N i].prod (Q i)) _ (measurable_count_tilted _ fun σ => by
      have := hH i σ; fun_prop) _ (Measure.pi fun _ : Fin m =>
        Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) (fun p x => patternField[N i, p.1, x p.2])
    (measurable_from_prod_countable_right fun p => by simp only [uncurry]; fun_prop)
    (isGaussianProcess_dotProduct_pi_pi _ _) (fun p => integral_dotProduct_pi_pi _ _)
    (fun σ σ' j j' => integral_patternField_mul_patternField_pi σ σ' j j') (Λ i) hi

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit
(OpenAI, Proposition 6.2, step (b)). Compare systems with `N i` spins, `M i + m` and `M i`
patterns, and the same independent additional energy, for example the perturbation. If the laws of
the overlap arrays of the system with `M i` patterns converge to a Ghirlanda–Guerra overlap law `Γ`,
and those of the system with `M i + m` patterns converge to `Γ'`, then all bounded continuous tests
of finitely many overlaps have the same averages under `Γ'` and `Γ`. The activation `f` is bounded
and Lipschitz. -/
theorem integral_eq_of_tendsto_overlapArray_patterns_add {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (m : ℕ) {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ}
    (hH : ∀ i σ, Measurable fun q => H i q σ) {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i + m, N i].prod (Q i)).bind fun z =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ a, f patternField[N i, σ, z.1 a] + H i z.2 σ).map fun σ k k' => overlap[N i, σ k, σ k'])
    (hΛoeq : ∀ᶠ i in l, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun z =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ a, f patternField[N i, σ, z.1 a] + H i z.2 σ).map fun σ k k' => overlap[N i, σ k, σ k'])
    {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Continuous F) {K : ℝ} (hK : ∀ Q, |F Q| ≤ K) :
    ∫ R, F (fun k k' => R k k') ∂(Γ' : Measure (ℕ → ℕ → ℝ)) =
      ∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_continuousMap_integral_tilted_pi_gaussian_eq_integral
    (ι := Fin m) hf hB hF hK
  have hFc : Continuous fun R : ℕ → ℕ → ℝ => F fun k k' => R k k' := hF.comp (by fun_prop)
  refine tendsto_nhds_unique ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hΛ hFc (K := K)
    (.of_forall fun _ => .of_forall fun _ => hK _)).2) ?_
  rw [← h2 Γ hΓ]
  refine (tendsto_integral_integral_patterns_add hf.continuous.measurable hH
    (F := fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) => F p.1)
    hΛo hΛoeq (hF.measurable.comp measurable_fst) (fun p => hK p.1) h1).congr'
      (hΛeq.mono fun i hi => ?_)
  have hq : Measurable fun σ : ℕ → Fin (N i) → ℤˣ => fun k k' => overlap[N i, σ k, σ k'] := by
    fun_prop
  beta_reduce
  rw [hi, integral_map hq.aemeasurable (f := fun R : ℕ → ℕ → ℝ => F fun k k' => R k k')
    hFc.aestronglyMeasurable]
  exact (Measure.integral_bind_infinitePi_comp
    (g := fun σ : Fin n → Fin (N i) → ℤˣ => F fun k k' => overlap[N i, σ k, σ k'])
    (measurable_count_tilted _ fun σ => by have := hf.continuous; have := hH i σ; fun_prop)
    Fin.val_injective (measurable_of_countable _).stronglyMeasurable
    fun σ => (Real.norm_eq_abs _).trans_le (hK _)).symm

/-- Restoring finitely many patterns preserves the Ghirlanda–Guerra limit. Under the hypotheses of
`integral_eq_of_tendsto_overlapArray_patterns_add`, the limit `Γ'` of the overlap laws of the
system with `M i + m` patterns is the Ghirlanda–Guerra limit `Γ` of the system with `M i`
patterns. -/
theorem eq_of_tendsto_overlapArray_patterns_add {ι : Type*} {l : Filter ι}
    [l.NeBot] {N M : ι → ℕ} (m : ℕ) {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ}
    (hH : ∀ i σ, Measurable fun q => H i q σ) {Λ Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : Tendsto Λ l (𝓝 Γ'))
    (hΛo : Tendsto Λo l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΛeq : ∀ᶠ i in l, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i + m, N i].prod (Q i)).bind fun z =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ a, f patternField[N i, σ, z.1 a] + H i z.2 σ).map fun σ k k' => overlap[N i, σ k, σ k'])
    (hΛoeq : ∀ᶠ i in l, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun z =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ a, f patternField[N i, σ, z.1 a] + H i z.2 σ).map
            fun σ k k' => overlap[N i, σ k, σ k']) :
    Γ' = Γ :=
  ProbabilityMeasure.toMeasure_injective <| Measure.ext_of_forall_integral_block_eq fun _ F =>
    integral_eq_of_tendsto_overlapArray_patterns_add m hf hB hH hΛ hΛo hΓ hΛeq hΛoeq F.continuous
      fun Q => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm Q)

end SpinGlasses
