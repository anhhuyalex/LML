/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.ConditionalMeanIdentification
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternMeanMoments
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredPairMoment
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The restored covariances are deterministic functions of the overlap

This file proves Proposition 6.2 of the paper. For replicas `σ⁰, σ¹, …` from the perturbed Gibbs
measure of the perceptron, consider the arrays of the overlaps `R`, of the empirical covariances
`B_N(σᵏ, σᵏ') = N⁻¹ ∑ a, u'(b_a(σᵏ)) u'(b_a(σᵏ'))` and of the corrections
`C_N(σᵏ) = N⁻¹ ∑ a, (u''(b_a(σᵏ)) - b_a(σᵏ) u'(b_a(σᵏ)))`. In the limit `N → ∞` there are a
nondecreasing function `a` and a constant `c` with `B_kk' = a(R_kk')` for `k ≠ k'`, `B_kk = a(1)`
and `C_k = c` almost surely, and `c + a(1) = ∫ r a(r) dμ` for the law `μ` of one overlap.

The proof removes two patterns. The overlaps of the smaller system satisfy the Ghirlanda–Guerra
identities in the limit. The first moments of `B` and `C` are means at one restored pattern, and
their second moments are means at two restored patterns, up to an error of order `1 / N`. Both are
moments of one function `a` and of one constant `c`, so the observables have no variance beyond the
one of the overlap.

## Main results

* `SpinGlasses.moments_of_tendsto_patternArray`: the first two moments, in the array limit, of an
  empirical mean over the patterns.
* `SpinGlasses.exists_ae_empirical_covariance_eq`, `SpinGlasses.exists_ae_empirical_correction_eq`:
  the limits of the empirical covariances and means of any bounded continuous observables of the
  fields.
* `SpinGlasses.ae_restored_covariance_of_tendsto`: the statement for any additional energy that is
  independent of the patterns, when the overlap laws of the smaller systems converge to a
  Ghirlanda–Guerra overlap law.
* `SpinGlasses.exists_good_parameters_forall_restored_covariance`: Proposition 6.2, for the
  perturbation with parameters in the good sets of Lemma 6.1.

The hypothesis `N → ∞` is needed: see `OneSpinCounterexample.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {ι : Type*} {l : Filter ι} [l.NeBot]
  {S X Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
  [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)]
  {κ : ∀ i, Measure (X i)} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ} {q : ∀ i, S i → S i → ℝ}
  {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → S i → ℝ}
  {N M : ι → ℕ} {u u' u'' : Θ → ℝ → ℝ}
  {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
  {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}

/-- **Averages in the array limit are limits of replica averages.** Let the laws `Λ i` of the
sampled arrays converge to `Λ'`. Let `h` be a continuous observable of the array that depends only
on the patterns and on the replicas `σ (e j)`, through `G i`. If `G i` is eventually at most `C` in
absolute value, then `|h| ≤ C` almost surely under `Λ'` and the replica averages of `G i` converge
to the mean of `h` under `Λ'`. -/
theorem tendsto_integral_of_tendsto_patternArray
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i))
    (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) {J : Type*} [Fintype J] {e : J → ℕ} (he : Injective e)
    {h : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ} (hh : Continuous h)
    {G : ∀ i, (Fin (M i) → X i) × Ω i → (J → S i) → ℝ}
    (hhG : ∀ i ω (σ : ℕ → S i), h typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ] =
      G i ω fun j => σ (e j)) {C : ℝ} (hC : ∀ᶠ i in l, ∀ ω τ, |G i ω τ| ≤ C) :
    (∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), |h X| ≤ C) ∧
      Tendsto (fun i => ∫ ω, ∫ τ, G i ω τ ∂Measure.pi (fun _ => typedGibbs[u, θ i, g i, H i, ω])
        ∂((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i))) l
          (𝓝 (∫ X, h X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))))) := by
  have := fun i => (hg i).isProbabilityMeasure
  refine Measure.tendsto_integral_of_tendsto_bind_map_infinitePi
    (fun i => measurable_typedGibbs hum (hg i).measurable_type (hg i).measurable_field (hH i))
    (fun i => measurable_typedArray (hg i).measurable_type (hg i).measurable_field _ hu'm hu''m _)
    hΛ hlim he hh (fun i => measurable_from_prod_countable_left (f := uncurry (G i)) fun τ => ?_)
    hhG hC
  -- `G i ω τ` is `h` of the array of replicas that extend `τ`
  have hm := hh.measurable.comp ((measurable_typedArray (Ω := Ω i) (I := Fin (M i))
    (hg i).measurable_type (hg i).measurable_field (q i) hu'm hu''m (N i)).comp
      (measurable_id.prodMk
        (measurable_const (a := extend e τ fun _ => Classical.arbitrary (S i)))))
  simpa only [comp_def, uncurry_apply_pair, id, hhG, he.extend_apply] using hm

/-- **The covariances of the fields in the sampled arrays.** Their law is the law of the covariance
array of the replicas. -/
theorem map_overlap_patternArray_eq {S X Ω : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω] {κ : Measure X}
    {θ : X → Θ} {g : S → X → ℝ} {q : S → S → ℝ} {N M : ℕ} {Q : Measure Ω}
    {H : Ω → S → ℝ} (hθ : Measurable θ) (hgm : ∀ s, Measurable (g s))
    (hH : ∀ s, Measurable fun z => H z s) (hum : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u'')) :
    (((Measure.pi fun _ : Fin M => κ).prod Q).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ, g, H, ω]).map fun σ =>
        typedArray[N, q, θ, g, u', u'', ω.1, σ]).map (fun X k k' => (X.1 k k').1) =
      (((Measure.pi fun _ : Fin M => κ).prod Q).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ, g, H, ω]).map
          fun σ k k' => q (σ k) (σ k') :=
  Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const
    (measurable_typedGibbs hum hθ hgm hH)) (measurable_typedArray hθ hgm q hu'm hu''m N)
      (by fun_prop) (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' =>
        (measurable_of_countable fun p : S × S => q p.1 p.2).comp
          (by fun_prop : Measurable fun σ : ℕ → S => (σ k, σ k'))) fun _ _ => rfl

/-- **The first two moments of an empirical mean in the array limit.** Consider systems of size
`N i → ∞` with `M i + m` patterns, `(M i + m) / N i → α`. Let the laws of the sampled arrays
converge to `Λ'`, and the laws of the covariance arrays of the systems with `M i` patterns to `Γ`.
Let `h` be a continuous observable of the array that is the empirical mean over the patterns of a
bounded function `A` of the type and of the fields of the replicas `σ (e j)`, for example an entry
of the empirical covariance. If `Ψ₁` computes the restored mean of `D A` at one pattern and `Ψ₂` the
one of the product of `A` at two patterns, then `h` is square integrable under `Λ'`, the mean of
`D h` is `α Ψ₁(Γ)` and the mean of `h²` is `α² Ψ₂(Γ)`. -/
theorem moments_of_tendsto_patternArray
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hN : Tendsto N l atTop) {m : ℕ}
    {α : ℝ} (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    {J : Type*} [Fintype J] {e : J → ℕ} (he : Injective e) {A : Θ → (J → ℝ) → ℝ}
    (hA : Measurable (uncurry A)) {K : ℝ} (hK : 0 ≤ K) (hAb : ∀ t y, |A t y| ≤ K)
    {h : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ} (hh : Continuous h)
    (hhA : ∀ i (ω : (Fin (M i + m) → X i) × Ω i) (σ : ℕ → S i),
      h typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ] =
        (N i : ℝ)⁻¹ * ∑ a, A (θ i (ω.1 a)) fun j => g i (σ (e j)) (ω.1 a))
    (D : (J → J → ℝ) →ᵇ ℝ) {j j' : Fin m} (hj : j ≠ j')
    {Ψ₁ Ψ₂ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
    (hΨ₁ : IsRestoredMean ν u (fun t p => D p.1 * A (t j) fun k => p.2 k j) Ψ₁)
    (hΨ₂ : IsRestoredMean ν u
      (fun t p => A (t j) (fun k => p.2 k j) * A (t j') fun k => p.2 k j') Ψ₂) :
    MemLp h 2 (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) ∧
      ∫ X, D (fun k k' => (X.1 (e k) (e k')).1) * h X
        ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) = α * Ψ₁ Γ ∧
      ∫ X, h X ^ 2 ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) = α ^ 2 * Ψ₂ Γ := by
  have hαle : ∀ᶠ i in l, ((M i + m : ℕ) : ℝ) / N i ≤ α + 1 :=
    (hα.eventually_lt_const (lt_add_one α)).mono fun _ h => h.le
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hDb (r : J → J → ℝ) : |D r| ≤ ‖D‖ := D.norm_coe_le_norm r
  have h1 := tendsto_integral_of_tendsto_patternArray hg hH hum hu'm hu''m hΛ hlim he
    (h := fun X => D (fun k k' => (X.1 (e k) (e k')).1) * h X) (by fun_prop)
    (G := fun i ω τ => D (fun k k' => q i (τ k) (τ k')) *
      ((N i : ℝ)⁻¹ * ∑ a, A (θ i (ω.1 a)) fun k => g i (τ k) (ω.1 a)))
    (fun i ω σ => by rw [hhA]) (C := ‖D‖ * ((α + 1) * K))
    (hαle.mono fun i hi ω τ => by
      rw [abs_mul]
      exact mul_le_mul (hDb _) (Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le hi hK
        fun _ _ => hAb _ _) (abs_nonneg _) (norm_nonneg _))
  have h2 := tendsto_integral_of_tendsto_patternArray hg hH hum hu'm hu''m hΛ hlim he
    (h := fun X => h X ^ 2) (by fun_prop)
    (G := fun i ω τ => ((N i : ℝ)⁻¹ * ∑ a, A (θ i (ω.1 a)) fun k => g i (τ k) (ω.1 a)) ^ 2)
    (fun i ω σ => by rw [hhA]) (C := ((α + 1) * K) ^ 2)
    (hαle.mono fun i hi ω τ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le hi hK fun _ _ => hAb _ _) 2)
  refine ⟨.of_bound hh.measurable.aestronglyMeasurable ((α + 1) * K) <| h2.1.mono fun X hX => ?_,
    tendsto_nhds_unique h1.2 (tendsto_integral_integral_mul_mean_patterns hg hum hα hH hlimo hΛo
      D.continuous.measurable hDb hA hAb j hΨ₁),
    tendsto_nhds_unique h2.2
      (tendsto_integral_integral_mean_patterns_sq hg hum hN hα hH hlimo hΛo hA hAb hj hΨ₂)⟩
  rw [abs_pow] at hX
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 hX

/-- **The covariances of the fields have the same limit law in the sampled arrays.** The sampled
arrays are taken in the systems with `M i + m` patterns and the laws `Λo i` of the covariance arrays
in those with `M i` patterns. If the second ones converge to a Ghirlanda–Guerra overlap law `Γ`,
then the covariances have the law `Γ` in the limit of the sampled arrays. -/
theorem map_overlap_eq_of_tendsto_patternArray
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) {m : ℕ}
    (hum : Measurable (uncurry u)) {L : ℝ≥0} (huL : ∀ t, LipschitzWith L (u t)) {B : ℝ}
    (huB : ∀ t x, |u t x| ≤ B) (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
    (hH : ∀ i s, Measurable fun z => H i z s)
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i + m) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ :=
  congrArg ProbabilityMeasure.toMeasure <| eq_of_tendsto_overlapArray_patterns_add hg hum huL huB hH
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Λ Λ' hlim
      (f := fun X k k' => (X.1 k k').1) (by fun_prop)) hlimo hΓ
    (.of_forall fun i => by
      rw [ProbabilityMeasure.toMeasure_map, hΛ i]
      exact map_overlap_patternArray_eq (hg i).measurable_type (hg i).measurable_field (hH i) hum
        hu'm hu''m)
    (.of_forall hΛo)

section Identification

/-! ### Covariances and corrections of bounded continuous observables

In this section the energies `u t` are bounded and Lipschitz continuous, uniformly in the type `t`,
and the observables of the fields in the sampled arrays are not assumed to be derivatives of `u`. -/

variable {α B C : ℝ} {L : ℝ≥0} {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
  {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}

variable (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hN : Tendsto N l atTop)
  (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
  (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
  (huL : ∀ t, LipschitzWith L (u t)) (huB : ∀ t x, |u t x| ≤ B)
  (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
  (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
    ((Measure.pi fun _ : Fin (M i + 2) => κ i).prod (Q i)).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
        typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
  (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
    (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
        fun σ k k' => q i (σ k) (σ k'))
  (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
  (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))

include hg hN hα hH hum huL huB hu'm hu''m hΛ hΛo hlim hlimo hΓ in
/-- **The empirical covariances are deterministic functions of the overlap.** Let the entries
`(X.1 k k').2` of the sampled arrays be the empirical covariances
`N⁻¹ ∑ b, u' (field b) u' (field' b)` of functions `u' t` of the fields that are continuous and
bounded by `C`. In the limit they are almost surely `a(R_kk')` for `k ≠ k'` and `a 1` for `k = k'`,
for a nondecreasing function `a` with values in `[0, α C²]`. -/
theorem exists_ae_empirical_covariance_eq (hu'c : ∀ t, Continuous (u' t))
    (hC : ∀ t x, |u' t x| ≤ C) :
    ∃ a : ℝ → ℝ, Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * C ^ 2) ∧
      ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
        (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hg i₀).isProbabilityMeasure_type
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hhh (t : Θ) (x y : ℝ) : |u' t x * u' t y| ≤ C * C :=
    abs_mul_le_mul_of_abs_le (hC t x) (hC t y)
  obtain ⟨Ψ, hΨ, hΨΓ⟩ :=
    exists_continuousMap_restoredPairMoment (ν := ν) (ι := Fin 2) hum huL huB hu'm hu'c hC
  obtain ⟨a₀, hmono, hmem, ha⟩ := hΨΓ Γ hΓ
  have hA (b : Fin 2) : Measurable (uncurry fun t (y : Fin 2 → ℝ) => u' t (y 0) * u' t (y b)) :=
    (hu'm.comp (by fun_prop : Measurable fun p : Θ × (Fin 2 → ℝ) => (p.1, p.2 0))).mul
      (hu'm.comp (by fun_prop : Measurable fun p : Θ × (Fin 2 → ℝ) => (p.1, p.2 b)))
  -- the moments of the covariances in the limit
  have hpair (b : Fin 2) {k k' : ℕ} (hk : k ≠ k') (D : ℝ →ᵇ ℝ) :=
    moments_of_tendsto_patternArray hg hN hα hH hum hu'm hu''m hΛ hΛo hlim hlimo
      (e := ![k, k']) (by simp [Injective, Fin.forall_fin_two, hk, hk.symm]) (hA b)
      (mul_self_nonneg C) (fun _ _ => hhh _ _ _)
      (h := fun X => (X.1 (![k, k'] 0) (![k, k'] b)).2) (by fun_prop) (fun i ω σ => rfl)
      (D.compContinuous ⟨fun r : Fin 2 → Fin 2 → ℝ => r 0 b, by fun_prop⟩) zero_ne_one
      (Ψ₁ := Ψ ({0}, D, b)) (Ψ₂ := Ψ (Finset.univ, 1, b))
      (by
        have h1 := hΨ {0} D b
        simp only [Finset.prod_singleton] at h1
        exact h1)
      (by simpa [Fin.prod_univ_two] using hΨ Finset.univ 1 b)
  have hR := map_overlap_eq_of_tendsto_patternArray hg hum huL huB hu'm hu''m hH hΛ hΛo hlim hlimo
    hΓ
  have hRk {k k' : ℕ} (hk : k ≠ k') :
      (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X => (X.1 k k').1) =
        (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1 := by
    rw [← map_apply_apply_eq_of_forall_perm hΓ.map_perm hk, ← hR,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have haD (x : ℝ) : 0 ≤ α * a₀ x ∧ α * a₀ x ≤ α * C ^ 2 :=
    ⟨mul_nonneg hα0 (hmem x).1, mul_le_mul_of_nonneg_left (hmem x).2 hα0⟩
  refine ⟨fun x => α * a₀ x, hmono.const_mul hα0, haD, ae_all_iff.2 fun k =>
    (ae_all_iff.2 fun k' => ae_all_iff.2 fun hk => ?_).and ?_⟩
  · refine ae_eq_comp_of_forall_integral_mul_eq_of_map_eq (a := fun x => α * a₀ x) (by fun_prop)
      (hRk hk) (hpair 1 hk 1).1 (hmono.measurable.const_mul α)
      (fun x => (abs_of_nonneg (haD x).1).trans_le (haD x).2)
      (fun D => (hpair 1 hk D).2.1.trans ?_) ((hpair 1 hk 1).2.2.trans ?_)
    · rw [(ha _ D).1, ← integral_const_mul]
      simp only [Finset.card_singleton, pow_one, mul_left_comm]
    · rw [(ha _ 1).1, ← integral_const_mul]
      simp [mul_pow]
  · obtain ⟨hL, h1, h2⟩ := hpair 0 k.succ_ne_self.symm 1
    rw [(ha _ 1).2] at h1 h2
    exact ae_eq_const_of_integral_sq_eq_sq hL (by simpa using h1) (by simpa [mul_pow] using h2)

include hg hN hα hH hum huL huB hu'm hu''m hΛ hΛo hlim hlimo hΓ in
/-- **The empirical means of one replica are deterministic.** Let the entries `X.2 k` of the sampled
arrays be the empirical means `N⁻¹ ∑ b, w (field b)` of functions `w t x = u'' t x - x u' t x` of
the fields that are continuous and bounded by `C`. In the limit they are almost surely equal to one
constant. -/
theorem exists_ae_empirical_correction_eq (hw : ∀ t, Continuous fun x => u'' t x - x * u' t x)
    (hC : ∀ t x, |u'' t x - x * u' t x| ≤ C) :
    ∃ c : ℝ, ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k, X.2 k = c := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have := (hg i₀).isProbabilityMeasure_type
  obtain ⟨t₀⟩ := ν.nonempty_of_neZero
  have hwm : Measurable (uncurry fun t x => u'' t x - x * u' t x) :=
    hu''m.sub (measurable_snd.mul hu'm)
  obtain ⟨Φ, hΦ, hΦΓ⟩ :=
    exists_continuousMap_restoredVisitMoment (ν := ν) (ι := Fin 2) hum huL huB hwm hw hC
  obtain ⟨c₀, -, hc₀⟩ := hΦΓ Γ hΓ
  refine ⟨α * c₀, ae_all_iff.2 fun k => ?_⟩
  obtain ⟨hL, h1, h2⟩ := moments_of_tendsto_patternArray hg hN hα hH hum hu'm hu''m hΛ hΛo
    hlim hlimo (injective_of_subsingleton fun _ : Fin 1 => k)
    (A := fun t (y : Fin 1 → ℝ) => u'' t (y 0) - y 0 * u' t (y 0))
    (hwm.comp (by fun_prop : Measurable fun p : Θ × (Fin 1 → ℝ) => (p.1, p.2 0)))
    ((abs_nonneg _).trans (hC t₀ 0)) (fun _ _ => hC _ _) (h := fun X => X.2 k)
    (by fun_prop) (fun i ω σ => rfl) 1 zero_ne_one (Ψ₁ := Φ {0}) (Ψ₂ := Φ Finset.univ)
    (by simpa only [Finset.prod_singleton, FunLike.coe_one, Pi.one_apply, one_mul] using hΦ {0})
    (by simpa [Fin.prod_univ_two] using hΦ Finset.univ)
  exact ae_eq_const_of_integral_sq_eq_sq hL (by simpa [hc₀] using h1)
    (by simpa [hc₀, mul_pow] using h2)

end Identification

/-- **The restored covariances are deterministic functions of the overlap** (OpenAI,
Proposition 6.2, for general patterns with random types and a general additional energy). Consider
systems of size `N i → ∞` with `M i + 2` patterns, `(M i + 2) / N i → α`, activations `u t` with
derivatives that are bounded uniformly in the type `t`, and an additional energy `H i` independent
of the patterns. Let the laws of the sampled arrays converge to `Λ'`, and let the laws of the
covariance arrays of the systems with `M i` patterns converge to a Ghirlanda–Guerra overlap law `Γ`.
Then the covariances have the law `Γ` under `Λ'`, and there are a nondecreasing function `a` with
values in `[0, α sup |u'|²]` and a constant `c` such that almost surely `B_kk' = a(R_kk')` for
`k ≠ k'`, `B_kk = a(1)` and `C_k = c`. Moreover `c + a(1) = ∫ r a(r) dμ` for the law `μ` of one
overlap under `Γ`. In the notation of the paper, `a_d = a(1)`; it is at least `a(r)` for every
`r ≤ 1`, because `a` is nondecreasing. -/
theorem ae_restored_covariance_of_tendsto
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hq : ∀ᶠ i in l, ∀ s, q i s s = 1)
    (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu''c : ∀ t, Continuous (u'' t)) {B D₁ D₂ D₃ : ℝ} (huB : ∀ t x, |u t x| ≤ B)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃)
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i + 2) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
          fun σ k k' => q i (σ k) (σ k'))
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D₁ ^ 2) ∧
        c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have hu'c (t : Θ) : Continuous (u' t) :=
    continuous_iff_continuousAt.2 fun x => (hu' t x).continuousAt
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have huL (t : Θ) : LipschitzWith D₁.toNNReal (u t) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x => (hu t x).differentiableAt) fun x => by
      rw [(hu t x).deriv, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ ((abs_nonneg _).trans (hu'b t 0))]
      exact hu'b t x
  have hR := map_overlap_eq_of_tendsto_patternArray hg hum huL huB hu'm hu''m hH hΛ hΛo hlim
    hlimo hΓ
  obtain ⟨a, hmono, hmem, haΛ⟩ := exists_ae_empirical_covariance_eq hg hN hα hH hum huL huB hu'm
    hu''m hΛ hΛo hlim hlimo hΓ hu'c hu'b
  obtain ⟨c, hcΛ⟩ := exists_ae_empirical_correction_eq hg hN hα hH hum huL huB hu'm hu''m hΛ hΛo
    hlim hlimo hΓ (fun t => (hu''c t).sub (continuous_id.mul (hu'c t))) (C := D₂ + D₃)
      fun t x => (abs_sub _ _).trans (add_le_add (hu''b t x) (hxu' t x))
  refine ⟨hR, a, c, hmono, hmem, ?_, ?_⟩
  · -- the exact identity (6.14)
    have ham := hmono.measurable
    have hid := integral_patternArray_correction_add_covariance_eq_of_tendsto hg hq hH hum hu hu'
      hu'b hu''b hxu' ((hα.eventually_lt_const (lt_add_one α)).mono fun _ h => h.le) hΛ hlim
    rw [← hR, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
    calc c + a 1 = ∫ X, (X.2 0 + (X.1 0 0).2) ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) := by
          rw [integral_congr_ae (g := fun _ => c + a 1) (by
            filter_upwards [haΛ, hcΛ] with X h1 h2 using by rw [h2 0, (h1 0).2])]
          simp
      _ = _ := hid.trans (integral_congr_ae (haΛ.mono fun X hX =>
          congrArg ((X.1 0 1).1 * ·) ((hX 0).1 1 zero_ne_one)))
  · filter_upwards [haΛ, hcΛ] with X h1 h2 k using ⟨(h1 k).1, (h1 k).2, h2 k⟩

/-! ### The perceptron with one activation -/

open scoped Matrix IsingPerturbation

/-- **The restored covariances for a smooth activation with compact support.** This is
`ae_restored_covariance_of_tendsto` for an activation `f` that is twice continuously differentiable
with compact support. -/
theorem ae_restored_covariance_of_contDiff {ι : Type*} {l : Filter ι} [l.NeBot] {N M : ι → ℕ}
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))} {Ω : ι → Type}
    [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i σ, Measurable fun q => H i q σ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) {D : ℝ} (hD : ∀ x, |deriv f x| ≤ D)
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i + 2, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, f patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, deriv f, deriv (deriv f), ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, f patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D ^ 2) ∧
        c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hf'' : Continuous (deriv (deriv f)) := hf'.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D₂, hD₂⟩ := hfc.deriv.deriv.exists_bound_of_continuous hf''
  obtain ⟨D₃, hD₃⟩ := (hfc.deriv.mul_left (f := fun x => x)).exists_bound_of_continuous
    (continuous_id.mul hf'.continuous)
  exact ae_restored_covariance_of_tendsto (fun i => isTypedGaussianField_patternField (N i))
    (hN.eventually_ne_atTop 0 |>.mono fun i hi σ =>
      inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hi) σ) hN hα hH
    (u := fun _ => f) (hf.continuous.measurable.comp measurable_snd)
    (fun _ x => (hf.differentiable two_ne_zero x).hasDerivAt)
    (fun _ x => (hf'.differentiable one_ne_zero x).hasDerivAt) (fun _ => hf'') (fun _ => hB)
    (fun _ => hD) (fun _ => hD₂) (fun _ => hD₃) hΛ hΛo hlim hlimo hΓ

/-- **Deterministic covariance and cavity correction** (OpenAI, Proposition 6.2). Let `f` be twice
continuously differentiable with compact support, and consider perceptrons with `N i → ∞` spins and
`M i + 2` patterns, where `(M i + 2) / N i → α`, with the perturbation of scale `s i → ∞` and
`M i / (s i)⁴ → 0`. There are measurable sets `S i` of parameters whose probability tends to `1`,
such that the following holds for all parameters eventually in `S i` and along every finer filter,
for example a subsequence. If the laws of the sampled arrays converge to `Λ'` and the overlap laws
of the systems with `M i` patterns converge to `Γ`, then `Γ` satisfies the Ghirlanda–Guerra
identities, the overlaps have the law `Γ` under `Λ'`, and there are a nondecreasing `a` with values
in `[0, α ‖f'‖²]` and a constant `c` such that almost surely `B_kk' = a(R_kk')` for `k ≠ k'`,
`B_kk = a(1)` and `C_k = c`; moreover `c + a(1) = ∫ r a(r) dμ` for the law `μ` of one overlap under
`Γ`. -/
theorem exists_good_parameters_forall_restored_covariance {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) {D : ℝ} (hD : ∀ x, |deriv f x| ≤ D) {s : ι → ℝ}
    (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (y : ι → ℕ → ℝ), (∀ᶠ i in l, y i ∈ S i) →
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
        {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
        {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)},
        l' ≤ l → Tendsto Λ l' (𝓝 Λ') → Tendsto Λo l' (𝓝 Γ) →
        (∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
          (patternLaw[M i + 2, N i].prod tensorField[N i]).bind fun ω =>
            (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
              ∑ b, f patternField[N i, σ, ω.1 b] + perturbation[N i, s i, y i, σ, ω.2]).map
                fun σ => patternArray[N i, deriv f, deriv (deriv f), ω.1, σ]) →
        (∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
          perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
        (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
        ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D ^ 2) ∧
          c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
          ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
            (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfe : Integrable (fun y => Real.exp |f y|) (gaussianReal 0 1) :=
    .of_bound (by have := hf.continuous; fun_prop) (Real.exp B) <| .of_forall fun y => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (hB y)
  obtain ⟨S, hS, hbox, hS1, hGG⟩ := exists_good_parameters_forall_ghirlandaGuerra_perceptron
    (hN.eventually_ne_atTop 0) hf.continuous.measurable hfe hst hMs
  refine ⟨S, hS, hbox, hS1, fun y hy {l' _ Λ Λ' Λo Γ} hl hlim hlimo hΛ hΛo => ?_⟩
  have hΓ := hGG y hy hl hlimo hΛo
  exact ⟨hΓ, ae_restored_covariance_of_contDiff (hN.mono_left hl) (hα.mono_left hl)
    (Q := fun i => tensorField[N i]) (H := fun i q σ => perturbation[N i, s i, y i, σ, q])
    (fun i => measurable_perturbation (s i) (y i)) hf hfc hD hΛ hΛo hlim hlimo hΓ⟩

end SpinGlasses
