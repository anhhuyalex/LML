/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ConditionalMeanIdentification
public import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternMeanMoments
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredPairMoment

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
open scoped Matrix NNReal BoundedContinuousFunction

namespace SpinGlasses

open scoped IsingPerturbation

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N M : ι → ℕ} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
  {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} {u u' u'' : ℝ → ℝ}
  {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
  {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}

/-- **Averages in the array limit are limits of replica averages.** Let the laws `Λ i` of the
sampled arrays converge to `Λ'`. Let `g` be a continuous observable of the array that depends only
on the patterns and on the replicas `σ (e j)`, through `G i`. If `G i` is eventually at most `C` in
absolute value, then `|g| ≤ C` almost surely under `Λ'` and the replica averages of `G i` converge
to the mean of `g` under `Λ'`. -/
theorem tendsto_integral_of_tendsto_patternArray (hH : ∀ i σ, Measurable fun q => H i q σ)
    (hu : Measurable u) (hu'm : Measurable u') (hu''m : Measurable u'')
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) {S : Type*} [Fintype S] {e : S → ℕ} (he : Injective e)
    {g : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ} (hg : Continuous g)
    {G : ∀ i, (Fin (M i) → Fin (N i) → ℝ) × Ω i → (S → Fin (N i) → ℤˣ) → ℝ}
    (hG : ∀ i τ, Measurable fun ω => G i ω τ)
    (hgG : ∀ i ω (σ : ℕ → Fin (N i) → ℤˣ), g patternArray[N i, u', u'', ω.1, σ] =
      G i ω fun j => σ (e j)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ ω τ, |G i ω τ| ≤ C) :
    (∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), |g X| ≤ C) ∧
      Tendsto (fun i => ∫ ω, ∫ τ, G i ω τ ∂Measure.pi (fun _ => Measure.count.tilted fun σ =>
        ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ) ∂(patternLaw[M i, N i].prod (Q i))) l
          (𝓝 (∫ X, g X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))))) :=
  Measure.tendsto_integral_of_tendsto_bind_map_infinitePi
    (fun i => measurable_count_tilted _ fun σ => by have := hH i σ; fun_prop) (fun i => by fun_prop)
    hΛ hlim he hg (fun i => measurable_from_prod_countable_left (f := uncurry (G i)) (hG i)) hgG hC

/-- **The overlaps in the sampled arrays.** The law of the overlaps in the array `patternArray` is
the law of the overlap array of the replicas. -/
theorem map_overlap_patternArray_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun q => H q σ) {u u' u'' : ℝ → ℝ}
    (hu : Measurable u) (hu'm : Measurable u') (hu''m : Measurable u'') :
    ((patternLaw[M, N].prod Q).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ).map fun σ =>
          patternArray[N, u', u'', ω.1, σ]).map (fun X k k' => (X.1 k k').1) =
      ((patternLaw[M, N].prod Q).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ).map fun σ k k' => overlap[N, σ k, σ k'] :=
  Measure.map_bind_map_eq_map_bind (Measure.measurable_infinitePi_const <|
    measurable_count_tilted _ fun σ => by have := hH σ; fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) fun _ _ => rfl

/-- **The first two moments of an empirical mean in the array limit.** Consider perceptrons with
`N i → ∞` spins and `M i + m` patterns, `(M i + m) / N i → α`. Let the laws of the sampled arrays
converge to `Λ'`, and the overlap laws of the systems with `M i` patterns to `Γ`. Let `g` be a
continuous observable of the array that is the empirical mean over the patterns of a bounded
function `A` of the fields of the replicas `σ (e j)`, for example an entry of the covariance. If
`Ψ₁` computes the restored mean of `D A` at one pattern and `Ψ₂` the one of the product of `A` at
two patterns, then `g` is square integrable under `Λ'`, the mean of `D g` is `α Ψ₁(Γ)` and the
mean of `g²` is `α² Ψ₂(Γ)`. -/
theorem moments_of_tendsto_patternArray {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} (hN : Tendsto N l atTop) {m : ℕ} {α : ℝ}
    (hα : Tendsto (fun i => ((M i + m : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i σ, Measurable fun q => H i q σ) (hu : Continuous u) (hu'm : Measurable u')
    (hu''m : Measurable u'')
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i + m, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    {S : Type*} [Fintype S] {e : S → ℕ} (he : Injective e) {A : (S → ℝ) → ℝ} (hA : Measurable A)
    {K : ℝ} (hK : 0 ≤ K) (hAb : ∀ y, |A y| ≤ K) {g : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ}
    (hg : Continuous g)
    (hgA : ∀ i (ω : (Fin (M i + m) → Fin (N i) → ℝ) × Ω i) (σ : ℕ → Fin (N i) → ℤˣ),
      g patternArray[N i, u', u'', ω.1, σ] =
        (N i : ℝ)⁻¹ * ∑ a, A fun j => patternField[N i, σ (e j), ω.1 a])
    (D : (S → S → ℝ) →ᵇ ℝ) {j j' : Fin m} (hj : j ≠ j')
    {Ψ₁ Ψ₂ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ)}
    (hΨ₁ : IsRestoredMean u (fun p => D p.1 * A fun k => p.2 k j) Ψ₁)
    (hΨ₂ : IsRestoredMean u (fun p => A (fun k => p.2 k j) * A fun k => p.2 k j') Ψ₂) :
    MemLp g 2 (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) ∧
      ∫ X, D (fun k k' => (X.1 (e k) (e k')).1) * g X
        ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) = α * Ψ₁ Γ ∧
      ∫ X, g X ^ 2 ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) = α ^ 2 * Ψ₂ Γ := by
  have hαle : ∀ᶠ i in l, ((M i + m : ℕ) : ℝ) / N i ≤ α + 1 :=
    (hα.eventually_lt_const (lt_add_one α)).mono fun _ h => h.le
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hDb (q : S → S → ℝ) : |D q| ≤ ‖D‖ := D.norm_coe_le_norm q
  have h1 := tendsto_integral_of_tendsto_patternArray hH hu.measurable hu'm hu''m hΛ hlim he
    (g := fun X => D (fun k k' => (X.1 (e k) (e k')).1) * g X) (by fun_prop)
    (G := fun i ω τ => D (fun k k' => overlap[N i, τ k, τ k']) *
      ((N i : ℝ)⁻¹ * ∑ a, A fun k => patternField[N i, τ k, ω.1 a]))
    (fun i τ => by fun_prop) (fun i ω σ => by rw [hgA]) (C := ‖D‖ * ((α + 1) * K))
    (hαle.mono fun i hi ω τ => by
      rw [abs_mul]
      exact mul_le_mul (hDb _) (Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le hi hK
        fun _ _ => hAb _) (abs_nonneg _) (norm_nonneg _))
  have h2 := tendsto_integral_of_tendsto_patternArray hH hu.measurable hu'm hu''m hΛ hlim he
    (g := fun X => g X ^ 2) (by fun_prop)
    (G := fun i ω τ => ((N i : ℝ)⁻¹ * ∑ a, A fun k => patternField[N i, τ k, ω.1 a]) ^ 2)
    (fun i τ => by fun_prop) (fun i ω σ => by rw [hgA]) (C := ((α + 1) * K) ^ 2)
    (hαle.mono fun i hi ω τ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le hi hK fun _ _ => hAb _) 2)
  refine ⟨.of_bound hg.measurable.aestronglyMeasurable ((α + 1) * K) <| h2.1.mono fun X hX => ?_,
    tendsto_nhds_unique h1.2 (tendsto_integral_integral_mul_mean_patterns hu hα hH hlimo hΛo
      D.continuous.measurable hDb hA hAb j hΨ₁),
    tendsto_nhds_unique h2.2
      (tendsto_integral_integral_mean_patterns_sq hu hN hα hH hlimo hΛo hA hAb hj hΨ₂)⟩
  rw [abs_pow] at hX
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 hX

/-- **The overlaps have the same limit law in the sampled arrays.** The sampled arrays are taken in
the systems with `M i + m` patterns and the overlap laws in those with `M i` patterns. If the second
ones converge to a Ghirlanda–Guerra overlap law `Γ`, then the overlaps have the law `Γ` in the limit
of the sampled arrays. -/
theorem map_overlap_eq_of_tendsto_patternArray {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} {m : ℕ} {L : ℝ≥0} (huL : LipschitzWith L u) {B : ℝ}
    (huB : ∀ x, |u x| ≤ B) (hu'm : Measurable u') (hu''m : Measurable u'')
    (hH : ∀ i σ, Measurable fun q => H i q σ)
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i + m, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ :=
  congrArg ProbabilityMeasure.toMeasure <| eq_of_tendsto_overlapArray_patterns_add m huL huB hH
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Λ Λ' hlim
      (f := fun X k k' => (X.1 k k').1) (by fun_prop)) hlimo hΓ
    (.of_forall fun i => by
      rw [ProbabilityMeasure.toMeasure_map, hΛ i]
      exact map_overlap_patternArray_eq (hH i) huL.continuous.measurable hu'm hu''m)
    (.of_forall hΛo)

section Identification

/-! ### Covariances and corrections of bounded continuous observables

In this section the energy `u` is bounded and Lipschitz continuous, and the observables of the
fields in the sampled arrays are not assumed to be derivatives of `u`. -/

variable {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} {α B : ℝ} {L : ℝ≥0}
  {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}

variable (hN : Tendsto N l atTop) (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
  (hH : ∀ i σ, Measurable fun q => H i q σ) (huL : LipschitzWith L u) (huB : ∀ x, |u x| ≤ B)
  (hu'm : Measurable u') (hu''m : Measurable u'')
  (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
    (patternLaw[M i + 2, N i].prod (Q i)).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
          patternArray[N i, u', u'', ω.1, σ])
  (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
    ((patternLaw[M i, N i].prod (Q i)).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ k k' => overlap[N i, σ k, σ k'])
  (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
  (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))

include hN hα hH huL huB hu''m hΛ hΛo hlim hlimo hΓ in
/-- **The empirical covariances are deterministic functions of the overlap.** Let the entries
`(X.1 k k').2` of the sampled arrays be the empirical covariances
`N⁻¹ ∑ b, h (field b) h (field' b)` of any bounded continuous function `h` of the fields. In the
limit they are almost surely `a(R_kk')` for `k ≠ k'` and `a 1` for `k = k'`, for a nondecreasing
function `a` with values in `[0, α ‖h‖²]`. -/
theorem exists_ae_empirical_covariance_eq (h : ℝ →ᵇ ℝ) (hu' : u' = h) :
    ∃ a : ℝ → ℝ, Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * ‖h‖ ^ 2) ∧
      ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
        (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 := by
  subst hu'
  have hu'm := h.continuous.measurable
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hhh (x y : ℝ) : |h x * h y| ≤ ‖h‖ * ‖h‖ := by
    rw [abs_mul]
    exact mul_le_mul (h.norm_coe_le_norm x) (h.norm_coe_le_norm y) (abs_nonneg _) (norm_nonneg _)
  obtain ⟨Ψ, hΨ, hΨΓ⟩ := exists_continuousMap_restoredPairMoment (ι := Fin 2) huL huB h
  obtain ⟨a₀, hmono, hmem, ha⟩ := hΨΓ Γ hΓ
  -- the moments of the covariances in the limit
  have hpair (b : Fin 2) {k k' : ℕ} (hk : k ≠ k') (D : ℝ →ᵇ ℝ) :=
    moments_of_tendsto_patternArray hN hα hH huL.continuous hu'm hu''m hΛ hΛo hlim hlimo
      (e := ![k, k']) (by simp [Injective, Fin.forall_fin_two, hk, hk.symm])
      (A := fun y : Fin 2 → ℝ => h (y 0) * h (y b)) (by fun_prop)
      (mul_nonneg (norm_nonneg h) (norm_nonneg h)) (fun _ => hhh _ _)
      (g := fun X => (X.1 (![k, k'] 0) (![k, k'] b)).2) (by fun_prop) (fun i ω σ => rfl)
      (D.compContinuous ⟨fun q : Fin 2 → Fin 2 → ℝ => q 0 b, by fun_prop⟩) zero_ne_one
      (Ψ₁ := Ψ ({0}, D, b)) (Ψ₂ := Ψ (Finset.univ, 1, b))
      (by
        have h1 := hΨ {0} D b
        simp only [Finset.prod_singleton] at h1
        exact h1)
      (by simpa [Fin.prod_univ_two] using hΨ Finset.univ 1 b)
  have hR := map_overlap_eq_of_tendsto_patternArray huL huB hu'm hu''m hH hΛ hΛo hlim hlimo hΓ
  have hRk {k k' : ℕ} (hk : k ≠ k') :
      (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X => (X.1 k k').1) =
        (Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1 := by
    rw [← map_apply_apply_eq_of_forall_perm hΓ.map_perm hk, ← hR,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have haD (x : ℝ) : 0 ≤ α * a₀ x ∧ α * a₀ x ≤ α * ‖h‖ ^ 2 :=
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

include hN hα hH huL huB hu'm hu''m hΛ hΛo hlim hlimo hΓ in
/-- **The empirical means of one replica are deterministic.** Let the entries `X.2 k` of the sampled
arrays be the empirical means `N⁻¹ ∑ b, w (field b)` of a bounded continuous function
`w x = u'' x - x u' x` of the fields. In the limit they are almost surely equal to one constant. -/
theorem exists_ae_empirical_correction_eq (w : ℝ →ᵇ ℝ) (hw : ∀ x, u'' x - x * u' x = w x) :
    ∃ c : ℝ, ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k, X.2 k = c := by
  obtain ⟨Φ, hΦ, hΦΓ⟩ := exists_continuousMap_restoredVisitMoment (ι := Fin 2) huL huB
  obtain ⟨c₀, -, hc₀⟩ := hΦΓ Γ hΓ w
  refine ⟨α * c₀, ae_all_iff.2 fun k => ?_⟩
  obtain ⟨hL, h1, h2⟩ := moments_of_tendsto_patternArray hN hα hH huL.continuous hu'm hu''m hΛ hΛo
    hlim hlimo (injective_of_subsingleton fun _ : Fin 1 => k) (A := fun y : Fin 1 → ℝ => w (y 0))
    (by fun_prop) (norm_nonneg w) (fun _ => w.norm_coe_le_norm _) (g := fun X => X.2 k)
    (by fun_prop) (fun i ω σ => by simp only [hw]) 1 zero_ne_one (Ψ₁ := Φ ({0}, w))
    (Ψ₂ := Φ (Finset.univ, w))
    (by simpa only [Finset.prod_singleton, FunLike.coe_one, Pi.one_apply, one_mul] using hΦ {0} w)
    (by simpa [Fin.prod_univ_two] using hΦ Finset.univ w)
  exact ae_eq_const_of_integral_sq_eq_sq hL (by simpa [hc₀] using h1)
    (by simpa [hc₀, mul_pow] using h2)

end Identification

/-- **The restored covariances are deterministic functions of the overlap** (OpenAI,
Proposition 6.2, for a general additional energy). Consider perceptrons with `N i → ∞` spins and
`M i + 2` patterns, `(M i + 2) / N i → α`, an activation `u` with bounded derivatives, and an
additional energy `H i` independent of the patterns. Let the laws of the sampled arrays converge to
`Λ'`, and let the overlap laws of the systems with `M i` patterns converge to a Ghirlanda–Guerra
overlap law `Γ`. Then the overlaps have the law `Γ` under `Λ'`, and there are a nondecreasing
function `a` with values in `[0, α ‖u'‖²]` and a constant `c` such that almost surely
`B_kk' = a(R_kk')` for `k ≠ k'`, `B_kk = a(1)` and `C_k = c`. Moreover `c + a(1) = ∫ r a(r) dμ` for
the law `μ` of one overlap under `Γ`. In the notation of the paper, `a_d = a(1)`; it is at least
`a(r)` for every `r ≤ 1`, because `a` is nondecreasing. -/
theorem ae_restored_covariance_of_tendsto {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i σ, Measurable fun q => H i q σ)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) (hu''c : Continuous u'')
    {B D₁ D₂ D₃ : ℝ} (huB : ∀ x, |u x| ≤ B) (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂)
    (hxu' : ∀ x, |x * u' x| ≤ D₃)
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i + 2, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      ((patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map
            fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D₁ ^ 2) ∧
        c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hu'c : Continuous u' := continuous_iff_continuousAt.2 fun x => (hu' x).continuousAt
  have hD₁ : 0 ≤ D₁ := (abs_nonneg _).trans (hu'b 0)
  have huL : LipschitzWith D₁.toNNReal u :=
    lipschitzWith_of_nnNorm_deriv_le (fun x => (hu x).differentiableAt) fun x => by
      rw [(hu x).deriv, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hD₁]
      exact hu'b x
  have hu'm := hu'c.measurable
  have hR := map_overlap_eq_of_tendsto_patternArray huL huB hu'm hu''c.measurable hH hΛ hΛo hlim
    hlimo hΓ
  obtain ⟨a, hmono, hmem, haΛ⟩ := exists_ae_empirical_covariance_eq hN hα hH huL huB
    hu''c.measurable hΛ hΛo hlim hlimo hΓ (.ofNormedAddCommGroup u' hu'c D₁ hu'b) rfl
  obtain ⟨c, hcΛ⟩ := exists_ae_empirical_correction_eq hN hα hH huL huB hu'm hu''c.measurable hΛ hΛo
    hlim hlimo hΓ (.ofNormedAddCommGroup (fun x => u'' x - x * u' x) (by fun_prop) (D₂ + D₃)
      fun x => (abs_sub _ _).trans (add_le_add (hu''b x) (hxu' x))) fun _ => rfl
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  refine ⟨hR, a, c, hmono, fun x => ⟨(hmem x).1, (hmem x).2.trans ?_⟩, ?_, ?_⟩
  · gcongr
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hD₁ _
  · -- the exact identity (6.14)
    have ham := hmono.measurable
    have hid := integral_patternArray_correction_add_covariance_eq_of_tendsto
      (hN.eventually_ne_atTop 0) hH hu hu' hu'b hu''b hxu'
      ((hα.eventually_lt_const (lt_add_one α)).mono fun _ h => h.le) hΛ hlim
    rw [← hR, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
    calc c + a 1 = ∫ X, (X.2 0 + (X.1 0 0).2) ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) := by
          rw [integral_congr_ae (g := fun _ => c + a 1) (by
            filter_upwards [haΛ, hcΛ] with X h1 h2 using by rw [h2 0, (h1 0).2])]
          simp
      _ = _ := hid.trans (integral_congr_ae (haΛ.mono fun X hX =>
          congrArg ((X.1 0 1).1 * ·) ((hX 0).1 1 zero_ne_one)))
  · filter_upwards [haΛ, hcΛ] with X h1 h2 k using ⟨(h1 k).1, (h1 k).2, h2 k⟩

/-- **The restored covariances for a smooth activation with compact support.** This is
`ae_restored_covariance_of_tendsto` for an activation `f` that is twice continuously differentiable
with compact support. -/
theorem ae_restored_covariance_of_contDiff {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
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
  exact ae_restored_covariance_of_tendsto hN hα hH
    (fun x => (hf.differentiable two_ne_zero x).hasDerivAt)
    (fun x => (hf'.differentiable one_ne_zero x).hasDerivAt) hf'' hB hD hD₂ hD₃ hΛ hΛo hlim hlimo hΓ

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
