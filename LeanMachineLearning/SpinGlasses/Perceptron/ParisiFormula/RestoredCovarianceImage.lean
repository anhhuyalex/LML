/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPatternImageOverlap
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredCovariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInDistributionUniform
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit

/-!
# The restored covariances when the covariance of the fields is a function of the overlap

`RestoredCovariance.lean` identifies the limits of the empirical covariances of the patterns when
the limiting covariance of the fields has the Ghirlanda–Guerra identities. Here these identities are
known for another array, the overlap `R` of the configurations, and the covariance `q` of the fields
is asymptotically `e (R)` for an increasing bijection `e` of the real line with `e 1 = 1`. Then the
empirical covariances are again a nondecreasing function of `R`, and the relation for the correction
contains `e (R)` in place of `R`.

It is enough to know that `q - e (R)` tends to zero in the systems without the last two patterns.
The energies of the patterns are bounded, so the same is true with these two patterns.

## Main results

* `SpinGlasses.ae_restored_covariance_of_tendsto_sub`: the theorem.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 6.2, is the case where
  `q` is the overlap and `e` is the identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Uniformity

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {ι : Type*} {l : Filter ι} [l.NeBot]
  {S X Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
  [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSpace (Ω i)] {κ : ∀ i, Measure (X i)} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ}
  {R q : ∀ i, S i → S i → ℝ} {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
  {H : ∀ i, Ω i → S i → ℝ} {N M : ι → ℕ} {u u' u'' : Θ → ℝ → ℝ}
  {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
  {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}

omit [l.NeBot] [∀ i, IsProbabilityMeasure (Q i)] in
/-- **The limit of the sampled arrays with the covariance of the fields in place of the overlap.**
Let the laws of the sampled arrays, formed with the overlaps `R`, converge to `Λ'`, and let
`q - e (R)` tend to zero in probability for a continuous `e`. Then the laws of the sampled arrays
that are formed with `q` converge to the image of `Λ'` under the application of `e` to the
overlaps. -/
theorem tendsto_typedArray_map_of_tendsto_sub
    (hθ : ∀ i, Measurable (θ i)) (hgm : ∀ i s, Measurable (g i s))
    (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u'')) {e : ℝ → ℝ}
    (he : Continuous e)
    (hsub : ∀ k k', Tendsto
      (fun x : Σ i, ℕ → S i => q x.1 (x.2 k) (x.2 k') - e (R x.1 (x.2 k) (x.2 k')))
      (asymptoticallyLikely l fun i => ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind
        fun ω => Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]) (𝓝 0))
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, R i, θ i, g i, u', u'', ω.1, σ])
    {Λq : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛq : ∀ i, (Λq i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) :
    Tendsto Λq l (𝓝 (Λ'.map fun X => (fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2))) := by
  have hT : Continuous fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) =>
      ((fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2) : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) := by
    fun_prop
  have hprob (i) (ω : (Fin (M i) → X i) × Ω i) :
      IsProbabilityMeasure typedGibbs[u, θ i, g i, H i, ω] :=
    isProbabilityMeasure_tilted .of_finite
  have hG (i) := Measure.measurable_infinitePi_const (ι := ℕ)
    (measurable_typedGibbs (I := Fin (M i)) hum (hθ i) (hgm i) (hH i))
  have hΦ (p : ∀ i, S i → S i → ℝ) (i) := measurable_typedArray (I := Fin (M i)) (Ω := Ω i) (hθ i)
    (hgm i) (p i) hu'm hu''m (N i)
  -- the joint law of the disorder and of the replicas
  let P (i : ι) : Measure (((Fin (M i) → X i) × Ω i) × (ℕ → S i)) :=
    ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map (Prod.mk ω)
  have hsnd (i) : (P i).map Prod.snd = ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind
      fun ω => Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω] :=
    Measure.snd_bind_map_prodMk aemeasurable_id (hG i)
  have hlaw {Y : Type} [MeasurableSpace Y] (i) {Φ : (Fin (M i) → X i) × Ω i → (ℕ → S i) → Y}
      (hm : Measurable (uncurry Φ)) : (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind
        fun ω => (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map (Φ ω)) =
          (P i).map (uncurry Φ) :=
    (Measure.map_uncurry_bind_map_prodMk (hG i) hm).symm
  refine ProbabilityMeasure.tendsto_of_tendsto_asymptoticallyLikely_uniformity (P := P)
    (fun i => (hT.measurable.comp (hΦ R i)).aemeasurable) (fun i => (hΦ q i).aemeasurable)
    (Λ := fun i => (Λ i).map fun X => (fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2))
    (fun i => ?_) (fun i => (hΛq i).trans (hlaw i (hΦ q i)))
    (((ProbabilityMeasure.continuous_map hT).tendsto Λ').comp hlim) ?_
  · rw [ProbabilityMeasure.toMeasure_map, hΛ i, hlaw i (hΦ R i),
      Measure.map_map hT.measurable (hΦ R i)]
  · simp only [uniformity_prod, Pi.uniformity, tendsto_inf, tendsto_iInf, tendsto_comap_iff]
    refine ⟨fun k k' => ⟨?_, ?_⟩, fun k => ?_⟩
    · rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
      exact (hsub k k').comp ((tendsto_map_asymptoticallyLikely (φ := fun _ => Prod.snd)
        fun i => measurable_snd.aemeasurable).mono_right (by simp only [hsnd]; exact le_rfl))
    · exact tendsto_diag_uniformity _ _
    · exact tendsto_diag_uniformity _ _

/-- The conclusion of `ae_restored_covariance_of_tendsto_sub`, if the relations are known after the
application of `e` to the overlaps. -/
private theorem restored_covariance_of_map_orderIso {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (e : ℝ ≃o ℝ) (he1 : e 1 = 1) {a : ℝ → ℝ} {K c : ℝ}
    (hR : ((Λ'.map fun X => (fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2) :
      ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) :
        Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) =
          (Γ.map fun B k k' => e (B k k') : ProbabilityMeasure (ℕ → ℕ → ℝ)))
    (ha : Monotone a) (hab : ∀ x, 0 ≤ a x ∧ a x ≤ K)
    (hca : c + a 1 = ∫ x, x * a x ∂((Γ.map fun B k k' => e (B k k') :
      ProbabilityMeasure (ℕ → ℕ → ℝ)) : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1)
    (haΛ : ∀ᵐ X ∂((Λ'.map fun X => (fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2) :
      ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))),
        ∀ k, (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ K) ∧
        c + a 1 = ∫ x, e x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have ham := ha.measurable
  have hem : Measurable e := e.continuous.measurable
  have hsm : Measurable e.symm := e.symm.continuous.measurable
  have heΓ : Measurable fun (B : ℕ → ℕ → ℝ) k k' => e (B k k') := by fun_prop
  have heΛ : Measurable fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) =>
      ((fun k k' => (e (X.1 k k').1, (X.1 k k').2), X.2) : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) := by
    fun_prop
  rw [ProbabilityMeasure.toMeasure_map] at hR haΛ hca
  refine ⟨?_, fun x => a (e x), c, ha.comp e.monotone, fun x => hab (e x), ?_, ?_⟩
  · -- apply the inverse of `e` to the overlaps
    have h := congrArg (Measure.map fun (B : ℕ → ℕ → ℝ) k k' => e.symm (B k k')) hR
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) heΛ,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) heΓ] at h
    simpa only [comp_def, OrderIso.symm_apply_apply, Measure.map_id'] using h
  · rw [Measure.map_map (by fun_prop) heΓ] at hca
    simp only [he1]
    rw [hca, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
      integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
    rfl
  · simpa only [he1] using ae_of_ae_map heΛ.aemeasurable haΛ

/-- **The restored covariances as functions of the overlap.** Consider systems of size `N i → ∞`
with `M i + 2` patterns, `(M i + 2) / N i → α`, activations `u t` with derivatives that are bounded
uniformly in the type `t`, and an additional energy `H i` independent of the patterns. Let `e` be an
increasing bijection of the real line with `e 1 = 1`. Suppose that the covariance `q` of the fields
satisfies `q - e (R) → 0` in probability for two replicas of the systems with `M i` patterns. Let
the laws of the sampled arrays, formed with the overlap `R`, converge to `Λ'`, and let the laws of
the overlap arrays of the systems with `M i` patterns converge to a Ghirlanda–Guerra overlap law
`Γ`. Then the overlaps have the law `Γ` under `Λ'`, and there are a nondecreasing function `a` with
values in `[0, α sup |u'|²]` and a constant `c` such that almost surely `B_kk' = a(R_kk')` for
`k ≠ k'`, `B_kk = a(1)` and `C_k = c`. Moreover `c + a(1) = ∫ e(r) a(r) dμ` for the law `μ` of one
overlap under `Γ`. -/
theorem ae_restored_covariance_of_tendsto_sub
    (hg : ∀ i, IsTypedGaussianField (κ i) ν (θ i) (g i) (q i)) (hq : ∀ᶠ i in l, ∀ s, q i s s = 1)
    (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu''c : ∀ t, Continuous (u'' t)) {B D₁ D₂ D₃ : ℝ} (huB : ∀ t x, |u t x| ≤ B)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃) (e : ℝ ≃o ℝ) (he1 : e 1 = 1)
    (hsub : ∀ k k', Tendsto
      (fun x : Σ i, ℕ → S i => q x.1 (x.2 k) (x.2 k') - e (R x.1 (x.2 k) (x.2 k')))
      (asymptoticallyLikely l fun i => ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind
        fun ω => Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]) (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i + 2) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, R i, θ i, g i, u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
          fun σ k k' => R i (σ k) (σ k'))
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D₁ ^ 2) ∧
        c + a 1 = ∫ x, e x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c := by
  have (i : ι) := (hg i).isProbabilityMeasure
  have hθ (i : ι) := (hg i).measurable_type
  have hgm (i : ι) := (hg i).measurable_field
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hec : Continuous e := e.continuous
  have hprob (i) (n : ℕ) (ω : (Fin n → X i) × Ω i) :
      IsProbabilityMeasure typedGibbs[u, θ i, g i, H i, ω] :=
    isProbabilityMeasure_tilted .of_finite
  have hGm (i) (n : ℕ) := measurable_typedGibbs (I := Fin n) hum (hθ i) (hgm i) (hH i)
  -- the laws of the arrays with the covariance of the fields
  let Λq (i : ι) : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) :=
    ⟨((Measure.pi fun _ : Fin (M i + 2) => κ i).prod (Q i)).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
        typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ],
      Measure.isProbabilityMeasure_bind_map_infinitePi (hGm i _)
        (measurable_typedArray (hθ i) (hgm i) (q i) hu'm hu''m (N i))⟩
  let Λqo (i : ι) : ProbabilityMeasure (ℕ → ℕ → ℝ) :=
    ⟨(((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map
        fun σ k k' => q i (σ k) (σ k'),
      Measure.isProbabilityMeasure_map_bind_infinitePi (hGm i _)
        (measurable_array_of_uncurry (measurable_of_countable _))⟩
  -- two more patterns do not change the convergence in probability
  have hsub' (k k' : ℕ) := tendsto_asymptoticallyLikely_patterns_add (m := 2) hum hθ hgm hH huB
    (e := Fin.val (n := max k k' + 1)) Fin.val_injective (F := fun i τ =>
      q i (τ ⟨k, by omega⟩) (τ ⟨k', by omega⟩) - e (R i (τ ⟨k, by omega⟩) (τ ⟨k', by omega⟩)))
    (hsub k k')
  have hlimq : Tendsto Λq l (𝓝 _) := tendsto_typedArray_map_of_tendsto_sub hθ hgm hH hum hu'm hu''m
    hec hsub' hΛ (fun _ => rfl) hlim
  have hlimqo : Tendsto Λqo l (𝓝 (Γ.map fun B k k' => e (B k k'))) :=
    tendsto_overlapLaw_map_of_tendsto_sub (fun i => measurable_of_countable _)
      (fun i => measurable_of_countable _) hec hsub hΛo (fun _ => rfl) hlimo
  have hΓ' := isGhirlandaGuerraOverlapLaw_map_of_tendsto_sub (fun i => measurable_of_countable _)
    (fun i => measurable_of_countable _) hec hsub (fun i => (hg i).isGaussianProcess)
    (fun i s t => (hg i).integral_mul_eq s t) hΛo hlimo hΓ
  rw [he1] at hΓ'
  obtain ⟨hR, a, c, ha, hab, hca, haΛ⟩ := ae_restored_covariance_of_tendsto hg hq hN hα hH hum hu
    hu' hu''c huB hu'b hu''b hxu' (fun _ => rfl) (fun _ => rfl) hlimq hlimqo hΓ'
  exact restored_covariance_of_map_orderIso e he1 hR ha hab hca haΛ

end SpinGlasses
