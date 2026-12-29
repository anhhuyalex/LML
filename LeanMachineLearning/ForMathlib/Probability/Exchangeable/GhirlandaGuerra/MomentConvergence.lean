/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfDenseSpan
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw

/-!
# Convergence of overlap arrays from some of the moments

Let `T` be a set of exponents such that the functions `x ^ p`, `p ∈ T`, have a dense span in
`C([-1, 1], ℝ)`. If the moments of order `p` of the overlap converge for all `p ∈ T`, and if the
Ghirlanda–Guerra identities with the functions `x ^ p`, `p ∈ T`, hold asymptotically, then the laws
of the overlap arrays converge. The reason is compactness: every limit law satisfies the
identities, so it is determined by the law of one overlap, and this law is determined by the
moments.

## Main declarations

* `ProbabilityTheory.IsGhirlandaGuerraOverlapLaw.eq_of_integral_pow_eq`: uniqueness.
* `ProbabilityTheory.exists_tendsto_isGhirlandaGuerraOverlapLaw`: convergence.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace ProbabilityTheory

open Set (Icc projIcc projIcc_of_mem)

/-- **The moments with a dense span determine the law of an overlap array with the Ghirlanda–Guerra
identities**: the law of the array is determined by the law of one overlap (Panchenko, Theorem
2.13), and this law is determined by the integrals of the functions `x ^ p`, `p ∈ T`. -/
theorem IsGhirlandaGuerraOverlapLaw.eq_of_integral_pow_eq {μ ν : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsGhirlandaGuerraOverlapLaw 1 μ)
    (hν : IsGhirlandaGuerraOverlapLaw 1 ν) {T : Set ℕ}
    (hT : Dense (Submodule.span ℝ monomials[T] : Set C(Icc (-1 : ℝ) 1, ℝ)))
    (h : ∀ p ∈ T, p ≠ 0 → ∫ R, R 0 1 ^ p ∂μ = ∫ R, R 0 1 ^ p ∂ν) : μ = ν := by
  have hY : Measurable fun R : ℕ → ℕ → ℝ => projIcc (-1 : ℝ) 1 (by norm_num) (R 0 1) :=
    continuous_projIcc.measurable.comp (by fun_prop)
  have hYe : ∀ {ρ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure ρ],
      IsGhirlandaGuerraOverlapLaw 1 ρ → ∀ᵐ R ∂ρ,
        (projIcc (-1 : ℝ) 1 (by norm_num) (R 0 1) : ℝ) = R 0 1 := fun hρ =>
    hρ.ae_apply_zero_one_mem_Icc.mono fun R hR => by
      rw [projIcc_of_mem _ ⟨by linarith [hR.1], hR.2⟩]
  have e : ∀ {ρ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure ρ],
      IsGhirlandaGuerraOverlapLaw 1 ρ → (ρ.map fun R => R 0 1) =
        (ρ.map fun R => projIcc (-1 : ℝ) 1 (by norm_num) (R 0 1)).map (↑) := fun hρ => by
    rw [Measure.map_map measurable_subtypeVal hY]
    exact Measure.map_congr ((hYe hρ).mono fun R hR => hR.symm)
  have hint : ∀ {ρ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure ρ],
      IsGhirlandaGuerraOverlapLaw 1 ρ → ∀ p : ℕ, ∫ x, Polynomial.toContinuousMapOn
        (Polynomial.X ^ p) (Icc (-1 : ℝ) 1) x
          ∂(ρ.map fun R => projIcc (-1 : ℝ) 1 (by norm_num) (R 0 1)) = ∫ R, R 0 1 ^ p ∂ρ :=
    fun hρ p => by
      rw [integral_map hY.aemeasurable (ContinuousMap.continuous _).aestronglyMeasurable]
      exact integral_congr_ae ((hYe hρ).mono fun R hR => by simp [hR])
  refine hμ.eq_of_map_apply_zero_one_eq hν ?_
  rw [e hμ, e hν]
  refine congrArg _ (Measure.ext_of_integral_eq_of_dense_span hT ?_)
  rintro _ ⟨p, hp, rfl⟩
  rw [hint hμ, hint hν]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · exact h p hp hp0

/-- **Convergence of overlap arrays from asymptotic identities** (Panchenko, Corollary 3.3). Let
`Λ i` be laws of exchangeable positive semidefinite arrays with the diagonal `1`. Let `T` be a set
of exponents such that the functions `x ^ p`, `p ∈ T`, have a dense span in `C([-1, 1], ℝ)`.
Suppose that for every `p ∈ T`, `p ≠ 0`, the moments of order `p` of the entries converge, and that
the Ghirlanda–Guerra identities for monomials and `x ^ p` hold asymptotically. Then `Λ i` converges
weakly, and the limit satisfies the identities. -/
theorem exists_tendsto_isGhirlandaGuerraOverlapLaw {ι : Type*} {l : Filter ι} [l.NeBot]
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ᶠ i in l, ∀ᵐ R ∂(Λ i).toMeasure, (Matrix.of R).PosSemidef ∧ ∀ k, R k k = 1)
    (he : ∀ᶠ i in l, ∀ e : ℕ → ℕ, Function.Injective e →
      (Λ i).toMeasure.map (fun R k k' => R (e k) (e k')) = (Λ i).toMeasure) {T : Set ℕ}
    (hT : Dense (Submodule.span ℝ monomials[T] : Set C(Icc (-1 : ℝ) 1, ℝ))) {M : ℕ → ℝ}
    (hM : ∀ p ∈ T, p ≠ 0 → Tendsto (fun i => ∫ R, R 0 1 ^ p ∂(Λ i).toMeasure) l (𝓝 (M p)))
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ), ∀ p ∈ T, p ≠ 0 →
      Tendsto (fun i => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂(Λ i).toMeasure -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(Λ i).toMeasure) * (∫ R, R 0 1 ^ p ∂(Λ i).toMeasure) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂(Λ i).toMeasure))
              l (𝓝 0)) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 Γ ∧ Tendsto Λ l (𝓝 Γ) ∧
      ∀ p ∈ T, p ≠ 0 → ∫ R, R 0 1 ^ p ∂Γ.toMeasure = M p := by
  have hK := Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {1})
    fun _ => isCompact_singleton
  have hbd : ∀ {R : ℕ → ℕ → ℝ}, ((Matrix.of R).PosSemidef ∧ ∀ k, R k k = 1) →
      ∀ k k', |R k k'| ≤ 1 := fun hR k k' => by
    simpa using hR.1.norm_le_one_of_apply_self_eq_one (hR.2 k) (hR.2 k')
  -- every limit along an ultrafilter is a law with the identities and the given moments
  have key : ∀ U : Ultrafilter ι, ↑U ≤ l → ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 Γ ∧ Tendsto Λ U (𝓝 Γ) ∧
        ∀ p ∈ T, p ≠ 0 → ∫ R, R 0 1 ^ p ∂Γ.toMeasure = M p := fun U hU => by
    obtain ⟨Γ, ⟨hΓK, hΓe⟩, hlim⟩ := (isCompact_setOf_exchangeable_arrays hK).ultrafilter_le_nhds'
      (U.map Λ) (hU (by
        filter_upwards [hΛ, he] with i h1 h2
        exact ⟨h1, fun e he' => ProbabilityMeasure.toMeasure_injective (h2 e he')⟩))
    have hlim' : Tendsto Λ U (𝓝 Γ) := hlim
    have hb : ∀ᶠ i in (U : Filter ι), ∀ k k', k ≠ k' → ∀ᵐ R ∂(Λ i).toMeasure, |R k k'| ≤ 1 :=
      (hΛ.filter_mono hU).mono fun i hi k k' _ => hi.mono fun R hR => hbd hR k k'
    refine ⟨Γ, ⟨ghirlandaGuerra_of_dense_span_pow
      (fun k k' _ => hΓK.mono fun R hR => hbd hR k k') hT fun n j m p hp hp0 =>
        integral_prod_pow_mul_pow_eq_of_tendsto hlim' hb j m p ((h n j m p hp hp0).mono_left hU),
        fun e _ => congrArg ProbabilityMeasure.toMeasure
          (hΓe e e.injective), hΓK.mono fun _ hR => hR.1, hΓK.mono fun _ hR => hR.2⟩, hlim',
      fun p hp hp0 => tendsto_nhds_unique (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hlim'
        (g := fun R : ℕ → ℕ → ℝ => R 0 1 ^ p) (K := 1) (by fun_prop) ?_).2
          ((hM p hp hp0).mono_left hU)⟩
    exact hb.mono fun i hi => (hi 0 1 zero_ne_one).mono fun R hR => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hR
  obtain ⟨Γ, hΓ, -, hΓM⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨Γ, hΓ, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_, hΓM⟩
  obtain ⟨Γ', hΓ', hlim, hΓM'⟩ := key U hU
  rwa [ProbabilityMeasure.toMeasure_injective (hΓ.eq_of_integral_pow_eq hΓ' hT fun p hp hp0 =>
    (hΓM p hp hp0).trans (hΓM' p hp hp0).symm)]

end ProbabilityTheory
