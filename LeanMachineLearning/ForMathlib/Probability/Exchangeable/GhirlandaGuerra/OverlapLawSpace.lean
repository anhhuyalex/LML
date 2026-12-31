/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.WeakLimit
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import Mathlib.Analysis.Matrix.MeasurableSpace
import TauCeti.Algebra.GroupAction.FiniteSupportPerm

/-!
# The space of the laws of overlap arrays with the Ghirlanda–Guerra identities

Let `𝒢` be the set of the laws of exchangeable positive semidefinite arrays with constant diagonal
`q` that satisfy the Ghirlanda–Guerra identities. The set `𝒢` is compact for the weak topology, and
by Theorem 2.13 the law of the entry `R 0 1` determines the law of the array. So the map from `𝒢` to
the laws on the line that sends the law of `R` to the law of `R 0 1` is a homeomorphism onto a
closed set. This contains the uniqueness theorem (Theorem 2.13), the continuity statement of
Theorem 2.17, and Remark 2.1. The file `OverlapLawExistence.lean` about the Ruelle cascades shows
that the image consists of all laws on `[0, q]`.

## Main declarations

* `ProbabilityTheory.IsGhirlandaGuerraOverlapLaw`: the laws in `𝒢`.
* `ProbabilityTheory.GhirlandaGuerra.isGhirlandaGuerraOverlapLaw_of_tendsto`: a weak limit of laws
  of exchangeable Gram arrays is in `𝒢` if it satisfies the identities.
* `ProbabilityTheory.GhirlandaGuerra.isGhirlandaGuerraOverlapLaw_map`: the law of `κ(R)` is in `𝒢`
  for an array `R` with entries in any measurable space, if `κ(R)` is almost surely positive
  semidefinite with constant diagonal.
* `ProbabilityTheory.IsGhirlandaGuerraOverlapLaw.map`: the law of `θ(R)` is in the corresponding set
  if `θ(R)` is almost surely positive semidefinite.
* `ProbabilityTheory.isCompact_setOf_isGhirlandaGuerraOverlapLaw`: the set `𝒢` is compact.
* `ProbabilityTheory.isClosedEmbedding_map_apply_zero_one`: the closed embedding.
* `ProbabilityTheory.exists_tendsto_of_tendsto_map_apply_zero_one`: Remark 2.1.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, Theorem 2.17 and
  Remark 2.1.
-/

@[expose] public section

open MeasureTheory Set Function Filter Topology

namespace ProbabilityTheory

/-- **All entries off the diagonal have the same law** in an array whose law is invariant under the
permutations that move finitely many indices. -/
theorem map_apply_apply_eq_of_forall_perm {E : Type*} [MeasurableSpace E]
    {μ : Measure (ℕ → ℕ → E)} (hμ : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      μ.map (fun R l l' => R (e l) (e l')) = μ) {k k' : ℕ} (hk : k ≠ k') :
    μ.map (fun R => R k k') = μ.map fun R => R 0 1 := by
  obtain ⟨e, he, h⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq
    ⟨![0, 1], by simp [Function.Injective, Fin.forall_fin_two]⟩
    ⟨![k, k'], by simp [Function.Injective, Fin.forall_fin_two, hk, hk.symm]⟩
  have h0 : e 0 = k := h 0
  have h1 : e 1 = k' := h 1
  conv_rhs => rw [← hμ e he]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [comp_def, h0, h1]

/-- **Laws of overlap arrays with the Ghirlanda–Guerra identities.**  The array is invariant in law
under permutations of finitely many indices, it is almost surely positive semidefinite, and its
diagonal entries are equal to the constant `q`. -/
structure IsGhirlandaGuerraOverlapLaw (q : ℝ) (μ : Measure (ℕ → ℕ → ℝ)) : Prop where
  ghirlandaGuerra : GhirlandaGuerra μ
  map_perm : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ
  ae_posSemidef : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef
  ae_diag_eq : ∀ᵐ R ∂μ, ∀ l, R l l = q

/-- **Limits of laws of Gram arrays.** Let the laws `Λ i` of exchangeable positive semidefinite
arrays with the diagonal `q` converge weakly. If the limit satisfies the Ghirlanda–Guerra
identities, then it is the law of an overlap array with these identities: the other properties pass
to the limit, because they define a compact set of laws. -/
theorem GhirlandaGuerra.isGhirlandaGuerraOverlapLaw_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (h : GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ))) (hlim : Tendsto Λ l (𝓝 Λ')) {q : ℝ}
    (hΛ : ∀ᶠ i in l,
      (∀ᵐ R ∂(Λ i : Measure (ℕ → ℕ → ℝ)), (Matrix.of R).PosSemidef ∧ ∀ k, R k k = q) ∧
      ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
        (Λ i : Measure (ℕ → ℕ → ℝ)).map (fun R k k' => R (e k) (e k')) = Λ i) :
    IsGhirlandaGuerraOverlapLaw q (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨h1, h2⟩ := exchangeable_array_of_tendsto (Matrix.isCompact_setOf_posSemidef_diag_mem
    (𝕜 := ℝ) (B := fun _ : ℕ => {q}) fun _ => isCompact_singleton) hlim hΛ
  exact ⟨h, fun e _ => h2 e e.injective, h1.mono fun _ hR => hR.1, h1.mono fun _ hR => hR.2⟩

/-- **A real function of the entries.** Let an array with entries in any measurable space satisfy
the Ghirlanda–Guerra identities, and let its law be invariant under the permutations of finitely
many indices. If the array `κ (R k k')` is almost surely positive semidefinite with the constant
diagonal `q`, then its law is the law of an overlap array with the Ghirlanda–Guerra identities. -/
theorem GhirlandaGuerra.isGhirlandaGuerraOverlapLaw_map {E : Type*} [MeasurableSpace E]
    {μ : Measure (ℕ → ℕ → E)} [SFinite μ] (h : GhirlandaGuerra μ)
    (hperm : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    {κ : E → ℝ} (hκ : Measurable κ) {q : ℝ}
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of fun k k' => κ (R k k')).PosSemidef)
    (hdiag : ∀ᵐ R ∂μ, ∀ k, κ (R k k) = q) :
    IsGhirlandaGuerraOverlapLaw q (μ.map fun R k k' => κ (R k k')) := by
  have hm : Measurable fun (R : ℕ → ℕ → E) k k' => κ (R k k') := by fun_prop
  refine ⟨h.map hκ, fun e he => ?_, ?_, ?_⟩
  · conv_rhs => rw [← hperm e he]
    rw [Measure.map_map (by fun_prop) hm, Measure.map_map hm (by fun_prop)]
    rfl
  · exact (ae_map_iff hm.aemeasurable
      (isClosed_setOfPred_posSemidef (n := ℕ) (R := ℝ)).measurableSet).2 hpsd
  · exact (ae_map_iff hm.aemeasurable (measurableSet_setOfPred.2 (by fun_prop))).2 hdiag

namespace IsGhirlandaGuerraOverlapLaw

variable {q : ℝ} {μ ν : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The overlaps are almost surely in `[0, q]` (Theorem 2.16). -/
theorem ae_apply_zero_one_mem_Icc (h : IsGhirlandaGuerraOverlapLaw q μ) :
    ∀ᵐ R ∂μ, R 0 1 ∈ Icc 0 q :=
  h.ghirlandaGuerra.ae_mem_Icc_of_exchangeable h.map_perm h.ae_posSemidef
    (h.ae_diag_eq.mono fun _ hR => (hR 0).le)

/-- The overlaps are almost surely ultrametric (Theorem 2.14). -/
theorem ae_min_le (h : IsGhirlandaGuerraOverlapLaw q μ) : ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃,
    l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂ :=
  h.ghirlandaGuerra.ae_min_le_of_exchangeable h.map_perm h.ae_posSemidef
    (h.ae_diag_eq.mono fun _ hR => (hR 0).le)

/-- The law of one overlap determines the law of the array (Theorem 2.13). -/
theorem eq_of_map_apply_zero_one_eq (hμ : IsGhirlandaGuerraOverlapLaw q μ)
    (hν : IsGhirlandaGuerraOverlapLaw q ν)
    (h01 : μ.map (fun R => R 0 1) = ν.map fun R => R 0 1) : μ = ν :=
  hμ.ghirlandaGuerra.eq_of_exchangeable hν.ghirlandaGuerra hμ.map_perm hν.map_perm
    hμ.ae_posSemidef hν.ae_posSemidef hμ.ae_diag_eq hν.ae_diag_eq h01

/-- All overlaps of different replicas are almost surely in `[0, q]`. -/
theorem ae_forall_apply_mem_Icc (h : IsGhirlandaGuerraOverlapLaw q μ) :
    ∀ᵐ R ∂μ, ∀ k k', k ≠ k' → R k k' ∈ Icc 0 q := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun k' => eventually_imp_distrib_left.2 fun hk => ?_
  have h1 : ∀ᵐ x ∂μ.map fun R => R 0 1, x ∈ Icc 0 q :=
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Icc).2
      h.ae_apply_zero_one_mem_Icc
  rw [← map_apply_apply_eq_of_forall_perm h.map_perm hk] at h1
  exact (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Icc).1 h1

/-- **A function of the overlaps.** If the array `θ (R k k')` is almost surely positive
semidefinite, then its law is again the law of an overlap array with the Ghirlanda–Guerra
identities. -/
theorem map (h : IsGhirlandaGuerraOverlapLaw q μ) {θ : ℝ → ℝ} (hθ : Measurable θ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of fun k k' => θ (R k k')).PosSemidef) :
    IsGhirlandaGuerraOverlapLaw (θ q) (μ.map fun R k k' => θ (R k k')) :=
  h.ghirlandaGuerra.isGhirlandaGuerraOverlapLaw_map h.map_perm hθ hpsd
    (h.ae_diag_eq.mono fun _ hR k => congrArg θ (hR k))

end IsGhirlandaGuerraOverlapLaw

/-- The laws of overlap arrays with the Ghirlanda–Guerra identities and diagonal `q` form a compact
set for the weak topology. -/
theorem isCompact_setOf_isGhirlandaGuerraOverlapLaw (q : ℝ) :
    IsCompact {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) | IsGhirlandaGuerraOverlapLaw q Γ} := by
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  refine IsSeqCompact.isCompact fun Γ hΓ => ?_
  obtain ⟨φ, ν, hφ, hlim, hK, he⟩ := exists_tendsto_exchangeable_arrays
      (K := {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l ∈ ({q} : Set ℝ)})
      (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {q}) fun _ =>
        isCompact_singleton) Γ (fun n => (hΓ n).ae_posSemidef.and (hΓ n).ae_diag_eq)
      fun n => (hΓ n).map_perm
  exact ⟨ν, ⟨.of_tendsto (fun n => (hΓ (φ n)).ghirlandaGuerra) hlim, fun e _ => he e e.injective,
    hK.mono fun R hR => hR.1, hK.mono fun R hR => hR.2⟩, φ, hφ, hlim⟩

/-- **The law of one overlap parametrizes the laws of the arrays continuously.**  The map that sends
the law of the array to the law of `R 0 1` is a homeomorphism onto a closed set of laws. It is
injective by Theorem 2.13 and continuous on a compact set. -/
theorem isClosedEmbedding_map_apply_zero_one (q : ℝ) :
    IsClosedEmbedding fun Γ : {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) //
      IsGhirlandaGuerraOverlapLaw q Γ} => Γ.val.map fun R => R 0 1 := by
  have := isCompact_iff_compactSpace.1 (isCompact_setOf_isGhirlandaGuerraOverlapLaw q)
  refine Continuous.isClosedEmbedding ((ProbabilityMeasure.continuous_map
    (f := fun R : ℕ → ℕ → ℝ => R 0 1) (by fun_prop)).comp continuous_subtypeVal) fun Γ Γ' h => ?_
  exact Subtype.ext (ProbabilityMeasure.toMeasure_injective
    (Γ.property.eq_of_map_apply_zero_one_eq Γ'.property (congrArg ProbabilityMeasure.toMeasure h)))

/-- For Ghirlanda–Guerra overlap laws with a fixed diagonal, weak convergence of (R_{01})
to the marginal of a given law implies weak convergence to that law. -/
theorem tendsto_of_tendsto_map_apply_zero_one {ι : Type*} {l : Filter ι} {q : ℝ}
    {Γ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : ∀ i, IsGhirlandaGuerraOverlapLaw q (Γ i)) (hΓ' : IsGhirlandaGuerraOverlapLaw q Γ')
    (h : Tendsto (fun i => (Γ i).map fun R => R 0 1) l (𝓝 (Γ'.map fun R => R 0 1))) :
    Tendsto Γ l (𝓝 Γ') := by
  have hlim : Tendsto (fun i => (⟨Γ i, hΓ i⟩ : {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) //
      IsGhirlandaGuerraOverlapLaw q Γ})) l (𝓝 ⟨Γ', hΓ'⟩) :=
    (isClosedEmbedding_map_apply_zero_one q).isInducing.tendsto_nhds_iff.2 h
  exact (continuous_subtypeVal.tendsto ⟨Γ', hΓ'⟩).comp hlim

/-- **Convergence of the array from convergence of one overlap** (Panchenko, Remark 2.1).  If the
laws of `R 0 1` converge weakly, then the laws of the arrays converge weakly, and the limit is again
the law of an overlap array with the Ghirlanda–Guerra identities. -/
theorem exists_tendsto_of_tendsto_map_apply_zero_one {ι : Type*} {l : Filter ι} [l.NeBot] {q : ℝ}
    {Γ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : ∀ i, IsGhirlandaGuerraOverlapLaw q (Γ i))
    {ζ : ProbabilityMeasure ℝ} (hζ : Tendsto (fun i => (Γ i).map fun R => R 0 1) l (𝓝 ζ)) :
    ∃ Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw q Γ' ∧
      Tendsto Γ l (𝓝 Γ') ∧ Γ'.map (fun R => R 0 1) = ζ := by
  have h := isClosedEmbedding_map_apply_zero_one q
  obtain ⟨Γ', rfl⟩ := h.isClosed_range.mem_of_tendsto hζ
    (.of_forall fun i => ⟨⟨Γ i, hΓ i⟩, rfl⟩)
  have hlim : Tendsto (fun i => (⟨Γ i, hΓ i⟩ : {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) //
    IsGhirlandaGuerraOverlapLaw q Γ})) l (𝓝 Γ') := h.isInducing.tendsto_nhds_iff.2 hζ
  exact ⟨Γ', Γ'.property, (continuous_subtypeVal.tendsto Γ').comp hlim, rfl⟩

end ProbabilityTheory
