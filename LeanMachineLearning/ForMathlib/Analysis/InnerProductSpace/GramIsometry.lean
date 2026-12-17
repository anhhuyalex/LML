/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.DenseRangeCodRestrict
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Families with the same Gram matrix are related by a linear isometry

If `h : ι → H` and `x : ι → H'` have the same Gram matrix, then `h i ↦ x i` extends to a linear
isometry on the closed span of the `h i`, and, after adding to the target a copy of `H` that
receives the orthogonal complement, to a linear isometry of the whole space `H` into
`WithLp 2 (H × H')`.  (Without the extra copy of `H` an isometry `H → H'` need not exist, because
the orthogonal complement of the span of the `h i` may be larger than that of the span of the
`x i`.)

## Main declarations

* `norm_sum_smul_sq`: the squared norm of a finite linear combination in terms of the Gram matrix.
* `exists_linearIsometry_of_inner_eq`: the isometry `U : H →ₗᵢ[𝕜] WithLp 2 (H × H')` with
  `U (h i) = (0, x i)`.
-/

@[expose] public section

open Set Submodule Topology
open scoped InnerProductSpace

variable {𝕜 ι H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- The squared norm of a finite linear combination in terms of the Gram matrix of the family. -/
theorem norm_sum_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪v i, v j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- The norm of a finite linear combination only depends on the Gram matrix of the family. -/
private lemma norm_linearCombination_eq {h : ι → H} {x : ι → H'}
    (hxh : ∀ i j, ⟪x i, x j⟫_𝕜 = ⟪h i, h j⟫_𝕜) (c : ι →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 x c‖ = ‖Finsupp.linearCombination 𝕜 h c‖ := by
  have hi : ⟪Finsupp.linearCombination 𝕜 x c, Finsupp.linearCombination 𝕜 x c⟫_𝕜 =
      ⟪Finsupp.linearCombination 𝕜 h c, Finsupp.linearCombination 𝕜 h c⟫_𝕜 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, hxh]
  simp only [@norm_eq_sqrt_re_inner 𝕜, hi]

/-- **Equal Gram matrices give an isometry on the closed span.**  If `x i` and `h i` have the same
inner products, there is a linear isometry from the closure of `span (range h)` to `H'` taking
`h i` to `x i`. -/
private lemma exists_linearIsometry_closure_span [CompleteSpace H'] {h : ι → H} {x : ι → H'}
    (hxh : ∀ i j, ⟪x i, x j⟫_𝕜 = ⟪h i, h j⟫_𝕜) :
    ∃ V : (span 𝕜 (range h)).topologicalClosure →ₗᵢ[𝕜] H',
      ∀ i, V ⟨h i, subset_closure (subset_span ⟨i, rfl⟩)⟩ = x i := by
  set S := (span 𝕜 (range h)).topologicalClosure
  set e : (ι →₀ 𝕜) →ₗ[𝕜] S := (Finsupp.linearCombination 𝕜 h).codRestrict S fun c =>
    (span 𝕜 (range h)).le_topologicalClosure (by
      rw [← Finsupp.range_linearCombination]; exact LinearMap.mem_range_self _ c) with he
  have hdense : DenseRange e :=
    denseRange_codRestrict_of_subset_closure (f := Finsupp.linearCombination 𝕜 h) _
      (by rw [← LinearMap.coe_range, Finsupp.range_linearCombination]; exact subset_rfl)
  have hnorm : ∀ c, ‖Finsupp.linearCombination 𝕜 x c‖ = ‖e c‖ := fun c => by
    rw [norm_linearCombination_eq hxh]; rfl
  refine ⟨(Finsupp.linearCombination 𝕜 x).extendOfIsometry hdense hnorm, fun i => ?_⟩
  have hei : e (Finsupp.single i 1) = ⟨h i, subset_closure (subset_span ⟨i, rfl⟩)⟩ :=
    Subtype.ext (by simp [he])
  have := (Finsupp.linearCombination 𝕜 x).extendOfIsometry_eq hdense hnorm (Finsupp.single i 1)
  rw [hei] at this
  simpa using this

/-- **Equal Gram matrices give a linear isometry of the whole space.**  If `h : ι → H` and
`x : ι → H'` have the same inner products, there is a linear isometry
`U : H → WithLp 2 (H × H')` with `U (h i) = (0, x i)`: on the closed span of the `h i` it is the
isometry of `exists_linearIsometry_closure_span` into the second factor, and on the orthogonal
complement it is the identity into the first factor. -/
theorem exists_linearIsometry_of_inner_eq [CompleteSpace H] [CompleteSpace H'] {h : ι → H}
    {x : ι → H'} (hxh : ∀ i j, ⟪x i, x j⟫_𝕜 = ⟪h i, h j⟫_𝕜) :
    ∃ U : H →ₗᵢ[𝕜] WithLp 2 (H × H'), ∀ i, U (h i) = WithLp.toLp 2 ((0 : H), x i) := by
  set S := (span 𝕜 (range h)).topologicalClosure
  obtain ⟨V, hV⟩ : ∃ V : S →ₗᵢ[𝕜] H', ∀ i, V ⟨h i, subset_closure (subset_span ⟨i, rfl⟩)⟩ = x i :=
    exists_linearIsometry_closure_span hxh
  have : CompleteSpace S := (isClosed_topologicalClosure _).completeSpace_coe
  let T : H →ₗ[𝕜] WithLp 2 (H × H') := (WithLp.linearEquiv 2 𝕜 (H × H')).symm.toLinearMap ∘ₗ
    ((Sᗮ.starProjection : H →L[𝕜] H).toLinearMap.prod
      (V.toLinearMap ∘ₗ (S.orthogonalProjectionOnto : H →L[𝕜] S).toLinearMap))
  refine ⟨⟨T, fun v => ?_⟩, fun i => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      S.norm_sq_eq_add_norm_sq_starProjection v]
    simp [T, add_comm]
  · have hi : h i ∈ S := subset_closure (subset_span ⟨i, rfl⟩)
    have h0 : Sᗮ.starProjection (h i) = 0 := starProjection_orthogonal_apply_eq_zero hi
    have h1 : S.orthogonalProjectionOnto (h i) = ⟨h i, hi⟩ :=
      orthogonalProjectionOnto_mem_subspace_eq_self ⟨h i, hi⟩
    simpa [T, h0, h1] using hV i
