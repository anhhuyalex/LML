/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import LeanMachineLearning.ForMathlib.Analysis.Semigroups.DissipativeDecay
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Semigroups.Restrict
public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Contraction semigroups with a subspace of fixed vectors

A contraction `T` of a Hilbert space and its adjoint have the same fixed vectors, so `⟪k, T x⟫ =
⟪k, x⟫` whenever `T k = k`. So if a contraction semigroup `S` fixes every vector of a subspace `K`,
then it maps `Kᗮ` into itself, and it commutes with the orthogonal projections onto `K` and `Kᗮ`.
The distance from `S t x` to its projection onto `K` decays exponentially if and only if the
generator satisfies a Poincaré inequality on `Kᗮ`.

For the semigroup of a Markov process on `L²(μ)`, with `μ` stationary, `K` is the space of constant
functions and `Kᗮ` is the space of functions with mean zero.

## Main results

* `ContinuousLinearMap.inner_apply_eq_inner_of_apply_eq_self`: fixed vectors of a contraction.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.starProjection_orthogonal_apply`: the semigroup
  commutes with the projection onto `Kᗮ`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_starProjection_orthogonal_le_exp_iff`: the
  Poincaré inequality is equivalent to exponential decay.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 2.18,
  `1 ⇔ 2`.
-/

public section

open Real
open scoped NNReal InnerProductSpace

/-- If a contraction `T` of a Hilbert space fixes `k`, then so does its adjoint:
`⟪k, T x⟫ = ⟪k, x⟫` for every `x`. -/
theorem ContinuousLinearMap.inner_apply_eq_inner_of_apply_eq_self {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : ‖T‖ ≤ 1) {k : E} (hk : T k = k) (x : E) : ⟪k, T x⟫_𝕜 = ⟪k, x⟫_𝕜 := by
  have hadj : adjoint T k = k := by
    have h1 : ‖adjoint T k‖ ≤ ‖k‖ := by
      refine (adjoint T).le_of_opNorm_le (c := 1) ?_ k |>.trans_eq (one_mul _)
      rwa [LinearIsometryEquiv.norm_map]
    have h2 : RCLike.re ⟪adjoint T k, k⟫_𝕜 = ‖k‖ ^ 2 := by
      rw [adjoint_inner_left, hk, inner_self_eq_norm_sq]
    have h3 := norm_sub_sq (𝕜 := 𝕜) (adjoint T k) k
    rw [h2] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm ?_ (sq_nonneg _))))
    linarith only [h3, h4]
  rw [← adjoint_inner_left, hadj]

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {K : Submodule ℝ X}

/-- A contraction semigroup that fixes the vectors of `K` maps `Kᗮ` into itself. -/
theorem apply_mem_orthogonal (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1) (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x = x)
    (t : ℝ≥0) (x : X) (hx : x ∈ Kᗮ) : S t x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro k hk
  rw [ContinuousLinearMap.inner_apply_eq_inner_of_apply_eq_self (h t) (hK t k hk), hx k hk]

variable [K.HasOrthogonalProjection]

/-- A contraction semigroup that fixes the vectors of `K` commutes with the orthogonal projection
onto `Kᗮ`. -/
theorem starProjection_orthogonal_apply (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x = x) (t : ℝ≥0) (x : X) :
    Kᗮ.starProjection (S t x) = S t (Kᗮ.starProjection x) := by
  have hP := hK t _ (K.starProjection_apply_mem x)
  have hsum : S t x = S t (Kᗮ.starProjection x) + K.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, (S t).map_sub, hP, sub_add_cancel]
  exact Submodule.eq_starProjection_of_mem_orthogonal'
    (apply_mem_orthogonal h hK t _ (Kᗮ.starProjection_apply_mem x))
    (K.le_orthogonal_orthogonal (K.starProjection_apply_mem x)) hsum

omit [CompleteSpace X] in
/-- The generator vanishes on the part of a vector in `K`. -/
private lemma mem_graph_starProjection_orthogonal (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x = x)
    (x : S.generator.domain) :
    (Kᗮ.starProjection (x : X), S.generator x) ∈ S.generator.graph := by
  have hx := S.mem_graph_generator_iff_tendsto.1 (S.generator.mem_graph x)
  refine S.mem_graph_generator_iff_tendsto.2 (hx.congr fun t => ?_)
  have hP := hK t.toNNReal _ (K.starProjection_apply_mem x)
  rw [S.realOperator_def, Submodule.starProjection_orthogonal_val, (S _).map_sub]
  rw [hP, sub_sub_sub_cancel_right]

/-- **Poincaré inequality and exponential decay.** Let `S` be a contraction semigroup on a real
Hilbert space, with generator `A`, that fixes the vectors of `K`, and let `P` be the orthogonal
projection onto `Kᗮ`. Then `‖P (S t x)‖ ≤ e^{-α t} ‖P x‖` for all `t` and `x` if and only if
`α ‖P x‖ ^ 2 ≤ -⟪A x, x⟫` on the domain of `A`. -/
theorem norm_starProjection_orthogonal_le_exp_iff (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1)
    (hK : ∀ t : ℝ≥0, ∀ x ∈ K, S t x = x) (α : ℝ) :
    (∀ (t : ℝ≥0) (x : X),
      ‖Kᗮ.starProjection (S t x)‖ ≤ exp (-α * t) * ‖Kᗮ.starProjection x‖) ↔
    ∀ x : S.generator.domain,
      α * ‖Kᗮ.starProjection (x : X)‖ ^ 2 ≤ -⟪S.generator x, (x : X)⟫_ℝ := by
  have hKo := apply_mem_orthogonal h hK
  have hdecay : (∀ (t : ℝ≥0) (x : X),
      ‖Kᗮ.starProjection (S t x)‖ ≤ exp (-α * t) * ‖Kᗮ.starProjection x‖) ↔
      ∀ t : ℝ≥0, ‖S.restrict hKo t‖ ≤ exp (-α * t) := by
    simp only [starProjection_orthogonal_apply h hK]
    refine forall_congr' fun t => ⟨fun H => ?_, fun H x => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (exp_nonneg _) fun z => ?_
      have := H z
      rwa [Submodule.starProjection_eq_self_iff.2 z.property, ← S.coe_restrict_apply hKo,
        Submodule.norm_coe, Submodule.norm_coe] at this
    · have := (S.restrict hKo t).le_of_opNorm_le H
        ⟨Kᗮ.starProjection x, Kᗮ.starProjection_apply_mem x⟩
      rwa [← Submodule.norm_coe, S.coe_restrict_apply hKo] at this
  rw [hdecay, norm_apply_le_exp_iff_inner_generator_le]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have hg := mem_graph_starProjection_orthogonal hK x
    have hPx := Kᗮ.starProjection_apply_mem (x : X)
    have hA := S.mem_of_mem_graph_generator hKo K.isClosed_orthogonal hg hPx
    have hr := (S.mem_graph_generator_restrict_iff hKo (x := ⟨_, hPx⟩) (y := ⟨_, hA⟩)).2 hg
    obtain ⟨z, hz, hAz⟩ := (LinearPMap.mem_graph_iff _).1 hr
    have := H z
    rw [hz, hAz, Submodule.coe_inner, ← Submodule.norm_coe] at this
    have hinner : ⟪S.generator x, (x : X)⟫_ℝ =
        ⟪S.generator x, Kᗮ.starProjection (x : X)⟫_ℝ := by
      rw [Submodule.starProjection_orthogonal_val, inner_sub_right,
        Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hA, sub_zero]
    rw [hinner]
    linarith only [this]
  · have hz := (S.mem_graph_generator_restrict_iff hKo).1 ((S.restrict hKo).generator.mem_graph z)
    obtain ⟨x, hx, hAx⟩ := (LinearPMap.mem_graph_iff _).1 hz
    have := H x
    rw [hx, hAx, Submodule.starProjection_eq_self_iff.2 (z : Kᗮ).property] at this
    rw [Submodule.coe_inner, ← Submodule.norm_coe]
    linarith only [this]

end TauCeti.Semigroups.StronglyContinuousSemigroup
