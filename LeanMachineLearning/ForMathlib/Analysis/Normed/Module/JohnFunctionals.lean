/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid.Basic

/-!
# John's theorem in terms of functionals

A finite-dimensional normed space of dimension `d` has functionals `φ i` of norm at most one and
positive weights `c i` with the sum `d` such that `‖x‖² ≤ ∑ i, c i |φ i x|²` for every `x`. The
functionals are the contact functionals of an ellipsoid of maximal volume in the unit ball, and the
inequality is John's decomposition of the identity.

The reverse inequality `∑ i, c i |φ i x|² ≤ d ‖x‖²` is clear, so that the norm is equivalent to a
Hilbert norm up to the factor `√d`.

## Main results

* `ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_sum_eq_finrank_and_norm_sq_le_sum`: the
  functionals of a given ellipsoid of maximal volume.
* `exists_sum_eq_finrank_and_norm_sq_le_sum`: the statement for a normed space.
-/

public section

open Module
open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]

/-- John's decomposition of the identity, in terms of the contact functionals. -/
theorem ContinuousLinearEquiv.IsMaxVolumeEllipsoid.exists_sum_eq_finrank_and_norm_sq_le_sum
    {T : E ≃L[𝕜] F} (hT : T.IsMaxVolumeEllipsoid) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (φ : Fin m → StrongDual 𝕜 F), (∀ i, 0 < c i) ∧
      ∑ i, c i = finrank 𝕜 E ∧ (∀ i, ‖φ i‖ ≤ 1) ∧ ∀ x, ‖x‖ ^ 2 ≤ ∑ i, c i * ‖φ i x‖ ^ 2 := by
  obtain ⟨m, u, c, hu, hc, hsum, hid⟩ := hT.exists_sum_rankOne_eq_id
  refine ⟨m, c, fun i ↦ (innerSL 𝕜 (u i)).comp (T.symm : F →L[𝕜] E), hc, hsum,
    fun i ↦ hT.norm_innerSL_comp_symm_le_one (hu i).1 (hu i).2, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := T.surjective x
  have h1 : ‖T y‖ ≤ ‖y‖ := by
    simpa using (T : E →L[𝕜] F).le_of_opNorm_le hT.norm_le_one y
  have h2 := congr(RCLike.re ⟪y, $hid y⟫_𝕜)
  simp only [_root_.sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.id_apply, inner_sum, inner_smul_right, map_sum, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_conj_symm y (u i), RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simp

variable (𝕜 F) in
omit [FiniteDimensional 𝕜 E] in
/-- **John's theorem in terms of functionals.** -/
theorem exists_sum_eq_finrank_and_norm_sq_le_sum [FiniteDimensional 𝕜 F] :
    ∃ (m : ℕ) (c : Fin m → ℝ) (φ : Fin m → StrongDual 𝕜 F), (∀ i, 0 < c i) ∧
      ∑ i, c i = finrank 𝕜 F ∧ (∀ i, ‖φ i‖ ≤ 1) ∧ ∀ x, ‖x‖ ^ 2 ≤ ∑ i, c i * ‖φ i x‖ ^ 2 := by
  have h : finrank 𝕜 (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) = finrank 𝕜 F :=
    finrank_euclideanSpace_fin
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := 𝕜) h
  rw [← h]
  exact hT.exists_sum_eq_finrank_and_norm_sq_le_sum
