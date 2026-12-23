/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unit dual certificates for infeasible systems of linear inequalities

If a compact convex set `K` does not meet a proper cone `C`, then a unit vector of the dual cone of
`C` is negative on `K`. For the nonnegative orthant this gives a certificate for the statement that
no point `y` of a ball satisfies the inequalities `b k ≤ (L y) k` for all `k`: a nonnegative unit
vector `u` with `⟪u, L y⟫ < ⟪u, b⟫` on the whole ball. The unit norm makes the certificate usable
for all right-hand sides near `b` at the same time.

## Main results

* `ProperCone.exists_norm_eq_one_forall_inner_neg`: the separation by a unit vector.
* `EuclideanSpace.exists_nonneg_norm_eq_one_forall_inner_lt`: the certificate for a compact convex
  set and the nonnegative orthant.
-/

@[expose] public section

open scoped RealInnerProductSpace

/-- **Separation by a unit vector.** If the nonempty compact convex set `K` is disjoint from the
proper cone `C`, then some unit vector of the inner dual cone of `C` has negative inner product with
every point of `K`. -/
theorem ProperCone.exists_norm_eq_one_forall_inner_neg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (C : ProperCone ℝ F) {K : Set F}
    (hKne : K.Nonempty) (hKc : Convex ℝ K) (hK : IsCompact K) (hKC : Disjoint K (C : Set F)) :
    ∃ u ∈ ProperCone.innerDual (C : Set F), ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪u, x⟫ < 0 := by
  obtain ⟨f, hf, hfK⟩ := C.hyperplane_separation hKc hK hKC
  set w := (InnerProductSpace.toDual ℝ F).symm f with hw
  have hwf (x : F) : ⟪w, x⟫ = f x := by simp [hw]
  have hw0 : w ≠ 0 := by
    obtain ⟨x, hx⟩ := hKne
    rintro h
    have h1 := hwf x
    rw [h, inner_zero_left] at h1
    exact (hfK x hx).ne h1.symm
  have hpos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
  refine ⟨‖w‖⁻¹ • w, fun x hx => ?_, by simp [norm_smul, hw0], fun x hx => ?_⟩
  · change 0 ≤ ⟪x, ‖w‖⁻¹ • w⟫
    rw [inner_smul_right, real_inner_comm, hwf]
    exact mul_nonneg hpos.le (hf x hx)
  · rw [real_inner_smul_left, hwf]
    exact mul_neg_of_pos_of_neg hpos (hfK x hx)

/-- **A unit certificate of infeasibility.** If no point `x` of the nonempty compact convex set `K`
satisfies `b k ≤ x k` for all `k`, then some nonnegative unit vector `u` satisfies
`⟪u, x⟫ < ⟪u, b⟫` for all `x ∈ K`. -/
theorem EuclideanSpace.exists_nonneg_norm_eq_one_forall_inner_lt {κ : Type*} [Fintype κ]
    {K : Set (EuclideanSpace ℝ κ)} (hKne : K.Nonempty) (hKc : Convex ℝ K) (hK : IsCompact K)
    (b : EuclideanSpace ℝ κ) (h : ¬∃ x ∈ K, ∀ k, b k ≤ x k) :
    ∃ u : EuclideanSpace ℝ κ, (∀ k, 0 ≤ u k) ∧ ‖u‖ = 1 ∧ ∀ x ∈ K, ⟪u, x⟫ < ⟪u, b⟫ := by
  classical
  let C : ProperCone ℝ (EuclideanSpace ℝ κ) :=
    ProperCone.innerDual (Set.range fun k => EuclideanSpace.single k (1 : ℝ))
  have hC (x : EuclideanSpace ℝ κ) : x ∈ C ↔ ∀ k, 0 ≤ x k := by
    simp [C, EuclideanSpace.inner_single_left]
  obtain ⟨u, hu, hu1, hlt⟩ := C.exists_norm_eq_one_forall_inner_neg (K := (· - b) '' K)
    (hKne.image _) (by simpa [sub_eq_add_neg, add_comm] using hKc.translate (-b))
    (hK.image (by fun_prop)) (Set.disjoint_left.2 fun x hx hxC => h (by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, fun k => by simpa using (hC _).1 hxC k⟩))
  refine ⟨u, fun k => ?_, hu1, fun x hx => ?_⟩
  · have := hu ((hC (EuclideanSpace.single k 1)).2 fun l => by
      by_cases hl : l = k <;> simp [hl])
    simpa [EuclideanSpace.inner_single_left] using this
  · have := hlt _ ⟨x, hx, rfl⟩
    rw [inner_sub_right] at this
    linarith
