/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Powers of a weighted convolution matrix

A matrix `T s s' = D s * κ (s' - s)` over a finite abelian group describes a walk with steps
weighted by `κ` and positions weighted by `D`. The entries of its powers are sums over the steps.
This is the form of the transfer matrix of a lattice model written in the variables of its
high-temperature expansion.

## Main results

* `Matrix.pow_convolution_apply`: the entries of the powers as sums over the steps.
* `Matrix.pow_convolution_fiber_apply`: the same when `κ h` sums the weights of the configurations
  of one step which move by `h`.
* `Matrix.map_convolution_eq_single`: when a homomorphism sends `D` and `κ` to the indicator of `0`,
  it sends the matrix to the projector on `0`.
-/

public section

open Finset

namespace Matrix

variable {H R : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H] [CommSemiring R]

/-- The entries of the powers of a weighted convolution matrix, as sums over the steps of the walk:
the `t`-th position is `s` plus the first `t` steps. -/
theorem pow_convolution_apply (D κ : H → R) (N : ℕ) (s s' : H) :
    (of (fun a b ↦ D a * κ (b - a)) ^ N) s s' =
      ∑ h : Fin N → H with s + ∑ t, h t = s',
        ∏ t, D (s + ∑ u with u < t, h u) * κ (h t) := by
  induction N generalizing s with
  | zero =>
    rcases eq_or_ne s s' with rfl | hs
    · simp [filter_singleton]
    · simp [hs, filter_singleton]
  | succ N ih =>
    rw [pow_succ']
    change ∑ m, D s * κ (m - s) * (of (fun a b ↦ D a * κ (b - a)) ^ N) m s' = _
    rw [sum_filter, ← (Fin.consEquiv fun _ : Fin (N + 1) ↦ H).sum_comp,
      Fintype.sum_prod_type,
      ← Equiv.sum_comp (Equiv.addLeft s) fun m ↦
        D s * κ (m - s) * (of (fun a b ↦ D a * κ (b - a)) ^ N) m s']
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Equiv.coe_addLeft, add_sub_cancel_left, ih, mul_sum, sum_filter]
    refine sum_congr rfl fun h _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := N), Fin.cons_zero, Fin.cons_succ,
      Fin.prod_univ_succ, ← add_assoc]
    refine if_congr Iff.rfl ?_ rfl
    have h0 : ({u | u < (0 : Fin (N + 1))} : Finset (Fin (N + 1))) = ∅ := by simp
    rw [h0, sum_empty, add_zero]
    refine congrArg _ (prod_congr rfl fun t _ ↦ ?_)
    rw [sum_filter, sum_filter, Fin.sum_univ_succ]
    simp [add_assoc]

/-- The powers of a convolution matrix whose step weights `κ h` sum over the configurations `a`
of one step moving by `δ a = h`: the sum runs over the configurations of all the steps. -/
theorem pow_convolution_fiber_apply {α : Type*} [Fintype α] (D : H → R) (δ : α → H) (ω : α → R)
    (N : ℕ) (s s' : H) :
    (of (fun x y ↦ D x * ∑ a with δ a = y - x, ω a) ^ N) s s' =
      ∑ A : Fin N → α with s + ∑ t, δ (A t) = s',
        ∏ t, D (s + ∑ u with u < t, δ (A u)) * ω (A t) := by
  rw [pow_convolution_apply D fun h ↦ ∑ a with δ a = h, ω a]
  have hexp (h : Fin N → H) : (∏ t, ∑ a with δ a = h t, ω a) =
      ∑ A : Fin N → α with (fun t ↦ δ (A t)) = h, ∏ t, ω (A t) := by
    rw [prod_univ_sum]
    refine sum_congr (Finset.ext fun A ↦ ?_) fun _ _ ↦ rfl
    simp [funext_iff]
  simp only [prod_mul_distrib]
  simp only [hexp, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun A : Fin N → α ↦ fun t ↦ δ (A t))
    (t := {h : Fin N → H | s + ∑ t, h t = s'}) (fun A hA ↦ by simpa using hA)]
  refine sum_congr rfl fun h hh ↦ sum_congr (Finset.ext fun A ↦ ?_) fun A hA ↦ ?_
  · simp only [mem_filter, mem_univ, true_and, iff_and_self]
    rintro rfl
    simpa using hh
  · rw [mem_filter] at hA
    simp only [← hA.2]

omit [Fintype H] in
/-- A homomorphism which sends the position weights and the step weights to the indicator of `0`
sends the convolution matrix to the projector on `0`. -/
theorem map_convolution_eq_single {S : Type*} [CommSemiring S] (f : R →+* S) {D κ : H → R}
    (hD : ∀ s, f (D s) = if s = 0 then 1 else 0) (hκ : ∀ h, f (κ h) = if h = 0 then 1 else 0) :
    (of fun a b ↦ D a * κ (b - a)).map f = single 0 0 1 := by
  ext a b
  rw [map_apply, of_apply, map_mul, hD, hκ]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [single_apply, eq_comm]
  · simp [ha, single_apply_of_row_ne ha.symm]

end Matrix
