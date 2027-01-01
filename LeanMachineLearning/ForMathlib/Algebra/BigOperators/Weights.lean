/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Algebra.BigOperators.Ring.Finset
public import TauCeti.Analysis.Normed.Module.Basic

/-!
# Weighted sums against a probability vector on a finite type

A probability vector `w : α → R` (`w ≥ 0`, `∑ w = 1`) on a finite type `α` defines the average
`∑ₐ wₐ fₐ`.  This file collects the elementary facts about such averages used for finite Gibbs
states: Jensen's inequality, the average of a constant or centred function, the square of an
average as a double sum over two independent replicas, and the triangle inequality.

The order-theoretic statements hold in any linearly ordered commutative ring `R`, the algebraic
identities in the weakest ring class their proofs need.

## Main declarations

* `Weights.sq_sum_mul_le_sum_mul_sq`: Jensen, `(∑ₐ wₐ fₐ)² ≤ ∑ₐ wₐ fₐ²`.
* `Weights.inv_card_le_sum_sq`: the sum of the squares of `n` weights is at least `1 / n`.
* `Weights.sum_mul_pos`: an average of positive numbers is positive.
* `Weights.sq_sum_mul_eq`: `(∑ₐ wₐ fₐ)² = ∑ₐ ∑ᵦ wₐ wᵦ fₐ fᵦ`.
* `Weights.sum_sum_mul_centered`: two replicas of a centred function average to zero.
* `Weights.sum_mul_mul_const`, `Weights.sum_mul_mul_const_left`: averaging over a replica the
  observable does not depend on changes nothing (`TauCeti.sum_mul_const_of_sum_eq_one` averages a
  constant).
* `Weights.abs_sum_mul_le`, `Weights.abs_sum_mul_le_sum_mul_abs`, `Weights.abs_sum_sum_mul_le`:
  absolute values of averages.
* `Weights.sum_mul_mul_le_of_sum_mul_eq_zero`: a covariance bound for a function of mean zero.
* `Weights.sum_smul_sub_avg`, `Weights.norm_normalized_weighted_sum_le`: module- and
  normed-space-valued versions.
-/

@[expose] public section

open Finset

namespace Weights

variable {α : Type*} [Fintype α]

section LinearOrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The sum of the squares of `n` numbers with the sum `1` is at least `1 / n`. -/
theorem inv_card_le_sum_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : α → K} (hw1 : ∑ a, w a = 1) : (Fintype.card α : K)⁻¹ ≤ ∑ a, w a ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
  rw [hw1, one_pow, card_univ] at h
  have hN : (0 : K) < Fintype.card α := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at h
    exact h.not_gt zero_lt_one
  exact (inv_le_iff_one_le_mul₀' hN).2 h

/-- A weighted average of positive numbers is positive: if `w ≥ 0` and `∑ w = 1` on a finite set
`t`, and `f > 0` on `t`, then `∑_{a ∈ t} wₐ fₐ > 0`. -/
theorem sum_mul_pos {κ : Type*} {t : Finset κ} {w f : κ → R} (hw : ∀ a ∈ t, 0 ≤ w a)
    (hw1 : ∑ a ∈ t, w a = 1) (hf : ∀ a ∈ t, 0 < f a) : 0 < ∑ a ∈ t, w a * f a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_lt_of_sum_lt (s := t) (f := fun _ => (0 : R)) (g := w)
    (by simp [hw1])
  exact Finset.sum_pos' (fun b hb => mul_nonneg (hw b hb) (hf b hb).le)
    ⟨a, ha, mul_pos h (hf a ha)⟩

/-- **Jensen for a (sub-)probability vector:** `(∑ₐ wₐ fₐ)² ≤ ∑ₐ wₐ fₐ²` when `w ≥ 0` and
`∑ w ≤ 1`, in any linearly ordered commutative ring. -/
theorem sq_sum_mul_le_sum_mul_sq {w f : α → R} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a ≤ 1) :
    (∑ a, w a * f a) ^ 2 ≤ ∑ a, w a * f a ^ 2 := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun a => w a * f a)
    (f := w) (g := fun a => w a * f a ^ 2) (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
  have h0 : 0 ≤ ∑ a, w a * f a ^ 2 := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
  exact this.trans (mul_le_of_le_one_left h0 hw1)

/-- **Jensen for two independent replicas:** `(∑ₐ ∑ᵦ wₐ wᵦ fₐᵦ)² ≤ ∑ₐ ∑ᵦ wₐ wᵦ fₐᵦ²`, in any
linearly ordered commutative ring. -/
theorem sq_sum_sum_mul_le {w : α → R} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a ≤ 1)
    (f : α → α → R) :
    (∑ a, ∑ b, w a * w b * f a b) ^ 2 ≤ ∑ a, ∑ b, w a * w b * f a b ^ 2 := by
  have hd : ∀ g : α → α → R, ∑ a, ∑ b, w a * w b * g a b = ∑ a, w a * ∑ b, w b * g a b :=
    fun g => by simp_rw [Finset.mul_sum, mul_assoc]
  rw [hd, hd]
  calc _ ≤ ∑ a, w a * (∑ b, w b * f a b) ^ 2 := sq_sum_mul_le_sum_mul_sq hw hw1
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (sq_sum_mul_le_sum_mul_sq hw hw1) (hw a)

end LinearOrderedCommRing

/-- Averaging a function of one replica over a second, independent replica changes nothing:
`∑ᵦ u wᵦ c = u c` (in any non-associative semiring). -/
theorem sum_mul_mul_const {R : Type*} [NonAssocSemiring R] {w : α → R} (hw1 : ∑ a, w a = 1)
    (u c : R) : ∑ y, u * w y * c = u * c := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, hw1, mul_one]

/-- Averaging a function of one replica over a second, independent replica changes nothing,
with the averaged replica first: `∑ₐ wₐ u c = u c` (in any non-associative semiring). -/
theorem sum_mul_mul_const_left {R : Type*} [NonAssocSemiring R] {w : α → R}
    (hw1 : ∑ a, w a = 1) (u c : R) : ∑ x, w x * u * c = u * c := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul]

/-- The square of a weighted sum is the double weighted sum of the product (in any commutative
semiring). -/
theorem sq_sum_mul_eq {R : Type*} [CommSemiring R] (w f : α → R) :
    (∑ a, w a * f a) ^ 2 = ∑ a, ∑ b, w a * w b * (f a * f b) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- A centred observable valued in any `R`-module has zero average against weights summing
to one. -/
theorem sum_smul_sub_avg {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {w : α → R}
    (hw1 : ∑ a, w a = 1) (f : α → E) : ∑ a, w a • (f a - ∑ b, w b • f b) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, sub_self]

/-- Two independent replicas of a centred function average to zero (in any commutative ring). -/
theorem sum_sum_mul_centered {R : Type*} [CommRing R] {w : α → R} (hw1 : ∑ a, w a = 1)
    (f : α → R) :
    ∑ a, ∑ b, w a * w b * ((f a - ∑ c, w c * f c) * (f b - ∑ c, w c * f c)) = 0 := by
  have h := sum_smul_sub_avg hw1 f
  simp only [smul_eq_mul] at h
  rw [← sq_sum_mul_eq, h, zero_pow two_ne_zero]

section LinearOrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A probability vector averages a function bounded by `M` to a number bounded by `M`, in any
linearly ordered commutative ring. For vector-valued observables see Mathlib's
`norm_sum_smul_le`. -/
theorem abs_sum_mul_le {w f : α → R} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {M : R}
    (hf : ∀ a, |f a| ≤ M) : |∑ a, w a * f a| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |w a * f a| ≤ ∑ a, w a * M := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg (hw a)]
        exact mul_le_mul_of_nonneg_left (hf a) (hw a)
    _ = M := TauCeti.sum_mul_const_of_sum_eq_one hw1 M

/-- A weighted average of `c` is at most the weighted average of `|c|` in absolute value, in any
linearly ordered commutative ring. -/
theorem abs_sum_mul_le_sum_mul_abs {w c : α → R} (hw : ∀ a, 0 ≤ w a) :
    |∑ a, w a * c a| ≤ ∑ a, w a * |c a| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
    rw [abs_mul, abs_of_nonneg (hw a)])

/-- **Signed weighted sum:** if `|z i| ≤ E` then `|∑ w i z i| ≤ (∑ |w i|) E`, for arbitrary
weights in any linearly ordered commutative ring. See `TauCeti.norm_sum_smul_le_sum_norm_mul` for
the normed-space version. -/
theorem abs_weighted_sum_le {ι : Type*} [Fintype ι] (w z : ι → R) {E : R}
    (hz : ∀ i, |z i| ≤ E) : |∑ i, w i * z i| ≤ (∑ i, |w i|) * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

/-- The same for a weighted average over two independent replicas, in any linearly ordered
commutative ring. -/
theorem abs_sum_sum_mul_le {w : α → R} (hw : ∀ a, 0 ≤ w a) (c : α → α → R) :
    |∑ a, ∑ a', w a * w a' * c a a'| ≤ ∑ a, ∑ a', w a * w a' * |c a a'| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw a) (hw a'))]))

end LinearOrderedCommRing

/-- **A weighted covariance bound.**  If `T` has weighted mean zero and `F` differs from a constant
`c` by at most `Λ |D|`, then `∑ w T F ≤ Λ / 2 (∑ w T² + ∑ w D²)`: replace `F` by `F - c` and use
`|T| |D| ≤ (T² + D²) / 2`. -/
theorem sum_mul_mul_le_of_sum_mul_eq_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {w T F D : α → K} {c Λ : K} (hΛ : 0 ≤ Λ) (hw : ∀ a, 0 ≤ w a)
    (h0 : ∑ a, w a * T a = 0) (hF : ∀ a, |F a - c| ≤ Λ * |D a|) :
    ∑ a, w a * T a * F a ≤ Λ / 2 * (∑ a, w a * T a ^ 2 + ∑ a, w a * D a ^ 2) := by
  have e : ∑ a, w a * T a * F a = ∑ a, w a * (T a * (F a - c)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, h0, zero_mul,
      sub_zero]
  rw [e, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : T a * (F a - c) ≤ |T a| * (Λ * |D a|) := (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hF a) (abs_nonneg _)))
  have h2 : |T a| * |D a| ≤ (T a ^ 2 + D a ^ 2) / 2 := by
    linarith [two_mul_le_add_sq |T a| |D a|, sq_abs (T a), sq_abs (D a)]
  calc w a * (T a * (F a - c)) ≤ w a * (Λ * ((T a ^ 2 + D a ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans ((mul_left_comm _ _ _).trans_le
          (mul_le_mul_of_nonneg_left h2 hΛ))) (hw a)
    _ = _ := by ring

/-- A normalized sum with nonnegative weights preserves a uniform norm bound.
If the weights sum to zero, Lean's division convention makes the normalized sum zero. -/
theorem norm_normalized_weighted_sum_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ι → ℝ} {z : ι → E} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ ≤ B) :
    ‖∑ i, (w i / ∑ j, w j) • z i‖ ≤ B := by
  have hw_sum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  calc
    _ ≤ (∑ i, ‖w i / ∑ j, w j‖) * B := TauCeti.norm_sum_smul_le_sum_norm_mul fun i _ => hz i
    _ = ((∑ i, w i) / ∑ j, w j) * B := by
      simp only [Real.norm_of_nonneg (div_nonneg (hw _) hw_sum), Finset.sum_div]
    _ ≤ B := mul_le_of_le_one_left hB (div_self_le_one _)

end Weights

/-- **Masses of an event and of its complement.** For weights `w` with nonzero total mass on a
finite set `s`, the normalized masses of `{P}` and `{¬ P}` add up to one. -/
theorem Finset.sum_ite_div_add_sum_ite_not_div {α K : Type*} [DivisionSemiring K] {s : Finset α}
    {w : α → K} (hZ : ∑ σ ∈ s, w σ ≠ 0) (P : α → Prop) [DecidablePred P] :
    (∑ σ ∈ s, if P σ then w σ else 0) / ∑ σ ∈ s, w σ +
      (∑ σ ∈ s, if ¬ P σ then w σ else 0) / ∑ σ ∈ s, w σ = 1 := by
  rw [← add_div, ← Finset.sum_add_distrib]
  convert div_self hZ using 3 with σ
  by_cases h : P σ <;> simp [h]
