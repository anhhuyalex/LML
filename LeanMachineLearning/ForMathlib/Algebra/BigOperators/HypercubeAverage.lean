/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Averages over the hypercube with prescribed means

For `x : ι → K` with `|x i| ≤ 1`, the product measure `λ_x` on the hypercube `ι → ℤˣ` with means
`∫ η_i dλ_x = x i` gives the configuration `η` the weight `∏ i, (1 + x i η i) / 2`. This file
studies the average `⟨f⟩_x = ∑ η, (∏ i, (1 + x i η i) / 2) f η` as a function of `x`
(Talagrand, Lemmas 6.3.2 and 6.3.3):

* it is affine in each coordinate `x i`, with slope the average of the discrete derivative
  `Δ_i f η = (f η⁺ - f η⁻) / 2`, where `η^±` replaces `η i` by `±1` (Lemma 6.3.2);
* the ratio `⟨g⟩_x / ⟨h⟩_x` of two averages with `|g| ≤ h`, `|Δ_i g| ≤ c_i h` and
  `|Δ_i h| ≤ c_i h` is Lipschitz: `|⟨g⟩_x / ⟨h⟩_x - ⟨g⟩_y / ⟨h⟩_y| ≤ ∑ i, 2 c_i |x i - y i|`
  (Lemma 6.3.3, in integrated form).

The identities hold over any field `K` (of characteristic zero where `2` is inverted), and the
inequalities over any linearly ordered field; `sum_prod_update_smul_eq` and
`norm_sum_prod_smul_le` are the versions for observables valued in a module, resp. a real normed
space.

The book proves the Lipschitz bound by differentiating. Here, on one coordinate both averages are
affine, so the ratio is a Möbius function and the bound is elementary
(`abs_div_sub_div_le_of_affine`); the general case follows by changing one coordinate at a time.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 6.3.2 and 6.3.3.
-/

@[expose] public section

open Finset

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lipschitz bound for a ratio of affine functions.** If `H(u) = c + u d` is positive at `t`
and `s`, `|b|, |d| ≤ κ H(s)` and `|G(t)| ≤ H(t)` for `G(u) = a + u b`, then
`|G(t) / H(t) - G(s) / H(s)| ≤ 2 κ |t - s|`, in any linearly ordered field. -/
theorem abs_div_sub_div_le_of_affine {a b c d t s κ : K} (ht : 0 < c + t * d)
    (hs : 0 < c + s * d) (hb : |b| ≤ κ * (c + s * d)) (hd : |d| ≤ κ * (c + s * d))
    (hG : |a + t * b| ≤ c + t * d) :
    |(a + t * b) / (c + t * d) - (a + s * b) / (c + s * d)| ≤ 2 * κ * |t - s| := by
  have key : (a + t * b) / (c + t * d) - (a + s * b) / (c + s * d) =
      (t - s) * (b * (c + t * d) - (a + t * b) * d) / ((c + t * d) * (c + s * d)) := by
    rw [div_sub_div _ _ ht.ne' hs.ne']; congr 1; ring
  rw [key, abs_div, abs_mul, abs_of_pos (mul_pos ht hs), div_le_iff₀ (mul_pos ht hs)]
  have h1 : |b * (c + t * d) - (a + t * b) * d| ≤ 2 * κ * ((c + t * d) * (c + s * d)) := by
    calc |b * (c + t * d) - (a + t * b) * d|
        ≤ |b| * (c + t * d) + |a + t * b| * |d| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos ht]
      _ ≤ κ * (c + s * d) * (c + t * d) + (c + t * d) * (κ * (c + s * d)) := by
          gcongr
      _ = 2 * κ * ((c + t * d) * (c + s * d)) := by ring
  calc |t - s| * |b * (c + t * d) - (a + t * b) * d|
      ≤ |t - s| * (2 * κ * ((c + t * d) * (c + s * d))) := by gcongr
    _ = 2 * κ * |t - s| * ((c + t * d) * (c + s * d)) := by ring

end LinearOrderedField

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Field

variable {K : Type*} [Field K]

/-- The weight of `η` for the means `Function.update x i t` is `(1 + t η_i)` times its weight for
the means `Function.update x i 0` (over any field). -/
theorem prod_update_one_add_mul (x : ι → K) (i : ι) (t : K) (η : ι → ℤˣ) :
    ∏ j, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2 =
      (1 + t * ((η i : ℤ) : K)) * ∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2 := by
  have h : ∀ j ∈ univ.erase i, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2 =
      (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2 := fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2)
      (Finset.mem_univ i), Finset.prod_congr rfl h]
  simp only [Function.update_self, zero_mul, add_zero]
  ring

/-- **Lemma 6.3.2, affine form, module-valued.** For an observable `f` valued in any
`K`-module, the average `⟨f⟩_x` is affine in `x i`:
`⟨f⟩_{x[i ↦ t]} = ⟨f⟩_{x[i ↦ 0]} + t • ⟨η_i f⟩_{x[i ↦ 0]}`. -/
theorem sum_prod_update_smul_eq {E : Type*} [AddCommGroup E] [Module K E]
    (x : ι → K) (i : ι) (t : K) (f : (ι → ℤˣ) → E) :
    ∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2) • f η =
      ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2) • f η +
        t • ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2) •
          (((η i : ℤ) : K) • f η) := by
  simp_rw [prod_update_one_add_mul x i t, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Lemma 6.3.2, affine form.** The average `⟨f⟩_x` is affine in `x i`:
`⟨f⟩_{x[i ↦ t]} = ⟨f⟩_{x[i ↦ 0]} + t ⟨η_i f⟩_{x[i ↦ 0]}` (over any field). -/
theorem sum_prod_update_mul_eq (x : ι → K) (i : ι) (t : K) (f : (ι → ℤˣ) → K) :
    ∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2) * f η =
      ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2) * f η +
        t * ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2) *
          (((η i : ℤ) : K) * f η) :=
  sum_prod_update_smul_eq x i t f

/-- Summing over the hypercube, each configuration is counted once with its `i`-th sign replaced by
`1` and once by `-1`: `2 ∑ F = ∑ η, (F η⁺ + F η⁻)`. -/
theorem two_mul_sum_eq_sum_update_add {M : Type*} [AddCommMonoid M]
    (F : (ι → ℤˣ) → M) (i : ι) :
    2 • ∑ η, F η = ∑ η, (F (Function.update η i 1) + F (Function.update η i (-1))) := by
  have hinv : Function.Involutive fun η : ι → ℤˣ => Function.update η i (-η i) := fun η => by
    simp
  have hφ := Equiv.sum_comp (hinv.toPerm _) F
  have key : ∀ η : ι → ℤˣ, F (Function.update η i 1) + F (Function.update η i (-1)) =
      F η + F (Function.update η i (-η i)) := fun η => by
    rcases Int.units_eq_one_or (η i) with h | h
    · rw [h, Function.update_eq_self_iff.2 h.symm]
    · rw [h, neg_neg, (Function.update_eq_self_iff (f := η) (a := i) (b := -1)).2 h.symm,
        add_comm]
  simp_rw [key, Finset.sum_add_distrib]
  rw [show ∑ η, F (Function.update η i (-η i)) = ∑ η, F η from hφ, two_nsmul]

/-- The weight of `η` with its `i`-th sign replaced by `e` (over any field). -/
theorem prod_update_sign (y : ι → K) (i : ι) (e : ℤˣ) (η : ι → ℤˣ) :
    ∏ j, (1 + y j * ((Function.update η i e j : ℤ) : K)) / 2 =
      (1 + y i * ((e : ℤ) : K)) / 2 * ∏ j ∈ univ.erase i, (1 + y j * ((η j : ℤ) : K)) / 2 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Lemma 6.3.2, slope.** The slope `⟨η_i f⟩_{x[i ↦ 0]}` of `t ↦ ⟨f⟩_{x[i ↦ t]}` is the average,
for any means `x`, of the discrete derivative `Δ_i f η = (f η⁺ - f η⁻) / 2` (over any field of
characteristic zero). -/
theorem sum_prod_update_zero_mul_coord [CharZero K] (x : ι → K) (i : ι) (f : (ι → ℤˣ) → K) :
    ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2) * (((η i : ℤ) : K) * f η) =
      ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) *
        ((f (Function.update η i 1) - f (Function.update η i (-1))) / 2) := by
  set P : (ι → ℤˣ) → K := fun η => ∏ j ∈ univ.erase i, (1 + x j * ((η j : ℤ) : K)) / 2
  have hP : ∀ η, ∏ j ∈ univ.erase i, (1 + Function.update x i 0 j * ((η j : ℤ) : K)) / 2 =
      P η := fun η => Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine mul_left_cancel₀ (two_ne_zero (α := K)) ?_
  have h1 := two_mul_sum_eq_sum_update_add (fun η => (∏ j, (1 + Function.update x i 0 j *
    ((η j : ℤ) : K)) / 2) * (((η i : ℤ) : K) * f η)) i
  have h2 := two_mul_sum_eq_sum_update_add (fun η => (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) *
    ((f (Function.update η i 1) - f (Function.update η i (-1))) / 2)) i
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [prod_update_sign, Function.update_self, Function.update_idem, hP]
  push_cast
  ring

/-- The weights of the product measure `λ_x` sum to `1` (over any field of characteristic
zero). -/
theorem sum_prod_one_add_mul_div_two [CharZero K] (x : ι → K) :
    ∑ η : ι → ℤˣ, ∏ j, (1 + x j * ((η j : ℤ) : K)) / 2 = 1 := by
  rw [hypercube_sum_prod_eq_prod_add (fun j (e : ℤˣ) => (1 + x j * ((e : ℤ) : K)) / 2)]
  refine Finset.prod_eq_one fun j _ => ?_
  push_cast; ring

end Field

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq ι] in
/-- For means in `[-1, 1]` the weights of `λ_x` are nonnegative (in any linearly ordered
field). -/
theorem prod_one_add_mul_div_two_nonneg {x : ι → K} (hx : ∀ i, |x i| ≤ 1) (η : ι → ℤˣ) :
    0 ≤ ∏ j, (1 + x j * ((η j : ℤ) : K)) / 2 :=
  Finset.prod_nonneg fun j _ => by
    have h1 : |x j * ((η j : ℤ) : K)| ≤ 1 := by
      rw [abs_mul]
      rcases Int.units_eq_one_or (η j) with h | h <;> simp [h, hx j]
    have := neg_abs_le (x j * ((η j : ℤ) : K))
    linarith

/-- Averages are monotone: for means in `[-1, 1]`, `|u| ≤ v` pointwise gives
`|⟨u⟩_x| ≤ ⟨v⟩_x` (in any linearly ordered field). See `norm_sum_prod_smul_le` for vector-valued
observables. -/
theorem abs_sum_prod_mul_le {x : ι → K} (hx : ∀ i, |x i| ≤ 1) {u v : (ι → ℤˣ) → K}
    (huv : ∀ η, |u η| ≤ v η) :
    |∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * u η| ≤
      ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * v η := by
  have hw := prod_one_add_mul_div_two_nonneg hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw η)]
  exact mul_le_mul_of_nonneg_left (huv η) (hw η)

omit [Fintype ι] [IsStrictOrderedRing K] in
/-- Changing one coordinate of means in `[-1, 1]` to a value in `[-1, 1]` keeps them in
`[-1, 1]` (in any linearly ordered field). -/
theorem abs_le_one_update {x : ι → K} (hx : ∀ j, |x j| ≤ 1) (i : ι) {t : K} (ht : |t| ≤ 1) :
    ∀ j, |Function.update x i t j| ≤ 1 := fun j => by
  rcases eq_or_ne j i with rfl | h
  · simpa using ht
  · simpa [Function.update_of_ne h] using hx j

/-- The average of a positive function is positive (in any linearly ordered field). -/
theorem sum_prod_mul_pos {x : ι → K} (hx : ∀ j, |x j| ≤ 1) {h : (ι → ℤˣ) → K}
    (hh : ∀ η, 0 < h η) : 0 < ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * h η := by
  have hw := prod_one_add_mul_div_two_nonneg hx
  obtain ⟨η, -, hη⟩ :
      ∃ η ∈ (univ : Finset (ι → ℤˣ)), 0 < ∏ j, (1 + x j * ((η j : ℤ) : K)) / 2 := by
    by_contra hcon
    push Not at hcon
    have := sum_prod_one_add_mul_div_two x
    rw [Finset.sum_eq_zero fun η hη => le_antisymm (hcon η hη) (hw η)] at this
    exact zero_ne_one this
  exact Finset.sum_pos' (fun η _ => mul_nonneg (hw η) (hh η).le)
    ⟨η, Finset.mem_univ _, mul_pos hη (hh η)⟩

/-- **Lemma 6.3.3, one coordinate.** Let `h > 0`, `|g| ≤ h`, and let the discrete derivatives in
the `i`-th sign satisfy `|Δ_i g|, |Δ_i h| ≤ c h`. For means in `[-1, 1]` changed only in the
`i`-th coordinate, from `s` to `t`, the ratio `⟨g⟩ / ⟨h⟩` changes by at most `2 c |t - s|`
(in any linearly ordered field). -/
theorem abs_div_sum_prod_update_sub_le {x : ι → K} (hx : ∀ j, |x j| ≤ 1) (i : ι) {t s : K}
    (ht : |t| ≤ 1) (hs : |s| ≤ 1) {g h : (ι → ℤˣ) → K} {c : K} (hh : ∀ η, 0 < h η)
    (hg : ∀ η, |g η| ≤ h η)
    (hΔg : ∀ η, |(g (Function.update η i 1) - g (Function.update η i (-1))) / 2| ≤ c * h η)
    (hΔh : ∀ η, |(h (Function.update η i 1) - h (Function.update η i (-1))) / 2| ≤ c * h η) :
    |(∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2) * g η) /
        (∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : K)) / 2) * h η) -
      (∑ η, (∏ j, (1 + Function.update x i s j * ((η j : ℤ) : K)) / 2) * g η) /
        (∑ η, (∏ j, (1 + Function.update x i s j * ((η j : ℤ) : K)) / 2) * h η)| ≤
      2 * c * |t - s| := by
  have hxt := abs_le_one_update hx i ht
  have hxs := abs_le_one_update hx i hs
  -- the slope of an average, as the average of a discrete derivative at the means `x[i ↦ s]`
  have slope := fun f : (ι → ℤˣ) → K => by
    have := sum_prod_update_zero_mul_coord (Function.update x i s) i f
    rwa [Function.update_idem] at this
  have hb := abs_sum_prod_mul_le hxs (v := fun η => c * h η) hΔg
  have hd := abs_sum_prod_mul_le hxs (v := fun η => c * h η) hΔh
  rw [← slope] at hb hd
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum] at hb hd
  rw [sum_prod_update_mul_eq x i s h] at hb hd
  have hG := abs_sum_prod_mul_le hxt hg
  have hHt := sum_prod_mul_pos hxt hh
  have hHs := sum_prod_mul_pos hxs hh
  rw [sum_prod_update_mul_eq x i t h] at hG hHt
  rw [sum_prod_update_mul_eq x i s h] at hHs
  rw [sum_prod_update_mul_eq x i t g] at hG
  rw [sum_prod_update_mul_eq x i t g, sum_prod_update_mul_eq x i t h,
    sum_prod_update_mul_eq x i s g, sum_prod_update_mul_eq x i s h]
  exact abs_div_sub_div_le_of_affine hHt hHs hb hd hG

/-- **Lemma 6.3.3.** Let `h > 0`, `|g| ≤ h`, and `|Δ_i g|, |Δ_i h| ≤ c_i h` for every coordinate
`i`. For means `x, y` in `[-1, 1]`,
`|⟨g⟩_x / ⟨h⟩_x - ⟨g⟩_y / ⟨h⟩_y| ≤ ∑ i, 2 c_i |x i - y i|` (in any linearly ordered field). -/
theorem abs_div_sum_prod_sub_le {x y : ι → K} (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    {g h : (ι → ℤˣ) → K} {c : ι → K} (hh : ∀ η, 0 < h η) (hg : ∀ η, |g η| ≤ h η)
    (hΔg : ∀ i η, |(g (Function.update η i 1) - g (Function.update η i (-1))) / 2| ≤ c i * h η)
    (hΔh : ∀ i η, |(h (Function.update η i 1) - h (Function.update η i (-1))) / 2| ≤ c i * h η) :
    |(∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * g η) /
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * h η) -
      (∑ η, (∏ j, (1 + y j * ((η j : ℤ) : K)) / 2) * g η) /
        (∑ η, (∏ j, (1 + y j * ((η j : ℤ) : K)) / 2) * h η)| ≤
      ∑ i, 2 * c i * |x i - y i| := by
  set R : (ι → K) → K := fun z => (∑ η, (∏ j, (1 + z j * ((η j : ℤ) : K)) / 2) * g η) /
    (∑ η, (∏ j, (1 + z j * ((η j : ℤ) : K)) / 2) * h η)
  let z : Finset ι → ι → K := fun S j => if j ∈ S then y j else x j
  have hz : ∀ S j, |z S j| ≤ 1 := fun S j => by
    simp only [z]; split_ifs
    · exact hy j
    · exact hx j
  have key : ∀ S : Finset ι, |R x - R (z S)| ≤ ∑ i ∈ S, 2 * c i * |x i - y i| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [z]
    | insert a S ha ih =>
      have h1 : z (insert a S) = Function.update (z S) a (y a) := by
        funext j
        rcases eq_or_ne j a with rfl | hj
        · simp [z]
        · simp [z, Finset.mem_insert, hj]
      have h2 : z S = Function.update (z S) a (x a) := by
        funext j
        rcases eq_or_ne j a with rfl | hj
        · simp [z, ha]
        · simp [Function.update_of_ne hj]
      have step := abs_div_sum_prod_update_sub_le (hz S) a (hy a) (hx a) hh hg (hΔg a) (hΔh a)
      rw [← h1, ← h2, abs_sub_comm (y a)] at step
      rw [Finset.sum_insert ha]
      calc |R x - R (z (insert a S))| ≤ |R x - R (z S)| + |R (z S) - R (z (insert a S))| :=
            abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_sub_comm (R (z S))]; linarith
  have := key univ
  have hzu : z univ = y := by funext j; simp [z]
  rwa [hzu] at this

end LinearOrderedField

/-- **Monotonicity of averages, normed version.** For means in `[-1, 1]` and an observable `u`
valued in a real seminormed space with `‖u‖ ≤ v` pointwise, `‖⟨u⟩_x‖ ≤ ⟨v⟩_x`. -/
theorem norm_sum_prod_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) {u : (ι → ℤˣ) → E} {v : (ι → ℤˣ) → ℝ}
    (huv : ∀ η, ‖u η‖ ≤ v η) :
    ‖∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) • u η‖ ≤
      ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * v η := by
  have hw := prod_one_add_mul_div_two_nonneg hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw η)]
  exact mul_le_mul_of_nonneg_left (huv η) (hw η)
