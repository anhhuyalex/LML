/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Bounds on finite sums and products
-/

@[expose] public section

namespace Finset

variable {ι R : Type*}

/-- A finite sum of terms that are each within `B` of `L` is within `card * B` of `card * L`. -/
theorem abs_sum_sub_card_mul_le_of_abs_sub_le [Fintype ι] [Ring R] [LinearOrder R]
    [IsOrderedRing R] (W : ι → R) (L B : R) (h : ∀ i, |W i - L| ≤ B) :
    |∑ i, W i - (Fintype.card ι : R) * L| ≤ (Fintype.card ι : R) * B := by
  have e : ∑ i, W i - (Fintype.card ι : R) * L = ∑ i, (W i - L) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Termwise bound on a finite sum.** If `|f i| ≤ g i` on `s` then
`|∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i`. -/
theorem abs_sum_le_sum_of_abs_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : Finset ι) {f g : ι → G} (h : ∀ i ∈ s, |f i| ≤ g i) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

/-- If `|f i| ≤ c * g i` on `s`, then `|∑ i ∈ s, f i| ≤ c * ∑ i ∈ s, g i`. -/
theorem abs_sum_le_mul_sum_of_abs_le [Ring R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι)
    {f g : ι → R} {c : R} (h : ∀ i ∈ s, |f i| ≤ c * g i) : |∑ i ∈ s, f i| ≤ c * ∑ i ∈ s, g i :=
  (s.abs_sum_le_sum_of_abs_le h).trans_eq (mul_sum ..).symm

/-- A finite sum of uniformly bounded terms is bounded by cardinality times the bound. -/
theorem abs_sum_le_card_mul_of_abs_le [Fintype ι] [Ring R] [LinearOrder R] [IsOrderedRing R]
    (f : ι → R) {C : R} (h : ∀ i, |f i| ≤ C) : |∑ i, f i| ≤ (Fintype.card ι : R) * C := by
  simpa using abs_sum_sub_card_mul_le_of_abs_sub_le f 0 C (by simpa using h)

/-- A multiple `c ∑ i ∈ s, f i` of a sum of terms bounded by `C` is bounded by `|c| · #s · C`. -/
theorem abs_mul_sum_le_abs_mul_card_mul_of_abs_le [Ring R] [LinearOrder R] [IsOrderedRing R]
    (c : R) (s : Finset ι) (f : ι → R) {C : R} (h : ∀ i ∈ s, |f i| ≤ C) :
    |c * ∑ i ∈ s, f i| ≤ |c| * s.card * C := by
  rw [abs_mul, mul_assoc, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul s _ C h))
    (abs_nonneg c)

/-- A nonnegative multiple `c ∑ i ∈ s, f i` of a sum of terms bounded by `C` is bounded by
`c · #s · C`. -/
theorem abs_mul_sum_le_mul_card_mul_of_abs_le [Ring R] [LinearOrder R] [IsOrderedRing R] {c : R}
    (hc : 0 ≤ c) (s : Finset ι) (f : ι → R) {C : R} (h : ∀ i ∈ s, |f i| ≤ C) :
    |c * ∑ i ∈ s, f i| ≤ c * s.card * C := by
  simpa only [abs_of_nonneg hc] using abs_mul_sum_le_abs_mul_card_mul_of_abs_le c s f h

/-- **Normalized partial sums of bounded vectors.** If `#S ≤ n` and the terms on `S`, valued in a
real seminormed space, have norm at most `c ≥ 0`, the `n⁻¹`-normalized sum over `S` has norm at
most `c`. -/
theorem norm_inv_natCast_smul_sum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ι} {n : ℕ} (hS : S.card ≤ n) {f : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ c) : ‖(n : ℝ)⁻¹ • ∑ i ∈ S, f i‖ ≤ c := by
  rw [norm_smul, norm_inv, Real.norm_natCast]
  refine inv_mul_le_of_le_mul₀ (Nat.cast_nonneg n) hc ?_
  calc ‖∑ i ∈ S, f i‖ ≤ ∑ _i ∈ S, c := norm_sum_le_of_le S hf
    _ = (S.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hS) hc

/-- **Normalized sums of bounded terms.** If `#s ≤ M` and `M / N ≤ A`, then a sum over `s` of terms
bounded by `C ≥ 0`, divided by `N`, is at most `A C` in absolute value. -/
theorem abs_inv_mul_sum_le_of_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset ι} {M N : ℕ} (hs : s.card ≤ M) {A : K} (hMN : (M : K) / N ≤ A) {C : K} (hC : 0 ≤ C)
    {f : ι → K} (hf : ∀ i ∈ s, |f i| ≤ C) : |(N : K)⁻¹ * ∑ i ∈ s, f i| ≤ A * C := by
  have hN : (0 : K) ≤ (N : K)⁻¹ := inv_nonneg.2 N.cast_nonneg
  refine (abs_mul_sum_le_mul_card_mul_of_abs_le hN s f hf).trans (mul_le_mul_of_nonneg_right ?_ hC)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hs) hN).trans ((inv_mul_eq_div _ _).trans_le hMN)

/-- **Normalized partial sums of bounded terms.** If `#S ≤ n` and the terms on `S` are bounded
by `c ≥ 0`, the `n⁻¹`-normalized sum over `S` is bounded by `c` (in any linearly ordered field;
see `norm_inv_natCast_smul_sum_le` for vector-valued terms). -/
theorem abs_inv_natCast_mul_sum_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : Finset ι} {n : ℕ} (hS : S.card ≤ n) {f : ι → K} {c : K} (hc : 0 ≤ c)
    (hf : ∀ i ∈ S, |f i| ≤ c) : |(n : K)⁻¹ * ∑ i ∈ S, f i| ≤ c :=
  (abs_inv_mul_sum_le_of_div_le hS (div_self_le_one _) hc hf).trans_eq (one_mul c)

/-- The averages over all tuples `i : S → κ` of two functions that differ by at most `c` differ by
at most `c`. -/
theorem abs_inv_card_pow_mul_sum_sub_le {K S κ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype S] [DecidableEq S] [Fintype κ] [Nonempty κ]
    {a b : (S → κ) → K} {c : K} (h : ∀ i, |a i - b i| ≤ c) :
    |((Fintype.card κ : K)⁻¹) ^ Fintype.card S * ∑ i, a i -
      ((Fintype.card κ : K)⁻¹) ^ Fintype.card S * ∑ i, b i| ≤ c := by
  have hcard : ((Fintype.card κ : K)⁻¹) ^ Fintype.card S = ((Fintype.card (S → κ) : ℕ) : K)⁻¹ := by
    simp
  rw [hcard, ← mul_sub, ← sum_sub_distrib]
  exact abs_inv_natCast_mul_sum_le card_univ.le
    ((abs_nonneg _).trans (h fun _ => Classical.arbitrary κ)) fun i _ => h i

/-- **A replica combination of bounded terms:** if `|f j| ≤ b` for all `j` and `|g| ≤ b`, then
`|∑ⱼ f j - |ι| g| ≤ 2 |ι| b`. -/
theorem abs_sum_sub_card_mul_le_of_abs_le [Fintype ι] [Ring R] [LinearOrder R] [IsOrderedRing R]
    (f : ι → R) (g b : R) (hf : ∀ j, |f j| ≤ b) (hg : |g| ≤ b) :
    |∑ j, f j - (Fintype.card ι : R) * g| ≤ 2 * (Fintype.card ι : R) * b := by
  have := abs_sum_sub_card_mul_le_of_abs_sub_le f g (2 * b) fun j =>
    (abs_sub _ _).trans ((add_le_add (hf j) hg).trans_eq (two_mul b).symm)
  exact this.trans_eq (by rw [← mul_assoc, Nat.cast_comm (Fintype.card ι) (2 : R)])

/-- If `|f i| ≤ g i` for each `i ∈ s`, then `|∏ i ∈ s, f i| ≤ ∏ i ∈ s, g i`. -/
theorem abs_prod_le_prod [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) {f g : ι → R} (hf : ∀ i ∈ s, |f i| ≤ g i) :
    |∏ i ∈ s, f i| ≤ ∏ i ∈ s, g i := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

/-- A product of factors of absolute value at most `C` has absolute value at most `C ^ #s`. -/
theorem abs_prod_le_pow_card [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) {f : ι → R} {C : R} (hf : ∀ i ∈ s, |f i| ≤ C) :
    |∏ i ∈ s, f i| ≤ C ^ s.card :=
  (s.abs_prod_le_prod hf).trans_eq (prod_const C)

/-- A set where `|R - x| ≥ δ'` is covered by the sets where `R ≥ x + δ'` and `R ≤ x - δ'`, so a
nonnegative sum over it is at most the sum of the two one-sided sums. -/
theorem sum_filter_abs_sub_le {α M K : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset α)
    (F : α → M) (R : α → K) (hF : ∀ y ∈ s, 0 ≤ F y) (x δ' : K) :
    ∑ y ∈ s.filter (fun y => δ' ≤ |R y - x|), F y ≤
      ∑ y ∈ s.filter (fun y => x + δ' ≤ R y), F y +
        ∑ y ∈ s.filter (fun y => R y ≤ x - δ'), F y := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  have hFy : ∀ p : Prop, [Decidable p] → 0 ≤ if p then F y else 0 := fun _ _ => by
    split_ifs
    exacts [hF y hy, le_rfl]
  by_cases h3 : δ' ≤ |R y - x|
  · rw [ite_eq_left h3]
    rcases le_abs'.1 h3 with h | h
    · rw [ite_eq_left (by linarith : R y ≤ x - δ')]; exact le_add_of_nonneg_left (hFy _)
    · rw [ite_eq_left (by linarith : x + δ' ≤ R y)]; exact le_add_of_nonneg_right (hFy _)
  · rw [ite_eq_right h3]; exact add_nonneg (hFy _) (hFy _)

/-- An average of terms bounded by `c ≥ 0` is at most `c`. -/
theorem inv_card_mul_sum_le [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {g : ι → R} {c : R} (hc : 0 ≤ c) (hg : ∀ i, g i ≤ c) :
    (Fintype.card ι : R)⁻¹ * ∑ i, g i ≤ c := by
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ g c fun i _ => hg i)
    (by positivity)).trans ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hc (inv_mul_le_one (a := (Fintype.card ι : R)))

end Finset
