/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingExplicitSeries
public import Mathlib.Analysis.MeanInequalitiesPow
import LeanMachineLearning.ForMathlib.Combinatorics.LatticeIsoperimetry

/-!
# Isoperimetry and the orders of the cluster coefficients

For isotropic coupling the `m`-th coefficient per site of the logarithmic derivative in the
fugacity is a polynomial `R` in `y = exp (-4 K)`, independent of the volume. Here `y` counts half
the boundary bonds of a droplet of reversed spins and `m` its volume. By the isoperimetric
inequality `R` has no terms below `y^(d m^((d-1)/d))`, and for `m = ℓ^d` the term
`y^(d ℓ^(d-1))` of the cubes is present. So the coefficient of `y^s` in the low temperature series
has degree at most `(s/d)^(d/(d-1))` in the fugacity, with equality at `s = d ℓ^(d-1)`.

## Main results

* `Ising.exists_intPolynomial_cluster_isoperimetric`: the lowest terms of the cluster polynomials.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.31314 (2026), Lemma G.1, for the cubic lattice. The proof
  here is on large periodic lattices and in every dimension.
-/

public section

open Finset PowerSeries Real
open scoped Polynomial

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

/-- The sites of the periodic lattice of side `k + 3`. -/
local notation "𝕋 " k:max => (ι → ZMod (k + 3))

/-- The unit vectors of the periodic lattice. -/
local notation "e[" k "]" => fun i : ι ↦ (Pi.single i 1 : ι → ZMod (k + 3))

/-- The number of bonds of the periodic lattice which leave `S` in the positive directions. This
is half the number of bonds which leave `S`. -/
local notation "p[" k ", " S "]" => ∑ i : ι,
  Finset.card (Finset.filter (fun x ↦ x ∈ S ∧ x + e[k] i ∉ S) Finset.univ)

/-- On a finite group, a finite set is left by the step `h` as often as by the step `-h`. -/
private lemma card_filter_sub_notMem {G : Type*} [AddGroup G] [DecidableEq G] (S : Finset G)
    (h : G) : #{x ∈ S | x - h ∉ S} = #{x ∈ S | x + h ∉ S} := by
  have e1 : #{x ∈ S | x - h ∉ S} = #(S \ S.map (addRightEmbedding h)) := by
    congr 1
    ext x
    rw [mem_filter, mem_sdiff, mem_map]
    refine and_congr_right fun _ ↦ not_congr ⟨fun h1 ↦ ⟨_, h1, sub_add_cancel x h⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    simpa using hy
  have e2 : #{x ∈ S | x + h ∉ S} = #(S.map (addRightEmbedding h) \ S) := by
    refine card_bij (fun x _ ↦ x + h) (fun x hx ↦ ?_) (fun a _ b _ hab ↦ add_right_cancel hab)
      fun y hy ↦ ?_
    · simp only [mem_filter] at hx
      simpa [hx.2] using hx.1
    · obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy1
      exact ⟨x, mem_filter.2 ⟨hx, hy2⟩, rfl⟩
  rw [e1, e2, card_sdiff_comm (card_map _).symm]

/-- The isoperimetric inequality on a large periodic lattice. -/
private lemma card_mul_rpow_le_exit [Nonempty ι] {k : ℕ} {S : Finset (𝕋 k)} (hS : S.Nonempty)
    (hk : #S < k + 3) :
    (Fintype.card ι : ℝ) * (#S : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) ≤
      p[k, S] := by
  set d := Fintype.card ι with hd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  have h := pow_mul_card_pow_le_sum_card_exit_pow hS (fun _ : ι ↦ (1 : ZMod (k + 3)))
    fun _ n hn hnS h ↦ by
      rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hn h) (by omega)
  have hp : ∑ j : ι, (#{x ∈ S | x + e[k] j ∉ S} + #{x ∈ S | x - e[k] j ∉ S}) = 2 * p[k, S] := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : #{x | x ∈ S ∧ x + e[k] j ∉ S} = #{x ∈ S | x + e[k] j ∉ S} := by
      congr 1
      ext x
      simp
    rw [card_filter_sub_notMem, two_mul, h1]
  rw [hp, ← hd, mul_pow 2 d, mul_pow 2, mul_assoc] at h
  have h' : d ^ d * #S ^ (d - 1) ≤ p[k, S] ^ d :=
    Nat.le_of_mul_le_mul_left h (pow_pos two_pos d)
  refine (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) hd0).1 ?_
  have he : ((#S : ℝ) ^ (((d : ℝ) - 1) / d)) ^ d = (#S : ℝ) ^ (d - 1) := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hd0),
      ← Nat.cast_pred (Nat.pos_of_ne_zero hd0), rpow_natCast]
  rw [mul_pow, he]
  exact_mod_cast h'

/-- The only point of the interval `{0, …, ℓ - 1}` of a large cyclic group which `+ 1` moves out of
it is `ℓ - 1`. -/
private lemma mem_interval_and_add_one_notMem_iff {n ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ < n)
    (a : ZMod n) : a ∈ (range ℓ).image (Nat.cast : ℕ → ZMod n) ∧
      a + 1 ∉ (range ℓ).image (Nat.cast : ℕ → ZMod n) ↔ a = ((ℓ - 1 : ℕ) : ZMod n) := by
  have hmem (t : ℕ) (ht : t < n) :
      (t : ZMod n) ∈ (range ℓ).image (Nat.cast : ℕ → ZMod n) ↔ t < ℓ := by
    refine ⟨fun h ↦ ?_, fun h ↦ mem_image_of_mem _ (mem_range.2 h)⟩
    obtain ⟨u, hu, hut⟩ := mem_image.1 h
    have hu' := mem_range.1 hu
    replace hut := congrArg ZMod.val hut
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt ht] at hut
    omega
  constructor
  · rintro ⟨ha, ha1⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    have ht' := mem_range.1 ht
    rw [← Nat.cast_add_one] at ha1
    rcases eq_or_lt_of_le (show t + 1 ≤ n by omega) with h | h
    · rw [show t = ℓ - 1 by omega]
    · rw [hmem _ h] at ha1
      rw [show t = ℓ - 1 by omega]
  · rintro rfl
    refine ⟨(hmem _ (by omega)).2 (by omega), ?_⟩
    rw [← Nat.cast_add_one, show ℓ - 1 + 1 = ℓ by omega, hmem _ hn]
    exact lt_irrefl _

/-- A cube of side `ℓ < k + 3` on the periodic lattice is left `d ℓ^(d-1)` times in the positive
directions. -/
private lemma exists_cube (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (hk : ℓ < k + 3) :
    ∃ S : Finset (𝕋 k), #S = ℓ ^ Fintype.card ι ∧
      p[k, S] = Fintype.card ι * ℓ ^ (Fintype.card ι - 1) := by
  set I : Finset (ZMod (k + 3)) := (range ℓ).image Nat.cast with hI
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (k + 3)) (range ℓ) := fun a ha b hb h ↦ by
    have ha' := mem_range.1 (mem_coe.1 ha)
    have hb' := mem_range.1 (mem_coe.1 hb)
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
  have hIc : #I = ℓ := by rw [hI, card_image_of_injOn hinj, card_range]
  have hstep := mem_interval_and_add_one_notMem_iff hℓ hk
  refine ⟨Fintype.piFinset fun _ ↦ I, by simp [hIc], ?_⟩
  rw [← smul_eq_mul (Fintype.card ι), ← card_univ, ← sum_const]
  refine sum_congr rfl fun i _ ↦ ?_
  have hset : ({x | x ∈ Fintype.piFinset (fun _ ↦ I) ∧ x + e[k] i ∉ Fintype.piFinset fun _ ↦ I} :
      Finset (𝕋 k)) =
      Fintype.piFinset (Function.update (fun _ ↦ I) i {((ℓ - 1 : ℕ) : ZMod (k + 3))}) := by
    ext x
    have hother (h : ∀ j, x j ∈ I) :
        (∀ j, (x + e[k] i : 𝕋 k) j ∈ I) ↔ x i + 1 ∈ I := by
      refine ⟨fun h' ↦ by simpa using h' i, fun h' j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simpa using h'
      · simpa [Pi.single_eq_of_ne hj] using h j
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, h'⟩ j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, mem_singleton]
        exact (hstep _).1 ⟨h j, fun h1 ↦ h' ((hother h).2 h1)⟩
      · rw [Function.update_of_ne hj]
        exact h j
    · intro h
      have hi : x i = ((ℓ - 1 : ℕ) : ZMod (k + 3)) := by simpa using h i
      have hall (j : ι) : x j ∈ I := by
        rcases eq_or_ne j i with rfl | hj
        · exact ((hstep _).2 hi).1
        · simpa [Function.update_of_ne hj] using h j
      exact ⟨hall, fun h' ↦ ((hstep _).2 hi).2 ((hother hall).1 h')⟩
  rw [hset, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), Function.update_self,
    card_singleton, one_mul, prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (ne_of_mem_erase hj), hIc], prod_const,
    card_erase_of_mem (mem_univ i), card_univ]

/-- `n ↦ ⌈c n^r⌉` is subadditive for `0 ≤ r ≤ 1`. -/
private lemma ceil_mul_rpow_add_le {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a b : ℕ) :
    ⌈c * ((a + b : ℕ) : ℝ) ^ r⌉₊ ≤ ⌈c * (a : ℝ) ^ r⌉₊ + ⌈c * (b : ℝ) ^ r⌉₊ := by
  refine Nat.ceil_le.2 ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (rpow_add_le_add_rpow (Nat.cast_nonneg a)
    (Nat.cast_nonneg b) hr0 hr1) hc).trans ?_
  rw [mul_add]
  exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)

/-- `n ↦ n^r` is strictly subadditive on positive integers for `r < 1`. -/
private lemma add_rpow_lt_add_rpow {r : ℝ} (hr1 : r < 1) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b : ℕ) : ℝ) ^ r < (a : ℝ) ^ r + (b : ℝ) ^ r := by
  have hm0 : (0 : ℝ) < (a + b : ℕ) := Nat.cast_pos.2 (by omega)
  have hlt (c : ℕ) (hc : 0 < c) (hcm : c < a + b) :
      (c : ℝ) / (a + b : ℕ) * ((a + b : ℕ) : ℝ) ^ r < (c : ℝ) ^ r := by
    have h0 : (0 : ℝ) < c / (a + b : ℕ) := div_pos (Nat.cast_pos.2 hc) hm0
    have h1 : (c : ℝ) / (a + b : ℕ) < 1 := (div_lt_one hm0).2 (Nat.cast_lt.2 hcm)
    refine (mul_lt_mul_of_pos_right (self_lt_rpow_of_lt_one h0 h1 hr1)
      (rpow_pos_of_pos hm0 r)).trans_eq ?_
    rw [← mul_rpow h0.le hm0.le, div_mul_cancel₀ _ hm0.ne']
  have h := add_lt_add (hlt a ha (by omega)) (hlt b hb (by omega))
  rwa [← add_mul, ← add_div, ← Nat.cast_add, div_self hm0.ne', one_mul] at h

/-- Truncating a subadditive function outside `(0, m]` keeps it subadditive. -/
private lemma ite_add_le (f : ℕ → ℕ) (hf : ∀ a b, f (a + b) ≤ f a + f b) (m a b : ℕ) :
    (if 0 < a + b ∧ a + b ≤ m then f (a + b) else 0) ≤
      (if 0 < a ∧ a ≤ m then f a else 0) + if 0 < b ∧ b ≤ m then f b else 0 := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp
  rcases b.eq_zero_or_pos with rfl | hb
  · simp
  by_cases hab : a + b ≤ m
  · simp only [ha, hb, hab, show a ≤ m by omega, show b ≤ m by omega, show 0 < a + b by omega,
      and_self, ite_true]
    exact hf a b
  · simp [hab]

/-- The isoperimetric exponent of the cube of side `ℓ` in dimension `d` is `d ℓ^(d-1)`. -/
private lemma mul_pow_rpow_eq {d : ℕ} (hd : d ≠ 0) (ℓ : ℕ) :
    (d : ℝ) * ((ℓ ^ d : ℕ) : ℝ) ^ (((d : ℝ) - 1) / d) = (d * ℓ ^ (d - 1) : ℕ) := by
  rw [Nat.cast_pow, ← rpow_natCast_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd), ← Nat.cast_pred (Nat.pos_of_ne_zero hd),
    rpow_natCast]
  push_cast
  ring

/-- Orders in `y` pass from the droplets to the logarithmic derivative: there are no terms below
the isoperimetric bound, and the term at the bound comes from the droplets of volume `m` alone. -/
private lemma coeff_logDeriv_isoperimetric [Nonempty ι] {k m : ℕ} (hm : 1 ≤ m) (hk : m < k + 3)
    {F G : (ℤ[X])⟦X⟧} (hF : F = ∑ S : Finset (𝕋 k), monomial #S (Polynomial.X ^ p[k, S]))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) :
    (∀ j : ℕ, (j : ℝ) < Fintype.card ι *
        (m : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) → (coeff m G).coeff j = 0) ∧
      ∀ ℓ, m = ℓ ^ Fintype.card ι →
        0 < (coeff m G).coeff (Fintype.card ι * ℓ ^ (Fintype.card ι - 1)) := by
  set d := Fintype.card ι with hd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  set r : ℝ := ((d : ℝ) - 1) / d with hr
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hd0)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hd1) (Nat.cast_nonneg _)
  have hr1 : r < 1 := (div_lt_one (zero_lt_one.trans_le hd1)).2 (sub_one_lt _)
  set φ : ℕ → ℕ := fun n ↦ if 0 < n ∧ n ≤ m then ⌈(d : ℝ) * (n : ℝ) ^ r⌉₊ else 0 with hφ
  have hsub (a b : ℕ) : φ (a + b) ≤ φ a + φ b :=
    ite_add_le (fun n ↦ ⌈(d : ℝ) * (n : ℝ) ^ r⌉₊)
      (ceil_mul_rpow_add_le (Nat.cast_nonneg d) hr0 hr1.le) m a b
  have hcoeff (n : ℕ) : coeff n F = ∑ S : Finset (𝕋 k) with #S = n, Polynomial.X ^ p[k, S] := by
    rw [hF, map_sum, sum_filter]
    exact sum_congr rfl fun S _ ↦ by simp only [coeff_monomial, eq_comm]
  have hdvd (n : ℕ) : Polynomial.X ^ φ n ∣ coeff n F := by
    rw [hcoeff]
    refine dvd_sum fun S hS ↦ pow_dvd_pow _ ?_
    obtain rfl := (mem_filter.1 hS).2
    by_cases h : 0 < #S ∧ #S ≤ m
    · simp only [hφ, h, and_self, ite_true]
      exact Nat.ceil_le.2 (card_mul_rpow_le_exit (card_pos.1 h.1) (by omega))
    · simp only [hφ, h, ite_false, Nat.zero_le]
  have hφm : φ m = ⌈(d : ℝ) * (m : ℝ) ^ r⌉₊ := by
    simp [hφ, show 0 < m by omega]
  have hG := PowerSeries.pow_dvd_coeff_of_mul_eq_X_mul_derivative hF0 hGF _ φ hsub hdvd m
  refine ⟨fun j hj ↦ Polynomial.X_pow_dvd_iff.1 hG j (hφm ▸ Nat.lt_ceil.2 hj), fun ℓ hℓ ↦ ?_⟩
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_pow hd0] at hℓ
    omega
  set Φ := d * ℓ ^ (d - 1) with hΦ
  have hroot : (d : ℝ) * (m : ℝ) ^ r = Φ := by rw [hℓ]; exact mul_pow_rpow_eq hd0 ℓ
  have hstrict (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = m) : Φ < φ a + φ b := by
    have h := mul_lt_mul_of_pos_left (add_rpow_lt_add_rpow hr1 ha hb)
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0) : (0 : ℝ) < d)
    rw [hab, hroot, mul_add] at h
    have h' : (Φ : ℝ) < (φ a : ℝ) + φ b := by
      refine h.trans_le ?_
      simp only [hφ, ha, hb, show a ≤ m by omega, show b ≤ m by omega, and_self, ite_true]
      exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)
    exact_mod_cast h'
  rw [PowerSeries.coeff_coeff_eq_of_mul_eq_X_mul_derivative hF0 hGF φ hsub hdvd hstrict]
  refine mul_pos (by exact_mod_cast (show 0 < m by omega)) ?_
  obtain ⟨S, hS, hpS⟩ := exists_cube (ι := ι) k hℓ0 (by
    have := Nat.le_self_pow hd0 ℓ
    omega)
  rw [hcoeff, Polynomial.finsetSum_coeff]
  refine sum_pos' (fun T _ ↦ ?_) ⟨S, mem_filter.2 ⟨mem_univ _, hS.trans hℓ.symm⟩, ?_⟩
  · rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  · rw [Polynomial.coeff_X_pow, ite_eq_left hpS.symm]
    exact one_pos

/-- **The isoperimetric bound for the cluster coefficients** (Li, Li, Qi and Sun, Lemma G.1, for
`d = 3`). For isotropic coupling the `m`-th cluster coefficient is an integer polynomial `R` in
`exp (-4 K)` of degree at most `d m`, without terms of degree below `d m^((d-1)/d)`, and for
`m = ℓ^d` with a positive term of degree `d ℓ^(d-1)`. -/
theorem exists_intPolynomial_cluster_isoperimetric [Nonempty ι] {m : ℕ} (hm : 1 ≤ m) :
    ∃ R : Polynomial ℤ, R.natDegree ≤ Fintype.card ι * m ∧
      (∀ K : ℝ, C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        R.eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K))) ∧
      (∀ j : ℕ, (j : ℝ) < Fintype.card ι *
        (m : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) → R.coeff j = 0) ∧
      ∀ ℓ, m = ℓ ^ Fintype.card ι →
        0 < R.coeff (Fintype.card ι * ℓ ^ (Fintype.card ι - 1)) := by
  obtain ⟨R, hdeg, hR⟩ := exists_intPolynomial_cluster (ι := ι) hm
  set k := 2 * m with hk
  set F : (ℤ[X])⟦X⟧ := ∑ S : Finset (𝕋 k), monomial #S (Polynomial.X ^ p[k, S]) with hF
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF, map_sum, sum_eq_single ∅]
    · simp
    · exact fun S _ hS ↦ by
        rw [coeff_monomial, ite_eq_right]
        exact fun h ↦ hS (card_eq_zero.1 h.symm)
    · exact fun h ↦ absurd (mem_univ _) h
  set G := X * d⁄dX F * invOfUnit F 1 with hG
  have hGF : G * F = X * d⁄dX F := by
    rw [hG, mul_assoc, mul_comm (invOfUnit F 1), mul_invOfUnit F 1 hF0, mul_one]
  set V := Fintype.card (𝕋 k) with hV
  have hGR : coeff m G = (V : ℤ[X]) * R := by
    refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective <|
      Polynomial.eq_of_infinite_eval_eq _ _ <|
        (Set.Ioi_infinite (0 : ℝ)).mono fun y (hy : y ∈ Set.Ioi (0 : ℝ)) ↦ ?_
    replace hy : 0 < y := hy
    set K := -(log y) / 4 with hK
    have hyK : Real.exp (-4 * K) = y := by
      rw [hK, show -4 * (-(log y) / 4) = log y by ring, exp_log hy]
    set ψ : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) y with hψ
    have hFψ : PowerSeries.map ψ F = E[(fun S : Finset (𝕋 k) ↦ y ^ p[k, S]), univ] := by
      rw [hF, powerset_univ, map_sum]
      refine sum_congr rfl fun S _ ↦ PowerSeries.ext fun n ↦ ?_
      rw [PowerSeries.coeff_map, coeff_monomial, coeff_monomial]
      split_ifs <;> simp [hψ]
    have h1 := coeff_logDeriv_cayley_eq e[k] (fun _ ↦ Real.exp (-2 * K)) hm
      (relation_periodic (k := k) (n := m) (by omega))
    simp only [prod_ite_eq_exp_pow, hyK] at h1
    rw [← hFψ, ← PowerSeries.map_eq_logDeriv_of_mul_eq_X_mul_derivative ψ hF0 hGF,
      PowerSeries.coeff_map, ← hV] at h1
    change Polynomial.eval y _ = Polynomial.eval y _
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_natCast,
      ← hyK, ← hR K, hyK]
    exact h1
  have hVpos : (0 : ℤ) < V := by exact_mod_cast Fintype.card_pos
  have hcoeff (j : ℕ) : (coeff m G).coeff j = V * R.coeff j := by
    rw [hGR, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul]
  obtain ⟨hlow, hcube⟩ := coeff_logDeriv_isoperimetric (ι := ι) (k := k) hm (by omega) hF hF0 hGF
  refine ⟨R, hdeg, hR, fun j hj ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · have h := hlow j hj
    rw [hcoeff] at h
    exact (mul_eq_zero.1 h).resolve_left hVpos.ne'
  · have h := hcube ℓ hℓ
    rw [hcoeff] at h
    exact pos_of_mul_pos_right h hVpos.le

end Ising
