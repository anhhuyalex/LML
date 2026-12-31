/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingExplicitSeries
public import Mathlib.Analysis.MeanInequalitiesPow
import LeanMachineLearning.ForMathlib.Combinatorics.LatticeIsoperimetry
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.DifferentialTranscendence
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.Transpose
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.SubstTranscendence
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
import LeanMachineLearning.ForMathlib.RingTheory.AlgebraicIndependent.ChangeOfConstants
import LeanMachineLearning.ForMathlib.RingTheory.AlgebraicIndependent.Triangular
import LeanMachineLearning.ForMathlib.RingTheory.AlgebraicIndependent.Derivation
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.CayleyCluster
import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.FilteredLogDeriv

/-!
# Isoperimetry and the orders of the cluster coefficients

For isotropic coupling the `m`-th coefficient per site of the logarithmic derivative in the
fugacity is a polynomial `R` in `y = exp (-4 K)`, independent of the volume. Here `y` counts half
the boundary bonds of a droplet of reversed spins and `m` its volume. By the isoperimetric
inequality `R` has no terms below `y^(d m^((d-1)/d))`, and for `m = ℓ^d` the term
`y^(d ℓ^(d-1))` of the cubes is present. So the coefficient of `y^s` in the low temperature series
has degree at most `(s/d)^(d/(d-1))` in the fugacity, with equality at `s = d ℓ^(d-1)`.

Rewriting `∑ m, c m (y) t^m / m`, the free energy per site as a series in the fugacity `t`, as a
series `g` in `y` with polynomial coefficients in `t`, the degrees grow fast enough in dimension
`d ≥ 2` for `g` to satisfy no algebraic differential equation in `t`.

## Main results

* `Ising.exists_intPolynomial_cluster_isoperimetric`: the lowest terms of the cluster polynomials.
* `Ising.exists_differentiallyTranscendental_lowTemperature`: the low temperature series is
  differentially transcendental in the fugacity.
* `Ising.exists_algebraicIndependent_iterate_derivative_lowTemperature`: the same at every
  temperature for which `y` is transcendental.
* `Ising.exists_algebraicIndependent_iterate_derivative_density`: the same for the density
  `t f'(t)` of reversed spins.
* `Ising.exists_algebraicIndependent_iterate_derivative_galoisVariable`: the same for `F (ξ)` and
  `ξ F'(ξ)`, where `f (t) = log (1 + t) - F (ξ)` and `ξ = (1 - y) t / (1 + t)²`.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.31314 (2026), Lemma G.1 and Theorem 6.6, for the cubic
  lattice. The proofs here are on large periodic lattices and in every dimension.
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

/-- The constant coefficient of a partition series over finite sets is the weight of the empty
set. -/
lemma constantCoeff_sum_monomial_card {R V : Type*} [CommSemiring R] [Fintype V]
    (w : Finset V → R) :
    constantCoeff (∑ S : Finset V, monomial #S (w S)) = w ∅ := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, map_sum, sum_eq_single ∅]
  · simp
  · exact fun S _ hS ↦ by
      rw [coeff_monomial, ite_eq_right]
      exact fun h ↦ hS (card_eq_zero.1 h.symm)
  · exact fun h ↦ absurd (mem_univ _) h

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
lemma card_mul_rpow_le_exit [Nonempty ι] {k : ℕ} {S : Finset (𝕋 k)} (hS : S.Nonempty)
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
lemma exists_cube (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (hk : ℓ < k + 3) :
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

/-- **Orders pass from the droplets to the logarithmic derivative.** Let the partition series
`F = ∑_S t^|S| w S y^(p S)` run over the finite sets of a finite type, with weights `w S` in any
commutative ring, and let `p S ≥ d |S|^((d-1)/d)` whenever `0 < |S| ≤ m`. Then the coefficient of
`t^m` in `t F' / F` has no terms below `y^(d m^((d-1)/d))`, and its term in `y^Φ` comes from the
sets of size `m` alone if `Φ < d a^((d-1)/d) + d b^((d-1)/d)` for every splitting `m = a + b`. -/
theorem coeff_logDeriv_isoperimetric {R V : Type*} [CommRing R] [Fintype V] {d m : ℕ}
    (hd0 : d ≠ 0) (hm : 1 ≤ m) (w : Finset V → R) (p : Finset V → ℕ)
    (hp : ∀ S : Finset V, S.Nonempty → #S ≤ m →
      (d : ℝ) * (#S : ℝ) ^ (((d : ℝ) - 1) / d) ≤ p S)
    {F G : (R[X])⟦X⟧}
    (hF : F = ∑ S : Finset V, monomial #S (Polynomial.C (w S) * Polynomial.X ^ p S))
    (hF0 : constantCoeff F = 1) (hGF : G * F = X * d⁄dX F) :
    (∀ j : ℕ, (j : ℝ) < d * (m : ℝ) ^ (((d : ℝ) - 1) / d) → (coeff m G).coeff j = 0) ∧
      ∀ Φ : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → a + b = m →
        (Φ : ℝ) < d * (a : ℝ) ^ (((d : ℝ) - 1) / d) + d * (b : ℝ) ^ (((d : ℝ) - 1) / d)) →
        (coeff m G).coeff Φ = m * ∑ S : Finset V with #S = m ∧ p S = Φ, w S := by
  classical
  set r : ℝ := ((d : ℝ) - 1) / d with hr
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hd0)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hd1) (Nat.cast_nonneg _)
  have hr1 : r < 1 := (div_lt_one (zero_lt_one.trans_le hd1)).2 (sub_one_lt _)
  set φ : ℕ → ℕ := fun n ↦ if 0 < n ∧ n ≤ m then ⌈(d : ℝ) * (n : ℝ) ^ r⌉₊ else 0 with hφ
  have hsub (a b : ℕ) : φ (a + b) ≤ φ a + φ b :=
    ite_add_le (fun n ↦ ⌈(d : ℝ) * (n : ℝ) ^ r⌉₊)
      (ceil_mul_rpow_add_le (Nat.cast_nonneg d) hr0 hr1.le) m a b
  have hcoeff (n : ℕ) : coeff n F =
      ∑ S : Finset V with #S = n, Polynomial.C (w S) * Polynomial.X ^ p S := by
    rw [hF, map_sum, sum_filter]
    exact sum_congr rfl fun S _ ↦ by simp only [coeff_monomial, eq_comm]
  have hdvd (n : ℕ) : Polynomial.X ^ φ n ∣ coeff n F := by
    rw [hcoeff]
    refine dvd_sum fun S hS ↦ (pow_dvd_pow _ ?_).mul_left _
    obtain rfl := (mem_filter.1 hS).2
    by_cases h : 0 < #S ∧ #S ≤ m
    · simp only [hφ, h, and_self, ite_true]
      exact Nat.ceil_le.2 (hp S (card_pos.1 h.1) h.2)
    · simp only [hφ, h, ite_false, Nat.zero_le]
  have hφm : φ m = ⌈(d : ℝ) * (m : ℝ) ^ r⌉₊ := by
    simp [hφ, show 0 < m by omega]
  have hG := PowerSeries.pow_dvd_coeff_of_mul_eq_X_mul_derivative hF0 hGF _ φ hsub hdvd m
  refine ⟨fun j hj ↦ Polynomial.X_pow_dvd_iff.1 hG j (hφm ▸ Nat.lt_ceil.2 hj), fun Φ hΦ ↦ ?_⟩
  have hstrict (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = m) : Φ < φ a + φ b := by
    have h' : (Φ : ℝ) < (φ a : ℝ) + φ b := by
      refine (hΦ a b ha hb hab).trans_le ?_
      simp only [hφ, ha, hb, show a ≤ m by omega, show b ≤ m by omega, and_self, ite_true]
      exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)
    exact_mod_cast h'
  rw [PowerSeries.coeff_coeff_eq_of_mul_eq_X_mul_derivative hF0 hGF φ hsub hdvd hstrict, hcoeff,
    Polynomial.finsetSum_coeff, ← filter_filter, sum_filter (fun S ↦ p S = Φ)]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm]

/-- The boundary `d ℓ^(d-1)` of a cube is smaller than the sum of the isoperimetric bounds of any
two parts of its volume. -/
lemma cube_lt_add_rpow {d m ℓ a b : ℕ} (hd0 : d ≠ 0) (hℓ : m = ℓ ^ d) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = m) : ((d * ℓ ^ (d - 1) : ℕ) : ℝ) <
      d * (a : ℝ) ^ (((d : ℝ) - 1) / d) + d * (b : ℝ) ^ (((d : ℝ) - 1) / d) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hd0)
  have hroot : (d : ℝ) * (m : ℝ) ^ (((d : ℝ) - 1) / d) = (d * ℓ ^ (d - 1) : ℕ) := by
    rw [hℓ]; exact mul_pow_rpow_eq hd0 ℓ
  have h := mul_lt_mul_of_pos_left
    (add_rpow_lt_add_rpow ((div_lt_one (zero_lt_one.trans_le hd1)).2 (sub_one_lt (d : ℝ))) ha hb)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0) : (0 : ℝ) < d)
  rwa [hab, hroot, mul_add] at h

/-- There is a set of size `m = ℓ ^ d` with the boundary of a cube of side `ℓ`. -/
private lemma sum_cube_pos [Nonempty ι] {k m ℓ : ℕ} (hm : 1 ≤ m) (hk : m < k + 3)
    (hℓ : m = ℓ ^ Fintype.card ι) :
    (0 : ℤ) < ∑ _S : Finset (𝕋 k) with #_S = m ∧
      p[k, _S] = Fintype.card ι * ℓ ^ (Fintype.card ι - 1), 1 := by
  have hℓ0 : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_pow Fintype.card_ne_zero] at hℓ
    omega
  obtain ⟨S, hS, hpS⟩ := exists_cube (ι := ι) k hℓ0 (by
    have := Nat.le_self_pow (Fintype.card_ne_zero (α := ι)) ℓ
    omega)
  exact sum_pos (fun _ _ ↦ one_pos) ⟨S, mem_filter.2 ⟨mem_univ _, hS.trans hℓ.symm, hpS⟩⟩

/-- **The logarithmic derivative on the periodic lattice.** Let `F = ∑ S, w S * t ^ #S` over a
commutative ring and `ψ` a homomorphism to `ℝ` which sends `w S` to the cut weight of `S` for the
bond weights `a`. On a lattice of side larger than `2 m`, `ψ` sends the `m`-th coefficient of
`t F' / F` to the number of sites times the cluster coefficient `c m`. -/
lemma map_coeff_logDeriv_periodic {A : Type*} [CommRing A] {k m : ℕ} (hm : 1 ≤ m)
    (hk : 2 * m < k + 3) (a : ι → ℝ) (ψ : A →+* ℝ) (w : Finset (𝕋 k) → A)
    (hw : ∀ S, ψ (w S) = ∏ i, ∏ z : 𝕋 k, ite (z ∈ S ↔ z + e[k] i ∈ S) (1 : ℝ) (a i))
    {F G : A⟦X⟧} (hF : F = ∑ S : Finset (𝕋 k), monomial #S (w S)) (hF0 : constantCoeff F = 1)
    (hGF : G * F = X * d⁄dX F) :
    ψ (coeff m G) = Fintype.card (𝕋 k) * C[a, m] := by
  have h1 := coeff_logDeriv_cayley_eq e[k] a hm (relation_periodic (k := k) (n := m) hk)
  have hFψ : PowerSeries.map ψ F = E[(fun S : Finset (𝕋 k) ↦
      ∏ i, ∏ z : 𝕋 k, ite (z ∈ S ↔ z + e[k] i ∈ S) (1 : ℝ) (a i)), univ] := by
    rw [hF, powerset_univ, map_sum]
    refine sum_congr rfl fun S _ ↦ PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, coeff_monomial, coeff_monomial]
    split_ifs <;> simp [hw]
  rw [← hFψ, ← PowerSeries.map_eq_logDeriv_of_mul_eq_X_mul_derivative ψ hF0 hGF,
    PowerSeries.coeff_map] at h1
  exact h1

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
    rw [hF, constantCoeff_sum_monomial_card]
    simp
  obtain ⟨G, hGF⟩ := exists_mul_eq_X_mul_derivative hF0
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
    have h1 := map_coeff_logDeriv_periodic (k := k) hm (by omega) (fun _ : ι ↦ Real.exp (-2 * K)) ψ
      (fun S ↦ Polynomial.X ^ p[k, S])
      (fun S ↦ by rw [prod_ite_eq_exp_pow, hyK]; simp [hψ]) hF hF0 hGF
    rw [← hV] at h1
    change Polynomial.eval y _ = Polynomial.eval y _
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_natCast,
      ← hyK, ← hR K, hyK]
    exact h1
  have hVpos : (0 : ℤ) < V := by exact_mod_cast Fintype.card_pos
  have hcoeff (j : ℕ) : (coeff m G).coeff j = V * R.coeff j := by
    rw [hGR, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul]
  have hF' : F = ∑ S : Finset (𝕋 k),
      monomial #S (Polynomial.C (1 : ℤ) * Polynomial.X ^ p[k, S]) := by
    simpa only [map_one, one_mul] using hF
  obtain ⟨hlow, hcube⟩ := coeff_logDeriv_isoperimetric Fintype.card_ne_zero hm (fun _ ↦ 1)
    (fun S : Finset (𝕋 k) ↦ p[k, S])
    (fun S hS hSm ↦ card_mul_rpow_le_exit hS (by omega)) hF' hF0 hGF
  refine ⟨R, hdeg, hR, fun j hj ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · have h := hlow j hj
    rw [hcoeff] at h
    exact (mul_eq_zero.1 h).resolve_left hVpos.ne'
  · have h : (0 : ℤ) < V * R.coeff (Fintype.card ι * ℓ ^ (Fintype.card ι - 1)) := by
      rw [← hcoeff, hcube _ fun a b ha hb hab ↦
        cube_lt_add_rpow Fintype.card_ne_zero hℓ ha hb hab]
      exact mul_pos (by exact_mod_cast (show 0 < m by omega))
        (sum_cube_pos (by omega) (by omega) hℓ)
    exact pos_of_mul_pos_right h hVpos.le

/-- `s ↦ (s/d)^p` has nondecreasing increments which tend to infinity, for `p > 1`. -/
lemma monotone_and_tendsto_increments_rpow {d p : ℝ} (hd : 0 < d) (hp : 1 < p) :
    (Monotone fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / d) ^ p - ((n : ℝ) / d) ^ p) ∧
      Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / d) ^ p - ((n : ℝ) / d) ^ p)
        Filter.atTop Filter.atTop := by
  set φ : ℕ → ℝ := fun n ↦ ((n : ℝ) / d) ^ p with hφ
  have hmono : Monotone fun n ↦ φ (n + 1) - φ n := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have h := (convexOn_rpow hp.le).2
      (show (n : ℝ) / d ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
      (show ((n + 2 : ℕ) : ℝ) / d ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; positivity)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    have hmid : (1 / 2 : ℝ) • ((n : ℝ) / d) + (1 / 2 : ℝ) • (((n + 2 : ℕ) : ℝ) / d) =
        ((n + 1 : ℕ) : ℝ) / d := by
      simp only [smul_eq_mul]
      push_cast
      ring
    rw [hmid] at h
    simp only [smul_eq_mul] at h
    change φ (n + 1) - φ n ≤ φ (n + 1 + 1) - φ (n + 1)
    simp only [hφ, show n + 1 + 1 = n + 2 from rfl]
    linarith
  refine ⟨hmono, ?_⟩
  -- the `n`-th increment is at least the mean of the earlier ones
  have hge (n : ℕ) : φ n / n ≤ φ (n + 1) - φ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [hφ, Nat.cast_zero, div_zero, zero_div, zero_add]
      rw [Real.zero_rpow (by linarith), sub_zero]
      positivity
    have h := Finset.sum_le_sum fun k (hk : k ∈ range n) ↦ hmono (mem_range.1 hk).le
    rw [sum_range_sub φ, sum_const, card_range, nsmul_eq_mul] at h
    have h0 : φ 0 = 0 := by simp [hφ, Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [h0, sub_zero] at h
    rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm]
    exact h
  have heq : (fun n : ℕ ↦ φ n / n) =ᶠ[Filter.atTop] fun n ↦ (n : ℝ) ^ (p - 1) / d ^ p := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hφ]
    rw [Real.div_rpow hn'.le hd.le, Real.rpow_sub_one hn'.ne']
    ring
  refine Filter.tendsto_atTop_mono hge (Filter.Tendsto.congr' heq.symm ?_)
  exact ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.rpow_pos_of_pos hd _)

/-- The series with polynomial coefficients in `t` obtained from a family of polynomials with
lowest degrees at least `d m^((d-1)/d)`, by exchanging the two variables. -/
private lemma exists_transpose {d : ℕ} (hd : 2 ≤ d) (c : ℕ → ℤ[X])
    (hlow : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, (j : ℝ) < d * (m : ℝ) ^ (((d : ℝ) - 1) / d) →
      (c m).coeff j = 0)
    (hcube : ∀ ℓ, 0 < ℓ → 0 < (c (ℓ ^ d)).coeff (d * ℓ ^ (d - 1))) :
    ∃ g : (ℚ[X])⟦X⟧, (∀ s m, (coeff s g).coeff m = ((c m).coeff s : ℚ) / m) ∧
      (∀ s, ((coeff s g).natDegree : ℝ) ≤ ((s : ℝ) / d) ^ ((d : ℝ) / (d - 1))) ∧
      ∃ᶠ s in Filter.atTop,
        ((coeff s g).natDegree : ℝ) = ((s : ℝ) / d) ^ ((d : ℝ) / (d - 1)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set p : ℝ := (d : ℝ) / (d - 1) with hp
  set N : ℕ → ℕ := fun s ↦ ⌊((s : ℝ) / d) ^ p⌋₊ with hN
  have hvan (s m : ℕ) (hm : N s < m) : (c m).coeff s = 0 := by
    have hm1 : 1 ≤ m := by omega
    refine hlow m hm1 s ?_
    have h1 := (Nat.floor_lt (by positivity)).1 hm
    have h2 := Real.rpow_lt_rpow (by positivity) h1
      (show (0 : ℝ) < ((d : ℝ) - 1) / d from div_pos hd1 hd0)
    have he : p * (((d : ℝ) - 1) / d) = 1 := by
      rw [hp]
      field_simp [hd1.ne', hd0.ne']
    rw [← Real.rpow_mul (by positivity), he, Real.rpow_one, div_lt_iff₀ hd0, mul_comm] at h2
    exact h2
  set g : (ℚ[X])⟦X⟧ := PowerSeries.mk fun s ↦
    ∑ m ∈ range (N s + 1), Polynomial.monomial m (((c m).coeff s : ℚ) / m) with hg
  have hcoeff (s m : ℕ) : (coeff s g).coeff m = ((c m).coeff s : ℚ) / m := by
    rw [hg, coeff_mk, Polynomial.finsetSum_coeff]
    have h : ∑ k ∈ range (N s + 1), (Polynomial.monomial k (((c k).coeff s : ℚ) / k)).coeff m =
        if m ∈ range (N s + 1) then ((c m).coeff s : ℚ) / m else 0 := by
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, sum_ite_eq]
    rw [h]
    split_ifs with h
    · rfl
    · rw [mem_range] at h
      rw [hvan s m (by omega), Int.cast_zero, zero_div]
  have hle (s : ℕ) : (coeff s g).natDegree ≤ N s := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ ?_
    rw [hcoeff, hvan s m hm, Int.cast_zero, zero_div]
  refine ⟨g, hcoeff, fun s ↦ (Nat.cast_le.2 (hle s)).trans (Nat.floor_le (by positivity)), ?_⟩
  refine Filter.frequently_atTop.2 fun b ↦ ?_
  set ℓ := b + 1 with hℓ
  refine ⟨d * ℓ ^ (d - 1), ?_, ?_⟩
  · have h1 := Nat.le_self_pow (show d - 1 ≠ 0 by omega) ℓ
    exact (show b ≤ ℓ ^ (d - 1) by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hφ : (((d * ℓ ^ (d - 1) : ℕ) : ℝ) / d) ^ p = (ℓ ^ d : ℕ) := by
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hd0.ne', Nat.cast_pow, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg _), Nat.cast_pred (show 0 < d by omega), hp,
      mul_div_cancel₀ _ hd1.ne', Real.rpow_natCast]
  have hdeg : (coeff (d * ℓ ^ (d - 1)) g).natDegree = ℓ ^ d := by
    refine le_antisymm ((hle _).trans_eq ?_) (Polynomial.le_natDegree_of_ne_zero ?_)
    · simp only [hN, hφ, Nat.floor_natCast]
    · rw [hcoeff]
      refine div_ne_zero (Int.cast_ne_zero.2 (hcube ℓ (by omega)).ne') (Nat.cast_ne_zero.2 ?_)
      exact (pow_pos (by omega : 0 < ℓ) d).ne'
  rw [hdeg, hφ]

/-- **The low temperature series of the Ising model is differentially transcendental in the
fugacity** (Li, Li, Qi and Sun, Theorem 6.6, for `d = 3`). Let `c m` be the cluster polynomials in
dimension `d ≥ 2`, so that `∑ m, c m (y) t^m / m` is the free energy per site, and `g` the same
series in `y`, with polynomial coefficients in `t`. Then no nonzero polynomial in `g` and its
derivatives in `t`, with coefficients of bounded degree in `t`, vanishes. -/
theorem exists_differentiallyTranscendental_lowTemperature (hd : 2 ≤ Fintype.card ι) :
    ∃ (c : ℕ → ℤ[X]) (g : (ℚ[X])⟦X⟧),
      (∀ m, 1 ≤ m → ∀ K : ℝ, C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        (c m).eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K))) ∧
      (∀ s m, (coeff s g).coeff m = ((c m).coeff s : ℚ) / m) ∧
      ∀ (r : ℕ) (P : MvPolynomial (Fin (r + 1)) (ℚ[X])⟦X⟧), P ≠ 0 →
        (∃ D, ∀ e n, (coeff n (P.coeff e)).natDegree ≤ D) →
        MvPolynomial.aeval (fun j : Fin (r + 1) ↦ (fun f : (ℚ[X])⟦X⟧ ↦ PowerSeries.mk fun n ↦
          Polynomial.derivative (coeff n f))^[(j : ℕ)] g) P ≠ 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  choose! c _ hc hlow hcube using fun m (hm : 1 ≤ m) ↦
    exists_intPolynomial_cluster_isoperimetric (ι := ι) hm
  set c' : ℕ → ℤ[X] := fun m ↦ if 1 ≤ m then c m else 0 with hc'
  obtain ⟨g, hg, hle, heq⟩ := exists_transpose hd c'
    (fun m hm j hj ↦ by simpa only [hc', hm, ite_true] using hlow m hm j hj)
    fun ℓ hℓ ↦ by
      have h1 : 1 ≤ ℓ ^ Fintype.card ι := Nat.one_le_pow _ _ hℓ
      simpa only [hc', h1, ite_true] using hcube _ h1 ℓ rfl
  refine ⟨c', g, fun m hm K ↦ by simpa only [hc', hm, ite_true] using hc m hm K, hg,
    fun r P hP hPdeg ↦ ?_⟩
  have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    linarith
  obtain ⟨hmono, hinc⟩ := monotone_and_tendsto_increments_rpow (p := (Fintype.card ι : ℝ) /
    (Fintype.card ι - 1)) hd0 ((one_lt_div hd1).2 (sub_one_lt _))
  refine PowerSeries.aeval_iterate_derivative_ne_zero_of_natDegree_growth
    (φ := fun s ↦ ((s : ℝ) / Fintype.card ι) ^ ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)))
    ?_ hmono hinc hle heq P hP hPdeg
  simp only [Nat.cast_zero, zero_div]
  exact Real.zero_rpow (div_pos hd0 hd1).ne'

/-- **The free energy at a transcendental temperature is differentially transcendental in the
fugacity** (Li, Li, Qi and Sun, Theorem 6.6, for `d = 3`). Let `d ≥ 2`, `c m` the cluster
polynomials and `y` transcendental over `ℚ`, as for all but countably many real `y`. Then the series
`∑ m, c m (y) t^m / m` and its derivatives of any order are algebraically independent over the
polynomials in `t`. -/
theorem exists_algebraicIndependent_iterate_derivative_lowTemperature (hd : 2 ≤ Fintype.card ι) :
    ∃ c : ℕ → ℤ[X],
      (∀ m, 1 ≤ m → ∀ K : ℝ, C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        (c m).eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K))) ∧
      ∀ (L : Type*) [Field L] [CharZero L] (y : L), Transcendental ℚ y → ∀ r : ℕ,
        AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j]
          (PowerSeries.mk fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m) := by
  obtain ⟨c, g, hc, hg, htr⟩ := exists_differentiallyTranscendental_lowTemperature (ι := ι) hd
  refine ⟨c, hc, fun L _ _ y hy r ↦ ?_⟩
  set F : (ℚ[X])⟦X⟧ := PowerSeries.mk fun m ↦
    Polynomial.C ((m : ℚ)⁻¹) * (c m).map (Int.castRingHom ℚ) with hF
  have hFg (s m : ℕ) : (coeff m F).coeff s = (coeff s g).coeff m := by
    rw [hF, coeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_map, hg, inv_mul_eq_div]
    rfl
  have hind := (PowerSeries.algebraicIndependent_iterate_derivative_of_transpose hFg
    (htr r)).comp _ (Fin.castSucc_injective r)
  set f : ℚ[X] →+* L := (Polynomial.aeval (R := ℚ) y).toRingHom with hf
  have hmap : PowerSeries.map f F =
      PowerSeries.mk fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m := by
    ext m
    rw [PowerSeries.coeff_map, hF, coeff_mk, coeff_mk, map_mul, div_eq_inv_mul]
    congr 1
    · simp [hf]
    · change Polynomial.aeval y ((c m).map (Int.castRingHom ℚ)) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact Subsingleton.elim _ _
  exact hmap ▸ PowerSeries.algebraicIndependent_iterate_derivative_map hind
    (transcendental_iff_injective.1 hy)

/-- Dropping the first member of an independent family indexed by `Fin (r + 1)`. -/
private lemma algebraicIndependent_succ {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {x : ℕ → S} {r : ℕ} (h : AlgebraicIndependent R fun j : Fin (r + 1) ↦ x j) :
    AlgebraicIndependent R fun j : Fin r ↦ x (j + 1) := by
  have := h.comp (Fin.succ (n := r)) (Fin.succ_injective r)
  simpa only [Function.comp_def, Fin.val_succ] using this

/-- **The density of reversed spins is differentially transcendental** (Li, Li, Qi and Sun,
Theorem 6.6). In dimension at least two, at every temperature with `y = exp (-4 K)`
transcendental, the series `t f'(t)`, where `f` is the low temperature free energy per site in the
fugacity `t`, and its derivatives are algebraically independent over the polynomials in `t`. -/
theorem exists_algebraicIndependent_iterate_derivative_density (hd : 2 ≤ Fintype.card ι) :
    ∃ c : ℕ → ℤ[X],
      (∀ m, 1 ≤ m → ∀ K : ℝ, C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        (c m).eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K))) ∧
      ∀ (L : Type*) [Field L] [CharZero L] (y : L), Transcendental ℚ y → ∀ r : ℕ,
        AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j]
          (X * d⁄dX (PowerSeries.mk fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m)) := by
  obtain ⟨c, hc, h⟩ := exists_algebraicIndependent_iterate_derivative_lowTemperature (ι := ι) hd
  exact ⟨c, hc, fun L _ _ y hy r ↦
    PowerSeries.algebraicIndependent_iterate_derivative_X_mul_derivative
      (algebraicIndependent_succ
        (x := fun n ↦ (⇑(derivative (R := L)))^[n] _) (h L y hy (r + 1)))⟩

/-- The derivatives of `(1 - y) x (1 + x)⁻²` are algebraic over the polynomials, and so are those
of `(1 + x)⁻¹`: the algebra generated by the latter is closed under differentiation. -/
private lemma isAlgebraic_adjoin_inv_one_add_X {L : Type*} [Field L] {u : L⟦X⟧}
    (hu : (1 + X) * u = 1) (a : L) :
    Algebra.IsAlgebraic L[X] (Algebra.adjoin L[X] {u}) ∧
      (∀ j, (⇑(derivative (R := L)))^[j] u ∈ Algebra.adjoin L[X] {u}) ∧
      ∀ k, (⇑(derivative (R := L)))^[k] (C a * X * u ^ 2) ∈ Algebra.adjoin L[X] {u} := by
  set M := Algebra.adjoin L[X] {u}
  have huM : u ∈ M := Algebra.subset_adjoin rfl
  have hcoe (p : L[X]) : (p : L⟦X⟧) ∈ M := by
    simpa [algebraMap_apply', Algebra.algebraMap_self] using M.algebraMap_mem p
  have hDu : d⁄dX u = -u ^ 2 := by
    have h := congrArg (d⁄dX) hu
    rw [Derivation.leibniz, map_add, derivative_X, Derivation.map_one_eq_zero, zero_add,
      smul_eq_mul, smul_eq_mul, mul_one] at h
    linear_combination u * h - d⁄dX u * hu
  have hD : ∀ v ∈ M, d⁄dX v ∈ M := by
    intro v hv
    induction hv using Algebra.adjoin_induction with
    | mem v hv =>
      obtain rfl := Set.mem_singleton_iff.1 hv
      rw [hDu]; exact neg_mem (pow_mem huM 2)
    | algebraMap p =>
      rw [algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq, derivative_coe]
      exact hcoe _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | mul v w hv' hw' hv hw =>
      rw [Derivation.leibniz]; exact add_mem (mul_mem hv' hw) (mul_mem hw' hv)
  have hiter (v : L⟦X⟧) (hv : v ∈ M) (k : ℕ) : (⇑(derivative (R := L)))^[k] v ∈ M := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  refine ⟨?_, hiter u huM, hiter _ (mul_mem (mul_mem ?_ ?_) (pow_mem huM 2))⟩
  · have hualg : IsAlgebraic L[X] u := by
      refine ⟨Polynomial.C (1 + Polynomial.X) * Polynomial.X - 1, fun h ↦ ?_, ?_⟩
      · simpa using congrArg (Polynomial.eval 0) h
      · simp [algebraMap_apply', hu]
    have : M ≤ Subalgebra.algebraicClosure L[X] L⟦X⟧ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hualg)
    exact ⟨fun b ↦ (isAlgebraic_algHom_iff M.val Subtype.val_injective).1 (this b.property)⟩
  · simpa using hcoe (Polynomial.C a)
  · simpa using hcoe Polynomial.X

/-- **The series `F (ξ)` and `ξ F'(ξ)` are differentially transcendental** (Li, Li, Qi and Sun,
Theorem 6.6).
In dimension at least two, at every temperature with `y = exp (-4 K)` transcendental, let `f` be the
low temperature free energy per site in the fugacity `t`, and let `F` be given by
`f (t) = log (1 + t) - F (ξ)` with `ξ = (1 - y) t / (1 + t)²`. Then `F` and its derivatives, and
`ξ F'(ξ)` and its derivatives, are algebraically independent over the polynomials in `ξ`. -/
theorem exists_algebraicIndependent_iterate_derivative_galoisVariable
    (hd : 2 ≤ Fintype.card ι) :
    ∃ c : ℕ → ℤ[X],
      (∀ m, 1 ≤ m → ∀ K : ℝ, C[fun _ : ι ↦ Real.exp (-2 * K), m] =
        (c m).eval₂ (Int.castRingHom ℝ) (Real.exp (-4 * K))) ∧
      ∀ (L : Type*) [Field L] [CharZero L] (y : L), Transcendental ℚ y →
        ∃ F ξ : L⟦X⟧, (1 + X) ^ 2 * ξ = PowerSeries.C (1 - y) * X ∧
          F.subst ξ = log L - PowerSeries.mk (fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m) ∧
          ∀ r : ℕ, (AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j] F) ∧
            AlgebraicIndependent L[X] fun j : Fin r ↦
              (⇑(derivative (R := L)))^[j] (X * d⁄dX F) := by
  obtain ⟨c, hc, h⟩ := exists_algebraicIndependent_iterate_derivative_lowTemperature (ι := ι) hd
  refine ⟨c, hc, fun L _ _ y hy ↦ ?_⟩
  set f : L⟦X⟧ := PowerSeries.mk fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m
  set u : L⟦X⟧ := invOfUnit (1 + X) 1 with hudef
  have hu : (1 + X) * u = 1 := mul_invOfUnit _ _ (by simp)
  have hy1 : (1 : L) - y ≠ 0 := sub_ne_zero.2 fun h1 ↦ hy (h1 ▸ isAlgebraic_one)
  set ξ : L⟦X⟧ := PowerSeries.C (1 - y) * X * u ^ 2 with hξ
  have hξ0 : constantCoeff ξ = 0 := by simp [hξ]
  have hξ1 : coeff 1 ξ = 1 - y := by
    rw [hξ, mul_right_comm, coeff_succ_mul_X]; simp [hudef]
  have hξne : ξ ≠ 0 := fun h0 ↦ hy1 (by rw [← hξ1, h0, map_zero])
  have hunit : IsUnit (coeff 1 ξ) := hξ1 ▸ hy1.isUnit
  have : CharZero L⟦X⟧ := charZero_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective
  set F : L⟦X⟧ := (log L - f).subst (ξ.substInvOfIsUnit hunit) with hF
  have hFξ : F.subst ξ = log L - f := by
    rw [hF, subst_comp_subst_apply (HasSubst.substInvOfIsUnit ξ hunit)
      (.of_constantCoeff_zero' hξ0), subst_substInvOfIsUnit_left ξ hξ0,
      ← map_algebraMap_eq_subst_X, Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  have hdef : (1 + X) ^ 2 * ξ = PowerSeries.C (1 - y) * X := by
    linear_combination PowerSeries.C (1 - y) * X * ((1 + X) * u + 1) * hu
  refine ⟨F, ξ, hdef, hFξ, fun r ↦ ?_⟩
  obtain ⟨halg, hmemu, hmemξ⟩ := isAlgebraic_adjoin_inv_one_add_X hu (1 - y)
  set M := Algebra.adjoin L[X] {u}
  suffices hF' : AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(derivative (R := L)))^[j + 1] F by
    refine ⟨hF'.iterate_of_iterate_succ (derivative (R := L)) (fun p ↦ ⟨p.derivative, ?_⟩) F,
      algebraicIndependent_iterate_derivative_X_mul_derivative hF'⟩
    simp [algebraMap_apply', Algebra.algebraMap_self, derivative_coe]
  refine (algebraicIndependent_iterate_derivative_of_subst hξ0 hξne
      (fun k ↦ (isAlgebraic_algHom_iff M.val Subtype.val_injective).2
        (halg.isAlgebraic ⟨_, hmemξ k⟩)) ?_)
  have hfind : AlgebraicIndependent M fun j : Fin r ↦ (⇑(derivative (R := L)))^[j + 1] f :=
    AlgebraicIndependent.extendScalars (S := M) (algebraicIndependent_succ
        (x := fun n ↦ (⇑(derivative (R := L)))^[n] _) (h L y hy (r + 1)))
  have hshift := hfind.smul_add_aeval_of_wellFounded (prec := (· < ·)) wellFounded_lt
    (a := fun _ ↦ -1) (fun _ ↦ neg_ne_zero.2 one_ne_zero)
    (g := fun j : Fin r ↦ MvPolynomial.C ⟨_, hmemu j⟩) (by simp)
  have hlog : d⁄dX (log L) = u := by
    have h1 := derivative_log_mul_one_add_X (A := L)
    linear_combination u * h1 - d⁄dX (log L) * hu
  have hinj : Function.Injective (algebraMap L[X] M) := fun p q hpq ↦ Polynomial.coe_injective L
    (by simpa [algebraMap_apply', Algebra.algebraMap_self] using congrArg Subtype.val hpq)
  have key (j : Fin r) : (⇑(derivative (R := L)))^[j + 1] (F.subst ξ) =
      (-1 : M) • (⇑(derivative (R := L)))^[j + 1] f + MvPolynomial.aeval
        (fun j : Fin r ↦ (⇑(derivative (R := L)))^[j + 1] f) (MvPolynomial.C
          (⟨(⇑(derivative (R := L)))^[j.val] u, hmemu j⟩ : M)) := by
    rw [hFξ, MvPolynomial.aeval_C, Function.iterate_succ_apply, map_sub, iterate_map_sub, hlog,
      ← Function.iterate_succ_apply, neg_smul, one_smul, neg_add_eq_sub]
    rfl
  rw [funext key]
  exact AlgebraicIndependent.restrictScalars hinj hshift

end Ising
