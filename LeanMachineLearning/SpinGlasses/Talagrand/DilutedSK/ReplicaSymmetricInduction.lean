/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# The induction on the number of sites behind Theorem 6.4.1

Theorem 6.4.1 of Talagrand's book bounds the transport cost `d(N, k, γ)` between the law of
`k` of the `N` magnetizations `⟨σ_i⟩` and `μ_γ^{⊗k}` by `2^{1-n} k + k³ A(n) / N` for every `n`.
The proof (end of Section 6.4, (6.97)–(6.103)) is a two-line induction on `n` once one has the
cavity estimate (6.97): for `N ≥ 2 p k²`,

`d(N, k, γ) ≤ k³ A(0) / N + B E D(N - k, r (p - 1), γ₀)`,

where `B = 4 E S e^{2S}`, `r` is a Poisson variable of mean `m ≤ 2 k γ₀` and `D(N', k', γ₀)` is
the supremum of `d(N', k', γ)` over `γ ≤ γ₀` (6.69).

This file isolates that induction: it is a statement about an arbitrary family of real numbers
`c γ N k` (the cost) satisfying `0 ≤ c ≤ 2 k` and the recursion (6.97), and contains no spin
system.  It is proved here once, so that the model-dependent estimates (Lemma 6.4.3,
Propositions 6.4.4 and 6.4.6, Lemma 6.4.7), which only have to establish (6.97), can be
developed separately.

## Main declarations

* `SpinGlasses.poisson_moment_combination_le`: `m + 3 m² + m³ ≤ 20 (γ + γ³) k³` for
  `0 ≤ m ≤ 2 k γ` and `k ≥ 1` (the crude bound (6.102) on `E r³`).
* `SpinGlasses.cost_le_of_poisson_recursion`: the induction (6.99), giving
  `c γ N k ≤ 2 · 2^{-n} k + k³ A(n) / N` for every `n`.
* `SpinGlasses.cost_le_of_poisson_recursion_of_le_half`: the case (6.66), where `A(n) ≤ 2 A(0)`
  and `n → ∞` gives `c γ N k ≤ 2 k³ A(0) / N` (6.67).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.4.1,
  (6.63)–(6.67), (6.97)–(6.103).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

/-- **The crude third-moment bound (6.102).** For a Poisson variable `r` of mean `m ≤ 2 k γ`,
`E r³ = m + 3 m² + m³ ≤ 20 (γ + γ³) k³` as soon as `k ≥ 1`. -/
theorem poisson_moment_combination_le {m k γ : ℝ} (hm : 0 ≤ m) (hmk : m ≤ 2 * k * γ) (hk : 1 ≤ k)
    (hγ : 0 ≤ γ) : m + 3 * m ^ 2 + m ^ 3 ≤ 20 * k ^ 3 * (γ + γ ^ 3) := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have h2 : m ^ 2 ≤ (2 * k * γ) ^ 2 := pow_le_pow_left₀ hm hmk 2
  have h3 : m ^ 3 ≤ (2 * k * γ) ^ 3 := pow_le_pow_left₀ hm hmk 3
  have hkk : k ≤ k ^ 3 := by nlinarith [mul_nonneg hk0 hk0, sq_nonneg (k - 1)]
  have hkk2 : k ^ 2 ≤ k ^ 3 := by nlinarith [mul_nonneg hk0 hk0]
  have hgg : γ ^ 2 ≤ γ + γ ^ 3 := by nlinarith [sq_nonneg (γ - 1), mul_nonneg hγ hγ]
  have e1 : 2 * k * γ ≤ 2 * k ^ 3 * γ := by nlinarith
  have e2 : 3 * (2 * k * γ) ^ 2 ≤ 12 * k ^ 3 * (γ + γ ^ 3) := by
    have : 3 * (2 * k * γ) ^ 2 = 12 * k ^ 2 * γ ^ 2 := by ring
    rw [this]
    have := mul_le_mul hkk2 hgg (sq_nonneg γ) (by positivity)
    nlinarith
  have e3 : (2 * k * γ) ^ 3 = 8 * k ^ 3 * γ ^ 3 := by ring
  have hg3 : 0 ≤ k ^ 3 * γ := by positivity
  have hg4 : 0 ≤ k ^ 3 * γ ^ 3 := by positivity
  nlinarith

/-- The auxiliary sequence of (6.64) is bounded below by `A₀` and so nonnegative. -/
theorem le_of_succ_eq_add_mul {A : ℕ → ℝ} {A₀ q : ℝ} (hq : 0 ≤ q) (hA₀ : 0 ≤ A₀)
    (h0 : A 0 = A₀) (hA : ∀ n, A (n + 1) = A₀ + q * A n) (n : ℕ) : A₀ ≤ A n := by
  induction n with
  | zero => exact h0.ge
  | succ n ih => rw [hA]; nlinarith [mul_nonneg hq (hA₀.trans ih)]

/-- **The induction (6.99) of Theorem 6.4.1.** Let `c γ N k` be real numbers with
`0 ≤ c ≤ 2 k` (the cost between the law of `k` magnetizations of an `N`-spin system of rate `γ`
and `μ_γ^{⊗k}`), and put `D(N', k') = sup_{γ' ≤ γ₀} c γ' N' k'`. Suppose the cavity estimate (6.97)
holds for `γ ≤ γ₀` and `N ≥ 2 p k²`: `c γ N k ≤ k³ A₀ / N + B E D(N - k, r (p - 1))` for a Poisson
number `r` of mean `m ≤ 2 k γ₀`. If `4 p γ₀ B ≤ 1` (this is (6.62), `B = 4 E S e^{2S}`),
`A₀ ≥ 4 p` and `A (n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A n`, then for every `n` and `N ≥ p`,
`c γ N k ≤ 2^{1-n} k + k³ A n / N`. -/
theorem cost_le_of_poisson_recursion {p : ℕ} (hp : 1 ≤ p) {γ₀ : ℝ≥0} {B A₀ : ℝ} (hB : 0 ≤ B)
    (hBγ : 4 * p * γ₀ * B ≤ 1) (hA₀ : 4 * p ≤ A₀) {A : ℕ → ℝ} (hA0 : A 0 = A₀)
    (hA : ∀ n, A (n + 1) = A₀ + 40 * p ^ 3 * (γ₀ + γ₀ ^ 3) * B * A n)
    {c : ℝ≥0 → ℕ → ℕ → ℝ} (hc0 : ∀ γ N k, 0 ≤ c γ N k) (hc2 : ∀ γ N k, c γ N k ≤ 2 * k)
    (hrec : ∀ γ ≤ γ₀, ∀ N k : ℕ, 2 * p * k ^ 2 ≤ N → ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧
      c γ N k ≤ k ^ 3 * A₀ / N + B * ∫ r : ℕ,
        (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * (p - 1))) ∂poissonMeasure m)
    (n N k : ℕ) (γ : ℝ≥0) (hγ : γ ≤ γ₀) (hN : p ≤ N) :
    c γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hA00 : 0 ≤ A₀ := by linarith
  have hq : 0 ≤ 40 * (p : ℝ) ^ 3 * (γ₀ + γ₀ ^ 3) * B := by positivity
  have hAn : ∀ n, A₀ ≤ A n := fun n =>
    le_of_succ_eq_add_mul (A := A) (q := 40 * (p : ℝ) ^ 3 * (γ₀ + γ₀ ^ 3) * B) hq hA00 hA0
      hA n
  have hAn0 : ∀ n, 0 ≤ A n := fun n => hA00.trans (hAn n)
  induction n generalizing N k γ with
  | zero =>
    simp only [pow_zero, mul_one, hA0]
    have : 0 ≤ (k : ℝ) ^ 3 * A₀ / N := by positivity
    linarith [hc2 γ N k]
  | succ n ih =>
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hp hN
    have hrhs : 0 ≤ (k : ℝ) ^ 3 * A (n + 1) / N := by have := hAn0 (n + 1); positivity
    by_cases hk : 2 * p * k ^ 2 ≤ N
    swap
    · -- Nothing to prove: `c ≤ 2 k` and the second term is already at least `2 k`.
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have := hc2 γ N 0
        simp only [Nat.cast_zero, mul_zero] at this ⊢
        simpa using this
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hlt : (N : ℝ) < 2 * p * k ^ 2 := by exact_mod_cast not_le.1 hk
      have h1 : 2 * (k : ℝ) ≤ k ^ 3 * A₀ / N := by
        rw [le_div_iff₀ hNpos]
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) (sub_nonneg.2 hk1'),
          mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) (sub_nonneg.2 hA₀)]
      have h2 : (k : ℝ) ^ 3 * A₀ / N ≤ k ^ 3 * A (n + 1) / N := by
        gcongr
        exact (hAn (n + 1))
      have : 0 ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) * k := by positivity
      linarith [hc2 γ N k]
    obtain ⟨m, hm, hcm⟩ := hrec γ hγ N k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have := hc2 γ N 0
      simp only [Nat.cast_zero, mul_zero] at this ⊢
      simpa using this
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkN : 2 * k ≤ N := by nlinarith
    have hpk : p ≤ p * k := Nat.le_mul_of_pos_right p hk1
    have hkp : k ≤ p * k := Nat.le_mul_of_pos_left k hp
    have hpk2 : p * k ≤ p * k ^ 2 := by
      rw [pow_two, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hk1
    have hpkN : p + k ≤ N := by nlinarith
    have hNk : p ≤ N - k := by omega
    have hNk' : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 2 * (N - k))
    have hMpos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hp hNk
    have : Nonempty {γ' : ℝ≥0 // γ' ≤ γ₀} := ⟨⟨γ₀, le_rfl⟩⟩
    have hDbdd : ∀ k' : ℕ, BddAbove
        (Set.range fun γ' : {γ' : ℝ≥0 // γ' ≤ γ₀} => c γ' (N - k) k') := fun k' =>
      ⟨2 * k', by rintro _ ⟨γ', rfl⟩; exact hc2 _ _ _⟩
    have hD0 : ∀ k' : ℕ, 0 ≤ ⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) k' := fun k' =>
      (hc0 γ₀ (N - k) k').trans (le_ciSup (hDbdd k') ⟨γ₀, le_rfl⟩)
    have hD2 : ∀ k' : ℕ, (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) k') ≤ 2 * k' := fun k' =>
      ciSup_le fun γ' => hc2 _ _ _
    have hDn : ∀ k' : ℕ, (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) k') ≤
        2 * (1 / 2) ^ n * k' + (k' : ℝ) ^ 3 * A n / ((N - k : ℕ) : ℝ) := fun k' =>
      ciSup_le fun γ' => ih (N - k) k' γ' γ'.2 hNk
    have hpq : (((p - 1 : ℕ)) : ℝ) ≤ p := Nat.cast_le.2 (Nat.sub_le p 1)
    have hpq0 : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpt : ∀ r : ℕ, (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * (p - 1))) ≤
        2 * (1 / 2) ^ n * p * r + 2 * p ^ 3 * A n / N * (r : ℝ) ^ 3 := by
      intro r
      refine (hDn _).trans ?_
      rw [Nat.cast_mul]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have hx : 0 ≤ ((r : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 3 * A n := by
        have := hAn0 n; positivity
      have h1 : 2 * (1 / 2) ^ n * ((r : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 2 * (1 / 2) ^ n * p * r := by
        have : (0 : ℝ) ≤ 2 * (1 / 2) ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq hr) this]
      have h2 : ((r : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 3 * A n / ((N - k : ℕ) : ℝ) ≤
          2 * p ^ 3 * A n / N * (r : ℝ) ^ 3 := by
        rw [div_le_iff₀ hMpos]
        have hA3 : ((r : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 3 ≤ (r * p) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpq hr) 3
        have hAA := hAn0 n
        have : ((r : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 3 * A n ≤ (r * p) ^ 3 * A n :=
          mul_le_mul_of_nonneg_right hA3 hAA
        have h3 : (r * (p : ℝ)) ^ 3 * A n = (2 * p ^ 3 * A n / N * (r : ℝ) ^ 3) * (N / 2) := by
          field_simp
        have hNM : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by linarith
        have h4 : 0 ≤ 2 * (p : ℝ) ^ 3 * A n / N * (r : ℝ) ^ 3 := by positivity
        calc _ ≤ (r * (p : ℝ)) ^ 3 * A n := this
          _ = _ := h3
          _ ≤ _ := mul_le_mul_of_nonneg_left hNM h4
      linarith
    have hi1 : Integrable (fun r : ℕ => ⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀},
        c γ' (N - k) (r * (p - 1))) (poissonMeasure m) := by
      refine Integrable.mono' ((integrable_id_poissonMeasure m).const_mul (2 * p))
        measurable_from_nat.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (hD0 _)]
      refine (hD2 _).trans ?_
      rw [Nat.cast_mul]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hpq hr]
    have hi2 : Integrable (fun r : ℕ => 2 * (1 / 2) ^ n * p * (r : ℝ) +
        2 * p ^ 3 * A n / N * (r : ℝ) ^ 3) (poissonMeasure m) :=
      ((integrable_id_poissonMeasure m).const_mul _).add
        ((integrable_pow_natCast_poissonMeasure m 3).const_mul _)
    have hI := integral_mono hi1 hi2 hpt
    rw [integral_add ((integrable_id_poissonMeasure m).const_mul _)
      ((integrable_pow_natCast_poissonMeasure m 3).const_mul _), integral_const_mul,
      integral_const_mul, integral_id_poissonMeasure, integral_cube_poissonMeasure] at hI
    have hm0 : (0 : ℝ) ≤ m := m.2
    have hγ0 : (0 : ℝ) ≤ γ₀ := γ₀.2
    have hmom := poisson_moment_combination_le hm0 hm hk1' hγ0
    have hh : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    have hT1 : B * (2 * (1 / 2) ^ n * p * m) ≤ (1 / 2) ^ n * k := by
      have e : B * (2 * (1 / 2) ^ n * p * m) ≤ B * (2 * (1 / 2) ^ n * p * (2 * k * γ₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hB
      have e2 : B * (2 * (1 / 2) ^ n * p * (2 * k * γ₀)) =
          ((1 / 2) ^ n * k) * (4 * p * γ₀ * B) := by ring
      have e3 : ((1 / 2) ^ n * k) * (4 * p * γ₀ * B) ≤ ((1 / 2) ^ n * k) * 1 :=
        mul_le_mul_of_nonneg_left hBγ (by positivity)
      linarith
    have hT2 : B * (2 * p ^ 3 * A n / N * (m + 3 * (m : ℝ) ^ 2 + (m : ℝ) ^ 3)) ≤
        k ^ 3 / N * (40 * p ^ 3 * (γ₀ + γ₀ ^ 3) * B * A n) := by
      have := hAn0 n
      have e : 2 * (p : ℝ) ^ 3 * A n / N * (m + 3 * (m : ℝ) ^ 2 + (m : ℝ) ^ 3) ≤
          2 * (p : ℝ) ^ 3 * A n / N * (20 * (k : ℝ) ^ 3 * (γ₀ + γ₀ ^ 3)) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
      calc _ ≤ B * (2 * (p : ℝ) ^ 3 * A n / N * (20 * (k : ℝ) ^ 3 * (γ₀ + γ₀ ^ 3))) :=
            mul_le_mul_of_nonneg_left e hB
        _ = _ := by ring
    have hAn1 := hA n
    calc c γ N k ≤ (k : ℝ) ^ 3 * A₀ / N + B * ∫ r : ℕ,
          (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * (p - 1))) ∂poissonMeasure m := hcm
      _ ≤ (k : ℝ) ^ 3 * A₀ / N + B * (2 * (1 / 2) ^ n * p * m +
          2 * p ^ 3 * A n / N * (m + 3 * (m : ℝ) ^ 2 + (m : ℝ) ^ 3)) := by
        gcongr
      _ ≤ (k : ℝ) ^ 3 * A₀ / N + ((1 / 2) ^ n * k +
          k ^ 3 / N * (40 * p ^ 3 * (γ₀ + γ₀ ^ 3) * B * A n)) := by
        rw [mul_add]; linarith
      _ = _ := by rw [hAn1]; ring

/-- An affine recursion with nonnegative coefficient at most `1/2` stays below twice its
nonnegative initial value. -/
theorem le_two_mul_of_succ_eq_add_mul {A : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hzero : A 0 = a) (hsucc : ∀ n, A (n + 1) = a + c * A n) :
    ∀ n, A n ≤ 2 * a := by
  intro n
  induction n with
  | zero => rw [hzero]; linarith
  | succ n ih =>
    rw [hsucc]
    nlinarith [mul_le_mul_of_nonneg_left ih hc, mul_le_mul_of_nonneg_right hc' ha]

/-- **(6.66) and (6.67).** If moreover the ratio `40 p³ (γ₀ + γ₀³) B` of the recursion for `A` is
at most `1/2`, then `A n ≤ 2 A₀` for every `n`, and letting `n → ∞` in
`cost_le_of_poisson_recursion` gives `c γ N k ≤ 2 k³ A₀ / N`. -/
theorem cost_le_of_poisson_recursion_of_le_half {p : ℕ} (hp : 1 ≤ p) {γ₀ : ℝ≥0} {B A₀ : ℝ}
    (hB : 0 ≤ B) (hBγ : 4 * p * γ₀ * B ≤ 1) (hA₀ : 4 * p ≤ A₀)
    (hq : 40 * (p : ℝ) ^ 3 * (γ₀ + γ₀ ^ 3) * B ≤ 1 / 2) {A : ℕ → ℝ} (hA0 : A 0 = A₀)
    (hA : ∀ n, A (n + 1) = A₀ + 40 * p ^ 3 * (γ₀ + γ₀ ^ 3) * B * A n)
    {c : ℝ≥0 → ℕ → ℕ → ℝ} (hc0 : ∀ γ N k, 0 ≤ c γ N k) (hc2 : ∀ γ N k, c γ N k ≤ 2 * k)
    (hrec : ∀ γ ≤ γ₀, ∀ N k : ℕ, 2 * p * k ^ 2 ≤ N → ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧
      c γ N k ≤ k ^ 3 * A₀ / N + B * ∫ r : ℕ,
        (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * (p - 1))) ∂poissonMeasure m)
    (N k : ℕ) (γ : ℝ≥0) (hγ : γ ≤ γ₀) (hN : p ≤ N) :
    c γ N k ≤ 2 * k ^ 3 * A₀ / N := by
  have hA00 : 0 ≤ A₀ := by
    have : (0 : ℝ) ≤ 4 * p := by positivity
    linarith
  have hA2 := le_two_mul_of_succ_eq_add_mul hA00 (by positivity) hq hA0 hA
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * k + k ^ 3 * (2 * A₀) / N)
      Filter.atTop (nhds (2 * 0 * k + k ^ 3 * (2 * A₀) / N)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).mul_const (k : ℝ)).add_const _
  have h := ge_of_tendsto' hlim fun n => by
    refine (cost_le_of_poisson_recursion hp hB hBγ hA₀ hA0 hA hc0 hc2 hrec n N k γ hγ hN).trans ?_
    gcongr
    exact hA2 n
  rw [mul_zero, zero_mul, zero_add] at h
  calc c γ N k ≤ _ := h
    _ = _ := by ring

end SpinGlasses
