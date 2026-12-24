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
* `SpinGlasses.mul_poisson_mean_le`: the arithmetic of the induction step (6.103).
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
  nlinarith

/-- The auxiliary sequence of (6.64) is bounded below by `A₀` and so nonnegative. -/
theorem le_of_succ_eq_add_mul {A : ℕ → ℝ} {A₀ q : ℝ} (hq : 0 ≤ q) (hA₀ : 0 ≤ A₀)
    (h0 : A 0 = A₀) (hA : ∀ n, A (n + 1) = A₀ + q * A n) (n : ℕ) : A₀ ≤ A n := by
  induction n with
  | zero => exact h0.ge
  | succ n ih => rw [hA]; nlinarith [mul_nonneg hq (hA₀.trans ih)]

/-- In the range `N ≤ 2 p k²`, where (6.97) is not available, the bound of (6.99) is trivial: its
second term is at least `2 k`. -/
theorem two_mul_le_cube_mul_div {p k N A₀ : ℝ} (hk : 0 ≤ k) (hN : 0 < N) (hNk : N ≤ 2 * p * k ^ 2)
    (hA₀ : 4 * p ≤ A₀) : 2 * k ≤ k ^ 3 * A₀ / N := by
  rw [le_div_iff₀ hN]
  have h1 := mul_le_mul_of_nonneg_left hNk (by positivity : 0 ≤ 2 * k)
  have h2 := mul_le_mul_of_nonneg_left hA₀ (by positivity : 0 ≤ k ^ 3)
  linarith only [h1, h2]

/-- The bound of (6.99) for `x ≤ r p` spins out of `M ≥ N / 2`, as a function of `r`. -/
theorem two_mul_mul_add_cube_mul_div_le {q x r p a M N : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hxr : x ≤ r * p) (ha : 0 ≤ a) (hN : 0 < N) (hNM : N ≤ 2 * M) :
    2 * q * x + x ^ 3 * a / M ≤ 2 * q * p * r + 2 * p ^ 3 * a / N * r ^ 3 := by
  have h1 : 2 * q * x ≤ 2 * q * (r * p) := by gcongr
  have h2 : x ^ 3 * a / M ≤ (r * p) ^ 3 * a / (N / 2) :=
    div_le_div₀ (mul_nonneg (pow_nonneg (hx.trans hxr) 3) ha)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxr 3) ha) (half_pos hN) (by linarith)
  calc _ ≤ 2 * q * (r * p) + (r * p) ^ 3 * a / (N / 2) := add_le_add h1 h2
    _ = _ := by field_simp

/-- **The induction step (6.103), after averaging over the Poisson variable.** If `m ≤ 2 k γ` and
`4 p γ B ≤ 1`, then `B` times the mean of the bound of (6.99) at level `n`, with `q = 2^{-n}` and
`a = A n`, is at most `q k + k³ (40 p³ (γ + γ³) B a) / N`. -/
theorem mul_poisson_mean_le {B q p m k γ a N : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hmk : m ≤ 2 * k * γ) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hN : 0 < N)
    (hBγ : 4 * p * γ * B ≤ 1) :
    B * (2 * q * p * m + 2 * p ^ 3 * a / N * (m + 3 * m ^ 2 + m ^ 3)) ≤
      q * k + k ^ 3 * (40 * p ^ 3 * (γ + γ ^ 3) * B * a) / N := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  calc _ ≤ B * (2 * q * p * (2 * k * γ) + 2 * p ^ 3 * a / N * (20 * k ^ 3 * (γ + γ ^ 3))) := by
        gcongr
        exact poisson_moment_combination_le hm hmk hk hγ
    _ = q * k * (4 * p * γ * B) + k ^ 3 * (40 * p ^ 3 * (γ + γ ^ 3) * B * a) / N := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (mul_nonneg hq hk0) hBγ) le_rfl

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
  have hAn := le_of_succ_eq_add_mul (by positivity) hA00 hA0 hA
  have hAn0 (n : ℕ) : 0 ≤ A n := hA00.trans (hAn n)
  induction n generalizing N k γ with
  | zero =>
    simp only [pow_zero, mul_one, hA0]
    have : 0 ≤ (k : ℝ) ^ 3 * A₀ / N := by positivity
    linarith [hc2 γ N k]
  | succ n ih =>
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hp hN
    by_cases hk : 1 ≤ k ∧ 2 * p * k ^ 2 ≤ N
    swap
    · -- Nothing to prove: `c ≤ 2 k` and the second term is already at least `2 k`.
      have h1 : 2 * (k : ℝ) ≤ k ^ 3 * A₀ / N := by
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · simp
        · exact two_mul_le_cube_mul_div k.cast_nonneg hNpos
            (by exact_mod_cast (not_le.1 fun h => hk ⟨hk1, h⟩).le) hA₀
      have h2 : (k : ℝ) ^ 3 * A₀ / N ≤ k ^ 3 * A (n + 1) / N := by gcongr; exact hAn (n + 1)
      have : 0 ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) * k := by positivity
      linarith [hc2 γ N k]
    obtain ⟨hk1, hk⟩ := hk
    obtain ⟨m, hm, hcm⟩ := hrec γ hγ N k hk
    have hpk : p * 1 ≤ p * k ^ 2 := Nat.mul_le_mul_left p (Nat.one_le_pow _ _ hk1)
    have hkk : k ≤ p * k ^ 2 :=
      (Nat.le_self_pow two_ne_zero k).trans (Nat.le_mul_of_pos_left _ hp)
    have hk' : 2 * (p * k ^ 2) ≤ N := by rwa [← mul_assoc]
    have hNk : p ≤ N - k := by omega
    have hNk' : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by exact_mod_cast (by lia : N ≤ 2 * (N - k))
    have : Nonempty {γ' : ℝ≥0 // γ' ≤ γ₀} := ⟨⟨γ₀, le_rfl⟩⟩
    have hpt (r : ℕ) : ‖⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) (r * (p - 1))‖ ≤
        2 * (1 / 2) ^ n * p * r + 2 * p ^ 3 * A n / N * (r : ℝ) ^ 3 := by
      rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => hc0 _ _ _)]
      refine (ciSup_le fun γ' : {γ' : ℝ≥0 // γ' ≤ γ₀} =>
        ih (N - k) (r * (p - 1)) γ' γ'.property hNk).trans ?_
      refine two_mul_mul_add_cube_mul_div_le (by positivity) (Nat.cast_nonneg _) ?_ (hAn0 n) hNpos
        hNk'
      exact_mod_cast Nat.mul_le_mul_left r (Nat.sub_le p 1)
    have hI := (Real.le_norm_self _).trans
      (norm_integral_poissonMeasure_le_of_norm_le_add_cube hpt m)
    calc c γ N k ≤ _ := hcm
      _ ≤ (k : ℝ) ^ 3 * A₀ / N + B * (2 * (1 / 2) ^ n * p * m +
          2 * p ^ 3 * A n / N * (m + 3 * (m : ℝ) ^ 2 + (m : ℝ) ^ 3)) := by gcongr
      _ ≤ (k : ℝ) ^ 3 * A₀ / N + ((1 / 2) ^ n * k +
          k ^ 3 * (40 * p ^ 3 * (γ₀ + γ₀ ^ 3) * B * A n) / N) := by
        gcongr
        exact mul_poisson_mean_le hB (by positivity) (by positivity) m.val_nonneg hm
          (by exact_mod_cast hk1) γ₀.val_nonneg (hAn0 n) hNpos hBγ
      _ = _ := by rw [hA n]; ring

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

/-- **The limit `n → ∞` in (6.66).** A number that is at most `2 (1/2)ⁿ k + k³ A n / N` for every
`n`, where `A` follows an affine recursion with nonnegative coefficient at most `1/2` and initial
value `a ≥ 0`, is at most `2 k³ a / N`. -/
theorem le_two_mul_cube_mul_div_of_forall_le {A : ℕ → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hzero : A 0 = a) (hsucc : ∀ n, A (n + 1) = a + c * A n) {x : ℝ} {k N : ℕ}
    (h : ∀ n, x ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N) : x ≤ 2 * k ^ 3 * a / N := by
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * k + k ^ 3 * (2 * a) / N)
      Filter.atTop (nhds (2 * 0 * k + k ^ 3 * (2 * a) / N)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).mul_const (k : ℝ)).add_const _
  refine (ge_of_tendsto' hlim fun n => (h n).trans ?_).trans_eq (by ring)
  gcongr
  exact le_two_mul_of_succ_eq_add_mul ha hc hc' hzero hsucc n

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
  have hA00 : 0 ≤ A₀ := (by positivity : (0 : ℝ) ≤ 4 * p).trans hA₀
  exact le_two_mul_cube_mul_div_of_forall_le hA00 (by positivity) hq hA0 hA fun n =>
    cost_le_of_poisson_recursion hp hB hBγ hA₀ hA0 hA hc0 hc2 hrec n N k γ hγ hN

end SpinGlasses
