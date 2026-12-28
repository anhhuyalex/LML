/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents

/-!
# Elementary estimates for powers of a sum

Most of the polynomial estimates hold in any linearly ordered commutative ring or field.

* `Finset.sum_pow_le_card_pow_mul_sum_pow`: `(∑ i ∈ s, f i)^m ≤ |s|^(m-1) ∑ i ∈ s, f i^m` for
  nonnegative `f`, the natural-exponent power-mean bound, and its three-term case `add_add_pow_le`.
* `add_pow_le_mul_pow_add_mul_pow`: a weighted (Young type) form of `add_pow_le`,
  `(a + b)^n ≤ (1 + θ)^(n-1) a^n + (1 + θ⁻¹)^(n-1) b^n`.
* `pow_add_sub_pow_sub_le`: for an odd exponent the symmetric difference of `a ± x` is controlled
  by `n x (|a| + x)^(n-1)`.
* `prod_abs_le_sum_pow`: the crude arithmetic-geometric inequality `∏ |a_j| ≤ ∑ |a_j|^n` for `n`
  numbers.
* `rpow_mul_rpow_le_of_le`, `mul_sq_le_cube_third`, `add_pow_three_le`: weighted AM-GM and the cubic
  Young-type inequalities; `Real.mul_rpow_half_le`: `(u v)^{p/2} ≤ (u^p + v^p)/2` for `u, v ≥ 0`.
* `abs_pow_le_of_abs_sub_le`, `abs_pow_succ_sub_pow_succ_le_of_abs_sub_le`,
  `abs_pow_succ_mul_sub_pow_succ_mul_le`: powers of two numbers at distance at most `c`.
* `abs_pow_succ_le_add_indicator`: `|x|^(n+1) ≤ t |x|^n + A^(n+1) 1{t ≤ |x|}` for `|x| ≤ A`.
* `Real.pow_mul_pow_rpow_div_le_add`: `(a^k b^l)^{n/(k+l)} ≤ a^n + b^n` for `a, b ≥ 0`.
* `pow_succ_sub_pow_sub_mul_le`: the second order Taylor remainder of a power,
  `0 ≤ (u+1)^{p+2} - u^{p+2} - (p+2) u^{p+1} ≤ (p+2)(p+1)(u+1)^p` for `u ≥ 0`.
* `Real.rpow_sub_rpow_le_mul_sub`, `Real.add_rpow_le_two_rpow_mul`,
  `Real.sq_abs_rpow_half_sub_le`: real powers of a difference and of a sum, and the powers
  `|a| ^ (p / 2)` and `|b| ^ (p / 2)` of two numbers at distance at most `d`.
* `Real.le_rpow_add_of_le_mul_rpow_add`: absorption of a lower power of `X` in a bound for `X`.
* `Real.pow_le_factorial_mul_exp`: `y^r ≤ r! exp y` for `y ≥ 0` (a one-line form of
  `Real.pow_div_factorial_le_exp`, used to bound moments by exponential moments).
* `abs_inv_succ_mul_sum_sub_le`: a sum of `m` errors of order `(N+1)^(-(k+1)/2)`, multiplied by
  `(N+1)⁻¹`, has order `(N+1)^(-(k+3)/2)`.
* `le_mul_of_forall_holderConjugate`: Hölder bounds for all conjugate exponents give the bound for
  the exponents `∞` and `1`.
-/

@[expose] public section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weighted AM-GM for a natural power and its complementary real exponent. -/
theorem Real.pow_mul_rpow_sub_div_le_add {x y : ℝ} {m n : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) (hmn : m ≤ n) :
    x ^ m * y ^ (((n - m : ℕ) : ℝ) / n) ≤ x ^ n + y := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw : (m : ℝ) / n ≤ 1 := (div_le_one hnR).2 (Nat.cast_le.mpr hmn)
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (Nat.cast_nonneg m) hnR.le)
    (sub_nonneg.mpr hw) (pow_nonneg hx n) hy
    (show (m : ℝ) / n + (1 - (m : ℝ) / n) = 1 by ring)
  have hxw : (x ^ n) ^ ((m : ℝ) / n) = x ^ m := by
    rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx,
      show (n : ℝ) * ((m : ℝ) / n) = m by field_simp, Real.rpow_natCast]
  have hsub : 1 - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hmn]; field_simp
  rw [hxw, hsub] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left (pow_nonneg hx n) hw)
    (mul_le_of_le_one_left hy ((div_le_one hnR).2 (Nat.cast_le.mpr (Nat.sub_le n m)))))

/-- A uniform variance bound controls all powers of its square root at any positive scale. -/
theorem Real.sqrt_div_pow_le {x v B : ℝ} (hx : 0 < x) (hv : 0 ≤ v) (hB : v ≤ B)
    (n : ℕ) : Real.sqrt (v / x) ^ n ≤ Real.sqrt B ^ n / x ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_div hv, div_pow]
  have he : Real.sqrt x ^ n = x ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ hx.le, Real.rpow_natCast]
  rw [he]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hB) n) (by positivity)

/-- **Weighted power inequality.** For `a, b ≥ 0` and `θ > 0`,
`(a + b)^n ≤ (1 + θ)^(n-1) a^n + (1 + θ⁻¹)^(n-1) b^n` (for `n = 0` it reads `1 ≤ 2`).
Convexity of `t ↦ t^n` applied with the weights `1/(1+θ)` and `θ/(1+θ)`; `θ = 1` recovers
`add_pow_le`. Valid in any linearly ordered field. -/
theorem add_pow_le_mul_pow_add_mul_pow {a b θ : 𝕜} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ)
    (n : ℕ) :
    (a + b) ^ n ≤ (1 + θ) ^ (n - 1) * a ^ n + (1 + θ⁻¹) ^ (n - 1) * b ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have h1 : (0 : 𝕜) < 1 + θ := by linarith
  have hw1 : 0 ≤ 1 / (1 + θ) := by positivity
  have hw2 : 0 ≤ θ / (1 + θ) := by positivity
  have hw : 1 / (1 + θ) + θ / (1 + θ) = 1 := by field_simp
  have hconv := (convexOn_pow n).2 (x := (1 + θ) * a) (y := (1 + θ) / θ * b)
    (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) hw1 hw2 hw
  simp only [smul_eq_mul] at hconv
  have hsum : 1 / (1 + θ) * ((1 + θ) * a) + θ / (1 + θ) * ((1 + θ) / θ * b) = a + b := by
    field_simp
  rw [hsum] at hconv
  refine hconv.trans (le_of_eq ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, mul_pow, div_pow, one_div]
  have hθ' : θ ≠ 0 := hθ.ne'
  have h1' : (1 + θ) ≠ 0 := h1.ne'
  have e : (1 + θ⁻¹) = (1 + θ) / θ := by
    field_simp
    ring
  rw [e, div_pow]
  field_simp
  ring_nf

/-- **Power of absolute sum bounded by sum of powers:**
`|x + y|^n ≤ 2^(n-1) (|x|^n + |y|^n)`, in any linearly ordered commutative ring. -/
theorem abs_add_pow_le (x y : R) (n : ℕ) :
    |x + y| ^ n ≤ 2 ^ (n - 1) * (|x| ^ n + |y| ^ n) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le x y) n).trans
    (add_pow_le (abs_nonneg x) (abs_nonneg y) n)


/-- For an odd exponent `n` and `x ≥ 0`, half the difference `(a + x)^n - (a - x)^n` is
nonnegative and at most `n x (|a| + x)^(n-1)`. Valid in any linearly ordered field. -/
theorem pow_add_sub_pow_sub_le {n : ℕ} (hn : Odd n) (a : 𝕜) {x : 𝕜} (hx : 0 ≤ x) :
    0 ≤ ((a + x) ^ n - (a - x) ^ n) / 2 ∧
      ((a + x) ^ n - (a - x) ^ n) / 2 ≤ n * x * (|a| + x) ^ (n - 1) := by
  refine ⟨?_, ?_⟩
  · have : (a - x) ^ n ≤ (a + x) ^ n := hn.pow_le_pow.2 (by linarith)
    linarith
  · have h := abs_pow_sub_pow_le (a + x) (a - x) n
    have hmax : max |a + x| |a - x| ≤ |a| + x := max_le
      ((abs_add_le _ _).trans (by rw [abs_of_nonneg hx]))
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hx]))
    have hd : |a + x - (a - x)| = 2 * x := by
      rw [show a + x - (a - x) = 2 * x by ring, abs_of_nonneg (by linarith)]
    rw [hd] at h
    have h2 : ((a + x) ^ n - (a - x) ^ n) ≤ 2 * x * n * (|a| + x) ^ (n - 1) :=
      (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _) (by positivity)))
    linarith

/-- The odd-power estimate `pow_add_sub_pow_sub_le` around a point `D` with `|D| ≤ |A| + x`. -/
theorem abs_pow_add_sub_pow_sub_div_two_le {A D x : 𝕜} (hx : 0 ≤ x) (hD : |D| ≤ |A| + x)
    (k : ℕ) : |((D + x) ^ (2 * k + 1) - (D - x) ^ (2 * k + 1)) / 2| ≤
      (2 * k + 1) * x * (|A| + 2 * x) ^ (2 * k) := by
  obtain ⟨h0, h1⟩ := pow_add_sub_pow_sub_le (n := 2 * k + 1) ⟨k, rfl⟩ D hx
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity)

/-- **Hölder absorption.** If `Z ≤ c^p V` for a Hölder conjugate pair `(p, r)` and `c, V, Z ≥ 0`,
then `Z^(1/p) V^(1/r) ≤ c V`: the powers of `V` recombine to `V^(1/p + 1/r) = V`. -/
theorem rpow_mul_rpow_le_mul_of_le_rpow_mul {p r : ℝ} (hpr : p.HolderConjugate r) {c V Z : ℝ}
    (hc : 0 ≤ c) (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hZV : Z ≤ c ^ p * V) :
    Z ^ (1 / p) * V ^ (1 / r) ≤ c * V := by
  have h1 : Z ^ (1 / p) ≤ (c ^ p * V) ^ (1 / p) :=
    Real.rpow_le_rpow hZ hZV (by have := hpr.one_div_pos; linarith)
  have h2 : (c ^ p * V) ^ (1 / p) = c * V ^ (1 / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) hV, ← Real.rpow_mul hc,
      mul_one_div_cancel hpr.ne_zero, Real.rpow_one]
  have h3 : V ^ (1 / p) * V ^ (1 / r) = V := by
    by_cases hV0 : V = 0
    · subst hV0
      rw [Real.zero_rpow hpr.one_div_ne_zero, zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne hV (Ne.symm hV0)),
        show 1 / p + 1 / r = 1 by simpa [one_div] using hpr.inv_add_inv_eq_one, Real.rpow_one]
  calc Z ^ (1 / p) * V ^ (1 / r) ≤ c * V ^ (1 / p) * V ^ (1 / r) :=
        mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.rpow_nonneg hV _)
    _ = c * V := by rw [mul_assoc, h3]

/-- `exp (1/2) ≤ 2`. -/
theorem Real.exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

/-- `(1 + 1/(4k))^(2k-1) ≤ 2` in any linearly ordered field, by Bernoulli's inequality for
`1 - 1/(4k)`. For `k = 0` the left side is `1`. -/
theorem one_add_inv_four_mul_pow_le_two (k : ℕ) :
    (1 + 1 / (4 * (k : 𝕜))) ^ (2 * k - 1) ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  set x : 𝕜 := 1 / (4 * (k : 𝕜)) with hx
  have hk0 : (0 : 𝕜) < k := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have : (1 : 𝕜) ≤ k := by exact_mod_cast hk
    linarith
  have hnx : ((2 * k - 1 : ℕ) : 𝕜) * x ≤ 1 / 2 := by
    rw [Nat.cast_sub (by omega), hx]
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb := one_add_mul_le_pow (a := -x) (by linarith) (2 * k - 1)
  have hprod : (1 + x) ^ (2 * k - 1) * (1 + -x) ^ (2 * k - 1) ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hp : 0 ≤ (1 + x) ^ (2 * k - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb hp]

/-- **Even power of a perturbed absolute value.** For `b ≥ 0`,
`(|a| + b)^(2k) ≤ 2 a^(2k) + (1 + 4k)^(2k-1) b^(2k)` in any linearly ordered field, the case
`θ = 1/(4k)` of `add_pow_le_mul_pow_add_mul_pow` (for `k = 0` both sides are `1` and `3`). -/
theorem abs_add_pow_two_mul_le {k : ℕ} (a : 𝕜) {b : 𝕜} (hb : 0 ≤ b) :
    (|a| + b) ^ (2 * k) ≤ 2 * a ^ (2 * k) + (1 + 4 * (k : 𝕜)) ^ (2 * k - 1) * b ^ (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  have h := add_pow_le_mul_pow_add_mul_pow (abs_nonneg a) hb
    (θ := 1 / (4 * (k : 𝕜))) (by positivity) (2 * k)
  have hinv : (1 / (4 * (k : 𝕜)))⁻¹ = 4 * k := by field_simp
  have hpow : 0 ≤ a ^ (2 * k) := Even.pow_nonneg ⟨k, by ring⟩ _
  rw [hinv, Even.pow_abs ⟨k, by ring⟩] at h
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (one_add_inv_four_mul_pow_le_two (𝕜 := 𝕜) k) hpow]

/-- The pair `((a + b) / a, (a + b) / b)` is Hölder conjugate for `a, b > 0`. -/
theorem Real.holderConjugate_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + b) / a).HolderConjugate ((a + b) / b) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by rw [lt_div_iff₀ ha]; linarith, ?_⟩
  field_simp

/-- The pair `((m + 1) / m, m + 1)` is Hölder conjugate for `m > 0`. -/
theorem Real.HolderConjugate.succ_div_self {m : ℝ} (hm : 0 < m) :
    ((m + 1) / m).HolderConjugate (m + 1) := by
  simpa using Real.holderConjugate_add_div hm one_pos

/-- Linear-to-exponential domination: `A + B ≤ (A + 1) * exp B` for `A, B ≥ 0`. -/
theorem Real.add_le_add_one_mul_exp {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A + B ≤ (A + 1) * Real.exp B := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_exp hB) hA, Real.add_one_le_exp B]

/-- Weighted AM-GM: `a * b ≤ (t a² + t⁻¹ b²) / 2` for `t > 0`, in any linearly ordered field. -/
theorem mul_le_half_mul_add_inv_mul {t a b : 𝕜} (ht : 0 < t) :
    a * b ≤ (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by
  have hsq : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
  have ht2 : 0 < 2 * t := by linarith
  have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := div_nonneg hsq ht2.le
  calc a * b = (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 - (t * a - b) ^ 2 / (2 * t) := by
        field_simp; ring
    _ ≤ (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by linarith

/-- `(x + y)^(2k) ≤ 2^(2k-1) (x^(2k) + y^(2k))`, in any linearly ordered commutative ring
and for every `k` (for `k = 0` both sides are `1` and `2`). -/
theorem add_pow_two_mul_le {k : ℕ} (x y : R) :
    (x + y) ^ (2 * k) ≤ 2 ^ (2 * k - 1) * (x ^ (2 * k) + y ^ (2 * k)) := by
  have h_even : Even (2 * k) := ⟨k, by ring⟩
  rw [← Even.pow_abs h_even (x + y), ← Even.pow_abs h_even x, ← Even.pow_abs h_even y]
  exact abs_add_pow_le x y _

/-- `(x₁ + x₂ + x₃ + x₄)^(2k) ≤ 4^(2k-1) (x₁^(2k) + x₂^(2k) + x₃^(2k) + x₄^(2k))`, in any linearly
ordered commutative ring. -/
theorem add_pow_four_two_mul_le {k : ℕ} (x₁ x₂ x₃ x₄ : R) :
    (x₁ + x₂ + x₃ + x₄) ^ (2 * k) ≤
      4 ^ (2 * k - 1) * (x₁ ^ (2 * k) + x₂ ^ (2 * k) + x₃ ^ (2 * k) + x₄ ^ (2 * k)) := by
  have h1 : (x₁ + x₂ + x₃ + x₄) = (x₁ + x₂) + (x₃ + x₄) := by ring
  rw [h1]
  refine (add_pow_two_mul_le (k := k) (x₁ + x₂) (x₃ + x₄)).trans ?_
  have h2 := add_pow_two_mul_le (k := k) x₁ x₂
  have h3 := add_pow_two_mul_le (k := k) x₃ x₄
  have h22 : (2 : R) ^ (2 * k - 1) * 2 ^ (2 * k - 1) = 4 ^ (2 * k - 1) := by
    rw [← mul_pow, show (2 : R) * 2 = 4 by norm_num]
  calc 2 ^ (2 * k - 1) * ((x₁ + x₂) ^ (2 * k) + (x₃ + x₄) ^ (2 * k))
    _ ≤ 2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) * (x₁ ^ (2 * k) + x₂ ^ (2 * k)) +
        2 ^ (2 * k - 1) * (x₃ ^ (2 * k) + x₄ ^ (2 * k))) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)
    _ = (2 ^ (2 * k - 1) * 2 ^ (2 * k - 1)) *
        (x₁ ^ (2 * k) + x₂ ^ (2 * k) + x₃ ^ (2 * k) + x₄ ^ (2 * k)) := by ring
    _ = 4 ^ (2 * k - 1) * (x₁ ^ (2 * k) + x₂ ^ (2 * k) + x₃ ^ (2 * k) + x₄ ^ (2 * k)) := by rw [h22]

/-- Passing from `N` to `N + 1` costs at most a factor `2 ^ k`:
`K / N ^ k ≤ 2 ^ k * K / (N + 1) ^ k` for `N ≥ 1` and `K ≥ 0`, in any linearly ordered field. -/
theorem div_pow_le_two_pow_mul_div_succ_pow {N : ℕ} (hN : 0 < N) (k : ℕ) {K : 𝕜} (hK : 0 ≤ K) :
    K / (N : 𝕜) ^ k ≤ 2 ^ k * K / ((N : 𝕜) + 1) ^ k := by
  have hN1 : (1 : 𝕜) ≤ N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : ((N : 𝕜) + 1) ^ k ≤ 2 ^ k * (N : 𝕜) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  calc K * ((N : 𝕜) + 1) ^ k ≤ K * (2 ^ k * (N : 𝕜) ^ k) := mul_le_mul_of_nonneg_left h2 hK
    _ = 2 ^ k * K * (N : 𝕜) ^ k := by ring

/-- Crude arithmetic-geometric mean inequality: the product of `n = |s|` absolute values is at most
the sum of their `n`-th powers (each factor is at most the largest one). Valid in any linearly
ordered commutative ring. -/
theorem prod_abs_le_sum_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → R) :
    ∏ j ∈ s, |a j| ≤ ∑ j ∈ s, |a j| ^ s.card := by
  obtain ⟨j₀, hj₀s, hj₀⟩ := Finset.exists_max_image s (fun j => |a j|) hs
  calc ∏ j ∈ s, |a j| ≤ ∏ _j ∈ s, |a j₀| :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => hj₀ j hj
    _ = |a j₀| ^ s.card := by simp
    _ ≤ ∑ j ∈ s, |a j| ^ s.card :=
        Finset.single_le_sum (f := fun j => |a j| ^ s.card) (fun j _ => by positivity) hj₀s

/-- The sharp form of `prod_abs_le_sum_pow`: the product of `n = |s|` absolute values is at most
the average of their `n`-th powers. -/
theorem prod_abs_le_sum_pow_div_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) :
    ∏ j ∈ s, |a j| ≤ (∑ j ∈ s, |a j| ^ s.card) / s.card := by
  have hn : s.card ≠ 0 := Finset.card_ne_zero.2 hs
  have hn' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
    (fun j => |a j| ^ s.card) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn']) (fun _ _ => by positivity)
  simp only [Real.pow_rpow_inv_natCast (abs_nonneg _) hn] at h
  rwa [← Finset.mul_sum, inv_mul_eq_div] at h

/-- Weighted AM-GM in the form used for all remainders: if `A ≤ c D'` and `D ≤ D'` then
`A^s D^t ≤ c D'` for `s + t = 1`, `c ≥ 1`. -/
theorem rpow_mul_rpow_le_of_le {A D D' c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hA : 0 ≤ A) (hAD : A ≤ c * D') (hD : 0 ≤ D) (hDD : D ≤ D') (hc : 1 ≤ c) :
    A ^ s * D ^ t ≤ c * D' := by
  have hD' : 0 ≤ D' := hD.trans hDD
  have hc0 : 0 ≤ c := by linarith
  calc A ^ s * D ^ t ≤ (c * D') ^ s * D' ^ t := by
        gcongr
    _ = c ^ s * (D' ^ s * D' ^ t) := by rw [Real.mul_rpow hc0 hD']; ring
    _ = c ^ s * D' := by
        rw [← Real.rpow_add' hD' (by rw [hst]; norm_num), hst, Real.rpow_one]
    _ ≤ c * D' := by
        gcongr
        calc c ^ s ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
          _ = c := Real.rpow_one c

/-- `t m² ≤ t³/3 + 2 m³/3` for `t, m ≥ 0` (Young's inequality with exponents `3`, `3/2`), in any
linearly ordered field. -/
theorem mul_sq_le_cube_third {t m : 𝕜} (ht : 0 ≤ t) (hm : 0 ≤ m) :
    t * m ^ 2 ≤ t ^ 3 / 3 + 2 * m ^ 3 / 3 := by
  nlinarith only [mul_nonneg (sq_nonneg (t - m)) (add_nonneg ht (mul_nonneg (by norm_num : (0 : 𝕜)
    ≤ 2) hm))]

/-- `(x + y)³ ≤ 4 (x³ + y³)` for `x, y ≥ 0`, in any linearly ordered commutative ring. -/
theorem add_pow_three_le {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith only [mul_nonneg (sq_nonneg (x - y)) (add_nonneg hx hy)]

/-- `(u v)^{p/2} ≤ (u^p + v^p)/2` for `u, v ≥ 0` and every real exponent `p`. -/
theorem Real.mul_rpow_half_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℝ) :
    (u * v) ^ (p / 2) ≤ (u ^ p + v ^ p) / 2 := by
  have e {w : ℝ} (hw : 0 ≤ w) : (w ^ (p / 2)) ^ 2 = w ^ p := by
    rw [← Real.rpow_mul_natCast hw]
    norm_num
  rw [Real.mul_rpow hu hv]
  linarith [two_mul_le_add_sq (u ^ (p / 2)) (v ^ (p / 2)), e hu, e hv]

/-- `|a b ^ m| ^ p ≤ c ^ p b ^ n` if `|a| ≤ c` and `m p = n` with `n` even. -/
theorem Real.abs_mul_pow_rpow_le {a b c p : ℝ} (hac : |a| ≤ c) (hp : 0 ≤ p) {m n : ℕ}
    (hmn : (m : ℝ) * p = n) (hn : Even n) : |a * b ^ m| ^ p ≤ c ^ p * b ^ n := by
  have hb : (|b| ^ m) ^ p = b ^ n := calc
    (|b| ^ m) ^ p = |b| ^ ((m : ℝ) * p) := (Real.rpow_natCast_mul (abs_nonneg _) _ _).symm
    _ = |b| ^ n := by rw [hmn, Real.rpow_natCast]
    _ = b ^ n := hn.pow_abs b
  rw [abs_mul, abs_pow, Real.mul_rpow (abs_nonneg _) (by positivity), hb]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hac hp) (hn.pow_nonneg _)

/-- `|x|^{(3 : ℝ)} = |x|^3`. -/
theorem abs_rpow_three (x : ℝ) : |x| ^ (3 : ℝ) = |x| ^ 3 := Real.rpow_natCast |x| 3

/-- **Powers are dominated by the exponential:** `y^r ≤ r! exp y` for `y ≥ 0`. -/
theorem Real.pow_le_factorial_mul_exp {y : ℝ} (hy : 0 ≤ y) (r : ℕ) :
    y ^ r ≤ (Nat.factorial r : ℝ) * Real.exp y := by
  have := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial r)).1
    (Real.pow_div_factorial_le_exp y hy r)
  rwa [mul_comm] at this

/-- **Second order Taylor remainder of a power:** for `u ≥ 0` and `p ≥ 0`,
`0 ≤ (u + 1)^{p+2} - u^{p+2} - (p + 2) u^{p+1} ≤ (p + 2) (p + 1) (u + 1)^p`, in any linearly
ordered commutative ring. -/
theorem pow_succ_sub_pow_sub_mul_le {u : R} (hu : 0 ≤ u) (p : ℕ) :
    0 ≤ (u + 1) ^ (p + 2) - u ^ (p + 2) - (p + 2 : R) * u ^ (p + 1) ∧
      (u + 1) ^ (p + 2) - u ^ (p + 2) - (p + 2 : R) * u ^ (p + 1) ≤
        (p + 2 : R) * (p + 1 : R) * (u + 1) ^ p := by
  induction p with
  | zero => constructor <;> simp <;> nlinarith
  | succ p ih =>
    obtain ⟨h0, h1⟩ := ih
    have e : (u + 1) ^ (p + 1 + 2) - u ^ (p + 1 + 2) - ((p + 1 : ℕ) + 2 : R) * u ^ (p + 1 + 1) =
        (u + 1) * ((u + 1) ^ (p + 2) - u ^ (p + 2) - (p + 2 : R) * u ^ (p + 1)) +
          (p + 2 : R) * u ^ (p + 1) := by
      push_cast
      ring
    rw [e]
    have hu1 : 0 ≤ u + 1 := by linarith
    have hup : u ^ (p + 1) ≤ (u + 1) ^ (p + 1) := pow_le_pow_left₀ hu (by linarith) _
    refine ⟨by positivity, ?_⟩
    calc (u + 1) * ((u + 1) ^ (p + 2) - u ^ (p + 2) - (p + 2 : R) * u ^ (p + 1)) +
          (p + 2 : R) * u ^ (p + 1)
        ≤ (u + 1) * ((p + 2 : R) * (p + 1 : R) * (u + 1) ^ p) + (p + 2 : R) * (u + 1) ^ (p + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hu1)
            (mul_le_mul_of_nonneg_left hup (by positivity))
      _ ≤ ((p + 1 : ℕ) + 2 : R) * ((p + 1 : ℕ) + 1 : R) * (u + 1) ^ (p + 1) := by
          push_cast
          have key : (u + 1) * ((p + 2 : R) * (p + 1 : R) * (u + 1) ^ p) =
              (p + 2 : R) * (p + 1 : R) * (u + 1) ^ (p + 1) := by ring
          rw [key]
          nlinarith [mul_nonneg (by positivity : (0 : R) ≤ p + 2) (pow_nonneg hu1 (p + 1))]

/-- Averaging errors of order `(N+1)^(-(k+1)/2)` over a finite index set and multiplying by
`(N+1)⁻¹` gives an error of order `(N+1)^(-(k+3)/2)`, with the summed constants. -/
theorem abs_inv_succ_mul_sum_sub_le {U : Type*} [Fintype U] (X Y C : U → ℝ) (k N : ℕ)
    (h : ∀ i, |X i - Y i| ≤ C i / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2)) :
    |(N + 1 : ℝ)⁻¹ * (∑ i, X i) - (N + 1 : ℝ)⁻¹ * ∑ i, Y i| ≤
      (∑ i, C i) / ((N : ℝ) + 1) ^ (((k + 3 : ℕ) : ℝ) / 2) := by
  have hrpow : ((N : ℝ) + 1) ^ (((k + 3 : ℕ) : ℝ) / 2) =
      ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [show (((k + 3 : ℕ) : ℝ) / 2) = 1 + (((k + 1 : ℕ) : ℝ) / 2) by push_cast; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  have he : (N + 1 : ℝ)⁻¹ * (∑ i, X i) - (N + 1 : ℝ)⁻¹ * ∑ i, Y i =
      (N + 1 : ℝ)⁻¹ * ∑ i, (X i - Y i) := by
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N + 1 : ℝ)⁻¹)]
  calc
    _ ≤ (N + 1 : ℝ)⁻¹ * ∑ i : U, |X i - Y i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N + 1 : ℝ)⁻¹ * ∑ i : U, C i / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = _ := by
      rw [← Finset.sum_div, hrpow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- **Power difference bounded by difference times sum of powers:**
`|x^{n+1} - y^{n+1}| ≤ (n + 1) |x - y| (|x|^n + |y|^n)`, a corollary of `abs_pow_sub_pow_le`, in any
linearly ordered commutative ring. -/
theorem abs_pow_sub_pow_le_mul_add (n : ℕ) (x y : R) :
    |x ^ (n + 1) - y ^ (n + 1)| ≤ ((n : R) + 1) * |x - y| * (|x| ^ n + |y| ^ n) := by
  have h := abs_pow_sub_pow_le x y (n + 1)
  have hmax : max |x| |y| ^ n ≤ |x| ^ n + |y| ^ n := by
    rcases max_cases |x| |y| with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) n)
    · rw [heq]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg x) n)
  calc |x ^ (n + 1) - y ^ (n + 1)|
      ≤ |x - y| * ↑(n + 1) * max |x| |y| ^ n := by simpa using h
    _ = ((n : R) + 1) * |x - y| * max |x| |y| ^ n := by push_cast; ring
    _ ≤ ((n : R) + 1) * |x - y| * (|x| ^ n + |y| ^ n) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

/-- **Odd-power difference inequality (Talagrand Section 2.5, Eq. (2.102)):**
`|x^{2k+1} - y^{2k+1}| ≤ (2k + 1) |x - y| (x^{2k} + y^{2k})`, in any linearly ordered commutative
ring. -/
theorem abs_pow_odd_sub_pow_odd_le (k : ℕ) (x y : R) :
    |x ^ (2 * k + 1) - y ^ (2 * k + 1)| ≤
      (2 * (k : R) + 1) * |x - y| * (x ^ (2 * k) + y ^ (2 * k)) := by
  have h := abs_pow_sub_pow_le_mul_add (2 * k) x y
  have he : Even (2 * k) := ⟨k, by ring⟩
  rw [he.pow_abs x, he.pow_abs y] at h
  exact h.trans_eq (by push_cast; ring)

/-- **Even-power difference inequality:**
`|x^{2k+2} - y^{2k+2}| ≤ (2k + 2) |x - y| (|x|^{2k+1} + |y|^{2k+1})`, in any linearly ordered
commutative ring. -/
theorem abs_pow_even_sub_pow_even_le (k : ℕ) (x y : R) :
    |x ^ (2 * k + 2) - y ^ (2 * k + 2)| ≤
      (2 * (k : R) + 2) * |x - y| * (|x| ^ (2 * k + 1) + |y| ^ (2 * k + 1)) :=
  (abs_pow_sub_pow_le_mul_add (2 * k + 1) x y).trans_eq (by push_cast; ring)

/-- **The moments of a perturbed variable.** If `|y - x| ≤ c`, then
`|y|^n ≤ 2^(n-1) (|x|^n + c^n)`, in any linearly ordered commutative ring. -/
theorem abs_pow_le_of_abs_sub_le {x y c : R} (h : |y - x| ≤ c) (n : ℕ) :
    |y| ^ n ≤ 2 ^ (n - 1) * (|x| ^ n + c ^ n) := by
  calc |y| ^ n = |x + (y - x)| ^ n := by rw [add_sub_cancel]
    _ ≤ 2 ^ (n - 1) * (|x| ^ n + |y - x| ^ n) := abs_add_pow_le _ _ n
    _ ≤ _ := by gcongr

/-- **The difference of the powers of two close numbers.** If `|y - x| ≤ c`, then
`|y^(n+1) - x^(n+1)| ≤ (n + 1) 2^(n+1) c (|x|^n + c^n)`, in any linearly ordered commutative
ring. -/
theorem abs_pow_succ_sub_pow_succ_le_of_abs_sub_le {x y c : R} (h : |y - x| ≤ c) (n : ℕ) :
    |y ^ (n + 1) - x ^ (n + 1)| ≤ (n + 1) * 2 ^ (n + 1) * (c * (|x| ^ n + c ^ n)) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans h
  have h1 : (2 : R) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)
  have h2 : (1 : R) ≤ 2 ^ n := one_le_pow₀ one_le_two
  calc |y ^ (n + 1) - x ^ (n + 1)| ≤ (n + 1) * |y - x| * (|y| ^ n + |x| ^ n) :=
        abs_pow_sub_pow_le_mul_add n y x
    _ ≤ (n + 1) * c * (2 ^ n * (|x| ^ n + c ^ n) + 2 ^ n * (|x| ^ n + c ^ n)) := by
        gcongr
        · exact (abs_pow_le_of_abs_sub_le h n).trans (by gcongr)
        · exact (le_add_of_nonneg_right (by positivity)).trans
            (le_mul_of_one_le_left (by positivity) h2)
    _ = _ := by ring

/-- **Two perturbed factors in a product with a power.** If `|x' - x| ≤ c`, `|y' - y| ≤ c`,
`|x| ≤ 2`, `|y| ≤ 2` and `c ≤ 1`, then `|x'^(n+1) y' - x^(n+1) y|` is at most a constant times
`c (|x|^n + c^n)`. -/
theorem abs_pow_succ_mul_sub_pow_succ_mul_le {x x' y y' c : R} (hc : c ≤ 1)
    (hx : |x' - x| ≤ c) (hy : |y' - y| ≤ c) (hx2 : |x| ≤ 2) (hy2 : |y| ≤ 2) (n : ℕ) :
    |x' ^ (n + 1) * y' - x ^ (n + 1) * y| ≤
      (3 * ((n + 1) * 2 ^ (n + 1)) + 2) * (c * (|x| ^ n + c ^ n)) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hx
  have h1 : |y'| ≤ 3 := by
    linarith [(abs_add_le (y' - y) y).trans' (by rw [sub_add_cancel] : |y'| ≤ |y' - y + y|)]
  calc |x' ^ (n + 1) * y' - x ^ (n + 1) * y|
      = |(x' ^ (n + 1) - x ^ (n + 1)) * y' + x ^ (n + 1) * (y' - y)| := by ring_nf
    _ ≤ |x' ^ (n + 1) - x ^ (n + 1)| * |y'| + |x| ^ n * |x| * |y' - y| := by
        rw [← pow_succ, ← abs_pow, ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ (n + 1) * 2 ^ (n + 1) * (c * (|x| ^ n + c ^ n)) * 3 + (|x| ^ n + c ^ n) * 2 * c := by
        gcongr
        · exact abs_pow_succ_sub_pow_succ_le_of_abs_sub_le hx n
        · exact le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- **A power of a bounded variable against the previous power and a tail.** If `|x| ≤ A` and
`0 ≤ t`, then `|x|^(n+1) ≤ t |x|^n + A^(n+1) 1{t ≤ |x|}`, in any linearly ordered commutative
ring. -/
theorem abs_pow_succ_le_add_indicator {x t A : R} (ht : 0 ≤ t) (hx : |x| ≤ A) (n : ℕ) :
    |x| ^ (n + 1) ≤ t * |x| ^ n + A ^ (n + 1) * (if t ≤ |x| then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (le_add_of_nonneg_left (by positivity))
  · rw [mul_zero, add_zero, pow_succ']
    exact mul_le_mul_of_nonneg_right (not_le.1 h).le (by positivity)

/-- **A real power of a product of two powers.** For `a, b ≥ 0`,
`(a^k b^l)^{n/(k+l)} ≤ a^n + b^n`. -/
theorem Real.pow_mul_pow_rpow_div_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k l : ℕ}
    (hkl : k + l ≠ 0) (n : ℕ) :
    (a ^ k * b ^ l) ^ ((n : ℝ) / ((k + l : ℕ) : ℝ)) ≤ a ^ n + b ^ n := by
  have h1 : a ^ k * b ^ l ≤ max a b ^ (k + l) := by
    rw [pow_add]
    gcongr
    exacts [le_max_left _ _, le_max_right _ _]
  refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans ?_
  rw [← Real.rpow_natCast (max a b), ← Real.rpow_mul (le_max_of_le_left ha),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hkl), Real.rpow_natCast]
  rcases max_choice a b with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

/-- **Young's inequality without denominators:** for conjugate exponents `(p, q)` and `x, y ≥ 0`,
`x^{1/p} y^{1/q} ≤ x + y`. -/
theorem rpow_inv_mul_rpow_inv_le_add {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / p) * y ^ (1 / q) ≤ x + y := by
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hyoung := Real.young_inequality_of_nonneg (Real.rpow_nonneg hx (1 / p))
    (Real.rpow_nonneg hy (1 / q)) hpq
  have hxp : (x ^ (1 / p)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hyq : (y ^ (1 / q)) ^ q = y := by
    rw [← Real.rpow_mul hy, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  rw [hxp, hyq] at hyoung
  exact hyoung.trans (add_le_add (div_le_self hx hp) (div_le_self hy hq))

/-- **Weighted Young inequality (Talagrand Section 2.5, proof of Theorem 2.5.2):**
for conjugate exponents `(p, q)`, `A > 0`, and `x, y ≥ 0`,
`x^{1/p} y^{1/q} ≤ x / A + A^{q/p} y`. -/
theorem rpow_inv_mul_rpow_inv_le_div_add_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    {A x y : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / p) * y ^ (1 / q) ≤ x / A + A ^ (q / p) * y := by
  have h := rpow_inv_mul_rpow_inv_le_add hpq (div_nonneg hx hA.le)
    (mul_nonneg (Real.rpow_nonneg hA.le (q / p)) hy)
  refine le_trans (le_of_eq ?_) h
  rw [Real.div_rpow hx hA.le, Real.mul_rpow (Real.rpow_nonneg hA.le _) hy,
    ← Real.rpow_mul hA.le,
    show q / p * (1 / q) = 1 / p by
      have hq_ne : q ≠ 0 := hpq.symm.ne_zero
      field_simp]
  have hA_ne : A ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  field_simp

/-- If `0 ≤ B ≤ L s` and `G ≤ L s` for `s > 0`, then
`B / s ^ 2 + B ^ 2 G / s ^ 4 ≤ (L + L ^ 3) / s`. This is the scalar estimate behind the Lipschitz
constant of a function of the disorder on the set where the radius is at most `L s`. Valid in any
linearly ordered field. -/
theorem div_sq_add_sq_mul_div_pow_four_le {s B G L : 𝕜} (hs : 0 < s) (hB : 0 ≤ B)
    (hBL : B ≤ L * s) (hGL : G ≤ L * s) : B / s ^ 2 + B ^ 2 * G / s ^ 4 ≤ (L + L ^ 3) / s := by
  have hLs : 0 ≤ L * s := hB.trans hBL
  have h3 : B / s ^ 2 ≤ L / s := by
    refine (div_le_div_of_nonneg_right hBL (by positivity)).trans_eq ?_
    field_simp
  have h4 : B ^ 2 * G / s ^ 4 ≤ L ^ 3 / s := by
    refine (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hGL (sq_nonneg B)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hBL 2) hLs)) (by positivity)).trans_eq ?_
    field_simp
  rw [add_div L]
  exact add_le_add h3 h4

/-- **Power-mean bound for a natural exponent.** For nonnegative `f` and `1 ≤ m`,
`(∑ i ∈ s, f i)^m ≤ |s|^(m-1) ∑ i ∈ s, f i^m`, in any linearly ordered semiring with
`ExistsAddOfLE`; a restatement of Mathlib's `pow_sum_le_card_mul_sum_pow`. -/
theorem Finset.sum_pow_le_card_pow_mul_sum_pow {ι S : Type*} [Semiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [ExistsAddOfLE S] (s : Finset ι) {f : ι → S}
    (hf : ∀ i ∈ s, 0 ≤ f i) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, f i) ^ m ≤ (s.card : S) ^ (m - 1) * ∑ i ∈ s, f i ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow hf n

/-- **A three-term power bound**, the case `|s| = 3` of
`Finset.sum_pow_le_card_pow_mul_sum_pow`: for nonnegative `a, b, c` and `n ≥ 1`,
`(a + b + c)^n ≤ 3^(n-1) (a^n + b^n + c^n)`, in any linearly ordered semiring with
`ExistsAddOfLE`. -/
theorem add_add_pow_le {S : Type*} [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
    [ExistsAddOfLE S] {a b c : S} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (a + b + c) ^ n ≤ 3 ^ (n - 1) * (a ^ n + b ^ n + c ^ n) := by
  simpa [Fin.sum_univ_three] using Finset.sum_pow_le_card_pow_mul_sum_pow Finset.univ
    (f := ![a, b, c]) (fun i _ => by fin_cases i <;> simpa) hn

open Filter Topology in
/-- **Hölder bounds in the limit `r → 1`.** If `x ≤ b (4 (u / 4) ^ (1 / r))` for all conjugate
exponents `p` and `r`, then `x ≤ b u`. The number `4` can be any positive number `m`. -/
theorem le_mul_of_forall_holderConjugate {x b u m : ℝ} (hm : 0 < m)
    (h : ∀ p r : ℝ, p.HolderConjugate r → x ≤ b * (m * (u / m) ^ (1 / r))) : x ≤ b * u := by
  have h1 : Tendsto (fun s : ℝ => b * (m * (u / m) ^ s)) (𝓝[<] 1)
      (𝓝 (b * (m * (u / m) ^ (1 : ℝ)))) :=
    (((Real.continuousAt_const_rpow' one_ne_zero).tendsto.const_mul m).const_mul b).mono_left
      nhdsWithin_le_nhds
  rw [Real.rpow_one, mul_div_cancel₀ _ hm.ne'] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have h2 := h (1 - s)⁻¹ s⁻¹ (Real.holderConjugate_iff.2
    ⟨(one_lt_inv₀ (sub_pos.2 hs.2)).2 (by linarith [hs.1]), by rw [inv_inv, inv_inv]; ring⟩)
  rwa [one_div, inv_inv] at h2

/-- **The tangent bound for real powers:** `x ^ r - y ^ r ≤ r x ^ (r - 1) (x - y)` for `0 ≤ y ≤ x`
and `r ≥ 1`. -/
theorem Real.rpow_sub_rpow_le_mul_sub {x y r : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (hr : 1 ≤ r) :
    x ^ r - y ^ r ≤ r * x ^ (r - 1) * (x - y) := by
  rcases (hy.trans h).eq_or_lt with rfl | hx
  · simp [le_antisymm h hy]
  have h1 := one_add_mul_self_le_rpow_one_add (s := y / x - 1)
    (by linarith [div_nonneg hy hx.le]) hr
  rw [add_sub_cancel, Real.div_rpow hy hx.le, le_div_iff₀ (Real.rpow_pos_of_pos hx r)] at h1
  have h2 : x ^ r = x ^ (r - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have h3 : (1 + r * (y / x - 1)) * x ^ r = x ^ r - r * x ^ (r - 1) * (x - y) := by
    rw [h2]
    field_simp
    ring
  linarith

/-- `(x + y) ^ q ≤ 2 ^ q (x ^ q + y ^ q)` for `x, y ≥ 0` and every real exponent `q ≥ 0`. -/
theorem Real.add_rpow_le_two_rpow_mul {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have h : (x + y) ^ q ≤ 2 ^ q * (max x y) ^ q := by
    rw [← Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))]
    exact Real.rpow_le_rpow (add_nonneg hx hy)
      (by linarith [le_max_left x y, le_max_right x y]) hq
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_choice x y with e | e <;> rw [e]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hy q)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg hx q)

/-- **The powers** `|a| ^ (p / 2)` and `|b| ^ (p / 2)` of two numbers at distance at most `d`, for
`p ≥ 2`: the square of their difference is at most `(p ^ 2 / 4) 2 ^ (p - 2)` times
`d ^ 2 |b| ^ (p - 2) + d ^ p`. -/
theorem Real.sq_abs_rpow_half_sub_le {a b d p : ℝ} (hp : 2 ≤ p) (h : |a - b| ≤ d) :
    (|a| ^ (p / 2) - |b| ^ (p / 2)) ^ 2 ≤
      p ^ 2 / 4 * 2 ^ (p - 2) * (d ^ 2 * |b| ^ (p - 2) + d ^ p) := by
  have hd := (abs_nonneg _).trans h
  have hab := (abs_abs_sub_abs_le a b).trans h
  have hq : 0 ≤ p - 2 := sub_nonneg.2 hp
  have key {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ |b| + d) (hxy : x - y ≤ d) :
      |x ^ (p / 2) - y ^ (p / 2)| ≤ p / 2 * (|b| + d) ^ (p / 2 - 1) * d := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy hyx (by linarith)))]
    refine (Real.rpow_sub_rpow_le_mul_sub hy hyx (by linarith)).trans ?_
    have := Real.rpow_le_rpow (hy.trans hyx) hx (by linarith : 0 ≤ p / 2 - 1)
    have h0 := Real.rpow_nonneg (hy.trans hyx) (p / 2 - 1)
    gcongr
  have h1 : |(|a| ^ (p / 2) - |b| ^ (p / 2))| ≤ p / 2 * (|b| + d) ^ (p / 2 - 1) * d := by
    rcases le_total |b| |a| with hle | hle
    · exact key (abs_nonneg b) hle (by linarith [(abs_le.1 hab).2]) (abs_le.1 hab).2
    · rw [abs_sub_comm]
      exact key (abs_nonneg a) hle (le_add_of_nonneg_right hd) (by linarith [(abs_le.1 hab).1])
  have h2 : ((|b| + d) ^ (p / 2 - 1)) ^ 2 = (|b| + d) ^ (p - 2) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have h3 : d ^ 2 * d ^ (p - 2) = d ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg hd (by norm_num) hq]
    congr 1
    push_cast
    ring
  calc _ ≤ (p / 2 * (|b| + d) ^ (p / 2 - 1) * d) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    _ = p ^ 2 / 4 * d ^ 2 * (|b| + d) ^ (p - 2) := by rw [← h2]; ring
    _ ≤ p ^ 2 / 4 * d ^ 2 * (2 ^ (p - 2) * (|b| ^ (p - 2) + d ^ (p - 2))) := by
        gcongr
        exact Real.add_rpow_le_two_rpow_mul (abs_nonneg b) hd hq
    _ = _ := by rw [← h3]; ring

/-- **Absorption of a lower power.** If `X ≤ (K / 2) (V X ^ ((p - 2) / p) + T)`, then
`X ≤ K ^ (p / 2) V ^ (p / 2) + K T`. -/
theorem Real.le_rpow_add_of_le_mul_rpow_add {p K X V T : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hV : 0 ≤ V) (hT : 0 ≤ T) (h : X ≤ K / 2 * (V * X ^ ((p - 2) / p) + T)) :
    X ≤ K ^ (p / 2) * V ^ (p / 2) + K * T := by
  have hp0 : 0 < p := by linarith
  have hKV : 0 ≤ K ^ (p / 2) * V ^ (p / 2) := by positivity
  rcases le_total X (K * T) with h1 | h1
  · linarith
  rcases hX.eq_or_lt with rfl | hX
  · positivity
  have h2 : X ≤ K * V * X ^ ((p - 2) / p) := by linarith
  have h3 : X = X ^ (2 / p) * X ^ ((p - 2) / p) := by
    have e : 2 / p + (p - 2) / p = 1 := by
      field_simp
      ring
    rw [← Real.rpow_add hX, e, Real.rpow_one]
  have h4 : X ^ (2 / p) ≤ K * V := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hX ((p - 2) / p))
    rwa [← h3]
  have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) h4 (by positivity : 0 ≤ p / 2)
  have e : 2 / p * (p / 2) = 1 := by field_simp
  rw [← Real.rpow_mul hX.le, e, Real.rpow_one, Real.mul_rpow hK hV] at h5
  linarith [mul_nonneg hK hT]
