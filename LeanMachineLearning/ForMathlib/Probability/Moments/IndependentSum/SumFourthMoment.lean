/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.Integration

/-!
# The fourth moment and the first absolute moment of a sum of independent variables

For independent centred variables `X i` the fourth moment of the sum `S = ∑ i, X i` is
`E S⁴ = 3 (∑ i, E X i²)² + ∑ i, (E X i⁴ - 3 (E X i²)²)`. By Hölder's inequality, a bound for the
fourth moment gives a lower bound for the first absolute moment. Together these show that `E |S|`
has the order of the standard deviation of `S` as soon as the variance is not small.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sum_pow_four`: the fourth moment of the sum.
* `ProbabilityTheory.integral_sq_pow_three_le`: `(E X²)³ ≤ (E |X|)² E X⁴`.
* `ProbabilityTheory.iIndepFun.div_sqrt_le_integral_abs_sum`: the lower bound for `E |S|`.
-/

public section

open Finset MeasureTheory Real

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_pow_of_memLp_four [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P)
    {k : ℕ} (hk : k ≤ 4) : Integrable (fun ω => X ω ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp
  have h : MemLp X k P := hX.mono_exponent (by exact_mod_cast hk)
  exact ((h.integrable_norm_pow h0.ne').mono' (hX.aestronglyMeasurable.pow k)
    (.of_forall fun ω => (norm_pow _ _).le))

/-- The second and the fourth moment of a sum of two independent centred variables. -/
private lemma integral_add_sq_and_add_pow_four [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hind : X ⟂ᵢ[P] Y) (hX : MemLp X 4 P) (hY : MemLp Y 4 P) (hX0 : ∫ ω, X ω ∂P = 0)
    (hY0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P ∧
      ∫ ω, (X ω + Y ω) ^ 4 ∂P = ∫ ω, X ω ^ 4 ∂P + ∫ ω, Y ω ^ 4 ∂P +
        6 * ((∫ ω, X ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P) := by
  have hiX {k : ℕ} (hk : k ≤ 4) := integrable_pow_of_memLp_four hX hk
  have hiY {k : ℕ} (hk : k ≤ 4) := integrable_pow_of_memLp_four hY hk
  have hpow (a b : ℕ) : (fun ω => X ω ^ a) ⟂ᵢ[P] (fun ω => Y ω ^ b) :=
    hind.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
  have hint {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) : Integrable (fun ω => X ω ^ a * Y ω ^ b) P :=
    (hpow a b).integrable_mul (hiX ha) (hiY hb)
  have hmul {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
      ∫ ω, X ω ^ a * Y ω ^ b ∂P = (∫ ω, X ω ^ a ∂P) * ∫ ω, Y ω ^ b ∂P :=
    (hpow a b).integral_fun_mul_eq_mul_integral (hiX ha).aestronglyMeasurable
      (hiY hb).aestronglyMeasurable
  have h1 (ω : Ω) : (X ω + Y ω) ^ 2 = ∑ k ∈ range 3, (2 : ℕ).choose k *
      (X ω ^ k * Y ω ^ (2 - k)) := by
    rw [add_pow]
    exact sum_congr rfl fun k _ => by ring
  have h2 (ω : Ω) : (X ω + Y ω) ^ 4 = ∑ k ∈ range 5, (4 : ℕ).choose k *
      (X ω ^ k * Y ω ^ (4 - k)) := by
    rw [add_pow]
    exact sum_congr rfl fun k _ => by ring
  have hk {n k : ℕ} (hn : n ≤ 4) (hk : k ∈ range (n + 1)) : k ≤ 4 ∧ n - k ≤ 4 := by
    have := mem_range.1 hk
    omega
  constructor
  · simp only [h1]
    rw [integral_finsetSum _ fun k h => (hint (hk (n := 2) (by norm_num) h).1
      (hk (n := 2) (by norm_num) h).2).const_mul _]
    simp only [integral_const_mul]
    rw [sum_congr rfl fun k h => by rw [hmul (hk (n := 2) (by norm_num) h).1
      (hk (n := 2) (by norm_num) h).2]]
    simp [sum_range_succ, hX0, hY0, add_comm]
  · simp only [h2]
    rw [integral_finsetSum _ fun k h => (hint (hk (n := 4) le_rfl h).1
      (hk (n := 4) le_rfl h).2).const_mul _]
    simp only [integral_const_mul]
    rw [sum_congr rfl fun k h => by rw [hmul (hk (n := 4) le_rfl h).1 (hk (n := 4) le_rfl h).2]]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.sub_zero, pow_zero, integral_const,
      probReal_univ, smul_eq_mul, pow_one, hX0, hY0, Nat.reduceSub, Nat.sub_self]
    norm_num [Nat.choose]
    ring

/-- The second and the fourth moment of a sum of independent centred variables. -/
private lemma iIndepFun.integral_sum_sq_and_pow_four {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    {s : Finset ι} (hX : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P = 3 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ^ 2 +
        ∑ i ∈ s, (∫ ω, X i ω ^ 4 ∂P - 3 * (∫ ω, X i ω ^ 2 ∂P) ^ 2) := by
  classical
  have := hind.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hS : MemLp (fun ω => ∑ j ∈ s, X j ω) 4 P := memLp_finsetSum _ fun j _ => hX j
    have hS0 : ∫ ω, ∑ j ∈ s, X j ω ∂P = 0 := by
      rw [integral_finsetSum _ fun j _ => (hX j).integrable (by norm_num)]
      exact sum_eq_zero fun j _ => h0 j
    have hi' : X i ⟂ᵢ[P] (fun ω => ∑ j ∈ s, X j ω) := by
      have h := (hind.indepFun_finsetSum_of_notMem₀
        (fun j => (hX j).aestronglyMeasurable.aemeasurable) hi).symm
      exact h.congr .rfl (.of_forall fun ω => by simp)
    have h := integral_add_sq_and_add_pow_four hi' (hX i) hS (h0 i) hS0
    simp only [sum_insert hi]
    rw [h.1, h.2, ih.1, ih.2]
    exact ⟨rfl, by ring⟩

/-- **The fourth moment of a sum of independent centred variables**:
`E (∑ i, X i)⁴ = 3 (∑ i, E X i²)² + ∑ i, (E X i⁴ - 3 (E X i²)²)`. -/
theorem iIndepFun.integral_sum_pow_four {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    {s : Finset ι} (hX : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P = 3 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ^ 2 +
      ∑ i ∈ s, (∫ ω, X i ω ^ 4 ∂P - 3 * (∫ ω, X i ω ^ 2 ∂P) ^ 2) :=
  (hind.integral_sum_sq_and_pow_four hX h0).2

/-- **The first absolute moment is not small if the fourth moment is not large**:
`(E X²)³ ≤ (E |X|)² E X⁴`. -/
theorem integral_sq_pow_three_le [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P) :
    (∫ ω, X ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |X ω| ∂P) ^ 2 * ∫ ω, X ω ^ 4 ∂P := by
  set a := ∫ ω, X ω ^ 2 ∂P with ha
  set b := ∫ ω, X ω ^ 4 ∂P with hb
  set m := ∫ ω, |X ω| ∂P with hm
  have hi1 : Integrable (fun ω => |X ω|) P := (hX.integrable (by norm_num)).abs
  have hi2 := integrable_pow_of_memLp_four hX (k := 2) (by norm_num)
  have hi4 := integrable_pow_of_memLp_four hX (k := 4) le_rfl
  have ha0 : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun ω => by positivity
  have hm0 : 0 ≤ m := integral_nonneg fun ω => abs_nonneg _
  -- `3 c² x² ≤ 2 c³ |x| + x⁴` for every `c ≥ 0`
  have key {c : ℝ} (hc : 0 ≤ c) : 3 * c ^ 2 * a ≤ 2 * c ^ 3 * m + b := by
    have h1 : ∫ ω, (2 * c ^ 3 * |X ω| + X ω ^ 4) ∂P = 2 * c ^ 3 * m + b := by
      rw [integral_add (hi1.const_mul _) hi4, integral_const_mul]
    rw [← h1, ha, ← integral_const_mul]
    refine integral_mono (hi2.const_mul _) ((hi1.const_mul _).add hi4) fun ω => ?_
    have h1 : 0 ≤ |X ω| * (|X ω| - c) ^ 2 * (|X ω| + 2 * c) := by positivity
    have h2 : X ω ^ 4 = |X ω| ^ 4 := (Even.pow_abs (by decide) _).symm
    simp only [h2, ← sq_abs (X ω)]
    linarith only [h1, show |X ω| * (|X ω| - c) ^ 2 * (|X ω| + 2 * c) =
      2 * c ^ 3 * |X ω| + |X ω| ^ 4 - 3 * c ^ 2 * |X ω| ^ 2 by ring]
  rcases hm0.eq_or_lt with h | hm0
  · -- the choice `c² a = b + 1` shows that `a = 0`
    rcases ha0.eq_or_lt with h' | ha0
    · simp [← h', ← h]
    have h1 := key (sqrt_nonneg ((b + 1) / a))
    have h2 : 3 * ((b + 1) / a) * a = 3 * (b + 1) := by field_simp
    rw [sq_sqrt (by positivity), h2, ← h, mul_zero] at h1
    linarith only [h1, hb0]
  -- the best choice is `c = a / m`
  have h1 := mul_le_mul_of_nonneg_left (key (c := a / m) (by positivity)) (sq_nonneg m)
  have h2 : m ^ 2 * (3 * (a / m) ^ 2 * a) = 3 * a ^ 3 := by field_simp
  have h3 : m ^ 2 * (2 * (a / m) ^ 3 * m + b) = 2 * a ^ 3 + m ^ 2 * b := by field_simp
  linarith only [h1, h2, h3]

/-- **The first absolute moment of a sum of independent centred variables** is at least
`v / √(κ + 3 v)`, where `v` is the variance and `∑ i, E X i⁴ ≤ κ v`. In particular it has the order
of the standard deviation `√v` as soon as `v` is not smaller than `κ`. -/
theorem iIndepFun.div_sqrt_le_integral_abs_sum {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    {s : Finset ι} (hX : ∀ i, MemLp (X i) 4 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {κ : ℝ}
    (hκ : ∑ i ∈ s, ∫ ω, X i ω ^ 4 ∂P ≤ κ * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) :
    (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) / √(κ + 3 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ≤
      ∫ ω, |∑ i ∈ s, X i ω| ∂P := by
  have := hind.isProbabilityMeasure
  set v := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P with hv
  have hm0 : 0 ≤ ∫ ω, |∑ i ∈ s, X i ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  have hv0 : 0 ≤ v := sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  rcases hv0.eq_or_lt with h | hv0
  · rwa [← h, zero_div]
  have hS := integral_sq_pow_three_le (memLp_finsetSum s fun i _ => hX i)
  rw [(hind.integral_sum_sq_and_pow_four hX h0).1, hind.integral_sum_pow_four hX h0, ← hv,
    sum_sub_distrib] at hS
  have h3 : 0 ≤ ∑ i ∈ s, 3 * (∫ ω, X i ω ^ 2 ∂P) ^ 2 := sum_nonneg fun i _ => by positivity
  have h4 : v ^ 3 ≤ (∫ ω, |∑ i ∈ s, X i ω| ∂P) ^ 2 * (v * (κ + 3 * v)) :=
    hS.trans (mul_le_mul_of_nonneg_left (by linarith only [hκ, h3]) (sq_nonneg _))
  have h5 : v ^ 2 ≤ (∫ ω, |∑ i ∈ s, X i ω| ∂P) ^ 2 * (κ + 3 * v) :=
    le_of_mul_le_mul_left (by linarith only [h4]) hv0
  have h6 : 0 < κ + 3 * v := pos_of_mul_pos_right
    ((by positivity : 0 < v ^ 2).trans_le h5) (sq_nonneg _)
  rw [div_le_iff₀ (sqrt_pos.2 h6)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, sq_sqrt h6.le]

end ProbabilityTheory
