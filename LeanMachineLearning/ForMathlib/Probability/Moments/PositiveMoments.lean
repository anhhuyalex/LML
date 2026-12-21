/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Laws with nonnegative moments

Under a product of laws all of whose moments are nonnegative, a product of factors `1 + r * M`,
with `r ≥ 0` and `M` a monomial, has mean at least one: expand the product, and every term is
nonnegative. This is the mechanism behind the Griffiths inequalities and behind the lower bound of
belief propagation for attractive binary models.

## Main results

* `MeasureTheory.one_le_integral_pi_prod_one_add_mul_prod_pow`: the inequality.
* `mul_pow_add_mul_neg_pow_nonneg`: a centred two-point law whose larger jump is positive has
  nonnegative moments.
* `exists_nonneg_correlation_units`: a law of two signs with nonnegative covariance is
  `a s * b t * (1 + r * (s - 𝔼 s) * (t - 𝔼 t))` with `r ≥ 0`.
-/

@[expose] public section

open Finset

/-- **A centred two-point law** with atoms `x` and `-y`, `0 ≤ y ≤ x`, has nonnegative moments. -/
theorem mul_pow_add_mul_neg_pow_nonneg {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q x y : R} (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h : p * x = q * y) (k : ℕ) : 0 ≤ p * x ^ k + q * (-y) ^ k := by
  rcases k with _ | n
  · simpa using add_nonneg hp hq
  have h1 : -(y ^ (n + 1)) ≤ (-y) ^ (n + 1) := by
    refine (abs_le.1 ?_).1
    rw [abs_pow, abs_neg, abs_of_nonneg hy]
  have h2 : p * x ^ (n + 1) - q * y ^ (n + 1) = p * x * (x ^ n - y ^ n) := by
    rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc, ← h, mul_sub]
  have h3 : 0 ≤ p * x * (x ^ n - y ^ n) :=
    mul_nonneg (mul_nonneg hp (hy.trans hyx)) (sub_nonneg.2 (pow_le_pow_left₀ hy hyx n))
  calc 0 ≤ p * x ^ (n + 1) - q * y ^ (n + 1) := h2 ▸ h3
    _ = p * x ^ (n + 1) + q * -(y ^ (n + 1)) := by rw [mul_neg, sub_eq_add_neg]
    _ ≤ p * x ^ (n + 1) + q * (-y) ^ (n + 1) := by gcongr

/-- **A positively correlated pair of signs.** A law `p` on `ℤˣ × ℤˣ` with marginals `a`, `b` and
nonnegative covariance is `p s t = a s * b t * (1 + r * (s - 𝔼 s) * (t - 𝔼 t))` with `r ≥ 0`;
the covariance is `4 * (p 1 1 * p (-1) (-1) - p 1 (-1) * p (-1) 1)`. -/
theorem exists_nonneg_correlation_units {p : ℤˣ → ℤˣ → ℝ} (hp : ∀ s t, 0 ≤ p s t)
    {a b : ℤˣ → ℝ} (ha : ∀ s, ∑ t, p s t = a s) (hb : ∀ t, ∑ s, p s t = b t)
    (h1 : a 1 + a (-1) = 1) (hdet : p 1 (-1) * p (-1) 1 ≤ p 1 1 * p (-1) (-1)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ s t : ℤˣ,
      0 ≤ 1 + r * (((s : ℝ) - (a 1 - a (-1))) * ((t : ℝ) - (b 1 - b (-1)))) ∧
      p s t = a s * b t *
        (1 + r * (((s : ℝ) - (a 1 - a (-1))) * ((t : ℝ) - (b 1 - b (-1))))) := by
  simp only [sum_units_int] at ha hb
  set d := p 1 1 * p (-1) (-1) - p 1 (-1) * p (-1) 1 with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hdet
  have ha0 : ∀ s, 0 ≤ a s := fun s => ha s ▸ add_nonneg (hp _ _) (hp _ _)
  have hb0 : ∀ t, 0 ≤ b t := fun t => hb t ▸ add_nonneg (hp _ _) (hp _ _)
  have h1' : b 1 + b (-1) = 1 := by
    rw [← h1, ← ha, ← ha, ← hb, ← hb]
    ring
  have hid : ∀ s t : ℤˣ, p s t = a s * b t + (s : ℝ) * (t : ℝ) * d := fun s t => by
    have hsum : p 1 1 + p 1 (-1) + p (-1) 1 + p (-1) (-1) = 1 := by
      rw [← h1, ← ha, ← ha]
      ring
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp only [← ha, ← hb, hd, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one]
    · linear_combination (-p 1 1) * hsum
    · linear_combination (-p 1 (-1)) * hsum
    · linear_combination (-p (-1) 1) * hsum
    · linear_combination (-p (-1) (-1)) * hsum
  set D := 4 * (a 1 * a (-1)) * (b 1 * b (-1)) with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_four (mul_nonneg (ha0 _) (ha0 _)))
    (mul_nonneg (hb0 _) (hb0 _))
  -- the covariance vanishes when a marginal is degenerate
  have hdeg : D = 0 → d = 0 := fun h => by
    have hrow : ∀ s, a s = 0 → p s 1 = 0 ∧ p s (-1) = 0 := fun s hs =>
      (add_eq_zero_iff_of_nonneg_left (hp _ _) (hp _ _)).1 ((ha s).trans hs)
    have hcol : ∀ t, b t = 0 → p 1 t = 0 ∧ p (-1) t = 0 := fun t ht =>
      (add_eq_zero_iff_of_nonneg_left (hp _ _) (hp _ _)).1 ((hb t).trans ht)
    simp only [hD, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
    rcases h with (h | h) | (h | h)
    · simp [hd, hrow _ h]
    · simp [hd, hrow _ h]
    · simp [hd, hcol _ h]
    · simp [hd, hcol _ h]
  have hkey : ∀ s t : ℤˣ, a s * b t *
      (d / D * (((s : ℝ) - (a 1 - a (-1))) * ((t : ℝ) - (b 1 - b (-1))))) =
      (s : ℝ) * (t : ℝ) * d := fun s t => by
    have hprod : a s * b t * (((s : ℝ) - (a 1 - a (-1))) * ((t : ℝ) - (b 1 - b (-1)))) =
        (s : ℝ) * (t : ℝ) * D := by
      have ea : a (-1) = 1 - a 1 := by linarith
      have eb : b (-1) = 1 - b 1 := by linarith
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or t with rfl | rfl <;>
        simp only [hD, ea, eb, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring
    rcases eq_or_ne D 0 with h | h
    · simp [hdeg h]
    · rw [mul_left_comm, hprod]
      field_simp
  refine ⟨d / D, div_nonneg hd0 hD0, fun s t => ?_⟩
  have heq : p s t = a s * b t *
      (1 + d / D * (((s : ℝ) - (a 1 - a (-1))) * ((t : ℝ) - (b 1 - b (-1))))) := by
    rw [mul_add, mul_one, hkey, hid]
  refine ⟨?_, heq⟩
  rcases (mul_nonneg (ha0 s) (hb0 t)).lt_or_eq with h | h
  · exact nonneg_of_mul_nonneg_right (heq ▸ hp s t) h
  · rcases eq_or_ne D 0 with hD' | hD'
    · simp [hD']
    refine absurd ?_ hD'
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases mul_eq_zero.1 h.symm with h | h <;> simp [hD, h]

namespace MeasureTheory

variable {ι A : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, Ω i → ℝ}
  {s : Finset A} {r : A → ℝ}

omit [∀ i, MeasurableSpace (Ω i)] in
private theorem prod_one_add_mul_prod_pow (y : ∀ i, Ω i) (n : A → ι → ℕ) :
    ∏ a ∈ s, (1 + r a * ∏ i, f i (y i) ^ n a i) =
      ∑ t ∈ s.powerset, (∏ a ∈ t, r a) * ∏ i, f i (y i) ^ ∑ a ∈ t, n a i := by
  classical
  rw [prod_one_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_comm]
  simp only [prod_pow_eq_pow_sum]

/-- Products of factors `1 + r * M`, with `M` a monomial in independent variables with finite
moments, are integrable. -/
theorem integrable_pi_prod_one_add_mul_prod_pow
    (hf : ∀ i k, Integrable (fun x => f i x ^ k) (μ i)) (n : A → ι → ℕ) :
    Integrable (fun y => ∏ a ∈ s, (1 + r a * ∏ i, f i (y i) ^ n a i)) (Measure.pi μ) := by
  simp only [prod_one_add_mul_prod_pow _ n]
  exact integrable_finsetSum _ fun t _ => (Integrable.fintype_prod_dep fun i => hf i _).const_mul _

/-- **Positivity of monomial expansions**: if all the moments of the independent variables are
nonnegative and `r ≥ 0`, then `1 ≤ 𝔼 ∏ a, (1 + r a * ∏ i, f i ^ n a i)`. -/
theorem one_le_integral_pi_prod_one_add_mul_prod_pow
    (hf : ∀ i k, Integrable (fun x => f i x ^ k) (μ i)) (h0 : ∀ i k, 0 ≤ ∫ x, f i x ^ k ∂μ i)
    (hr : ∀ a ∈ s, 0 ≤ r a) (n : A → ι → ℕ) :
    1 ≤ ∫ y, ∏ a ∈ s, (1 + r a * ∏ i, f i (y i) ^ n a i) ∂Measure.pi μ := by
  classical
  set F := fun (t : Finset A) (y : ∀ i, Ω i) =>
    (∏ a ∈ t, r a) * ∏ i, f i (y i) ^ ∑ a ∈ t, n a i with hF
  have hint : ∀ t, Integrable (F t) (Measure.pi μ) := fun t =>
    (Integrable.fintype_prod_dep fun i => hf i _).const_mul _
  have hF0 : ∀ t ∈ s.powerset, 0 ≤ ∫ y, F t y ∂Measure.pi μ := fun t ht => by
    rw [hF]
    simp only
    rw [integral_const_mul, integral_fintype_prod_eq_prod fun i x => f i x ^ ∑ a ∈ t, n a i]
    exact mul_nonneg (prod_nonneg fun a ha => hr a (mem_powerset.1 ht ha))
      (prod_nonneg fun i _ => h0 i _)
  have h1 : ∫ y, F ∅ y ∂Measure.pi μ = 1 := by simp [hF]
  simp only [prod_one_add_mul_prod_pow _ n]
  rw [integral_finsetSum _ fun t _ => hint t, ← h1]
  exact single_le_sum hF0 (empty_mem_powerset s)

end MeasureTheory
