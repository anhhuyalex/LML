/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiWithDensity
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Laws with nonnegative moments

Under a product of laws all of whose moments are nonnegative, a product of factors `1 + r * M`,
with `r ≥ 0` and `M` a monomial, has mean at least one: expand the product, and every term is
nonnegative. This is the mechanism behind the Griffiths inequalities and behind the lower bound of
belief propagation for attractive binary models.

## Main results

* `MeasureTheory.one_le_integral_pi_prod_one_add_mul_prod_pow`: the inequality, and
  `MeasureTheory.one_le_lintegral_pi_prod_mul_ofReal_prod_one_add` for product densities.
* `mul_pow_add_mul_neg_pow_nonneg`: a centred two-point law whose larger jump is positive has
  nonnegative moments.
* `exists_nonneg_correlation_units`: a law of two signs with nonnegative covariance is
  `a s * b t * (1 + r * (s - 𝔼 s) * (t - 𝔼 t))` with `r ≥ 0`, and
  `exists_nonneg_correlation_units_ennreal` for a normalized `ℝ≥0∞` table.
* `exists_sign_forall_sum_units_mul_sub_pow_nonneg`: for laws on `ℤˣ` which lean to the same side,
  one sign makes all centred moments nonnegative.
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

/-- A signed law on `ℤˣ × ℤˣ` of mass one is the product of its marginals plus the determinant,
with the sign `s t`. -/
private theorem eq_sum_mul_sum_add_mul_det (p : ℤˣ → ℤˣ → ℝ)
    (h : p 1 1 + p 1 (-1) + p (-1) 1 + p (-1) (-1) = 1) (s t : ℤˣ) :
    p s t = (p s 1 + p s (-1)) * (p 1 t + p (-1) t) +
      (s : ℝ) * (t : ℝ) * (p 1 1 * p (-1) (-1) - p 1 (-1) * p (-1) 1) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one]
  · linear_combination (-p 1 1) * h
  · linear_combination (-p 1 (-1)) * h
  · linear_combination (-p (-1) 1) * h
  · linear_combination (-p (-1) (-1)) * h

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
    rw [← h1, ← ha, ← ha, ← hb, ← hb]; ring
  have hid : ∀ s t : ℤˣ, p s t = a s * b t + (s : ℝ) * (t : ℝ) * d := fun s t => by
    rw [← ha, ← hb]
    exact eq_sum_mul_sum_add_mul_det p (by rw [← h1, ← ha, ← ha]; ring) s t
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
    · rw [mul_left_comm, hprod]; field_simp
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

open scoped ENNReal

/-- **The sign which makes all the centred spin moments nonnegative**: let `a i` be laws on `ℤˣ`,
all leaning to the same side.  Then some `ε = ±1` makes every moment of `ε * (s - 𝔼 s)` under
every `a i` nonnegative. -/
theorem exists_sign_forall_sum_units_mul_sub_pow_nonneg {κ : Type*} {a : κ → ℤˣ → ℝ}
    (ha0 : ∀ i s, 0 ≤ a i s) (ha1 : ∀ i, a i 1 + a i (-1) = 1)
    (h : (∀ i, a i (-1) ≤ a i 1) ∨ ∀ i, a i 1 ≤ a i (-1)) :
    ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ i (k : ℕ), 0 ≤ ∑ s : ℤˣ, a i s * (ε * ((s : ℝ) - (a i 1 - a i (-1)))) ^ k := by
  have hm (i : κ) : a i (-1) = 1 - a i 1 := by linarith [ha1 i]
  rcases h with h | h
  · refine ⟨-1, by norm_num, fun i k => ?_⟩
    have h2 := mul_pow_add_mul_neg_pow_nonneg (ha0 i (-1)) (ha0 i 1)
      (mul_nonneg zero_le_two (ha0 i (-1))) (mul_le_mul_of_nonneg_left (h i) zero_le_two)
      (by ring : a i (-1) * (2 * a i 1) = a i 1 * (2 * a i (-1))) k
    rw [sum_units_int, add_comm]
    convert h2 using 4 <;>
      simp only [hm, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring
  · refine ⟨1, one_mul 1, fun i k => ?_⟩
    have h2 := mul_pow_add_mul_neg_pow_nonneg (ha0 i 1) (ha0 i (-1))
      (mul_nonneg zero_le_two (ha0 i 1)) (mul_le_mul_of_nonneg_left (h i) zero_le_two)
      (by ring : a i 1 * (2 * a i (-1)) = a i (-1) * (2 * a i 1)) k
    rw [sum_units_int]
    convert h2 using 4 <;>
      simp only [hm, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] <;> ring

/-- **A positively correlated pair of signs, in `ℝ≥0∞`.**  Let the normalized table `W s t / z` have
marginals `β` and `γ`, and let the determinant of `W` be nonnegative.  Then the table is
`β s * γ t * (1 + r * (s - 𝔼 s) * (t - 𝔼 t))` with `r ≥ 0`. -/
theorem exists_nonneg_correlation_units_ennreal {W : ℤˣ → ℤˣ → ℝ≥0∞} {z : ℝ≥0∞}
    {β γ : ℤˣ → ℝ≥0∞} (hz0 : z ≠ 0) (hW : ∀ s t, W s t ≠ ∞)
    (hrow : ∀ s, ∑ t, W s t / z = β s) (hcol : ∀ t, ∑ s, W s t / z = γ t) (hβ1 : ∑ s, β s = 1)
    (hdet : W 1 (-1) * W (-1) 1 ≤ W 1 1 * W (-1) (-1)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ s t : ℤˣ,
      0 ≤ 1 + r * (((s : ℝ) - ((β 1).toReal - (β (-1)).toReal)) *
          ((t : ℝ) - ((γ 1).toReal - (γ (-1)).toReal))) ∧
      W s t / z = β s * γ t * ENNReal.ofReal (1 + r *
        (((s : ℝ) - ((β 1).toReal - (β (-1)).toReal)) *
          ((t : ℝ) - ((γ 1).toReal - (γ (-1)).toReal)))) := by
  have hpt (s t : ℤˣ) : W s t / z ≠ ∞ := ENNReal.div_ne_top (hW s t) hz0
  have hβt (s : ℤˣ) : β s ≠ ∞ := hrow s ▸ ENNReal.sum_ne_top.2 fun t _ => hpt s t
  have hγt (t : ℤˣ) : γ t ≠ ∞ := hcol t ▸ ENNReal.sum_ne_top.2 fun s _ => hpt s t
  set p := fun s t => (W s t / z).toReal with hp
  have hrow' (s : ℤˣ) : ∑ t, p s t = (β s).toReal := by
    rw [hp, ← hrow s, ENNReal.toReal_sum fun t _ => hpt s t]
  have hcol' (t : ℤˣ) : ∑ s, p s t = (γ t).toReal := by
    rw [hp, ← hcol t, ENNReal.toReal_sum fun s _ => hpt s t]
  have h1 : (β 1).toReal + (β (-1)).toReal = 1 := by
    rw [← ENNReal.toReal_add (hβt _) (hβt _), ← sum_units_int β, hβ1, ENNReal.toReal_one]
  have hdet' : p 1 (-1) * p (-1) 1 ≤ p 1 1 * p (-1) (-1) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (hW _ _) (hW _ _)) hdet
    simp only [ENNReal.toReal_mul] at h
    simp only [hp, ENNReal.toReal_div, div_mul_div_comm]
    gcongr
  obtain ⟨r, hr0, hr⟩ := exists_nonneg_correlation_units (p := p) (fun _ _ => ENNReal.toReal_nonneg)
    hrow' hcol' h1 hdet'
  refine ⟨r, hr0, fun s t => ⟨(hr s t).1, ?_⟩⟩
  rw [← ENNReal.ofReal_toReal (hpt s t), ← ENNReal.ofReal_toReal (hβt s),
    ← ENNReal.ofReal_toReal (hγt t), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact congrArg ENNReal.ofReal (hr s t).2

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

/-- **Positivity of monomial expansions for product densities**: let the `β i` be measurable
probability densities, under which all moments of `f i` are nonnegative.  For `r ≥ 0` and monomials
making every factor nonnegative,
`1 ≤ ∫⁻ x, ∏ i, β i (x i) * ∏ a, (1 + r a * ∏ i, f i (x i) ^ n a i)`.
-/
theorem one_le_lintegral_pi_prod_mul_ofReal_prod_one_add {ι A : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (μ i)]
    {β : ∀ i, Ω i → ℝ≥0∞} [∀ i, IsProbabilityMeasure ((μ i).withDensity (β i))]
    {f : ∀ i, Ω i → ℝ} {s : Finset A} {r : A → ℝ} (hβ : ∀ i, Measurable (β i))
    (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i (k : ℕ), Integrable (fun x => f i x ^ k) ((μ i).withDensity (β i)))
    (h0 : ∀ i (k : ℕ), 0 ≤ ∫ x, f i x ^ k ∂(μ i).withDensity (β i))
    (hr : ∀ a ∈ s, 0 ≤ r a) (n : A → ι → ℕ)
    (hg0 : ∀ x : ∀ i, Ω i, ∀ a ∈ s, 0 ≤ 1 + r a * ∏ i, f i (x i) ^ n a i) :
    1 ≤ ∫⁻ x, (∏ i, β i (x i)) *
      ENNReal.ofReal (∏ a ∈ s, (1 + r a * ∏ i, f i (x i) ^ n a i)) ∂Measure.pi μ := by
  have hgm : Measurable fun x : ∀ i, Ω i => ∏ a ∈ s, (1 + r a * ∏ i, f i (x i) ^ n a i) := by
    refine Finset.measurable_prod _ fun a _ => (Measurable.const_mul ?_ _).const_add _
    exact Finset.measurable_prod _ fun i _ => ((hfm i).comp (measurable_pi_apply i)).pow_const _
  have hβpi : Measurable fun x : ∀ i, Ω i => ∏ i, β i (x i) :=
    Finset.measurable_prod _ fun i _ => (hβ i).comp (measurable_pi_apply i)
  have h1 := ENNReal.ofReal_le_ofReal (one_le_integral_pi_prod_one_add_mul_prod_pow
    (μ := fun i => (μ i).withDensity (β i)) hf h0 hr n)
  rw [ENNReal.ofReal_one, ofReal_integral_eq_lintegral_ofReal
      (integrable_pi_prod_one_add_mul_prod_pow (s := s) (r := r) hf n)
      (ae_of_all _ fun x => prod_nonneg (hg0 x)),
    Measure.pi_withDensity fun i => (hβ i).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hβpi hgm.ennreal_ofReal] at h1
  exact h1

end MeasureTheory
