/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ProdSampleMean
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumMoments
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second order expansion for products of independent sample means

Let `P` be the product over blocks of the sample means of a nonnegative `f` with mean `1` and
variance `τ`, and let `s` be the sum of the inverse block sizes. The Laplace transform of `P` is
`exp (-a) (1 + a² τ s / 2)` up to an error of order `s²`, uniformly in the number of blocks.

## Main results

* `ProbabilityTheory.exists_abs_integral_exp_neg_mul_prod_sampleMean_sub_le`.

## References

* No source found for this form. It is the rigorous version of the leading finite-width correction
  in J. Zavatone-Veth, PhD thesis, Harvard University, 2024, (2.21), stated there as a formal
  Edgeworth series.
-/

public section

open MeasureTheory
open scoped Nat

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

/-- Third order Taylor bound for `exp (-x)` around a nonnegative point. -/
private lemma abs_exp_neg_sub_taylor_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    |Real.exp (-x) - Real.exp (-a) *
      (1 - (x - a) + (x - a) ^ 2 / 2 - (x - a) ^ 3 / 6)| ≤ (x - a) ^ 4 / 24 := by
  rcases eq_or_ne a x with rfl | hax
  · simp
  have hf : ContDiff ℝ 4 fun t : ℝ => Real.exp (-1 * t) := by fun_prop
  obtain ⟨c, hc, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hax hf.contDiffOn
  have hc0 : 0 ≤ c := (le_min ha hx).trans hc.1.le
  have hd : ∀ (k : ℕ) (t : ℝ), iteratedDeriv k (fun t : ℝ => Real.exp (-1 * t)) t =
      (-1) ^ k * Real.exp (-1 * t) := fun k t => by rw [iteratedDeriv_exp_const_mul]
  have hw : ∀ k ∈ Finset.range 4, iteratedDerivWithin k (fun t : ℝ => Real.exp (-1 * t))
      (Set.uIcc a x) a = (-1) ^ k * Real.exp (-1 * a) := fun k hk => by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hax)
      ((hf.of_le (by exact_mod_cast (Finset.mem_range.1 hk).le)).contDiffAt) Set.left_mem_uIcc,
      hd]
  rw [taylor_within_apply, Finset.sum_congr rfl fun k hk => by rw [hw k hk], hd] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, smul_eq_mul,
    neg_one_mul] at h
  push_cast at h
  have e : Real.exp (-x) - Real.exp (-a) *
      (1 - (x - a) + (x - a) ^ 2 / 2 - (x - a) ^ 3 / 6) =
      Real.exp (-c) * (x - a) ^ 4 / 24 := by
    linear_combination h
  rw [e, abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) ?_) (by norm_num)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 hc0)

/-- The Laplace transform of a nonnegative variable of mean `1`, from bounds on its central
moments. -/
private lemma abs_integral_exp_neg_mul_sub_le_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → ℝ} (hPm : Measurable P) (hP0 : ∀ h, 0 ≤ P h)
    (hint : ∀ n ≤ 4, Integrable (fun h => (P h - 1) ^ n) μ) {τs C s a A : ℝ}
    (c1 : ∫ h, (P h - 1) ^ 1 ∂μ = 0) (c2 : |∫ h, (P h - 1) ^ 2 ∂μ - τs| ≤ C * s ^ 2)
    (c3 : |∫ h, (P h - 1) ^ 3 ∂μ| ≤ 4 * C * s ^ 2)
    (c4 : ∫ h, (P h - 1) ^ 4 ∂μ ≤ 11 * C * s ^ 2) (ha : a ∈ Set.Icc 0 A) (hC : 0 ≤ C) :
    |∫ h, Real.exp (-(a * P h)) ∂μ - Real.exp (-a) * (1 + a ^ 2 * τs / 2)| ≤
      (A ^ 2 * C / 2 + A ^ 3 * (4 * C) / 6 + A ^ 4 * (11 * C) / 24) * s ^ 2 := by
  obtain ⟨ha0, haA⟩ := ha
  have hA0 : 0 ≤ A := ha0.trans haA
  set T : Ω → ℝ := fun h => Real.exp (-a) * (1 - a * (P h - 1) ^ 1 + a ^ 2 / 2 * (P h - 1) ^ 2 -
    a ^ 3 / 6 * (P h - 1) ^ 3) with hT
  have i1 := (hint 1 (by norm_num)).const_mul a
  have i2 := (hint 2 (by norm_num)).const_mul (a ^ 2 / 2)
  have i3 := (hint 3 (by norm_num)).const_mul (a ^ 3 / 6)
  have i12 := ((integrable_const (1 : ℝ)).sub' i1).fun_add i2
  have hTint : Integrable T μ := (i12.sub' i3).const_mul _
  have hTval : ∫ h, T h ∂μ = Real.exp (-a) * (1 + a ^ 2 / 2 * ∫ h, (P h - 1) ^ 2 ∂μ -
      a ^ 3 / 6 * ∫ h, (P h - 1) ^ 3 ∂μ) := by
    rw [hT, integral_const_mul, integral_sub i12 i3, integral_add
      ((integrable_const (1 : ℝ)).sub' i1) i2, integral_sub (integrable_const _) i1]
    simp only [integral_const_mul, c1, integral_const, probReal_univ, one_smul, mul_zero,
      sub_zero]
  have hE : Integrable (fun h => Real.exp (-(a * P h))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun h => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha0 (hP0 h)))
  have hrem : |∫ h, Real.exp (-(a * P h)) ∂μ - ∫ h, T h ∂μ| ≤
      a ^ 4 / 24 * ∫ h, (P h - 1) ^ 4 ∂μ := by
    rw [← integral_sub hE hTint, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hint 4 le_rfl).const_mul _) (ae_of_all _ fun h => ?_)
    have h' := abs_exp_neg_sub_taylor_le ha0 (mul_nonneg ha0 (hP0 h))
    rw [Real.norm_eq_abs, hT]
    refine (le_of_eq_of_le (congrArg _ (by ring)) h').trans_eq (by ring)
  have he : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ha0)
  have hmain : |∫ h, T h ∂μ - Real.exp (-a) * (1 + a ^ 2 * τs / 2)| ≤
      a ^ 2 / 2 * (C * s ^ 2) + a ^ 3 / 6 * (4 * C * s ^ 2) := by
    have e : ∫ h, T h ∂μ - Real.exp (-a) * (1 + a ^ 2 * τs / 2) =
        Real.exp (-a) * (a ^ 2 / 2 * (∫ h, (P h - 1) ^ 2 ∂μ - τs) -
          a ^ 3 / 6 * ∫ h, (P h - 1) ^ 3 ∂μ) := by rw [hTval]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 2 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 3 / 6)]
    exact add_le_add (mul_le_mul_of_nonneg_left c2 (by positivity))
      (mul_le_mul_of_nonneg_left c3 (by positivity))
  have h4 : a ^ 4 / 24 * ∫ h, (P h - 1) ^ 4 ∂μ ≤ a ^ 4 / 24 * (11 * C * s ^ 2) :=
    mul_le_mul_of_nonneg_left c4 (by positivity)
  have h2 : a ^ 2 * (C * s ^ 2) ≤ A ^ 2 * (C * s ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haA 2) (by positivity)
  have h3 : a ^ 3 * (C * s ^ 2) ≤ A ^ 3 * (C * s ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haA 3) (by positivity)
  have h5 : a ^ 4 * (C * s ^ 2) ≤ A ^ 4 * (C * s ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 haA 4) (by positivity)
  have ht := abs_sub_le (∫ h, Real.exp (-(a * P h)) ∂μ) (∫ h, T h ∂μ)
    (Real.exp (-a) * (1 + a ^ 2 * τs / 2))
  nlinarith

/-- The central moments of a variable of mean `1`, from bounds on its raw moments. -/
private lemma central_moments_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → ℝ} {τs e : ℝ}
    (hint : ∀ k ≤ 4, Integrable (fun h => P h ^ k) μ) (h1 : ∫ h, P h ∂μ = 1)
    (e2 : |∫ h, P h ^ 2 ∂μ - 1 - τs| ≤ e) (e3 : |∫ h, P h ^ 3 ∂μ - 1 - 3 * τs| ≤ e)
    (e4 : |∫ h, P h ^ 4 ∂μ - 1 - 6 * τs| ≤ e) :
    (∀ n ≤ 4, Integrable (fun h => (P h - 1) ^ n) μ) ∧ ∫ h, (P h - 1) ^ 1 ∂μ = 0 ∧
      |∫ h, (P h - 1) ^ 2 ∂μ - τs| ≤ e ∧ |∫ h, (P h - 1) ^ 3 ∂μ| ≤ 4 * e ∧
      ∫ h, (P h - 1) ^ 4 ∂μ ≤ 11 * e := by
  set m : ℕ → ℝ := fun k => ∫ h, P h ^ k ∂μ with hmdef
  have hm0 : m 0 = 1 := by simp [hmdef]
  have hm1 : m 1 = 1 := by simpa [hmdef] using h1
  have hc : ∀ n ≤ 4, ∫ h, (P h - 1) ^ n ∂μ =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ (n - k) * m k := fun n hn => by
    simp_rw [sub_eq_add_neg, add_pow]
    rw [integral_finsetSum _ fun k hk => ((hint k ((Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk)).trans hn)).mul_const _).mul_const _]
    exact Finset.sum_congr rfl fun k _ => by
      rw [integral_mul_const, integral_mul_const, hmdef]
      ring
  have hcint : ∀ n ≤ 4, Integrable (fun h => (P h - 1) ^ n) μ := fun n hn => by
    simp_rw [sub_eq_add_neg, add_pow]
    exact integrable_finsetSum _ fun k hk => ((hint k ((Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk)).trans hn)).mul_const _).mul_const _
  change |m 2 - 1 - τs| ≤ e at e2
  change |m 3 - 1 - 3 * τs| ≤ e at e3
  change |m 4 - 1 - 6 * τs| ≤ e at e4
  rw [abs_le] at e2 e3 e4
  refine ⟨hcint, ?_, ?_, ?_, ?_⟩
  · rw [hc 1 (by norm_num)]
    simp [Finset.sum_range_succ, hm0, hm1]
  · rw [hc 2 (by norm_num), abs_le]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, hm0, hm1]
    push_cast
    constructor <;> linarith [e2.1, e2.2]
  · rw [hc 3 (by norm_num), abs_le]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, hm0, hm1]
    push_cast
    constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]
  · rw [hc 4 le_rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, hm0, hm1]
    push_cast
    linarith [e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- A product of numbers close to `1` is close to `1` plus the sum of the deviations. -/
private lemma abs_prod_one_add_sub_le {κ : Type*} (t : Finset κ) (u : κ → ℝ) :
    |∏ k ∈ t, (1 + u k) - 1 - ∑ k ∈ t, u k| ≤
      (∑ k ∈ t, |u k|) ^ 2 * Real.exp (∑ k ∈ t, |u k|) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Finset.sum_insert hk]
    set S := ∑ j ∈ t, |u j| with hS
    set D := ∏ j ∈ t, (1 + u j) - 1 - ∑ j ∈ t, u j with hD
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsum : |∑ j ∈ t, u j| ≤ S := Finset.abs_sum_le_sum_abs _ _
    have he : (1 + u k) * ∏ j ∈ t, (1 + u j) - 1 - (u k + ∑ j ∈ t, u j) =
        (1 + u k) * D + u k * ∑ j ∈ t, u j := by rw [hD]; ring
    rw [he, Real.exp_add]
    have h1 : |1 + u k| ≤ Real.exp |u k| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, add_comm]
      exact Real.add_one_le_exp _
    have h2 : 1 ≤ Real.exp |u k| := Real.one_le_exp (abs_nonneg _)
    have h3 : 1 ≤ Real.exp S := Real.one_le_exp hS0
    have h4 : |u k| * S ≤ |u k| * S * (Real.exp |u k| * Real.exp S) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h2 h3)
    calc |(1 + u k) * D + u k * ∑ j ∈ t, u j|
        ≤ |1 + u k| * |D| + |u k| * |∑ j ∈ t, u j| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul]
      _ ≤ Real.exp |u k| * (S ^ 2 * Real.exp S) + |u k| * S :=
          add_le_add (mul_le_mul h1 ih (abs_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))
      _ ≤ (|u k| + S) ^ 2 * (Real.exp |u k| * Real.exp S) := by
          have h5 : 0 ≤ Real.exp |u k| * Real.exp S := by positivity
          nlinarith [mul_nonneg (sq_nonneg (u k)) h5, mul_nonneg (mul_nonneg (abs_nonneg (u k))
            hS0) h5, sq_abs (u k)]

/-- Binomial expansion of a moment of the sample mean of `1 + g`, transported to `Fin n`. -/
private lemma integral_sampleMean_one_add_pow {g : α → ℝ}
    (hint : ∀ j ≤ 4, Integrable (fun x => g x ^ j) ν) (β : Type*) [Fintype β] [Nonempty β]
    {k : ℕ} (hk : k ≤ 4) :
    ∫ z, ((Fintype.card β : ℝ)⁻¹ * ∑ i, (1 + g (z i))) ^ k ∂Measure.pi (fun _ : β => ν) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((Fintype.card β : ℝ)⁻¹ ^ j *
        ∫ y : Fin (Fintype.card β) → α, (∑ i, g (y i)) ^ j ∂Measure.pi (fun _ => ν)) := by
  set n := Fintype.card β with hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hm : ∫ z, ((n : ℝ)⁻¹ * ∑ i, (1 + g (z i))) ^ k ∂Measure.pi (fun _ : β => ν) =
      ∫ y : Fin n → α, (1 + (n : ℝ)⁻¹ * ∑ i, g (y i)) ^ k ∂Measure.pi (fun _ => ν) := by
    have e := measurePreserving_piCongrLeft (fun _ : Fin n => ν) (Fintype.equivFin β)
    rw [← e.integral_comp' fun y : Fin n → α => (1 + (n : ℝ)⁻¹ * ∑ i, g (y i)) ^ k]
    refine integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ k) ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul,
      mul_one, mul_add, inv_mul_cancel₀ hn0]
    refine congrArg (fun t => 1 + (n : ℝ)⁻¹ * t) ?_
    refine Fintype.sum_equiv (Fintype.equivFin β) _ _ fun i => ?_
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have hS : ∀ j ≤ 4, Integrable (fun y : Fin n → α => (∑ i, g (y i)) ^ j)
      (Measure.pi fun _ : Fin n => ν) := fun j hj =>
    integrable_pow_sum_pi (fun i hi => hint i (hi.trans hj)) n
  rw [hm]
  simp_rw [add_comm (1 : ℝ), add_pow, one_pow, mul_one, mul_pow]
  rw [integral_finsetSum _ fun j hj => ((hS j ((Nat.lt_succ_iff.1
    (Finset.mem_range.1 hj)).trans hk)).const_mul _).mul_const _]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, integral_const_mul, mul_comm]

/-- Factors `1 + c x_b + O(x_b²)` multiply to `1 + c ∑ x_b + O((∑ x_b)²)`. -/
private lemma abs_prod_one_add_sub_linear_le {κ : Type*} [Fintype κ] {u x : κ → ℝ} {c D B : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hcD : c ≤ D) (hx0 : ∀ b, 0 ≤ x b) (hx1 : ∀ b, x b ≤ 1)
    (hs : ∑ b, x b ≤ 1) (hu : ∀ b, |u b - c * x b| ≤ B * x b ^ 2) :
    |∏ b, (1 + u b) - 1 - c * ∑ b, x b| ≤
      ((D + B) ^ 2 * Real.exp (D + B) + B) * (∑ b, x b) ^ 2 := by
  set s := ∑ b, x b with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun b _ => hx0 b
  have hD : 0 ≤ D := hc.trans hcD
  have habs : ∑ b, |u b| ≤ (D + B) * s := by
    rw [hsdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h2 : |c * x b| ≤ D * x b := by
      rw [abs_of_nonneg (mul_nonneg hc (hx0 b))]
      exact mul_le_mul_of_nonneg_right hcD (hx0 b)
    have h3 : B * x b ^ 2 ≤ B * x b :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (hx0 b) (hx1 b) two_ne_zero) hB
    have h4 := abs_sub_abs_le_abs_sub (u b) (c * x b)
    rw [add_mul]
    linarith [hu b]
  have hsq : |∑ b, u b - c * s| ≤ B * s ^ 2 := by
    rw [hsdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hu b).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hx0 b) hB
  have hprod := abs_prod_one_add_sub_le Finset.univ u
  have hT : (∑ b, |u b|) ^ 2 * Real.exp (∑ b, |u b|) ≤
      (D + B) ^ 2 * Real.exp (D + B) * s ^ 2 := by
    have h0 : 0 ≤ ∑ b, |u b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : Real.exp (∑ b, |u b|) ≤ Real.exp (D + B) :=
      Real.exp_le_exp.2 (habs.trans (mul_le_of_le_one_right (by positivity) hs))
    refine (mul_le_mul (pow_le_pow_left₀ h0 habs 2) h2 (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    ring
  have h := abs_add_le (∏ b, (1 + u b) - 1 - ∑ b, u b) (∑ b, u b - c * s)
  rw [sub_add_sub_cancel] at h
  linarith

/-- The first four moments of a sample mean of mean `1` are `1 + C(k, 2) τ / n + O(n⁻²)`. -/
private lemma exists_abs_moment_sampleMean_sub_le {g : α → ℝ}
    (hint : ∀ j ≤ 4, Integrable (fun x => g x ^ j) ν) (h0 : ∫ x, g x ∂ν = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (β : Type) [Fintype β] [Nonempty β], ∀ k ∈ Finset.range 5,
      |∫ z, ((Fintype.card β : ℝ)⁻¹ * ∑ i, (1 + g (z i))) ^ k ∂Measure.pi (fun _ : β => ν) -
        1 - k.choose 2 * (∫ x, g x ^ 2 ∂ν) / Fintype.card β| ≤ B / (Fintype.card β : ℝ) ^ 2 := by
  set μ₂ := ∫ x, g x ^ 2 ∂ν with h2
  set μ₃ := ∫ x, g x ^ 3 ∂ν with h3
  set μ₄ := ∫ x, g x ^ 4 ∂ν with h4
  refine ⟨4 * |μ₃| + 3 * μ₂ ^ 2 + |μ₄ - 3 * μ₂ ^ 2|, by positivity, fun β _ _ k hk => ?_⟩
  set n := Fintype.card β with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨e2, e3, e4⟩ := integral_sum_pow_two_three_four_pi hint h0 n
  have e1 : ∫ y : Fin n → α, ∑ i, g (y i) ∂Measure.pi (fun _ => ν) = 0 := by
    have hg : Integrable g ν := by simpa using hint 1 (by norm_num)
    rw [integral_finsetSum _ fun i _ => integrable_comp_eval (μ := fun _ : Fin n => ν) hg]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_comp_eval (μ := fun _ : Fin n => ν) hg.aestronglyMeasurable, h0]
  have hb : ∀ {t : ℝ}, |t| ≤ 4 * |μ₃| + 3 * μ₂ ^ 2 + |μ₄ - 3 * μ₂ ^ 2| →
      |t / (n : ℝ) ^ 2| ≤ (4 * |μ₃| + 3 * μ₂ ^ 2 + |μ₄ - 3 * μ₂ ^ 2|) / (n : ℝ) ^ 2 :=
    fun ht => by
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right ht (by positivity)
  have ha3 : |μ₃ / n| ≤ |μ₃| := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) hn1
  have ha4 : |(μ₄ - 3 * μ₂ ^ 2) / n| ≤ |μ₄ - 3 * μ₂ ^ 2| := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) hn1
  have h0s : ∫ y : Fin n → α, (∑ i, g (y i)) ^ 0 ∂Measure.pi (fun _ => ν) = 1 := by simp
  have h1s : ∫ y : Fin n → α, (∑ i, g (y i)) ^ 1 ∂Measure.pi (fun _ => ν) = 0 := by
    simpa using e1
  rw [integral_sampleMean_one_add_pow hint β (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ← hn]
  have hμ₃ := abs_nonneg μ₃
  have hμ₄ := abs_nonneg (μ₄ - 3 * μ₂ ^ 2)
  have hμ₂ := sq_nonneg μ₂
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    have := Finset.mem_range.1 hk
    omega
  all_goals simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0s, h1s, e2, e3, e4,
    Nat.choose, ← h2, ← h3, ← h4]
  all_goals push_cast
  · simpa using by positivity
  · simpa using by positivity
  · refine le_of_eq_of_le (abs_eq_zero.2 ?_) (by positivity)
    field_simp
    ring
  · refine le_of_eq_of_le (congrArg _ (show _ = (μ₃) / (n : ℝ) ^ 2 by field_simp; ring))
      (hb (by linarith))
  · refine le_of_eq_of_le (congrArg _ (show _ =
      (4 * μ₃ + 3 * μ₂ ^ 2 + (μ₄ - 3 * μ₂ ^ 2) / n) / (n : ℝ) ^ 2 by field_simp; ring)) (hb ?_)
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * μ₂ ^ 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- Powers up to the fourth of a product of sample means are integrable. -/
private lemma integrable_prod_sampleMean_pow {κ : Type*} [Fintype κ] (ι : κ → Type*)
    [∀ k, Fintype (ι k)] {f : α → ℝ} (hf : MemLp f 4 ν) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun h => (∏ b, (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (h b i)) ^ k)
      (Measure.pi fun b => Measure.pi fun _ : ι b => ν) := by
  have hpow : ∀ b, Integrable (fun z : ι b → α => ((Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (z i)) ^ k)
      (Measure.pi fun _ : ι b => ν) := fun b => by
    have hmean : MemLp (fun z : ι b → α => (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (z i)) 4
        (Measure.pi fun _ : ι b => ν) := by
      have hi : ∀ i : ι b, MemLp (fun z : ι b → α => f (z i)) 4 (Measure.pi fun _ : ι b => ν) :=
        fun i => hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι b => ν) i)
      exact (memLp_finsetSum Finset.univ fun i _ => hi i).const_mul _
    have hk' := hmean.mono_exponent (p := (k : ENNReal)) (by exact_mod_cast hk)
    refine hk'.integrable_norm_pow'.mono' (hk'.aestronglyMeasurable.pow k) (ae_of_all _ fun z => ?_)
    exact (norm_pow _ _).le
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod_dep
    (f := fun (b : κ) (z : ι b → α) => ((Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (z i)) ^ k) hpow

/-- The first four moments of a product of sample means are `1 + C(k, 2) τ s + O(s²)`. -/
private lemma exists_abs_moment_prod_sampleMean_sub_le {f : α → ℝ}
    (hint : ∀ j ≤ 4, Integrable (fun x => (f x - 1) ^ j) ν) (h1 : ∫ x, (f x - 1) ∂ν = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Type) [Fintype κ] (ι : κ → Type) [∀ k, Fintype (ι k)]
      [∀ k, Nonempty (ι k)], ∑ k, (Fintype.card (ι k) : ℝ)⁻¹ ≤ 1 → ∀ k ∈ Finset.range 5,
      |∫ h, (∏ b, (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (h b i)) ^ k
          ∂(Measure.pi fun b => Measure.pi fun _ : ι b => ν) - 1 -
        k.choose 2 * (∫ x, (f x - 1) ^ 2 ∂ν) * ∑ b, (Fintype.card (ι b) : ℝ)⁻¹| ≤
        C * (∑ b, (Fintype.card (ι b) : ℝ)⁻¹) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_moment_sampleMean_sub_le (g := fun x => f x - 1) hint h1
  set τ := ∫ x, (f x - 1) ^ 2 ∂ν with hτ
  have hτ0 : 0 ≤ τ := integral_nonneg fun x => sq_nonneg _
  refine ⟨(6 * τ + B) ^ 2 * Real.exp (6 * τ + B) + B, by positivity,
    fun κ _ ι _ _ hs k hk => ?_⟩
  set s := ∑ b, (Fintype.card (ι b) : ℝ)⁻¹ with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  set u : κ → ℝ := fun b => ∫ z, ((Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (z i)) ^ k
    ∂Measure.pi (fun _ : ι b => ν) - 1 with hu
  have hfac : ∫ h, (∏ b, (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (h b i)) ^ k
      ∂(Measure.pi fun b => Measure.pi fun _ : ι b => ν) = ∏ b, (1 + u b) := by
    simp_rw [← Finset.prod_pow, hu, add_sub_cancel]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun (b : κ) (z : ι b → α) => ((Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (z i)) ^ k)
  have hrem : ∀ b, |u b - k.choose 2 * τ / Fintype.card (ι b)| ≤
      B * ((Fintype.card (ι b) : ℝ)⁻¹) ^ 2 := fun b => by
    have h := hB (ι b) k hk
    simp only [add_sub_cancel] at h
    rwa [inv_pow, ← div_eq_mul_inv]
  have hch : (k.choose 2 : ℝ) ≤ 6 := by
    have : k.choose 2 ≤ Nat.choose 4 2 :=
      Nat.choose_le_choose 2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    exact_mod_cast this
  rw [hfac]
  refine abs_prod_one_add_sub_linear_le (x := fun b => (Fintype.card (ι b) : ℝ)⁻¹)
    (c := k.choose 2 * τ) hB0 (by positivity) (mul_le_mul_of_nonneg_right hch hτ0)
    (fun b => by positivity) (fun b => inv_le_one_of_one_le₀
      (by exact_mod_cast Fintype.card_pos)) hs fun b => ?_
  rw [← div_eq_mul_inv]
  exact hrem b

/-- **Second order expansion of the Laplace transform of a product of sample means.** Let `f ≥ 0`
have mean `1` and variance `τ`, and let `s = ∑ 1 / n_k ≤ 1`. Then
`∫ exp (-a P) = exp (-a) (1 + a² τ s / 2) + O(s²)`, uniformly for `a ∈ [0, A]`, in the number of
blocks and in their sizes. -/
theorem exists_abs_integral_exp_neg_mul_prod_sampleMean_sub_le {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (h4 : MemLp f 4 ν) (h1 : ∫ x, f x ∂ν = 1) (A : ℝ) :
    ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] (ι : κ → Type) [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)],
      ∑ k, (Fintype.card (ι k) : ℝ)⁻¹ ≤ 1 → ∀ a ∈ Set.Icc 0 A,
      |∫ h, Real.exp (-(a * ∏ b, (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (h b i)))
          ∂(Measure.pi fun b => Measure.pi fun _ : ι b => ν) -
        Real.exp (-a) * (1 + a ^ 2 * (∫ x, (f x - 1) ^ 2 ∂ν) *
          (∑ b, (Fintype.card (ι b) : ℝ)⁻¹) / 2)| ≤
        C * (∑ b, (Fintype.card (ι b) : ℝ)⁻¹) ^ 2 := by
  have hg : MemLp (fun x => f x - 1) 4 ν := h4.sub (memLp_const 1)
  have hint : ∀ j ≤ 4, Integrable (fun x => (f x - 1) ^ j) ν := fun j hj => by
    have hj' := hg.mono_exponent (p := (j : ENNReal)) (by exact_mod_cast hj)
    exact hj'.integrable_norm_pow'.mono' (hj'.aestronglyMeasurable.pow j)
      (ae_of_all _ fun x => (norm_pow _ _).le)
  have h1' : ∫ x, (f x - 1) ∂ν = 0 := by
    rw [integral_sub (h4.integrable (by norm_num)) (integrable_const _), h1]
    simp
  obtain ⟨C, hC0, hC⟩ := exists_abs_moment_prod_sampleMean_sub_le hint h1'
  refine ⟨A ^ 2 * C / 2 + A ^ 3 * (4 * C) / 6 + A ^ 4 * (11 * C) / 24,
    fun κ _ ι _ _ hs a ha => ?_⟩
  set τ := ∫ x, (f x - 1) ^ 2 ∂ν with hτ
  set s := ∑ b, (Fintype.card (ι b) : ℝ)⁻¹ with hsdef
  set μ := Measure.pi fun b => Measure.pi fun _ : ι b => ν with hμ
  set P : ((b : κ) → ι b → α) → ℝ := fun h => ∏ b, (Fintype.card (ι b) : ℝ)⁻¹ * ∑ i, f (h b i)
    with hP
  have hP0 : ∀ h, 0 ≤ P h := fun h => Finset.prod_nonneg fun b _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf0 _)
  have hPm : Measurable P := by fun_prop
  have hPint : ∀ k ≤ 4, Integrable (fun h => P h ^ k) μ := fun k hk =>
    integrable_prod_sampleMean_pow ι h4 hk
  have hm : ∀ k ∈ Finset.range 5, |∫ h, P h ^ k ∂μ - 1 - k.choose 2 * τ * s| ≤ C * s ^ 2 :=
    fun k hk => hC κ ι hs k hk
  have hm1 : ∫ h, P h ∂μ = 1 := by
    have e := integral_prod_sampleMean (ν := ν) (ι := ι) (f := f) (h4.mono_exponent (by norm_num))
    rw [hμ, hP, e, h1, one_pow]
  obtain ⟨hcint, c1, c2, c3, c4⟩ :=
    central_moments_of_moments (τs := τ * s) (e := C * s ^ 2) hPint hm1
      (by simpa [Nat.choose, mul_assoc] using hm 2 (by simp))
      (by simpa [Nat.choose, mul_assoc] using hm 3 (by simp))
      (by simpa [Nat.choose, mul_assoc] using hm 4 (by simp))
  rw [mul_assoc (a ^ 2) τ s]
  exact abs_integral_exp_neg_mul_sub_le_of_moments hPm hP0 hcint c1 c2
    (c3.trans_eq (by ring)) (c4.trans_eq (by ring)) ha hC0

end ProbabilityTheory
