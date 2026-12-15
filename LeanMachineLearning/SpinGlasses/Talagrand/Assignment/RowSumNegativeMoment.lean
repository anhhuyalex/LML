/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The first negative moment of a weighted row sum

Let `a l` be i.i.d. weights `exp (-γ c l)` with uniform costs, and let `0 ≤ u l ≤ 1` with
`m γ ≤ ∑ u l`. The variable `(∑ a l u l)⁻¹` is the row ratio that corresponds to the column ratios
`u`. This file bounds its mean: `m E (∑ a l u l)⁻¹` is at most `4/3 + m e^{-3m/4} / (m/2 - 1)`, up
to terms that vanish when `γ → ∞`.

The proof uses `E S⁻¹ = ∫ t in 0..∞, E e^{-tS}` and three bounds for the Laplace transform
`L(t) = E e^{-ta}` of one weight. Jensen's inequality gives `E e^{-tS} ≤ L(t) ^ ∑ u`.

## Main statements

* `SpinGlasses.ae_pos_and_integrable_inv_sum_mul_weightLaw`: the sum is positive and its inverse is
  integrable for `m > 2`.
* `SpinGlasses.mul_integral_inv_sum_mul_weightLaw_le`: the bound for the mean.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6, Theorem 7.1.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped SpinGlasses.Assignment

namespace SpinGlasses

/-! ### The Laplace transform of one weight -/

/-- `∫ x in 0..b, exp (-(c x)) = (1 - exp (-(c b))) / c`. -/
private lemma intervalIntegral_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    ∫ x in (0 : ℝ)..b, exp (-(c * x)) = (1 - exp (-(c * b))) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => exp (-y)) hc]
  simp [div_eq_inv_mul]

/-- A lower bound for `1 - L(t)` on a part `[0, b]` of the costs, from
`1 - e^{-z} ≥ z - z² / 2`. -/
private lemma le_integral_one_sub_exp {γ b t : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (t * (1 - exp (-(γ * b))) - t ^ 2 / 4) / γ ≤
      ∫ x in (0 : ℝ)..b, (1 - exp (-(t * exp (-(γ * x))))) := by
  have hpt (x : ℝ) : t * exp (-(γ * x)) - t ^ 2 / 2 * exp (-(2 * γ * x)) ≤
      1 - exp (-(t * exp (-(γ * x)))) := by
    have h := Real.exp_neg_le_one_sub_add_sq_div_two (by positivity : 0 ≤ t * exp (-(γ * x)))
    rw [mul_pow, ← exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(γ * x) = -(2 * γ * x) by push_cast; ring] at h
    linarith
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 b :=
    hf.intervalIntegrable _ _
  refine le_trans ?_ (intervalIntegral.integral_mono_on hb (hi (by fun_prop)) (hi (by fun_prop))
    fun x _ => hpt x)
  rw [intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_neg_mul hγ.ne', intervalIntegral_exp_neg_mul (by positivity)]
  have h : t ^ 2 / 2 * ((1 - exp (-(2 * γ * b))) / (2 * γ)) ≤ t ^ 2 / 2 * (1 / (2 * γ)) := by
    gcongr
    linarith [exp_pos (-(2 * γ * b))]
  calc _ = t * ((1 - exp (-(γ * b))) / γ) - t ^ 2 / 2 * (1 / (2 * γ)) := by field_simp; ring
    _ ≤ _ := by linarith

/-- `L(t) ≤ exp (-A)` if `A ≤ 1 - L(t)`. -/
private lemma integral_exp_neg_mul_weightLaw_le_exp {γ t A : ℝ}
    (hA : A ≤ ∫ x in (0 : ℝ)..1, (1 - exp (-(t * exp (-(γ * x)))))) :
    ∫ a, exp (-(t * a)) ∂weightLaw[γ] ≤ exp (-A) := by
  rw [integral_map_exp_neg_mul (g := fun a => exp (-(t * a))) (by fun_prop)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hA
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hA
  linarith [add_one_le_exp (-A)]

/-- **The Laplace transform of one weight for `t ≥ 0`:**
`L(t) ≤ exp (-(t (1 - e^{-γ}) - t² / 4) / γ)`. -/
private lemma integral_exp_neg_mul_weightLaw_le_of_nonneg {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ a, exp (-(t * a)) ∂weightLaw[γ] ≤ exp (-((t * (1 - exp (-γ)) - t ^ 2 / 4) / γ)) :=
  integral_exp_neg_mul_weightLaw_le_exp (by
    simpa only [mul_one] using le_integral_one_sub_exp hγ zero_le_one ht)

/-- **The Laplace transform of one weight for `1 ≤ t ≤ e^γ`:**
`L(t) ≤ exp (-(3 / 4 - t e^{-γ} + log t / 2) / γ)`. With `s = log t / γ`, the weight `t e^{-γ x}` is
at least `1` for `x ≤ s`, and there `1 - e^{-z} ≥ 1 / 2`. The part `x ≥ s` is the case `t = 1` on
`[0, 1 - s]`. -/
private lemma integral_exp_neg_mul_weightLaw_le_of_one_le {γ t : ℝ} (hγ : 0 < γ) (ht1 : 1 ≤ t)
    (htγ : t ≤ exp γ) :
    ∫ a, exp (-(t * a)) ∂weightLaw[γ] ≤ exp (-((3 / 4 - t * exp (-γ) + log t / 2) / γ)) := by
  have ht0 : 0 < t := one_pos.trans_le ht1
  set s := log t / γ with hs
  have hγs : γ * s = log t := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg (log_nonneg ht1) hγ.le
  have hs1 : s ≤ 1 := (div_le_one hγ).2 ((log_le_iff_le_exp ht0).2 htγ)
  have hi (a b : ℝ) : IntervalIntegrable (fun x => 1 - exp (-(t * exp (-(γ * x))))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : s / 2 ≤ ∫ x in (0 : ℝ)..s, (1 - exp (-(t * exp (-(γ * x))))) := by
    have h := intervalIntegral.integral_mono_on hs0 intervalIntegrable_const (hi 0 s)
      (f := fun _ => 1 / 2) fun x hx => ?_
    · simpa [div_eq_mul_inv] using h
    · have hz : 1 ≤ t * exp (-(γ * x)) := by
        calc 1 = t * exp (-(γ * s)) := by rw [hγs, exp_neg, exp_log ht0, mul_inv_cancel₀ ht0.ne']
          _ ≤ t * exp (-(γ * x)) := by gcongr; exact hx.2
      linarith [(exp_le_exp.2 (neg_le_neg hz)).trans
        (Real.exp_neg_le_one_sub_add_sq_div_two zero_le_one)]
  have h2 : (3 / 4 - t * exp (-γ)) / γ ≤ ∫ x in s..1, (1 - exp (-(t * exp (-(γ * x))))) := by
    have h := le_integral_one_sub_exp hγ (sub_nonneg.2 hs1) zero_le_one
    have he (x : ℝ) : t * exp (-(γ * x)) = exp (-(γ * (x - s))) := by
      rw [show -(γ * (x - s)) = log t + -(γ * x) by rw [← hγs]; ring, exp_add, exp_log ht0]
    have hshift := intervalIntegral.integral_comp_sub_right (a := s) (b := 1)
      (fun x => 1 - exp (-(1 * exp (-(γ * x))))) s
    simp only [sub_self, one_mul, ← he, mul_one] at hshift h
    rw [hshift]
    exact (le_of_eq (by ring)).trans h
  refine integral_exp_neg_mul_weightLaw_le_exp ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s 1)]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [hs]; ring

/-! ### The Laplace transform of a weighted sum -/

section WeightedSum

variable {κ : Type*} [Fintype κ] {γ m : ℝ} {u : κ → ℝ}

/-- **From one weight to a weighted sum.** If `L(t) ≤ exp (-A / γ)` with `A ≥ 0` and
`m γ ≤ ∑ u`, then `E exp (-t ∑ a l u l) ≤ exp (-m A)`. -/
private lemma integral_exp_neg_mul_sum_mul_le (hγ : 0 < γ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm : m * γ ≤ ∑ l, u l) {t A : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hL : ∫ a, exp (-(t * a)) ∂weightLaw[γ] ≤ exp (-(A / γ))) :
    ∫ a, exp (-(t * ∑ l, a l * u l)) ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤ exp (-(m * A)) := by
  set Q := Measure.pi fun _ : κ => weightLaw[γ]
  have h := mgf_neg_sum_mul_le_prod (P := Q) (ε := fun l a => a l) (iIndepFun_pi (X := fun _ => id)
    fun _ => aemeasurable_id) (fun l => (measurable_pi_apply l).aemeasurable)
    (fun l => (ae_forall_pos_pi_weightLaw hγ.le).mono fun a ha => (ha l).le) hu0 hu1 ht
  have hmgf (l : κ) : mgf (fun a : κ → ℝ => a l) Q (-t) = ∫ a, exp (-(t * a)) ∂weightLaw[γ] := by
    simp only [mgf, neg_mul]
    exact integral_comp_eval (μ := fun _ : κ => weightLaw[γ]) (i := l)
      (f := fun x : ℝ => exp (-(t * x))) (by fun_prop)
  simp only [hmgf] at h
  calc ∫ a, exp (-(t * ∑ l, a l * u l)) ∂Q = mgf (fun a : κ → ℝ => ∑ l, u l * a l) Q (-t) := by
        simp only [mgf, neg_mul, mul_comm (u _)]
    _ ≤ ∏ l, exp (-(A / γ)) ^ u l := h.trans (Finset.prod_le_prod₀
        (fun l _ => rpow_nonneg (integral_nonneg fun _ => (exp_pos _).le) _)
        fun l _ => rpow_le_rpow (integral_nonneg fun _ => (exp_pos _).le) hL (hu0 l))
    _ = exp (-(A / γ) * ∑ l, u l) := by
        rw [← rpow_sum_of_pos (exp_pos _), ← exp_mul]
    _ ≤ exp (-(m * A)) := by
        refine exp_le_exp.2 ?_
        calc -(A / γ) * ∑ l, u l ≤ -(A / γ) * (m * γ) := by
              rw [neg_mul, neg_mul]; gcongr
          _ = -(m * A) := by field_simp

/-- **Positivity and integrability of `(∑ a l u l)⁻¹`** for i.i.d. weights at scale `γ ≥ 1`, if
`m γ ≤ ∑ u` with `m > 2`. -/
theorem ae_pos_and_integrable_inv_sum_mul_weightLaw (hγ : 1 ≤ γ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm2 : 2 < m) (hm : m * γ ≤ ∑ l, u l) :
    (∀ᵐ a ∂(Measure.pi fun _ : κ => weightLaw[γ]), 0 < ∑ l, a l * u l) ∧
      Integrable (fun a : κ → ℝ => (∑ l, a l * u l)⁻¹)
        (Measure.pi fun _ : κ => weightLaw[γ]) := by
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  set Q := Measure.pi fun _ : κ => weightLaw[γ]
  have hSm : AEMeasurable (fun a : κ → ℝ => ∑ l, a l * u l) Q   :=
    (by fun_prop : Measurable _).aemeasurable
  have hS0 : 0 ≤ᵐ[Q] fun a : κ → ℝ => ∑ l, a l * u l :=
    (ae_forall_pos_pi_weightLaw hγ0.le).mono fun a ha =>
      Finset.sum_nonneg fun l _ => mul_nonneg (ha l).le (hu0 l)
  have hL (t : ℝ) (ht : 1 ≤ t) : mgf (fun a : κ → ℝ => ∑ l, a l * u l) Q (-t) ≤ t ^ (-(m / 2)) := by
    have ht0 := one_pos.trans_le ht
    have h := integral_exp_neg_mul_sum_mul_le hγ0 hu0 hu1 hm ht0.le
      (A := log t / 2) (by linarith [log_nonneg ht])
      ((integral_exp_neg_mul_map_exp_neg_mul_le hγ ht).trans_eq (by
        rw [rpow_def_of_pos ht0]; congr 1; field_simp))
    simp only [mgf, neg_mul]
    refine h.trans_eq ?_
    rw [rpow_def_of_pos ht0]; congr 1; ring
  refine ⟨ae_pos_of_mgf_neg_le hSm hS0 (by linarith) hL, ?_⟩
  simpa only [rpow_neg_one] using
    (integrable_rpow_neg_of_mgf_neg_le hSm hS0 hL one_pos (by linarith)).1

/-- **Three bounds for the Laplace transform of the sum.** Let `e^{-γ/2} ≤ δ < 1/4` and
`c = (3/4 - δ) m`. Then `E exp (-t ∑ a l u l)` is at most `e^{-ct}` for `t ≤ 1`, at most
`e^{-c} t^{-m/2}` for `1 < t ≤ e^{γ/2}`, and at most `t^{-m/2}` for `t > e^{γ/2}`. -/
private lemma integral_exp_neg_mul_sum_mul_le_add_indicator (hγ : 1 ≤ γ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hm : m * γ ≤ ∑ l, u l) {δ : ℝ} (hδ1 : δ < 1 / 4)
    (hγδ : exp (-γ / 2) ≤ δ) {t : ℝ} (ht : 0 < t) :
    ∫ a, exp (-(t * ∑ l, a l * u l)) ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      exp (-((3 / 4 - δ) * m * t)) +
        (Set.Ioi 1).indicator (fun t => exp (-((3 / 4 - δ) * m)) * t ^ (-(m / 2))) t +
        (Set.Ioi (exp (γ / 2))).indicator (fun t => t ^ (-(m / 2))) t := by
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  have key {A : ℝ} := integral_exp_neg_mul_sum_mul_le (A := A) hγ0 hu0 hu1 hm ht.le
  have hi2 : 0 ≤ (Set.Ioi 1).indicator
      (fun t => exp (-((3 / 4 - δ) * m)) * t ^ (-(m / 2))) t :=
    Set.indicator_nonneg (fun t ht => mul_nonneg (exp_pos _).le
      (rpow_nonneg (zero_le_one.trans (Set.mem_Ioi.1 ht).le) _)) t
  have hi3 : 0 ≤ (Set.Ioi (exp (γ / 2))).indicator (fun t : ℝ => t ^ (-(m / 2))) t :=
    Set.indicator_nonneg (fun t ht =>
      rpow_nonneg ((exp_pos _).le.trans (Set.mem_Ioi.1 ht).le) _) t
  have hpow {c : ℝ} : exp (-(m * (c + log t / 2))) = exp (-(c * m)) * t ^ (-(m / 2)) := by
    rw [rpow_def_of_pos ht, ← exp_add]; congr 1; ring
  rcases le_or_gt t 1 with ht1 | ht1
  · have hδ : exp (-γ) ≤ δ := (exp_le_exp.2 (by linarith)).trans hγδ
    have h := key (A := (3 / 4 - δ) * t) (mul_nonneg (by linarith) ht.le)
      ((integral_exp_neg_mul_weightLaw_le_of_nonneg hγ0 ht.le).trans
        (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hγ0.le))))
    rw [show m * ((3 / 4 - δ) * t) = (3 / 4 - δ) * m * t by ring] at h
    linarith
  rcases le_or_gt t (exp (γ / 2)) with htγ | htγ
  · have hδ : t * exp (-γ) ≤ δ := by
      calc t * exp (-γ) ≤ exp (γ / 2) * exp (-γ) := by gcongr
        _ = exp (-γ / 2) := by rw [← exp_add]; congr 1; ring
        _ ≤ δ := hγδ
    have h := key (A := 3 / 4 - δ + log t / 2) (by linarith [log_nonneg ht1.le])
      ((integral_exp_neg_mul_weightLaw_le_of_one_le hγ0 ht1.le
        (htγ.trans (exp_le_exp.2 (by linarith)))).trans
        (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (by linarith) hγ0.le))))
    rw [hpow] at h
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 ht1)]
    linarith [exp_pos (-((3 / 4 - δ) * m * t))]
  · have h := key (A := 0 + log t / 2) (by linarith [log_nonneg ht1.le])
      ((integral_exp_neg_mul_map_exp_neg_mul_le hγ ht1.le).trans_eq (by
        rw [rpow_def_of_pos ht]; congr 1; field_simp; ring))
    rw [hpow, zero_mul, neg_zero, exp_zero, one_mul] at h
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 htγ) fun t : ℝ => t ^ (-(m / 2))]
    linarith [exp_pos (-((3 / 4 - δ) * m * t))]

/-- The part of `∫ t in 0..∞` of a power `t ^ (-p)`, `p > 1`, above `b > 0`. -/
private lemma integrableOn_and_integral_indicator_rpow {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    IntegrableOn ((Set.Ioi b).indicator fun t : ℝ => t ^ (-p)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi b).indicator (fun t : ℝ => t ^ (-p)) t =
        b ^ (-(p - 1)) / (p - 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hb
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).2 h).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 hb.le,
    integral_Ioi_rpow_of_lt (by linarith) hb, show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]

/-- **The mean of the inverse of a weighted sum.** Let `γ ≥ 1`, `0 ≤ u ≤ 1` and `m γ ≤ ∑ u` with
`m > 2`. If `e^{-γ/2} ≤ δ` and `e^{-(m/2-1) γ/2} / (m/2 - 1) ≤ δ` for some `δ < 1/4`, then
`m E (∑ a l u l)⁻¹ ≤ 4 / (3 - 4 δ) + m e^{-(3/4-δ) m} / (m/2 - 1) + m δ`. -/
theorem mul_integral_inv_sum_mul_weightLaw_le (hγ : 1 ≤ γ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm2 : 2 < m) (hm : m * γ ≤ ∑ l, u l) {δ : ℝ} (hδ1 : δ < 1 / 4) (hγδ : exp (-γ / 2) ≤ δ)
    (htail : exp (-(m / 2 - 1) * (γ / 2)) / (m / 2 - 1) ≤ δ) :
    m * ∫ a, (∑ l, a l * u l)⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      4 / (3 - 4 * δ) + m * exp (-(3 / 4 - δ) * m) / (m / 2 - 1) + m * δ := by
  have hm0 : 0 < m := by linarith
  have hc : 0 < (3 / 4 - δ) * m := mul_pos (by linarith) hm0
  obtain ⟨hpos, hint⟩ := ae_pos_and_integrable_inv_sum_mul_weightLaw hγ hu0 hu1 hm2 hm
  have hlap := integral_rpow_neg_eq_integral_laplace (P := Measure.pi fun _ : κ => weightLaw[γ])
    (by fun_prop : Measurable fun a : κ → ℝ => ∑ l, a l * u l).aemeasurable hpos one_pos
    (by simpa only [rpow_neg_one] using hint)
  simp only [rpow_neg_one, Real.Gamma_one, inv_one, one_mul, sub_self, rpow_zero] at hlap
  have h1 : IntegrableOn (fun t : ℝ => exp (-((3 / 4 - δ) * m * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hc
  obtain ⟨h2, hI2⟩ := integrableOn_and_integral_indicator_rpow (by linarith : 1 < m / 2) one_pos
  obtain ⟨h3, hI3⟩ := integrableOn_and_integral_indicator_rpow (by linarith : 1 < m / 2)
    (exp_pos (γ / 2))
  replace h2 := h2.const_mul (exp (-((3 / 4 - δ) * m)))
  have hle : ∫ a, (∑ l, a l * u l)⁻¹ ∂(Measure.pi fun _ : κ => weightLaw[γ]) ≤
      1 / ((3 / 4 - δ) * m) + exp (-((3 / 4 - δ) * m)) / (m / 2 - 1) + δ := by
    rw [hlap]
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun a => (exp_pos _).le)
      ((h1.add h2).add h3) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => by
        simpa only [Pi.add_apply, Set.indicator_const_mul] using
          integral_exp_neg_mul_sum_mul_le_add_indicator hγ hu0 hu1 hm hδ1 hγδ ht))).trans ?_
    rw [integral_add' (h1.add h2) h3, integral_add' h1 h2, integral_const_mul, hI2, hI3, one_rpow,
      mul_one_div]
    refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) ?_
    · have h := integral_exp_mul_Ioi (a := -((3 / 4 - δ) * m)) (by linarith) 0
      simpa only [neg_mul, mul_zero, neg_zero, exp_zero, neg_div_neg_eq] using h
    · rw [← exp_mul, show γ / 2 * -(m / 2 - 1) = -(m / 2 - 1) * (γ / 2) by ring]
      exact htail
  refine (mul_le_mul_of_nonneg_left hle hm0.le).trans_eq ?_
  have h34 : 3 - 4 * δ ≠ 0 := by linarith
  have hm2' : m / 2 - 1 ≠ 0 := by linarith
  rw [neg_mul]
  field_simp

end WeightedSum

end SpinGlasses
