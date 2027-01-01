/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Basic.Real.ConjExponents
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialCriterion
import Mathlib.Analysis.MeanInequalities

/-!
# Sums of variables with tails between exponential and Gaussian

Let `X i` be independent centered variables with `P (|X i| ≥ u) ≤ κ exp (-u ^ p)` for an exponent
`1 < p ≤ 2`, and let `q ≥ 2` be the conjugate exponent. The logarithmic moment generating function
of `X i` at `l` is at most a constant times `max (l²) (|l| ^ q)`. So a weighted sum `∑ i, s i * X i`
has a Gaussian tail for small deviations `t`, with the variance `∑ (s i)²`, and the tail
`exp (-c t ^ p / ‖s‖_q ^ p)` for large ones.

For `p ≥ 2` the variables are sub-Gaussian, and for `p = 1` they are sub-exponential:
see `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_measureReal_abs_ge_le` and
`ProbabilityTheory.hasSubexponentialMGF_of_measureReal_abs_ge_le`.

## Main results

* `ProbabilityTheory.mgf_le_exp_max_of_tail_le`: the moment generating function of one variable.
* `ProbabilityTheory.measureReal_ge_le_exp_neg_min`: the Chernoff bound for a logarithmic moment
  generating function `A l² + B l ^ q`.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_tail_le`: weighted sums.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 2.27. The condition that the variables are centered is missing there.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {p q κ : ℝ}

/-- The tail bound gives a bound for `𝔼 exp (|X| ^ p / 2)`. -/
private theorem integral_exp_half_rpow_le (hX : AEMeasurable X P) (hp : 0 < p)
    (h : ∀ u, 0 < u → P.real {ω | u ≤ |X ω|} ≤ κ * exp (-u ^ p)) :
    Integrable (fun ω ↦ exp (1 / 2 * |X ω| ^ p)) P ∧
      ∫ ω, exp (1 / 2 * |X ω| ^ p) ∂P ≤ 1 + κ := by
  have h1 := integral_exp_mul_le_of_measureReal_le (c := 1 / 2) (η := 1) (C := κ)
    (Y := fun ω ↦ |X ω| ^ p) (by fun_prop) (by norm_num) (by norm_num) fun t ht ↦ ?_
  · refine ⟨h1.1, h1.2.trans_eq ?_⟩
    rw [probReal_univ]
    ring
  · have h2 := h (t ^ p⁻¹) (rpow_pos_of_pos ht _)
    rw [rpow_inv_rpow ht.le hp.ne'] at h2
    rw [one_mul]
    refine (measureReal_mono fun ω hω ↦ ?_).trans h2
    exact (rpow_inv_le_iff_of_pos ht.le (abs_nonneg _) hp).2 hω

/-- Young's inequality with the weight `1 / 2` for the first term. -/
private theorem mul_le_half_rpow_add (hpq : p.HolderConjugate q) (hq : 2 ≤ q) {l x : ℝ} (hl : 0 ≤ l)
    (hx : 0 ≤ x) : l * x ≤ 1 / 2 * x ^ p + 2 ^ (q - 2) * l ^ q := by
  have hp := hpq.pos
  have ha : (0 : ℝ) < p / 2 := by positivity
  have h := young_inequality_of_nonneg (a := (p / 2) ^ p⁻¹ * x) (b := (2 / p) ^ p⁻¹ * l)
    (by positivity) (by positivity) hpq
  have h1 : (p / 2) ^ p⁻¹ * (2 / p) ^ p⁻¹ = 1 := by
    rw [← mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ two_ne_zero,
      div_self hp.ne', one_rpow]
  have h2 : ((p / 2) ^ p⁻¹ * x) ^ p / p = 1 / 2 * x ^ p := by
    rw [mul_rpow (by positivity) hx, rpow_inv_rpow ha.le hp.ne']
    field
  have h3 : ((2 / p) ^ p⁻¹ * l) ^ q / q ≤ 2 ^ (q - 2) * l ^ q := by
    rw [mul_rpow (by positivity) hl, ← rpow_mul (by positivity), ← div_eq_inv_mul]
    rw [hpq.symm.div_conj_eq_sub_one, mul_div_right_comm]
    gcongr
    calc (2 / p) ^ (q - 1) / q ≤ 2 ^ (q - 1) / 2 := by
          have := hpq.symm.sub_one_pos
          gcongr
          exact div_le_self zero_le_two hpq.lt.le
      _ = 2 ^ (q - 2) := by
          rw [← rpow_sub_one two_ne_zero]
          ring_nf
  calc l * x = (p / 2) ^ p⁻¹ * x * ((2 / p) ^ p⁻¹ * l) := by
        linear_combination (- l * x) * h1
    _ ≤ _ := h.trans (h2 ▸ add_le_add_right h3 _)

/-- The exponential moments of `|X|`. -/
private theorem integral_exp_mul_abs_le (hX : AEMeasurable X P) (hpq : p.HolderConjugate q)
    (hq : 2 ≤ q)
    (h : ∀ u, 0 < u → P.real {ω | u ≤ |X ω|} ≤ κ * exp (-u ^ p)) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω ↦ exp (l * |X ω|)) P ∧
      ∫ ω, exp (l * |X ω|) ∂P ≤ (1 + κ) * exp (2 ^ (q - 2) * l ^ q) := by
  obtain ⟨hi, hle⟩ := integral_exp_half_rpow_le hX hpq.pos h
  have hb (ω : Ω) : exp (l * |X ω|) ≤ exp (1 / 2 * |X ω| ^ p) * exp (2 ^ (q - 2) * l ^ q) := by
    rw [← exp_add]
    exact exp_le_exp.2 (mul_le_half_rpow_add hpq hq hl (abs_nonneg _))
  have hi' : Integrable (fun ω ↦ exp (l * |X ω|)) P :=
    (hi.mul_const _).mono' (AEMeasurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω ↦ by
      rw [norm_of_nonneg (exp_pos _).le]
      exact hb ω)
  refine ⟨hi', (integral_mono hi' (hi.mul_const _) hb).trans ?_⟩
  rw [integral_mul_const]
  gcongr

/-- **The moment generating function of a centered variable with the tail `κ exp (-u ^ p)`**,
`1 < p ≤ 2`: its logarithm at `l` is at most `(1 + κ) exp (2 ^ (q - 2)) max (l²) (|l| ^ q)`, where
`q ≥ 2` is the conjugate exponent. -/
theorem mgf_le_exp_max_of_tail_le (hX : AEMeasurable X P) (h0 : ∫ ω, X ω ∂P = 0)
    (hpq : p.HolderConjugate q) (hq : 2 ≤ q)
    (h : ∀ u, 0 < u → P.real {ω | u ≤ |X ω|} ≤ κ * exp (-u ^ p)) (l : ℝ) :
    Integrable (fun ω ↦ exp (l * X ω)) P ∧
      mgf X P l ≤ exp ((1 + κ) * exp (2 ^ (q - 2)) * max (l ^ 2) (|l| ^ q)) := by
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h 1 one_pos)) (exp_pos _)
  set K : ℝ := 2 ^ (q - 2)
  have hK : 1 ≤ K := one_le_rpow one_le_two (by linarith)
  obtain ⟨hi, hle⟩ := integral_exp_mul_abs_le hX hpq hq h (abs_nonneg l)
  have hb (ω : Ω) : exp (l * X ω) ≤ exp (|l| * |X ω|) :=
    exp_le_exp.2 ((le_abs_self _).trans_eq (abs_mul _ _))
  have hi' : Integrable (fun ω ↦ exp (l * X ω)) P :=
    hi.mono' (hX.const_mul l).exp.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [norm_of_nonneg (exp_pos _).le]
      exact hb ω)
  refine ⟨hi', ?_⟩
  rcases le_total |l| 1 with hl | hl
  · obtain ⟨hi1, hle1⟩ := integral_exp_mul_abs_le hX hpq hq h zero_le_one
    have h1 := (hasSubexponentialMGF_of_integral_exp_mul_abs_le hX one_pos h0 hi1 hle1).mgf_le l
      (by simpa using hl)
    refine h1.trans (exp_le_exp.2 ?_)
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (l ^ 2) (|l| ^ q))
      (by positivity : 0 ≤ (1 + κ) * exp K)
    simp only [one_rpow, mul_one, one_pow, div_one]
    linarith
  · have h1 : 1 ≤ |l| ^ q := one_le_rpow hl (by linarith)
    refine (integral_mono hi' hi hb).trans (hle.trans ?_)
    have h2 : (1 + κ) ≤ exp (κ * |l| ^ q) :=
      (add_comm _ _).trans_le ((add_one_le_exp κ).trans
        (exp_le_exp.2 (le_mul_of_one_le_right hκ h1)))
    refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
    rw [← exp_add, ← add_mul]
    refine exp_le_exp.2 (mul_le_mul ?_ (le_max_right _ _) (by positivity) (by positivity))
    nlinarith [add_one_le_exp K]

/-- The moment generating function of a multiple of the variable. -/
private theorem mgf_mul_le_of_tail_le (hX : AEMeasurable X P) (h0 : ∫ ω, X ω ∂P = 0)
    (hpq : p.HolderConjugate q) (hq : 2 ≤ q)
    (h : ∀ u, 0 < u → P.real {ω | u ≤ |X ω|} ≤ κ * exp (-u ^ p)) (s l : ℝ) :
    Integrable (fun ω ↦ exp (l * (s * X ω))) P ∧ mgf (fun ω ↦ s * X ω) P l ≤
      exp ((1 + κ) * exp (2 ^ (q - 2)) * (s ^ 2 * l ^ 2 + |s| ^ q * |l| ^ q)) := by
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h 1 one_pos)) (exp_pos _)
  obtain ⟨h1, h2⟩ := mgf_le_exp_max_of_tail_le hX h0 hpq hq h (s * l)
  refine ⟨h1.congr (.of_forall fun ω ↦ by ring_nf), ?_⟩
  rw [mgf_const_mul]
  refine h2.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [mul_pow, abs_mul, mul_rpow (abs_nonneg s) (abs_nonneg l)]
  exact max_le_add_of_nonneg (by positivity) (by positivity)

/-- **The Chernoff bound with two regimes.** If the logarithmic moment generating function of `Z` is
at most `A l² + B l ^ q` for `l ≥ 0`, and `p ≤ 2` is the conjugate exponent of `q`, then
`P (Z ≥ t) ≤ exp (-min (t² / A) (t ^ p / B ^ (p - 1)) / 8)` for `t ≥ 0`. -/
theorem measureReal_ge_le_exp_neg_min {Z : Ω → ℝ} {A B t : ℝ} (hpq : p.HolderConjugate q)
    (hp : p ≤ 2) (hA : 0 < A) (hB : 0 < B) (ht : 0 ≤ t)
    (hZ : ∀ l, 0 ≤ l → Integrable (fun ω ↦ exp (l * Z ω)) P ∧
      mgf Z P l ≤ exp (A * l ^ 2 + B * l ^ q)) :
    P.real {ω | t ≤ Z ω} ≤ exp (-(min (t ^ 2 / A) (t ^ p / B ^ (p - 1)) / 8)) := by
  have hp1 := hpq.sub_one_pos
  have hq1 := hpq.symm.sub_one_pos
  have hpq1 : (p - 1) * (q - 1) = 1 := by linarith [hpq.sub_one_mul_conj]
  set l := min (t / (4 * A)) ((t / (4 * B)) ^ (p - 1)) with hl
  have hl0 : 0 ≤ l := le_min (by positivity) (by positivity)
  have h1 : A * l ^ 2 ≤ l * t / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_left _ _ : l ≤ t / (4 * A))
      (by positivity : 0 ≤ A * l)
    refine (by rw [sq, mul_assoc] : A * l ^ 2 = A * l * l).trans_le (this.trans_eq ?_)
    field
  have h2 : B * l ^ q ≤ l * t / 4 := by
    have h3 : l ^ (q - 1) ≤ t / (4 * B) := by
      refine (rpow_le_rpow hl0 (min_le_right _ _) hq1.le).trans_eq ?_
      rw [← rpow_mul (by positivity), hpq1, rpow_one]
    have h4 : l ^ q = l * l ^ (q - 1) := by
      rw [← rpow_one_add' hl0 (by linarith [hpq.symm.pos])]
      ring_nf
    rw [h4]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B * l)
    refine (mul_assoc _ _ _).symm.trans_le (this.trans_eq ?_)
    field
  obtain ⟨hi, hm⟩ := hZ l hl0
  refine (measure_ge_le_exp_mul_mgf t hl0 hi).trans
    ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_)
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h5 : min (t ^ 2 / A) (t ^ p / B ^ (p - 1)) / 8 ≤ l * t / 2 := by
    rcases min_choice (t / (4 * A)) ((t / (4 * B)) ^ (p - 1)) with h6 | h6
    · rw [hl, h6]
      refine (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans_eq ?_
      field
    · rw [hl, h6]
      refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans ?_
      have h7 : (4 : ℝ) ^ (p - 1) ≤ 4 :=
        rpow_le_self_of_one_le (by norm_num) (by linarith)
      have h8 : t ^ p = t ^ (p - 1) * t := by
        rw [← rpow_add_one' ht (by linarith [hpq.pos])]
        ring_nf
      rw [div_rpow ht (by positivity), mul_rpow (by norm_num) hB.le, h8]
      calc t ^ (p - 1) * t / B ^ (p - 1) / 8 = t ^ (p - 1) / (4 * B ^ (p - 1)) * t / 2 := by field
        _ ≤ _ := by gcongr
  linarith

/-- **Weighted sums of variables with tails between exponential and Gaussian** (Boucheron, Lugosi
and Massart, Exercise 2.27, for centered variables). Let the `X i` be independent and centered with
`P (|X i| ≥ u) ≤ κ exp (-u ^ p)` for `u > 0`, where `1 < p ≤ 2`, and let `q` be the conjugate
exponent. Then `P (∑ s i X i ≥ t) ≤ exp (-min (t² / ‖s‖₂²) (t ^ p / ‖s‖_q ^ p) / L)` for `t ≥ 0`,
with `L = 8 (1 + κ) exp (2 ^ (q - 2))`. The variables need not have the same law. -/
theorem iIndepFun.measureReal_sum_ge_le_of_tail_le {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hpq : p.HolderConjugate q) (hp : p ≤ 2)
    (h : ∀ i u, 0 < u → P.real {ω | u ≤ |X i ω|} ≤ κ * exp (-u ^ p)) (s : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i, s i * X i ω} ≤
      exp (-(min (t ^ 2 / ∑ i, s i ^ 2) (t ^ p / (∑ i, |s i| ^ q) ^ (p / q)) /
        (8 * ((1 + κ) * exp (2 ^ (q - 2)))))) := by
  have hq : 2 ≤ q := by
    have h1 := hpq.sub_one_mul_conj
    nlinarith [hpq.sub_one_pos, hpq.symm.pos]
  by_cases hs : s = 0
  · simp [hs, zero_rpow hpq.symm.ne_zero, zero_rpow (div_pos hpq.pos hpq.symm.pos).ne',
      measureReal_le_one]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hs
  have hj' : s j ≠ 0 := hj
  have hκ : 0 ≤ κ :=
    nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (h j 1 one_pos)) (exp_pos _)
  set C := (1 + κ) * exp (2 ^ (q - 2)) with hCdef
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by positivity))
  have hC0 : 0 < C := one_pos.trans_le hC
  have ha : 0 < ∑ i, s i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩
  have hb0 : 0 < ∑ i, |s i| ^ q :=
    Finset.sum_pos' (fun i _ ↦ by positivity) ⟨j, Finset.mem_univ j, by positivity⟩
  have hind' : iIndepFun (fun i ω ↦ s i * X i ω) P :=
    hind.comp (fun i x ↦ s i * x) fun i ↦ by fun_prop
  have hb (i : ι) (l : ℝ) := mgf_mul_le_of_tail_le (hX i) (h0 i) hpq hq (h i) (s i) l
  have hsum (l : ℝ) : mgf (∑ i, fun ω ↦ s i * X i ω) P l =
      ∏ i, mgf (fun ω ↦ s i * X i ω) P l := hind'.mgf_sum₀ (fun i ↦ (hX i).const_mul _) _
  have hfun : (∑ i, fun ω ↦ s i * X i ω) = fun ω ↦ ∑ i, s i * X i ω := by
    ext ω
    simp
  rw [hfun] at hsum
  refine (measureReal_ge_le_exp_neg_min hpq hp (mul_pos hC0 ha) (mul_pos hC0 hb0) ht
    fun l hl ↦ ⟨?_, ?_⟩).trans (exp_le_exp.2 (neg_le_neg ?_))
  · refine mgf_pos_iff.1 ?_
    rw [hsum]
    exact Finset.prod_pos fun i _ ↦ mgf_pos (hb i l).1
  · rw [hsum]
    refine (Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i _ ↦ (hb i l).2).trans_eq ?_
    rw [← exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [abs_of_nonneg hl]
    congr 1
    rw [hCdef]
    ring
  · rw [hpq.div_conj_eq_sub_one, mul_rpow hC0.le hb0.le, mul_comm 8 C, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have h1 : C ^ (p - 1) ≤ C := rpow_le_self_of_one_le hC (by linarith)
    rw [← min_div_div_right hC0.le]
    refine min_le_min (by rw [div_div, mul_comm]) ?_
    rw [div_div, mul_comm]
    gcongr

end ProbabilityTheory
