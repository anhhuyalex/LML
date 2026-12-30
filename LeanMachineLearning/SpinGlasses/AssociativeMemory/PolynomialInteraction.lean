/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpDominatesLinear
public import LeanMachineLearning.SpinGlasses.AssociativeMemory.InteractionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail

/-!
# The capacity of an associative memory with a polynomial interaction

The interaction function `F` is `F x = x ^ (k + 1)`, or any function for which the difference
`F (x + 1) - F (x - 1)` is of order `x ^ k`. The patterns have independent uniform signs on `N`
sites. The start is a pattern in which some signs are reversed, so that its overlap with the pattern
is at least `m N`. The number of patterns is at most `N ^ k / (c log N)`. If
`c > 2 b (2 k - 1)‼ / m ^ (2 k)`, then one update restores the pattern at `N ^ b` given pairs
(pattern, site), with probability tending to one. So `b = 1` is one pattern, and `b = k + 1` is all
patterns.

The constant `(2 k - 1)‼` is the moment of order `2 k` of a Gaussian variable. It bounds the second
moment of the noise, by Khintchine's inequality. Krotov and Hopfield find the constant
`2 (2 k - 1)‼` for `b = 1` and `m = 1` by a Gaussian approximation of the noise. The large values of
the noise are cut off at overlaps of order `N ^ (3 / 4)`, where Bernstein's inequality still gives
the Gaussian exponent.

## Main results

* `SpinGlasses.measureReal_exists_sign_interactionField_polynomial_le`: the bound for finite `N`.
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_of_polynomial`: the limit, for an
  interaction function with a difference of order `x ^ k`.
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_pow`: the case `F x = x ^ (k + 1)`.
* `SpinGlasses.tendsto_measureReal_exists_sign_interactionField_max_pow`: the rectified case
  `F x = max x 0 ^ (k + 1)`.

## References

* D. Krotov and J. J. Hopfield, *Dense associative memory for pattern recognition*, NeurIPS 2016.
* M. Demircigil, J. Heusel, M. Löwe, S. Upgang and F. Vermet, *On a model of associative memory
  with huge storage capacity*, J. Stat. Phys. 168 (2017), 288–299, Theorems 1.1 and 1.2.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function Filter Real TauCeti.Probability
open scoped Topology Nat

namespace SpinGlasses

section Power

/-- The lower bound for the difference of a power. The bound for the sum is used in the
induction. -/
private theorem mul_pow_le_pow_sub_pow_and (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    2 * (k + 1) * x ^ k ≤ (x + 1) ^ (k + 1) - (x - 1) ^ (k + 1) ∧
      2 * x ^ (k + 1) ≤ (x + 1) ^ (k + 1) + (x - 1) ^ (k + 1) := by
  have hx0 : 0 ≤ x := by linarith
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := mul_le_mul_of_nonneg_left h1 hx0
    have h4 := mul_le_mul_of_nonneg_left h2 hx0
    have h5 : 0 ≤ 2 * ((k : ℝ) + 1) * x ^ k := by positivity
    push_cast
    constructor
    · linear_combination h3 + h2
    · linear_combination h4 + h1 + h5

/-- For `x ≥ 1` the difference `(x + 1) ^ (k + 1) - (x - 1) ^ (k + 1)` is at least
`2 (k + 1) x ^ k`. -/
theorem mul_pow_le_pow_sub_pow (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    2 * (k + 1) * x ^ k ≤ (x + 1) ^ (k + 1) - (x - 1) ^ (k + 1) :=
  (mul_pow_le_pow_sub_pow_and k hx).1

/-- The absolute value of `(x + 1) ^ (k + 1) - (x - 1) ^ (k + 1)` is at most
`2 (k + 1) (|x| + 1) ^ k`. -/
theorem abs_pow_sub_pow_le_mul_pow (k : ℕ) (x : ℝ) :
    |(x + 1) ^ (k + 1) - (x - 1) ^ (k + 1)| ≤ 2 * (k + 1) * (|x| + 1) ^ k := by
  have h := abs_pow_sub_pow_le (x + 1) (x - 1) (k + 1)
  have h1 : |x + 1| ≤ |x| + 1 := (abs_add_le x 1).trans_eq (by rw [abs_one])
  have h2 : |x - 1| ≤ |x| + 1 := (abs_sub x 1).trans_eq (by rw [abs_one])
  refine h.trans ?_
  rw [show x + 1 - (x - 1) = 2 by ring, abs_two, Nat.add_sub_cancel]
  push_cast
  gcongr
  exact max_le h1 h2

end Power

section FiniteSize

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The truncated second moment of the noise of one pattern, for a difference of order `x ^ k`. -/
private theorem integral_indicator_sq_le {F : ℝ → ℝ} {K : ℝ} {k : ℕ}
    (hup : ∀ x, |F (x + 1) - F (x - 1)| ≤ K * (|x| + 1) ^ k) (B : ℝ) (i : ι) {u : ℝ}
    (hu : 0 < u) :
    ∫ x, {y : ℝ | |y| ≤ B}.indicator (· ^ 2) (F (∑ j ∈ univ.erase i, x j + 1) -
        F (∑ j ∈ univ.erase i, x j - 1)) ∂(Measure.pi fun _ : ι => rademacherMeasure) ≤
      K ^ 2 * ((1 + u) ^ (2 * k) * ((2 * k - 1)‼ * (Fintype.card ι : ℝ) ^ k) +
        (1 + 1 / u) ^ (2 * k)) := by
  have hint := integrable_abs_sum_add_one_pow_pi_rademacherMeasure (univ.erase i) (2 * k)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => Set.indicator_nonneg
    (fun y _ => sq_nonneg y) _) (hint.const_mul (K ^ 2)) (ae_of_all _ fun x => ?_)).trans ?_
  · refine (Set.indicator_le_self' (fun y _ => sq_nonneg y) _).trans ?_
    calc (F (∑ j ∈ univ.erase i, x j + 1) - F (∑ j ∈ univ.erase i, x j - 1)) ^ 2
        ≤ (K * (|∑ j ∈ univ.erase i, x j| + 1) ^ k) ^ 2 := sq_le_sq' (abs_le.1 (hup _)).1
          (abs_le.1 (hup _)).2
      _ = K ^ 2 * (|∑ j ∈ univ.erase i, x j| + 1) ^ (2 * k) := by rw [mul_pow, ← pow_mul']
  · rw [integral_const_mul]
    gcongr
    exact integral_abs_sum_add_one_pow_pi_rademacherMeasure_le _ k hu

/-- **A polynomial interaction, finite size.** The difference `F (x + 1) - F (x - 1)` is of order
`x ^ k`, and the overlap of every start with its pattern is at least `m N`. The bound is written
with `u = N ^ (-1 / 4)`. The noise is cut off at overlaps of size `u N = N ^ (3 / 4)`. -/
theorem measureReal_exists_sign_interactionField_polynomial_le {F : ℝ → ℝ} (hF : Measurable F)
    {K : ℝ} (hK : 0 < K) {k : ℕ} (hlow : ∀ x, 1 ≤ x → K * x ^ k ≤ F (x + 1) - F (x - 1))
    (hup : ∀ x, |F (x + 1) - F (x - 1)| ≤ K * (|x| + 1) ^ k) {R : Measure (κ → ι → ℝ)}
    [IsProbabilityMeasure R] (hd : ∀ᵐ d ∂R, ∀ ν j, d ν j = 1 ∨ d ν j = -1) (A : Finset (κ × ι))
    {m u : ℝ} (hm : ∀ᵐ d ∂R, ∀ p ∈ A, m * Fintype.card ι ≤ ∑ j, d p.1 j) (hu : 0 < u)
    (huN : u ^ 4 * Fintype.card ι = 1) (hmu : 2 * u ^ 4 ≤ m) :
    (R.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure)).real
        {q | ∃ p ∈ A, Real.sign (interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠
          q.2 p.1 p.2} ≤
      A.card * (Fintype.card κ * (2 * exp (-(Fintype.card ι * u ^ 2 / 2))) +
        exp (-((m - u ^ 4) ^ (2 * k) / (2 * (Fintype.card κ / (Fintype.card ι : ℝ) ^ k *
          ((1 + u) ^ (2 * k) * (2 * k - 1)‼ + (u + u ^ 2) ^ (2 * k)) +
            (u + u ^ 4) ^ k * (m - u ^ 4) ^ k / 3))))) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hu4 : 0 < u ^ 4 := by positivity
  have hN0 : 0 < N := pos_of_mul_pos_right (huN ▸ one_pos) hu4.le
  have hmu0 : 0 < m - u ^ 4 := by linarith
  have h1N : 1 ≤ (m - u ^ 4) * N := by nlinarith
  refine (measureReal_exists_sign_interactionField_ne_le F R A).trans
    ((measureReal_exists_mul_interactionField_nonpos_le hF hd A
      (s := K * ((m - u ^ 4) * N) ^ k) (B := K * (u * N + 1) ^ k)
      (τ := 2 * exp (-(N * u ^ 2 / 2))) (by positivity) (by positivity) ?_ (fun i => ?_)
      fun i => integral_indicator_sq_le hup _ i hu).trans_eq ?_)
  · filter_upwards [hd, hm] with d hd hm p hp
    have h1 := add_sum_erase univ (d p.1) (mem_univ p.2)
    have h2 : d p.1 p.2 ≤ 1 := by rcases hd p.1 p.2 with h | h <;> linarith
    have h3 : (m - u ^ 4) * N ≤ ∑ j ∈ univ.erase p.2, d p.1 j := by
      rw [sub_mul, huN]
      linarith [hm p hp]
    refine le_trans ?_ (hlow _ (h1N.trans h3))
    gcongr
  · have hind := iIndepFun_eval_pi_rademacherMeasure (ι := ι)
    refine (measureReal_mono fun y hy => ?_).trans
      ((hind.measureReal_le_abs_sum_mul_le_of_hasLaw_rademacherMeasure (S := univ.erase i)
        hasLaw_eval_pi_rademacherMeasure (y := fun _ => 1) (s := u * N) (by positivity) hN0
        (by simp [hN])).trans_eq ?_)
    · have hy := lt_of_mul_lt_mul_left ((show _ < _ from hy).trans_le (hup _)) hK.le
      simpa only [mul_one, Set.mem_ofPred_eq] using
        (lt_of_add_lt_add_right (lt_of_pow_lt_pow_left₀ k (by positivity) hy)).le
    · congr 2
      field_simp
  · have hu1 : 1 + 1 / u = (u + u ^ 2) / u ^ 2 := by
      field_simp
      ring
    have hN1 : N = (u ^ 4)⁻¹ := eq_inv_of_mul_eq_one_right huN
    have hB : u * N + 1 = (u + u ^ 4) * N := by linear_combination -huN
    have hu2 : (1 + 1 / u) ^ (2 * k) = (u + u ^ 2) ^ (2 * k) * N ^ k := by
      have hu3 : (u ^ 2) ^ (2 * k) = (u ^ 4) ^ k := by ring
      rw [hu1, div_pow, hu3, hN1]
      simp only [inv_pow, div_eq_mul_inv]
    congr 4
    rw [hB, hu2, neg_div, neg_inj]
    simp only [mul_pow]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring

end FiniteSize

section Limit

/-- The limit of the exponent of the finite bound, divided by `x = log N`, with
`u = N ^ (-1 / 4) = exp (-x / 4)`. -/
private theorem tendsto_polynomial_exponent {m c D : ℝ} (hc : 0 < c) (hD : 0 < D) {k : ℕ}
    (hk : k ≠ 0) {u : ℝ → ℝ} (hu : u = fun x => exp (-(x / 4))) :
    Tendsto (fun x => (m - u x ^ 4) ^ (2 * k) / (2 * (c⁻¹ * ((1 + u x) ^ (2 * k) * D +
      (u x + u x ^ 2) ^ (2 * k)) + x * ((u x + u x ^ 4) ^ k * (m - u x ^ 4) ^ k / 3)))) atTop
        (𝓝 (m ^ (2 * k) * c / (2 * D))) := by
  have h4 : Tendsto (fun x : ℝ => x / 4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hu0 : Tendsto u atTop (𝓝 0) := hu ▸ tendsto_exp_neg_atTop_nhds_zero.comp h4
  have hxu : Tendsto (fun x => x * u x) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h4).const_mul 4
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [hu, Function.comp_apply, pow_one]
    ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hW : Tendsto (fun x => x * ((u x + u x ^ 4) ^ (j + 1) * (m - u x ^ 4) ^ (j + 1) / 3)) atTop
      (𝓝 0) := by
    have h : Tendsto (fun x => u x ^ j * (1 + u x ^ 3) ^ (j + 1) * (m - u x ^ 4) ^ (j + 1) / 3)
        atTop (𝓝 (0 ^ j * (1 + 0 ^ 3) ^ (j + 1) * (m - 0 ^ 4) ^ (j + 1) / 3)) :=
      (((hu0.pow j).mul (((hu0.pow 3).const_add 1).pow (j + 1))).mul
        (((hu0.pow 4).const_sub m).pow (j + 1))).div_const 3
    have h' := hxu.mul h
    rw [zero_mul] at h'
    refine h'.congr fun x => ?_
    rw [show u x + u x ^ 4 = u x * (1 + u x ^ 3) by ring, mul_pow]
    ring
  have hV : Tendsto (fun x => c⁻¹ * ((1 + u x) ^ (2 * (j + 1)) * D +
      (u x + u x ^ 2) ^ (2 * (j + 1)))) atTop (𝓝 (c⁻¹ * ((1 + 0) ^ (2 * (j + 1)) * D +
        (0 + 0 ^ 2) ^ (2 * (j + 1))))) :=
    ((((hu0.const_add 1).pow _).mul_const D).add ((hu0.add (hu0.pow 2)).pow _)).const_mul _
  have h := (((hu0.pow 4).const_sub m).pow (2 * (j + 1))).div ((hV.add hW).const_mul 2)
    (by simp [hc.ne', hD.ne'])
  convert h using 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero, one_pow,
    one_mul, mul_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_false,
    Nat.succ_eq_add_one]
  field_simp

/-- The finite bound for `a ≤ N ^ b` pairs and `M ≤ N ^ k / (c log N)` patterns, written with the
exponential function of `log N`. The numbers `P`, `V` and `W` are the parts of the exponent. -/
private theorem polynomial_bound_le {N a M b c P V W : ℝ} {k : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hL : 1 ≤ log N) (hLc : c⁻¹ ≤ log N) (hM0 : 0 ≤ M) (hM : M ≤ N ^ k / (c * log N))
    (ha : a ≤ N ^ b) (hP : 0 ≤ P) (hV : 0 < V) (hW : 0 < W) :
    a * (M * (2 * exp (-(N * exp (-(log N / 4)) ^ 2 / 2))) +
        exp (-(P / (2 * (M / N ^ k * V + W))))) ≤
      2 * exp ((b + k) * log N - 1 / 2 * exp (1 / 2 * log N)) +
        exp (log N * (b - P / (2 * (c⁻¹ * V + log N * W)))) := by
  have hL0 : 0 < log N := one_pos.trans_le hL
  have hcL : 1 ≤ c * log N := by rwa [← div_le_iff₀' hc, one_div]
  have hNk : N ^ k = exp (k * log N) := by rw [exp_natCast_mul, exp_log hN]
  have hM1 : M ≤ exp (k * log N) := hNk ▸ hM.trans (div_le_self (by positivity) hcL)
  have hMN : M / N ^ k ≤ 1 / (c * log N) := by
    rw [div_le_iff₀ (by positivity), one_div_mul_eq_div]
    exact hM
  have hNu : N * exp (-(log N / 4)) ^ 2 = exp (1 / 2 * log N) := by
    nth_rw 1 [← exp_log hN]
    rw [← exp_natCast_mul, ← exp_add]
    push_cast
    ring_nf
  have hE : log N * (P / (2 * (c⁻¹ * V + log N * W))) ≤ P / (2 * (M / N ^ k * V + W)) := by
    have h : 2 * (1 / (c * log N) * V + W) = 2 * (c⁻¹ * V + log N * W) / log N := by field_simp
    calc log N * (P / (2 * (c⁻¹ * V + log N * W))) = P / (2 * (1 / (c * log N) * V + W)) := by
          rw [h, div_div_eq_mul_div, mul_comm P, mul_div_assoc]
      _ ≤ _ := by gcongr
  rw [rpow_def_of_pos hN] at ha
  rw [mul_add, hNu]
  refine add_le_add ?_ ?_
  · calc a * (M * (2 * exp (-(exp (1 / 2 * log N) / 2))))
        ≤ exp (log N * b) * (exp (k * log N) * (2 * exp (-(exp (1 / 2 * log N) / 2)))) := by gcongr
      _ = _ := by
        rw [mul_left_comm (exp (k * log N)), mul_left_comm (exp (log N * b)), ← exp_add, ← exp_add]
        ring_nf
  · calc a * exp (-(P / (2 * (M / N ^ k * V + W))))
        ≤ exp (log N * b) * exp (-(log N * (P / (2 * (c⁻¹ * V + log N * W))))) := by gcongr
      _ = _ := by rw [← exp_add]; ring_nf

variable {α : Type*} {l : Filter α} {κ ι : α → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)]
  {R : ∀ n, Measure (κ n → ι n → ℝ)} [∀ n, IsProbabilityMeasure (R n)]

/-- **The polynomial capacity of an associative memory**, for an interaction function whose
difference `F (x + 1) - F (x - 1)` is of order `x ^ k`, `k ≥ 1`. There are at most
`N ^ k / (c log N)` patterns, and `A` is a set of at most `N ^ b` pairs (pattern, site). The start
for the pattern `ν` is `d ν j * ξ ν j` with random signs `d` that are independent of the patterns,
and its overlap with the pattern is at least `m N`, `m > 0`. If `2 b (2 k - 1)‼ < c m ^ (2 k)`, then
one update gives the value of the pattern at all pairs in `A`, with probability tending to one. -/
theorem tendsto_measureReal_exists_sign_interactionField_of_polynomial
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {F : ℝ → ℝ} (hF : Measurable F)
    {K : ℝ} (hK : 0 < K) {k : ℕ} (hk : k ≠ 0)
    (hlow : ∀ x, 1 ≤ x → K * x ^ k ≤ F (x + 1) - F (x - 1))
    (hup : ∀ x, |F (x + 1) - F (x - 1)| ≤ K * (|x| + 1) ^ k) {m b c : ℝ} (hc : 0 < c)
    (hm0 : 0 < m) (hbc : 2 * b * (2 * k - 1)‼ < c * m ^ (2 * k))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤
      (Fintype.card (ι n) : ℝ) ^ k / (c * log (Fintype.card (ι n))))
    {A : ∀ n, Finset (κ n × ι n)}
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ (Fintype.card (ι n) : ℝ) ^ b)
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hm : ∀ n, ∀ᵐ d ∂R n, ∀ p ∈ A n, m * Fintype.card (ι n) ≤ ∑ j, d p.1 j) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ p ∈ A n, Real.sign (interactionField F q.2 (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠
          q.2 p.1 p.2}) l (𝓝 0) := by
  have hN' : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hL := tendsto_log_atTop.comp hN'
  set u : ℝ → ℝ := fun x => exp (-(x / 4)) with hu
  have hD : (0 : ℝ) < (2 * k - 1)‼ := Nat.cast_pos.2 (Nat.doubleFactorial_pos _)
  set q : ℝ → ℝ := fun x => (m - u x ^ 4) ^ (2 * k) / (2 * (c⁻¹ * ((1 + u x) ^ (2 * k) *
    (2 * k - 1)‼ + (u x + u x ^ 2) ^ (2 * k)) + x * ((u x + u x ^ 4) ^ k *
      (m - u x ^ 4) ^ k / 3))) with hq
  have hqt : Tendsto q atTop (𝓝 (m ^ (2 * k) * c / (2 * (2 * k - 1)‼))) :=
    tendsto_polynomial_exponent hc hD hk hu
  have hneg : b - m ^ (2 * k) * c / (2 * (2 * k - 1)‼) < 0 := by
    rw [sub_neg, lt_div_iff₀ (by positivity)]
    linarith
  have hT1 : Tendsto (fun x => 2 * exp ((b + k) * x - 1 / 2 * exp (1 / 2 * x))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_mul_sub_mul_exp_atBot (b + k)
      (c := 1 / 2) (K := 1 / 2) (by norm_num) (by norm_num))).const_mul 2
  have hT2 : Tendsto (fun x => exp (x * (b - q x))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.atTop_mul_neg hneg (hqt.const_sub b))
  have hu0 : Tendsto (fun x => 2 * u x ^ 4) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 4 by norm_num))).pow 4).const_mul 2
  have hT := (hT1.add hT2).comp hL
  rw [add_zero] at hT
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hT
  filter_upwards [hκ, hA, hN'.eventually_gt_atTop 0, hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop c⁻¹, hL.eventually (hu0.eventually_le_const hm0)]
    with n hκ hA hN0 hL1 hLc hmu
  have hexp : exp (log (Fintype.card (ι n))) = (Fintype.card (ι n) : ℝ) := exp_log hN0
  refine (measureReal_exists_sign_interactionField_polynomial_le hF hK hlow hup (hd n) (A n) (hm n)
    (u := u (log (Fintype.card (ι n)))) (exp_pos _) ?_ hmu).trans ?_
  · rw [hu, ← exp_natCast_mul]
    nth_rw 2 [← hexp]
    rw [← exp_add, exp_eq_one_iff]
    push_cast
    ring
  have hu1 : 0 < u (log (Fintype.card (ι n))) := exp_pos _
  have hmu1 : 0 < m - u (log (Fintype.card (ι n))) ^ 4 := by
    have hmu : 2 * u (log (Fintype.card (ι n))) ^ 4 ≤ m := hmu
    linarith [pow_pos hu1 4]
  exact polynomial_bound_le hc hN0 hL1 hLc (Nat.cast_nonneg _) hκ hA
    (P := (m - u (log (Fintype.card (ι n))) ^ 4) ^ (2 * k))
    (V := (1 + u (log (Fintype.card (ι n)))) ^ (2 * k) * (2 * k - 1)‼ +
      (u (log (Fintype.card (ι n))) + u (log (Fintype.card (ι n))) ^ 2) ^ (2 * k))
    (W := (u (log (Fintype.card (ι n))) + u (log (Fintype.card (ι n))) ^ 4) ^ k *
      (m - u (log (Fintype.card (ι n))) ^ 4) ^ k / 3)
    (by positivity) (by positivity) (by positivity)

/-- **The capacity for the interaction `F x = x ^ (k + 1)`** (Krotov and Hopfield; Demircigil,
Heusel, Löwe, Upgang and Vermet, Theorem 1.1, whose dynamics is the one of this theorem). There are
at most `N ^ k / (c log N)` patterns with `c m ^ (2 k) > 2 b (2 k - 1)‼`, and the overlap of every
start with its pattern is at least `m N`. Then one update gives the value of the pattern at `N ^ b`
given pairs (pattern, site), with probability tending to one. For `b = 1` this is one pattern, and
for `b = k + 1` all patterns. -/
theorem tendsto_measureReal_exists_sign_interactionField_pow
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {k : ℕ} (hk : k ≠ 0) {m b c : ℝ}
    (hc : 0 < c) (hm0 : 0 < m) (hbc : 2 * b * (2 * k - 1)‼ < c * m ^ (2 * k))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤
      (Fintype.card (ι n) : ℝ) ^ k / (c * log (Fintype.card (ι n))))
    {A : ∀ n, Finset (κ n × ι n)}
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ (Fintype.card (ι n) : ℝ) ^ b)
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hm : ∀ n, ∀ᵐ d ∂R n, ∀ p ∈ A n, m * Fintype.card (ι n) ≤ ∑ j, d p.1 j) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ p ∈ A n, Real.sign (interactionField (· ^ (k + 1)) q.2
          (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠ q.2 p.1 p.2}) l (𝓝 0) :=
  tendsto_measureReal_exists_sign_interactionField_of_polynomial hN (by fun_prop)
    (K := 2 * (k + 1)) (by positivity) hk (fun _ hx => mul_pow_le_pow_sub_pow k hx)
    (abs_pow_sub_pow_le_mul_pow k) hc hm0 hbc hκ hA hd hm

/-- **The capacity for the rectified interaction `F x = max x 0 ^ (k + 1)`** of Krotov and
Hopfield, under the same conditions as for `x ^ (k + 1)`. -/
theorem tendsto_measureReal_exists_sign_interactionField_max_pow
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {k : ℕ} (hk : k ≠ 0) {m b c : ℝ}
    (hc : 0 < c) (hm0 : 0 < m) (hbc : 2 * b * (2 * k - 1)‼ < c * m ^ (2 * k))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤
      (Fintype.card (ι n) : ℝ) ^ k / (c * log (Fintype.card (ι n))))
    {A : ∀ n, Finset (κ n × ι n)}
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ (Fintype.card (ι n) : ℝ) ^ b)
    (hd : ∀ n, ∀ᵐ d ∂R n, ∀ ν j, d ν j = 1 ∨ d ν j = -1)
    (hm : ∀ n, ∀ᵐ d ∂R n, ∀ p ∈ A n, m * Fintype.card (ι n) ≤ ∑ j, d p.1 j) :
    Tendsto (fun n =>
      ((R n).prod (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)).real
        {q | ∃ p ∈ A n, Real.sign (interactionField (fun x => max x 0 ^ (k + 1)) q.2
          (fun j => q.1 p.1 j * q.2 p.1 j) p.2) ≠ q.2 p.1 p.2}) l (𝓝 0) := by
  refine tendsto_measureReal_exists_sign_interactionField_of_polynomial hN (by fun_prop)
    (K := 2 * (k + 1)) (by positivity) hk (fun x hx => ?_) (fun x => ?_) hc hm0 hbc hκ hA hd hm
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    exact mul_pow_le_pow_sub_pow k hx
  · have h := abs_pow_sub_pow_le (max (x + 1) 0) (max (x - 1) 0) (k + 1)
    have h1 : |max (x + 1) 0 - max (x - 1) 0| ≤ 2 :=
      (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [add_sub_sub_cancel]; norm_num)
    have h2 {y : ℝ} (hy : y ≤ |x| + 1) : |max y 0| ≤ |x| + 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le hy (by positivity)
    refine h.trans ?_
    rw [Nat.add_sub_cancel]
    push_cast
    gcongr
    exact max_le (h2 (by linarith [le_abs_self x])) (h2 (by linarith [le_abs_self x]))

end Limit

end SpinGlasses
