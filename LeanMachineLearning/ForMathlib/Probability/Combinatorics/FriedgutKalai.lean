/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import Mathlib.Algebra.Order.Chebyshev
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.JuntaApproximation
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.L1L2Inequality
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Influences and sharp thresholds on the biased cube

Let `S` be a family of subsets of a finite set of `n` points, `ℙ_p` the law of the random subset
containing each point independently with probability `p`, and `Iᵢ = ℙ_p (i is pivotal)` the
influence of `i`. Talagrand's `L¹`-`L²` inequality bounds the variance of a function by its
influences. The logarithmic Sobolev inequality, applied to martingale increments, gives with
explicit constants independent of `p`:

* some influence satisfies `ℙ_p(S) (1 - ℙ_p(S)) log n ≤ n Iᵢ`;
* if `S` is invariant under a transitive group of permutations, then
  `ℙ_p(S) (1 - ℙ_p(S)) log n ≤ ∑ Iᵢ`, a logarithmic improvement of the Poincaré inequality;
* if moreover `S` is increasing, the width of its critical window between the levels `ε` and
  `1 - ε` is at most `2 log ((1 - ε) / ε) / log n` (Friedgut and Kalai).

## Main results

* `ProbabilityTheory.integral_norm_sub_integral_update_pow_bernoulli`: the moments of the
  fluctuation of a function in one coordinate of the biased cube.
* `ProbabilityTheory.variance_pi_bernoulli_le_sum_div_log`: the `L¹`-`L²` inequality for every
  function on the biased cube.
* `ProbabilityTheory.variance_pi_bernoulli_le_sum_div_one_add_log`: the same for functions which
  depend on each coordinate with a small probability only.
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_le_sum_div_log`: the case of the indicator of a
  family, in terms of influences.
* `ProbabilityTheory.exists_setBernoulli_real_mul_log_card_le`: there is a point of large
  influence.
* `ProbabilityTheory.sq_setBernoulli_real_mul_log_card_le`: the sum of the squared influences.
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_mul_log_le`: the logarithmic gain if every
  influence is a small part of the total influence.
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet_of_le_ncard`: the
  inequality for families with many symmetries;
  `ProbabilityTheory.setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet`: the transitive case.
* `IsUpperSet.sub_mul_log_le_of_mul_pivotalSet_le_sum`,
  `IsUpperSet.sub_mul_log_card_le_of_pivotalSet_eq`: sharp thresholds for small or equal influences.
* `IsUpperSet.sub_mul_log_le_of_setBernoulli_real_mem_Icc`,
  `IsUpperSet.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc`: the sharp threshold theorem.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 8.19,
  Theorem 8.24 and Corollary 8.25, and Problems 8.8, 8.10 and 8.12(e).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 9.18 and Exercise 9.8.
* E. Friedgut and G. Kalai, *Every monotone graph property has a sharp threshold*, Proceedings of
  the American Mathematical Society 124 (1996), 2993-3002.
-/

public section

open Finset Function MeasureTheory Set unitInterval

/-- The two-point logarithmic Sobolev constant is at least `√(p (1 - p))`. -/
theorem Real.sqrt_mul_one_sub_le_twoPointConstant {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    √(p * (1 - p)) ≤ Real.twoPointConstant p := by
  rcases eq_or_ne p (1 / 2) with rfl | hp
  · rw [Real.twoPointConstant_half, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h := TauCeti.sqrt_mul_lt_logMean (sub_pos.2 hp1) hp0 fun h => hp (by linarith)
  rw [← Real.twoPointConstant_eq_logMean, mul_comm (1 - p)] at h
  exact h.le

namespace ProbabilityTheory

/-- **Moments of the fluctuation in one coordinate** of the biased cube:
`E ‖f - E_i f‖^r = (p (1 - p)^r + (1 - p) p^r) E ‖D_i f‖^r`, where `E_i` averages the coordinate
`i` and `D_i f` is the difference of the two values of `f` along it. -/
theorem integral_norm_sub_integral_update_pow_bernoulli {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (p : I) (f : (κ → Bool) → E)
    (i : κ) (r : ℕ) :
    ∫ q, ‖f q - ∫ y, f (update q i y) ∂Ber(true, false, p)‖ ^ r
        ∂Measure.pi (fun _ => Ber(true, false, p)) =
      (p * (1 - p) ^ r + (1 - p) * p ^ r) *
        ∫ q, ‖f (update q i true) - f (update q i false)‖ ^ r
          ∂Measure.pi (fun _ => Ber(true, false, p)) := by
  rw [integral_pi_eq_integral_update (fun _ => Ber(true, false, p)) i Integrable.of_finite,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [update_idem, integral_bernoulliMeasure, smul_eq_mul]
  set a := f (update q i true)
  set b := f (update q i false)
  have ha : a - ((p : ℝ) • a + (1 - p : ℝ) • b) = (1 - p : ℝ) • (a - b) := by module
  have hb : b - ((p : ℝ) • a + (1 - p : ℝ) • b) = -((p : ℝ) • (a - b)) := by module
  rw [ha, hb, norm_neg, norm_smul_of_nonneg (sub_nonneg.2 p.property.2)]
  rw [norm_smul_of_nonneg p.property.1, mul_pow, mul_pow]
  ring

/-- **Talagrand's `L¹`-`L²` inequality on the biased cube** (van Handel, Corollary 8.19): for
`p ∈ (0, 1)`, with `c p` the two-point logarithmic Sobolev constant and `Dᵢ f` the difference of the
two values of `f` along the coordinate `i`,
`Var f ≤ (6 / (5 c p)) ∑ᵢ p (1 - p) Sᵢ / (1 + log (Sᵢ / (4 p (1 - p) Tᵢ²)) / 2)`, where
`Sᵢ = E (Dᵢ f)²` and `Tᵢ = E |Dᵢ f|`. -/
theorem variance_pi_bernoulli_le_sum_div_log {κ : Type*} [Fintype κ] [DecidableEq κ] {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (f : (κ → Bool) → ℝ) :
    Var[f; Measure.pi fun _ => Ber(true, false, p)] ≤ 6 / (5 * Real.twoPointConstant p) * ∑ i,
      p * (1 - p) * (∫ q, |f (update q i true) - f (update q i false)| ^ 2
          ∂Measure.pi fun _ => Ber(true, false, p)) /
        (1 + Real.log ((∫ q, |f (update q i true) - f (update q i false)| ^ 2
              ∂Measure.pi fun _ => Ber(true, false, p)) /
          (4 * p * (1 - p) * (∫ q, |f (update q i true) - f (update q i false)|
              ∂Measure.pi fun _ => Ber(true, false, p)) ^ 2)) / 2) := by
  set ν : κ → Measure Bool := fun _ => Ber(true, false, p) with hν
  -- The logarithmic Sobolev inequality on two points.
  have hLS (i : κ) (g : Bool → ℝ) :
      Real.twoPointConstant p * (ν i).entropy (fun x => g x ^ 2) ≤ Var[g; ν i] := by
    have hfalse : (Ber(true, false, p)).real {false} = 1 - p := by
      rw [bernoulliMeasure_real_apply p (measurableSet_singleton false)]
      simp
    have h := (Ber(true, false, p)).twoPointConstant_mul_entropy_sq_le_variance g
    rwa [hfalse, Real.twoPointConstant_one_sub] at h
  refine (variance_pi_le_sum_lpNorm_sq_div_log ν (Real.twoPointConstant_pos hp.1 hp.2) hLS
    f).trans_eq (congrArg _ (sum_congr rfl fun i _ => ?_))
  set δ : (κ → Bool) → ℝ := fun q => f q - ∫ y, f (update q i y) ∂ν i with hδ
  set S := ∫ q, |f (update q i true) - f (update q i false)| ^ 2 ∂Measure.pi ν with hS
  set T := ∫ q, |f (update q i true) - f (update q i false)| ∂Measure.pi ν with hT
  have hpq : 0 < (p : ℝ) * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hS0 : 0 ≤ S := integral_nonneg fun q => sq_nonneg _
  have hT0 : 0 ≤ T := integral_nonneg fun q => abs_nonneg _
  have hx : 0 ≤ p * (1 - p) * S := mul_nonneg hpq.le hS0
  have h2 : lpNorm δ 2 (Measure.pi ν) = √(p * (1 - p) * S) := by
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := δ) (p := 2) (μ := Measure.pi ν)),
      sq_lpNorm_two_eq_integral_norm_sq MeasureTheory.AEStronglyMeasurable.of_discrete]
    simp only [Real.norm_eq_abs, hδ, hS, hν]
    have h := integral_norm_sub_integral_update_pow_bernoulli p f i 2
    simp only [Real.norm_eq_abs] at h
    rw [h]
    congr 1
    ring
  have h1 : lpNorm δ 1 (Measure.pi ν) = 2 * (p * (1 - p)) * T := by
    rw [lpNorm_one_eq_integral_norm MeasureTheory.AEStronglyMeasurable.of_discrete]
    have h := integral_norm_sub_integral_update_pow_bernoulli p f i 1
    simp only [pow_one, Real.norm_eq_abs] at h
    simp only [Real.norm_eq_abs, hδ, hT, hν]
    rw [h]
    ring
  have hlog : Real.log (lpNorm δ 2 (Measure.pi ν) / lpNorm δ 1 (Measure.pi ν)) =
      Real.log (S / (4 * p * (1 - p) * T ^ 2)) / 2 := by
    have e : p * (1 - p) * S / (2 * (p * (1 - p)) * T) ^ 2 = S / (4 * p * (1 - p) * T ^ 2) := by
      rw [show (2 * ((p : ℝ) * (1 - p)) * T) ^ 2 =
        p * (1 - p) * (4 * p * (1 - p) * T ^ 2) by ring, mul_div_mul_left _ _ hpq.ne']
    rw [h2, h1, ← e]
    rw [← Real.log_sqrt (div_nonneg hx (sq_nonneg _)), Real.sqrt_div hx,
      Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hpq.le) hT0)]
  rw [hlog, h2, Real.sq_sqrt hx]

variable {ι : Type*} [Countable ι]

omit [Countable ι] in
/-- The discrete derivative of the indicator of `S` is the indicator of the pivotal event. -/
private theorem abs_indicator_update_sub [DecidableEq ι] {u : Finset ι} (S : Set (Set ι))
    (q : u → Bool) (i : u) :
    |S.indicator (1 : Set ι → ℝ) (Subtype.val '' {j | update q i true j = true}) -
        S.indicator 1 (Subtype.val '' {j | update q i false j = true})| =
      (pivotalSet S (i : ι)).indicator 1 (Subtype.val '' {j | q j = true}) := by
  rw [Set.image_val_setOfPred_update_true, Set.image_val_setOfPred_update_false]
  set s : Set ι := Subtype.val '' {j | q j = true}
  by_cases h1 : insert (i : ι) s ∈ S <;> by_cases h0 : s \ {(i : ι)} ∈ S <;> simp [h1, h0]

/-- The moments of the discrete derivative of the indicator of `S` are the influence. -/
private theorem integral_abs_indicator_update_sub_pow [DecidableEq ι] (u : Finset ι)
    (S : Set (Set ι)) (p : I) (i : u) {r : ℕ} (hr : r ≠ 0) :
    let f : (u → Bool) → ℝ := fun q => S.indicator 1 (Subtype.val '' {j | q j = true})
    ∫ q, |f (update q i true) - f (update q i false)| ^ r
        ∂Measure.pi (fun _ => Ber(true, false, p)) =
      setBer((u : Set ι), p).real (pivotalSet S i) := by
  intro f
  rw [setBernoulli_real_eq_integral_pi u _ p]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [f, abs_indicator_update_sub]
  by_cases h : Subtype.val '' {j | q j = true} ∈ pivotalSet S (i : ι) <;>
    simp [h, hr, -mem_pivotalSet]

/-- The variance of the indicator of `S` on the biased cube. -/
private theorem variance_indicator_image_val (u : Finset ι) (S : Set (Set ι)) (p : I) :
    Var[fun q : u → Bool => S.indicator (1 : Set ι → ℝ) (Subtype.val '' {j | q j = true});
        Measure.pi fun _ => Ber(true, false, p)] =
      setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) := by
  set f : (u → Bool) → ℝ := fun q => S.indicator 1 (Subtype.val '' {j | q j = true}) with hf
  have hsq : f ^ 2 = f := by
    funext q
    by_cases hq : Subtype.val '' {j | q j = true} ∈ S <;> simp [hf, hq]
  rw [variance_eq_sub MemLp.of_discrete, hsq, setBernoulli_real_eq_integral_pi u S p]
  simp only [hf]
  ring

/-- **Talagrand's `L¹`-`L²` inequality for influences** (van Handel, Corollary 8.19): for
`p ∈ (0, 1)`, with `c p` the two-point logarithmic Sobolev constant and `Iᵢ` the influence,
`ℙ(S) (1 - ℙ(S)) ≤ (6 / (5 c p)) ∑ p (1 - p) Iᵢ / (1 - log (4 p (1 - p) Iᵢ) / 2)`. -/
theorem setBernoulli_real_mul_one_sub_le_sum_div_log (u : Finset ι) (S : Set (Set ι)) {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) ≤
      6 / (5 * Real.twoPointConstant p) * ∑ i ∈ u,
        p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) /
          (1 - Real.log (4 * p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i)) / 2) := by
  classical
  set f : (u → Bool) → ℝ := fun q => S.indicator 1 (Subtype.val '' {j | q j = true}) with hf
  have h := variance_pi_bernoulli_le_sum_div_log hp f
  rw [variance_indicator_image_val u S p] at h
  refine h.trans_eq (congrArg _ ?_)
  rw [← sum_coe_sort u]
  refine sum_congr rfl fun i _ => ?_
  have h1 := integral_abs_indicator_update_sub_pow u S p i one_ne_zero
  simp only [pow_one] at h1
  rw [integral_abs_indicator_update_sub_pow u S p i two_ne_zero, h1]
  set J := setBer((u : Set ι), p).real (pivotalSet S i) with hJ
  rcases eq_or_ne J 0 with h0 | h0
  · rw [h0, mul_zero, zero_div, zero_div]
  have e : J / (4 * p * (1 - p) * J ^ 2) = (4 * p * (1 - p) * J)⁻¹ := by
    rw [sq, ← mul_assoc, div_mul_cancel_right₀ h0]
  rw [e, Real.log_inv, neg_div, ← sub_eq_add_neg]

/-- **The total influence is large if all influences are small** (Boucheron, Lugosi and Massart,
Theorem 9.17, for families that need not be increasing). If every influence is at most `δ ≤ 1`, then
`ℙ(S) (1 - ℙ(S)) c(p) (2 + log (1 / (4 p (1 - p) δ))) ≤ (12 / 5) p (1 - p) ∑ Iᵢ`, where `c(p)` is
the two-point logarithmic Sobolev constant. -/
theorem setBernoulli_real_mul_one_sub_mul_two_sub_log_le (u : Finset ι) (S : Set (Set ι)) {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ≤ δ) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) *
        (Real.twoPointConstant p * (2 - Real.log (4 * p * (1 - p) * δ))) ≤
      12 / 5 * (p * (1 - p) * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i)) := by
  have hq : (0 : ℝ) < p * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hq1 : 4 * (p : ℝ) * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * (p : ℝ) - 1)]
  have hlog : Real.log (4 * p * (1 - p) * δ) ≤ 0 :=
    Real.log_nonpos (by nlinarith) (by nlinarith)
  have hc := Real.twoPointConstant_pos hp.1 hp.2
  have hD : 0 < 1 - Real.log (4 * p * (1 - p) * δ) / 2 := by linarith
  have h := (setBernoulli_real_mul_one_sub_le_sum_div_log u S hp).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
      (?_ : _ ≤ p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) /
        (1 - Real.log (4 * p * (1 - p) * δ) / 2))) (by positivity))
  · rw [← sum_div, ← mul_sum, div_mul_div_comm, le_div_iff₀ (by positivity)] at h
    linarith
  · rcases (measureReal_nonneg : 0 ≤ setBer((u : Set ι), p).real (pivotalSet S i)).eq_or_lt
      with h0 | h0
    · simp [← h0]
    · have h1 := Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left (hδ i hi)
        (by nlinarith : (0 : ℝ) ≤ 4 * p * (1 - p)))
      exact div_le_div_of_nonneg_left (by positivity) hD (by linarith)

/-- At `p = 0` and `p = 1` the random subset is constant, so every family has probability `0`
or `1`. -/
private theorem setBernoulli_real_mul_one_sub_eq_zero (u : Set ι) (S : Set (Set ι)) {p : I}
    (hp : (p : ℝ) ∉ Ioo (0 : ℝ) 1) :
    setBer(u, p).real S * (1 - setBer(u, p).real S) = 0 := by
  have h : p = 0 ∨ p = 1 := by
    rcases p.property.1.eq_or_lt with h0 | h0
    · exact .inl (Subtype.ext h0.symm)
    · exact .inr (Subtype.ext (p.property.2.eq_of_not_lt fun h1 => hp ⟨h0, h1⟩))
  rcases h with rfl | rfl
  · by_cases h : ∅ ∈ S <;> simp [setBernoulli_zero, measureReal_def, h]
  · by_cases h : u ∈ S <;> simp [setBernoulli_one, measureReal_def, h]

/-- `p (1 - p)` is at most half of the two-point logarithmic Sobolev constant. -/
private theorem mul_one_sub_div_twoPointConstant_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) / Real.twoPointConstant p ≤ 1 / 2 := by
  have hpq : 0 ≤ p * (1 - p) := (mul_pos hp0 (sub_pos.2 hp1)).le
  have hc := Real.twoPointConstant_pos hp0 hp1
  rw [div_le_iff₀ hc]
  have h2 : √(p * (1 - p)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (2 * p - 1)]
  have h3 := mul_le_mul (Real.sqrt_mul_one_sub_le_twoPointConstant hp0 hp1) h2
    (Real.sqrt_nonneg _) hc.le
  rw [Real.mul_self_sqrt hpq] at h3
  linarith

/-- **The `L¹`-`L²` inequality for small influences**: if `f` depends on each coordinate with
probability at most `q ≤ 1`, then `Var f ≤ (3 / 5) ∑ E (Dᵢ f)² / (1 + log (1 / q) / 2)`. The
Poincaré inequality has no logarithm. -/
theorem variance_pi_bernoulli_le_sum_div_one_add_log {κ : Type*} [Fintype κ] [DecidableEq κ] {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (f : (κ → Bool) → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ∀ i, (Measure.pi fun _ : κ => Ber(true, false, p)).real
      {x | f (update x i true) ≠ f (update x i false)} ≤ q) :
    Var[f; Measure.pi fun _ => Ber(true, false, p)] ≤
      3 / 5 * (∑ i, ∫ x, |f (update x i true) - f (update x i false)| ^ 2
        ∂Measure.pi fun _ => Ber(true, false, p)) / (1 + Real.log (1 / q) / 2) := by
  set μ : Measure (κ → Bool) := Measure.pi fun _ => Ber(true, false, p)
  have hc := Real.twoPointConstant_pos hp.1 hp.2
  have hpq : 0 < (p : ℝ) * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hlog : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rwa [le_div_iff₀ hq, one_mul])
  refine (variance_pi_bernoulli_le_sum_div_log hp f).trans ?_
  rw [mul_sum, mul_sum, sum_div]
  refine sum_le_sum fun i _ => ?_
  set A : Set (κ → Bool) := {x | f (update x i true) ≠ f (update x i false)}
  set S := ∫ x, |f (update x i true) - f (update x i false)| ^ 2 ∂μ
  set T := ∫ x, |f (update x i true) - f (update x i false)| ∂μ with hT
  have hS : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have hT0 : 0 ≤ T := integral_nonneg fun x => abs_nonneg _
  rcases hS.eq_or_lt with hS0 | hS0
  · simp [← hS0]
  -- the Cauchy-Schwarz inequality on the event that `f` depends on the coordinate `i`
  have hTS : T ^ 2 ≤ S * q := by
    have hTA : ∫ x in A, |f (update x i true) - f (update x i false)| ∂μ = T :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [not_not.1 hx, sub_self, abs_zero]
    have h1 := norm_setIntegral_le_mul_of_integral_sq_le (μ := μ) (Set.toFinite A).measurableSet
      (measure_ne_top _ _) (X := fun x => |f (update x i true) - f (update x i false)|)
      .of_discrete (Real.sqrt_nonneg q) (Real.sqrt_nonneg S) (by rw [Real.sq_sqrt hq.le]; exact h i)
      (by simp only [Real.norm_eq_abs, abs_abs, Real.sq_sqrt hS]; exact le_rfl)
    rw [hTA, Real.norm_of_nonneg hT0] at h1
    refine (pow_le_pow_left₀ hT0 h1 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hq.le, mul_comm]
  have hT1 : 4 * p * (1 - p) * T ^ 2 ≤ S * q := by
    refine le_trans (mul_le_of_le_one_left (sq_nonneg T) ?_) hTS
    nlinarith only [sq_nonneg (2 * (p : ℝ) - 1)]
  have hT2 : 0 < T := by
    refine hT0.lt_of_ne fun h0 => hS0.ne' ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) .of_finite).1 h0.symm
    refine integral_eq_zero_of_ae (h1.mono fun x hx => ?_)
    simpa using hx
  have hlog' : Real.log (1 / q) ≤ Real.log (S / (4 * p * (1 - p) * T ^ 2)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hq (by nlinarith only [mul_pos hpq (pow_pos hT2 2)]), one_mul]
    exact hT1
  have h2 := mul_one_sub_div_twoPointConstant_le hp.1 hp.2
  calc 6 / (5 * Real.twoPointConstant p) *
        (p * (1 - p) * S / (1 + Real.log (S / (4 * p * (1 - p) * T ^ 2)) / 2))
      = 6 / 5 * (p * (1 - p) / Real.twoPointConstant p) *
          (S / (1 + Real.log (S / (4 * p * (1 - p) * T ^ 2)) / 2)) := by ring
    _ ≤ 3 / 5 * (S / (1 + Real.log (1 / q) / 2)) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_left hS (by linarith) (by linarith))
          (div_nonneg hS (by linarith)) (by norm_num)
    _ = _ := by ring

/-- The two-point logarithmic Sobolev inequality with a constant `α ≥ 2 p (1 - p)`, for every
`p ∈ [0, 1]`. -/
theorem exists_mul_entropy_sq_bernoulli_le_variance (p : I) : ∃ α : ℝ, 0 < α ∧
    2 * (p * (1 - p)) ≤ α ∧ ∀ g : Bool → ℝ,
      α * (Ber(true, false, p)).entropy (fun x => g x ^ 2) ≤ Var[g; Ber(true, false, p)] := by
  by_cases hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1
  · have hc := Real.twoPointConstant_pos hp.1 hp.2
    refine ⟨Real.twoPointConstant p, hc, ?_, fun g => ?_⟩
    · have h := mul_one_sub_div_twoPointConstant_le hp.1 hp.2
      rw [div_le_iff₀ hc] at h
      linarith
    · have hfalse : (Ber(true, false, p)).real {false} = 1 - p := by
        rw [bernoulliMeasure_real_apply p (measurableSet_singleton false)]
        simp
      have h := (Ber(true, false, p)).twoPointConstant_mul_entropy_sq_le_variance g
      rwa [hfalse, Real.twoPointConstant_one_sub] at h
  · refine ⟨1, one_pos, ?_, fun g => ?_⟩
    · nlinarith [sq_nonneg (2 * (p : ℝ) - 1)]
    · refine le_of_eq_of_le ?_ (variance_nonneg _ _)
      rw [Measure.entropy_def]
      simp only [integral_bernoulliMeasure]
      have h : (p : ℝ) = 0 ∨ (p : ℝ) = 1 :=
        p.property.1.eq_or_lt.imp Eq.symm fun h0 => p.property.2.eq_of_not_lt fun h1 => hp ⟨h0, h1⟩
      rcases h with h | h <;> simp [h]

/-- The influence of the point `i` on the event `S` of the biased cube, as a mean variance, is
`p (1 - p) ℙ(i is pivotal)`. -/
theorem integral_variance_indicator_update [DecidableEq ι] (u : Finset ι) (S : Set (Set ι))
    (p : I) (i : u) :
    ∫ q, Var[fun t => {q : u → Bool | Subtype.val '' {j | q j = true} ∈ S}.indicator
        (fun _ => (1 : ℝ)) (update q i t); Ber(true, false, p)]
          ∂Measure.pi (fun _ => Ber(true, false, p)) =
      p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) := by
  have h := integral_norm_sub_integral_update_pow_bernoulli p
    (fun q : u → Bool => S.indicator (1 : Set ι → ℝ) (Subtype.val '' {j | q j = true})) i 2
  simp only [Real.norm_eq_abs] at h
  rw [integral_abs_indicator_update_sub_pow u S p i two_ne_zero] at h
  rw [← integral_sub_coordAverage_sq (fun _ : u => Ber(true, false, p))]
  simp only [coordAverage_apply]
  simp only [sq_abs] at h
  refine Eq.trans ?_ (h.trans (by ring))
  rfl

/-- **The logarithmic gain from many equal influences**: if `A` is at least the sum of the
influences and `m ≥ 0` times each influence is at most `A`, then `ℙ(S) (1 - ℙ(S)) log m ≤ A`. -/
theorem setBernoulli_real_mul_one_sub_mul_log_le (u : Finset ι) (S : Set (Set ι)) (p : I)
    {m A : ℝ} (hm : 0 ≤ m) (hA : ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ≤ A)
    (h : ∀ i ∈ u, m * setBer((u : Set ι), p).real (pivotalSet S i) ≤ A) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) * Real.log m ≤ A := by
  classical
  obtain ⟨α, hα, hpα, hLS⟩ := exists_mul_entropy_sq_bernoulli_le_variance p
  have hpq : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg p.property.1 (sub_nonneg.2 p.property.2)
  have hA0 : 0 ≤ A := (sum_nonneg fun i _ => measureReal_nonneg).trans hA
  rcases le_total m 1 with hm1 | hm
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg measureReal_nonneg
      (sub_nonneg.2 measureReal_le_one)) (Real.log_nonpos hm hm1)).trans hA0
  have h1 := mul_integral_indicator_sub_sq_mul_log_le (fun _ : u => Ber(true, false, p)) hα.le
    (fun _ => hLS) {q | Subtype.val '' {j | q j = true} ∈ S} (s := Finset.univ)
    (a := p * (1 - p) * A) hm ?_ fun i _ => ?_
  · have h2 : α * (setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) *
        Real.log m) ≤ α * A := by
      rw [← variance_indicator_image_val, variance_eq_integral Measurable.of_discrete.aemeasurable,
        ← mul_assoc]
      simp only [Finset.piecewise_univ] at h1
      refine le_trans (le_of_eq ?_) (h1.trans ?_)
      · rfl
      · linear_combination mul_le_mul_of_nonneg_right hpα hA0
    exact le_of_mul_le_mul_left h2 hα
  · simp only [integral_variance_indicator_update]
    rw [← mul_sum, sum_coe_sort u fun i => setBer((u : Set ι), p).real (pivotalSet S i)]
    exact mul_le_mul_of_nonneg_left hA hpq
  · rw [integral_variance_indicator_update, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i i.property) hpq

/-- **Some point has a large influence** (van Handel, Problem 8.10; Bourgain, Kahn, Kalai,
Katznelson and Linial): for every family `S` and every `p`,
`ℙ(S) (1 - ℙ(S)) log n ≤ n ℙ(i is pivotal)` for some `i`. -/
theorem exists_setBernoulli_real_mul_log_card_le {u : Finset ι} (hu : u.Nonempty)
    (S : Set (Set ι)) (p : I) :
    ∃ i ∈ u, setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) *
      Real.log #u ≤ #u * setBer((u : Set ι), p).real (pivotalSet S i) := by
  obtain ⟨i, hi, hmax⟩ :=
    u.exists_max_image (fun i => setBer((u : Set ι), p).real (pivotalSet S i)) hu
  refine ⟨i, hi, ?_⟩
  refine setBernoulli_real_mul_one_sub_mul_log_le u S p (Nat.cast_nonneg _) ?_
    fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (Nat.cast_nonneg _)
  exact (sum_le_card_nsmul u _ _ hmax).trans_eq (nsmul_eq_mul _ _)

/-- **A lower bound for the sum of the squared influences** (Boucheron, Lugosi and Massart,
Exercise 9.8, with a constant that does not depend on `p`): for every family `S` and every `p`,
`(ℙ(S) (1 - ℙ(S)) log n)² ≤ 4 n ∑ ℙ(i is pivotal)²`. -/
theorem sq_setBernoulli_real_mul_log_card_le (u : Finset ι) (S : Set (Set ι))
    (p : I) :
    (setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) * Real.log #u) ^ 2 ≤
      4 * #u * ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ^ 2 := by
  set v := ∑ i ∈ u, setBer((u : Set ι), p).real (pivotalSet S i) ^ 2 with hv
  have hv0 : 0 ≤ v := sum_nonneg fun i _ ↦ sq_nonneg _
  have h := setBernoulli_real_mul_one_sub_mul_log_le u S p (Real.sqrt_nonneg (#u : ℝ))
    (A := √(#u * v)) ?_ fun i hi ↦ ?_
  · rw [Real.log_sqrt (Nat.cast_nonneg _)] at h
    have hV : 0 ≤ setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) :=
      mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
    have h1 := pow_le_pow_left₀ (mul_nonneg hV (div_nonneg (Real.log_natCast_nonneg _)
      zero_le_two)) h 2
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  · exact Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq
  · rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    gcongr
    exact Real.le_sqrt_of_sq_le
      (single_le_sum (f := fun i ↦ setBer((u : Set ι), p).real (pivotalSet S i) ^ 2)
        (fun i _ ↦ sq_nonneg _) hi)

section Invariant

variable {S : Set (Set ι)} {m : ℕ}

/-- If every point can be moved to at least `m` points by permutations which preserve `S`, then the
influence of every point is at most the part `1 / m` of the total influence. -/
private theorem mul_setBernoulli_real_pivotalSet_le_sum_of_le_ncard [Fintype ι]
    (hS : ∀ i : ι, m ≤ {j | ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S}.ncard)
    (p : I) (i : ι) : (m : ℝ) * setBer(Set.univ, p).real (pivotalSet S i) ≤
      ∑ i, setBer(Set.univ, p).real (pivotalSet S i) := by
  classical
  have hJ0 (i : ι) : 0 ≤ setBer(Set.univ, p).real (pivotalSet S i) := measureReal_nonneg
  have heq (i : ι) (e : Equiv.Perm ι) (heS : ∀ s, e '' s ∈ S ↔ s ∈ S) :
      setBer(Set.univ, p).real (pivotalSet S (e i)) =
        setBer(Set.univ, p).real (pivotalSet S i) := by
    have hmap := map_image_setBernoulli e.injective Set.univ p
    rw [Set.image_univ_of_surjective e.surjective] at hmap
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply Measurable.of_discrete (Set.toFinite _).measurableSet]
    congr 1
    ext s
    have h1 : insert (e i) (e '' s) = e '' insert i s := (image_insert_eq ..).symm
    have h0 : e '' s \ {e i} = e '' (s \ {i}) := by
      rw [image_sdiff e.injective, image_singleton]
    simp only [Set.mem_preimage, mem_pivotalSet, h1, h0, heS]
  set O := {j | ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S} with hO
  calc (m : ℝ) * setBer(Set.univ, p).real (pivotalSet S i) ≤
      #O.toFinset * setBer(Set.univ, p).real (pivotalSet S i) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (hJ0 i)
        exact (hS i).trans_eq (Set.ncard_eq_toFinset_card' O)
    _ = ∑ j ∈ O.toFinset, setBer(Set.univ, p).real (pivotalSet S j) := by
        rw [sum_congr rfl fun j hj => ?_, sum_const, nsmul_eq_mul]
        obtain ⟨e, rfl, heS⟩ := Set.mem_toFinset.1 hj
        exact heq i e heS
    _ ≤ _ := sum_le_univ_sum_of_nonneg hJ0

/-- **Families with symmetries** (van Handel, Problem 8.8): if every point can be
moved to at least `m` points by permutations which preserve `S`, then
`ℙ(S) (1 - ℙ(S)) log m ≤ ∑ ℙ(i is pivotal)`. -/
theorem setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet_of_le_ncard [Fintype ι]
    (hS : ∀ i : ι, m ≤ {j | ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S}.ncard)
    (p : I) :
    setBer(Set.univ, p).real S * (1 - setBer(Set.univ, p).real S) * Real.log m ≤
      ∑ i, setBer(Set.univ, p).real (pivotalSet S i) := by
  simpa only [coe_univ] using setBernoulli_real_mul_one_sub_mul_log_le Finset.univ S p
    (Nat.cast_nonneg m) le_rfl fun i _ => by
      simpa only [coe_univ] using mul_setBernoulli_real_pivotalSet_le_sum_of_le_ncard hS p i

omit [Countable ι] in
/-- For a transitive family of permutations, every point can be moved to all points. -/
private theorem card_le_ncard_of_transitive [Fintype ι] {Q : Equiv.Perm ι → Prop}
    (hS : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ Q e) (i : ι) :
    Fintype.card ι ≤ {j | ∃ e : Equiv.Perm ι, e i = j ∧ Q e}.ncard := by
  have h : {j | ∃ e : Equiv.Perm ι, e i = j ∧ Q e} = Set.univ := Set.eq_univ_of_forall (hS i)
  rw [h, ncard_univ, Nat.card_eq_fintype_card]

/-- **Invariant families** (van Handel, Theorem 8.24): if `S` is invariant under a transitive
family of permutations, then `ℙ(S) (1 - ℙ(S)) log n ≤ ∑ ℙ(i is pivotal)`. -/
theorem setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet [Fintype ι]
    (hS : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S) (p : I) :
    setBer(Set.univ, p).real S * (1 - setBer(Set.univ, p).real S) *
      Real.log (Fintype.card ι) ≤
        ∑ i, setBer(Set.univ, p).real (pivotalSet S i) :=
  setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet_of_le_ncard
    (card_le_ncard_of_transitive hS) p

/-- **Sharp thresholds from small influences.** Let `S` be an increasing family. If between `p` and
`q` every influence is at most the part `1 / m` of the total influence, `ℙ_p(S) ≥ ε` and
`ℙ_q(S) ≤ 1 - ε`, then `(q - p) log m ≤ 2 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_log_le_of_mul_pivotalSet_le_sum (hS : IsUpperSet S)
    (u : Finset ι) {m : ℝ} (hm : 0 ≤ m) {p q : I} (hpq : p ≤ q)
    (h : ∀ t ∈ Set.Icc p q, ∀ i ∈ u, m * setBer((u : Set ι), t).real (pivotalSet S i) ≤
      ∑ j ∈ u, setBer((u : Set ι), t).real (pivotalSet S j))
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer((u : Set ι), p).real S)
    (hq : setBer((u : Set ι), q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log m ≤ 2 * Real.log ((1 - ε) / ε) :=
  hS.sub_mul_le_of_le_sum_pivotalSet u hpq (fun t ht _ => by
    linear_combination setBernoulli_real_mul_one_sub_mul_log_le u S t hm le_rfl (h t ht)) hε hp hq

/-- **Sharp thresholds from equal influences** (Boucheron, Lugosi and Massart, Corollary 9.18, with
a better constant). Let `S` be an increasing family. If between `p` and `q` all `n` points have the
same influence, `ℙ_p(S) ≥ ε` and `ℙ_q(S) ≤ 1 - ε`, then `(q - p) log n ≤ 2 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_log_card_le_of_pivotalSet_eq (hS : IsUpperSet S)
    (u : Finset ι) {p q : I} (hpq : p ≤ q)
    (h : ∀ t ∈ Set.Icc p q, ∀ i ∈ u, ∀ j ∈ u, setBer((u : Set ι), t).real (pivotalSet S i) =
      setBer((u : Set ι), t).real (pivotalSet S j))
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer((u : Set ι), p).real S)
    (hq : setBer((u : Set ι), q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log #u ≤ 2 * Real.log ((1 - ε) / ε) :=
  hS.sub_mul_log_le_of_mul_pivotalSet_le_sum u (Nat.cast_nonneg _) hpq (fun t ht i hi => by
    rw [← sum_congr rfl fun j hj => h t ht i hi j hj, sum_const, nsmul_eq_mul]) hε hp hq

/-- **Sharp thresholds from symmetries** (van Handel, Problem 8.8): for an increasing family such
that every point can be moved to at least `m` points by permutations which preserve the family, if
`ℙ_p(S) ≥ ε` and `ℙ_q(S) ≤ 1 - ε`, then `(q - p) log m ≤ 2 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_log_le_of_setBernoulli_real_mem_Icc [Finite ι]
    (hS : IsUpperSet S)
    (hinv : ∀ i : ι, m ≤ {j | ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S}.ncard)
    {p q : I} (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer(Set.univ, p).real S)
    (hq : setBer(Set.univ, q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log m ≤ 2 * Real.log ((1 - ε) / ε) := by
  have := Fintype.ofFinite ι
  rw [← coe_univ] at hp hq
  exact hS.sub_mul_log_le_of_mul_pivotalSet_le_sum Finset.univ (Nat.cast_nonneg m) hpq
    (fun t _ i _ => by
      simpa only [coe_univ] using mul_setBernoulli_real_pivotalSet_le_sum_of_le_ncard hinv t i)
    hε hp hq

/-- **The Friedgut-Kalai sharp threshold theorem** (van Handel, Corollary 8.25): for an
increasing family invariant under a transitive family of permutations, if `ℙ_p(S) ≥ ε` and
`ℙ_q(S) ≤ 1 - ε`, then `(q - p) log n ≤ 2 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc [Fintype ι]
    (hS : IsUpperSet S)
    (hinv : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S) {p q : I}
    (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer(Set.univ, p).real S)
    (hq : setBer(Set.univ, q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log (Fintype.card ι) ≤ 2 * Real.log ((1 - ε) / ε) :=
  hS.sub_mul_log_le_of_setBernoulli_real_mem_Icc (card_le_ncard_of_transitive hinv) hpq hε hp hq

end Invariant

end ProbabilityTheory
