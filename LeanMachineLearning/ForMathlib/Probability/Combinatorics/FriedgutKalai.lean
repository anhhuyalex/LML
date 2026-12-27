/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MargulisRusso
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogOdds
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.SetBernoulli
import LeanMachineLearning.ForMathlib.Probability.MarkovChain.L1L2Inequality

/-!
# Influences and sharp thresholds on the biased cube

Let `S` be a family of subsets of a finite set of `n` points, `ℙ_p` the law of the random subset
containing each point independently with probability `p`, and `Iᵢ = ℙ_p (i is pivotal)` the
influence of `i`. Talagrand's `L¹`-`L²` inequality gives, with explicit constants independent of
`p`:

* some influence satisfies `ℙ_p(S) (1 - ℙ_p(S)) log n ≤ 4 n Iᵢ`;
* if `S` is invariant under a transitive group of permutations, then
  `ℙ_p(S) (1 - ℙ_p(S)) log n ≤ 4 ∑ Iᵢ`, a logarithmic improvement of the Poincaré inequality;
* if moreover `S` is increasing, the width of its critical window between the levels `ε` and
  `1 - ε` is at most `8 log ((1 - ε) / ε) / log n` (Friedgut and Kalai).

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
* `ProbabilityTheory.setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet`: the inequality for
  invariant families.
* `IsUpperSet.setBernoulli_real_odds_mul_exp_le` and
  `IsUpperSet.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc`: the sharp threshold theorem.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 8.19,
  Theorem 8.24 and Corollary 8.25, and Problem 8.10.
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
`p ∈ (0, 1)`, with `c p` the two-point logarithmic Sobolev constant and `Dᵢ f` the difference of
the two values of `f` along the coordinate `i`,
`Var f ≤ (2 / c p) ∑ p (1 - p) E (Dᵢ f)² / (1 + log (E (Dᵢ f)² / (4 p (1 - p) (E |Dᵢ f|)²)) / 2)`.
-/
theorem variance_pi_bernoulli_le_sum_div_log {κ : Type*} [Fintype κ] [DecidableEq κ] {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (f : (κ → Bool) → ℝ) :
    Var[f; Measure.pi fun _ => Ber(true, false, p)] ≤ 2 / Real.twoPointConstant p * ∑ i,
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

/-- **Talagrand's `L¹`-`L²` inequality for influences** (van Handel, Corollary 8.19): for
`p ∈ (0, 1)`, with `c p` the two-point logarithmic Sobolev constant and `Iᵢ` the influence,
`ℙ(S) (1 - ℙ(S)) ≤ (2 / c p) ∑ p (1 - p) Iᵢ / (1 - log (4 p (1 - p) Iᵢ) / 2)`. -/
theorem setBernoulli_real_mul_one_sub_le_sum_div_log (u : Finset ι) (S : Set (Set ι)) {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) ≤
      2 / Real.twoPointConstant p * ∑ i ∈ u,
        p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i) /
          (1 - Real.log (4 * p * (1 - p) * setBer((u : Set ι), p).real (pivotalSet S i)) / 2) := by
  classical
  set f : (u → Bool) → ℝ := fun q => S.indicator 1 (Subtype.val '' {j | q j = true}) with hf
  have hvar : Var[f; Measure.pi fun _ => Ber(true, false, p)] =
      setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) := by
    have hsq : f ^ 2 = f := by
      funext q
      by_cases hq : Subtype.val '' {j | q j = true} ∈ S <;> simp [hf, hq]
    rw [variance_eq_sub MemLp.of_discrete, hsq, setBernoulli_real_eq_integral_pi u S p]
    simp only [hf]
    ring
  have h := variance_pi_bernoulli_le_sum_div_log hp f
  rw [hvar] at h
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
probability at most `q ≤ 1`, then `Var f ≤ ∑ E (Dᵢ f)² / (1 + log (1 / q) / 2)`. The Poincaré
inequality has no logarithm. -/
theorem variance_pi_bernoulli_le_sum_div_one_add_log {κ : Type*} [Fintype κ] [DecidableEq κ] {p : I}
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (f : (κ → Bool) → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ∀ i, (Measure.pi fun _ : κ => Ber(true, false, p)).real
      {x | f (update x i true) ≠ f (update x i false)} ≤ q) :
    Var[f; Measure.pi fun _ => Ber(true, false, p)] ≤
      (∑ i, ∫ x, |f (update x i true) - f (update x i false)| ^ 2
        ∂Measure.pi fun _ => Ber(true, false, p)) / (1 + Real.log (1 / q) / 2) := by
  set μ : Measure (κ → Bool) := Measure.pi fun _ => Ber(true, false, p)
  have hc := Real.twoPointConstant_pos hp.1 hp.2
  have hpq : 0 < (p : ℝ) * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hlog : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rwa [le_div_iff₀ hq, one_mul])
  refine (variance_pi_bernoulli_le_sum_div_log hp f).trans ?_
  rw [mul_sum, sum_div]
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
  calc 2 / Real.twoPointConstant p *
        (p * (1 - p) * S / (1 + Real.log (S / (4 * p * (1 - p) * T ^ 2)) / 2))
      = 2 * (p * (1 - p) / Real.twoPointConstant p) *
          (S / (1 + Real.log (S / (4 * p * (1 - p) * T ^ 2)) / 2)) := by ring
    _ ≤ 1 * (S / (1 + Real.log (1 / q) / 2)) :=
        mul_le_mul (by linarith) (div_le_div_of_nonneg_left hS (by linarith) (by linarith))
          (div_nonneg hS (by linarith)) zero_le_one
    _ = _ := one_mul _

/-- A small influence has a large logarithm: `n M < log n` forces `log n / 2 ≤ -log M`. -/
private theorem half_log_le_neg_log_of_mul_lt_log {n M : ℝ} (hn : 1 ≤ n) (hM : 0 < M)
    (h : n * M < Real.log n) : Real.log n / 2 ≤ -Real.log M := by
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log n := (mul_pos hn0 hM).trans h
  have h1 : Real.log M ≤ Real.log (Real.log n) - Real.log n := by
    rw [← Real.log_div hlog.ne' hn0.ne']
    refine Real.log_le_log hM ?_
    rw [le_div_iff₀ hn0, mul_comm]
    exact h.le
  have h2 : Real.log (Real.log n) ≤ Real.log n / 2 := by
    have h3 := Real.log_le_sub_one_of_pos (half_pos hlog)
    rw [Real.log_div hlog.ne' two_ne_zero] at h3
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
  linarith

/-- The summands of the `L¹`-`L²` inequality increase with the influence. -/
private theorem mul_div_one_sub_log_le {c J M : ℝ} (hc : 0 ≤ c) (hc4 : 4 * c ≤ 1) (hJ : 0 ≤ J)
    (hJM : J ≤ M) (hM : M ≤ 1) :
    c * J / (1 - Real.log (4 * c * J) / 2) ≤ c * M / (1 - Real.log M / 2) := by
  have hM0 : 0 ≤ M := hJ.trans hJM
  have hD : 0 < 1 - Real.log M / 2 := by linarith [Real.log_nonpos hM0 hM]
  rcases (mul_nonneg hc hJ).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]
    exact div_nonneg (mul_nonneg hc hM0) hD.le
  have h4 : 0 < 4 * c * J := by linear_combination 4 * h0
  have hle : Real.log (4 * c * J) ≤ Real.log M :=
    Real.log_le_log h4 ((mul_le_of_le_one_left hJ hc4).trans hJM)
  exact div_le_div₀ (mul_nonneg hc hM0) (mul_le_mul_of_nonneg_left hJM hc) hD (by linarith)

/-- **Some point has a large influence** (van Handel, Problem 8.10; Bourgain, Kahn, Kalai,
Katznelson and Linial): for every family `S` and every `p`,
`ℙ(S) (1 - ℙ(S)) log n ≤ 4 n ℙ(i is pivotal)` for some `i`. -/
theorem exists_setBernoulli_real_mul_log_card_le {u : Finset ι} (hu : u.Nonempty)
    (S : Set (Set ι)) (p : I) :
    ∃ i ∈ u, setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) *
      Real.log #u ≤ 4 * #u * setBer((u : Set ι), p).real (pivotalSet S i) := by
  obtain ⟨i, hi, hmax⟩ :=
    u.exists_max_image (fun i => setBer((u : Set ι), p).real (pivotalSet S i)) hu
  refine ⟨i, hi, ?_⟩
  set M := setBer((u : Set ι), p).real (pivotalSet S i) with hM
  set V := setBer((u : Set ι), p).real S * (1 - setBer((u : Set ι), p).real S) with hV
  set n : ℝ := (#u : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.2 hu.card_pos
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hRHS : 0 ≤ 4 * n * M := mul_nonneg (mul_nonneg zero_le_four (by linarith)) hM0
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  by_cases hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1
  swap
  · rw [hV, setBernoulli_real_mul_one_sub_eq_zero _ S hp, zero_mul]
    exact hRHS
  have hV0 : 0 ≤ V := mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
  have hV4 : V ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * setBer((u : Set ι), p).real S - 1)]
  rcases le_or_gt (Real.log n) (n * M) with h | h
  · exact (mul_le_mul_of_nonneg_right hV4 hlog).trans (by linarith)
  rcases hM0.eq_or_lt with hM0' | hMpos
  · have hz (j : ι) (hj : j ∈ u) : setBer((u : Set ι), p).real (pivotalSet S j) = 0 :=
      le_antisymm ((hmax j hj).trans_eq hM0'.symm) measureReal_nonneg
    have hP := setBernoulli_real_mul_one_sub_le_sum_pivotalSet u S p
    rw [sum_eq_zero hz, mul_zero] at hP
    exact (mul_nonpos_of_nonpos_of_nonneg hP hlog).trans hRHS
  have hpq : 0 < (p : ℝ) * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have h4pq : 4 * ((p : ℝ) * (1 - p)) ≤ 1 := by nlinarith [sq_nonneg (2 * (p : ℝ) - 1)]
  have hc := Real.twoPointConstant_pos hp.1 hp.2
  have hlogM := half_log_le_neg_log_of_mul_lt_log hn1 hMpos h
  set D := 1 - Real.log M / 2 with hD
  have hD0 : 0 < D := by linarith
  have hsum := (setBernoulli_real_mul_one_sub_le_sum_div_log u S hp).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => p * (1 - p) * M / D) fun j hj => by
      have h := mul_div_one_sub_log_le hpq.le h4pq measureReal_nonneg (hmax j hj)
        measureReal_le_one
      simpa only [← mul_assoc] using h) (div_nonneg zero_le_two hc.le))
  rw [sum_const, nsmul_eq_mul, ← hV, ← hn] at hsum
  have hratio := mul_one_sub_div_twoPointConstant_le hp.1 hp.2
  have hVD : V * D ≤ 2 * (p * (1 - p) / Real.twoPointConstant p) * (n * M) := by
    refine (mul_le_mul_of_nonneg_right hsum hD0.le).trans_eq ?_
    field_simp
  have hVD' : V * D ≤ n * M := by
    refine hVD.trans ?_
    have := mul_le_mul_of_nonneg_right hratio (mul_nonneg (by linarith : 0 ≤ n) hM0)
    linarith
  have := mul_le_mul_of_nonneg_left (show Real.log n / 4 ≤ D by linarith) hV0
  linarith

section Invariant

variable [Fintype ι] {S : Set (Set ι)}

/-- **Invariant families** (van Handel, Theorem 8.24): if `S` is invariant under a transitive
family of permutations, then `ℙ(S) (1 - ℙ(S)) log n ≤ 4 ∑ ℙ(i is pivotal)`. -/
theorem setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet
    (hS : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S) (p : I) :
    setBer(Set.univ, p).real S * (1 - setBer(Set.univ, p).real S) *
      Real.log (Fintype.card ι) ≤
        4 * ∑ i, setBer(Set.univ, p).real (pivotalSet S i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  have heq (i j : ι) : setBer(Set.univ, p).real (pivotalSet S j) =
      setBer(Set.univ, p).real (pivotalSet S i) := by
    obtain ⟨e, he, heS⟩ := hS i j
    have hmap := map_image_setBernoulli e.injective Set.univ p
    rw [image_univ_of_surjective e.surjective] at hmap
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply Measurable.of_discrete (Set.toFinite _).measurableSet]
    congr 1
    ext s
    have h1 : insert j (e '' s) = e '' insert i s := by rw [image_insert_eq, he]
    have h0 : e '' s \ {j} = e '' (s \ {i}) := by
      rw [image_sdiff e.injective, image_singleton, he]
    simp only [Set.mem_preimage, mem_pivotalSet, h1, h0, heS]
  obtain ⟨i, -, hi⟩ := exists_setBernoulli_real_mul_log_card_le
    (univ_nonempty (α := ι)) S p
  rw [coe_univ, card_univ] at hi
  refine hi.trans_eq ?_
  rw [sum_congr rfl fun j _ => heq i j, sum_const, card_univ]
  rw [nsmul_eq_mul, mul_assoc]

/-- Along the parameter, the log-odds of an invariant increasing family grow at least at rate
`log n / 4`. -/
private theorem monotoneOn_setBernoulli_log_odds_sub (hS : IsUpperSet S)
    (hinv : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S)
    (huS : Set.univ ∈ S) (h0 : ∅ ∉ S) :
    MonotoneOn (fun t =>
      Real.log (setBer(Set.univ, projIcc 0 1 zero_le_one t).real S) -
        Real.log (1 - setBer(Set.univ, projIcc 0 1 zero_le_one t).real S) -
        Real.log (Fintype.card ι) / 4 * t) (Ioo 0 1) := by
  have hu : ((Finset.univ : Finset ι) : Set ι) = Set.univ := coe_univ
  have hIcc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine monotoneOn_log_sub_log_one_sub_sub (convex_Ioo 0 1)
    (g' := fun t => ∑ i, setBer(Set.univ, projIcc 0 1 zero_le_one t).real (pivotalSet S i))
    (h' := fun _ => Real.log (Fintype.card ι) / 4)
    (fun t ht => ?_) (fun t _ => ?_) (fun t ht => ?_) fun t ht => ?_
  · have h := (hS.hasDerivWithinAt_setBernoulli_real Finset.univ ⟨t, hIcc ht⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [hu] at h
    simpa only [projIcc_of_mem _ (hIcc ht)] using h
  · simpa using (hasDerivAt_id t).const_mul (Real.log (Fintype.card ι) / 4)
  · have h := setBernoulli_real_mem_Ioo (u := Finset.univ) (hu.symm ▸ huS) h0
      (p := ⟨t, hIcc ht⟩) ht
    rw [hu] at h
    simpa only [projIcc_of_mem _ (hIcc ht)] using h
  · have h := setBernoulli_real_mul_one_sub_mul_log_le_sum_pivotalSet hinv ⟨t, hIcc ht⟩
    simp only [projIcc_of_mem _ (hIcc ht)]
    linear_combination h / 4

/-- **The sharp threshold theorem**, odds form: for an increasing family invariant under a
transitive family of permutations, the odds grow at least like `exp ((q - p) log n / 4)`. -/
theorem _root_.IsUpperSet.setBernoulli_real_odds_mul_exp_le (hS : IsUpperSet S)
    (hinv : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S) {p q : I}
    (hpq : p ≤ q) :
    setBer(Set.univ, p).real S * (1 - setBer(Set.univ, q).real S) *
        Real.exp ((q - p) * Real.log (Fintype.card ι) / 4) ≤
      setBer(Set.univ, q).real S * (1 - setBer(Set.univ, p).real S) := by
  have hu : ((Finset.univ : Finset ι) : Set ι) = Set.univ := coe_univ
  have hab : setBer(Set.univ, p).real S ≤ setBer(Set.univ, q).real S := by
    have h := hS.monotone_setBernoulli_real Finset.univ hpq
    simpa only [hu] using h
  -- If `p ∈ {0, 1}`, the probability is `0` or `1`.
  have hIoo (r : I) (hr : setBer(Set.univ, r).real S ∈ Ioo (0 : ℝ) 1) :
      (r : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    by_contra h
    exact (mul_pos hr.1 (sub_pos.2 hr.2)).ne'
      (setBernoulli_real_mul_one_sub_eq_zero Set.univ S h)
  rcases (measureReal_nonneg : 0 ≤ setBer(Set.univ, p).real S).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
    exact mul_nonneg measureReal_nonneg (by norm_num)
  rcases (measureReal_le_one : setBer(Set.univ, q).real S ≤ 1).eq_or_lt with hb | hb
  · rw [hb, sub_self, mul_zero]
    rw [zero_mul, one_mul]
    exact sub_nonneg.2 measureReal_le_one
  have hPp : setBer(Set.univ, p).real S ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans_lt hb⟩
  have hPq : setBer(Set.univ, q).real S ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hab, hb⟩
  have huS : Set.univ ∈ S := by
    by_contra h
    have h' := setBernoulli_real_eq_zero hS (hu.symm ▸ h) p
    rw [hu] at h'
    exact ha.ne' h'
  have h0 : ∅ ∉ S := fun h => by
    have : S = Set.univ := eq_univ_of_forall fun s => hS (Set.empty_subset s) h
    exact hPp.2.ne (by rw [this, probReal_univ])
  have h := monotoneOn_setBernoulli_log_odds_sub hS hinv huS h0 (hIoo p hPp) (hIoo q hPq) hpq
  simp only [projIcc_val] at h
  set a := setBer(Set.univ, p).real S
  set b := setBer(Set.univ, q).real S
  have ha1 : 0 < 1 - a := sub_pos.2 hPp.2
  have hb1 : 0 < 1 - b := sub_pos.2 hPq.2
  refine (Real.log_le_log_iff (mul_pos (mul_pos hPp.1 hb1) (Real.exp_pos _))
    (mul_pos hPq.1 ha1)).1 ?_
  rw [Real.log_mul (mul_pos hPp.1 hb1).ne' (Real.exp_pos _).ne', Real.log_mul hPp.1.ne' hb1.ne',
    Real.log_exp, Real.log_mul hPq.1.ne' ha1.ne']
  linear_combination h

/-- **The Friedgut-Kalai sharp threshold theorem** (van Handel, Corollary 8.25): for an
increasing family invariant under a transitive family of permutations, if `ℙ_p(S) ≥ ε` and
`ℙ_q(S) ≤ 1 - ε`, then `(q - p) log n ≤ 8 log ((1 - ε) / ε)`. -/
theorem _root_.IsUpperSet.sub_mul_log_card_le_of_setBernoulli_real_mem_Icc (hS : IsUpperSet S)
    (hinv : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ s, e '' s ∈ S ↔ s ∈ S) {p q : I}
    (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ setBer(Set.univ, p).real S)
    (hq : setBer(Set.univ, q).real S ≤ 1 - ε) :
    ((q : ℝ) - p) * Real.log (Fintype.card ι) ≤ 8 * Real.log ((1 - ε) / ε) := by
  have h := hS.setBernoulli_real_odds_mul_exp_le hinv hpq
  set a := setBer(Set.univ, p).real S
  set b := setBer(Set.univ, q).real S
  set E := Real.exp ((q - p) * Real.log (Fintype.card ι) / 4) with hE
  have ha1 : a ≤ 1 := measureReal_le_one
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hmono : a ≤ b := by
    have h := hS.monotone_setBernoulli_real Finset.univ hpq
    simpa only [coe_univ] using h
  have hε1 : 0 < 1 - ε := hε.trans_le (hp.trans (hmono.trans hq))
  have h1 : ε * ε * E ≤ (1 - ε) * (1 - ε) :=
    calc ε * ε * E ≤ a * (1 - b) * E := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hp (by linarith) hε.le (hε.le.trans hp)
      _ ≤ b * (1 - a) := h
      _ ≤ (1 - ε) * (1 - ε) := mul_le_mul hq (by linarith) (sub_nonneg.2 ha1) (hb0.trans hq)
  have h2 : E ≤ ((1 - ε) / ε) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hε 2)]
    linear_combination h1
  have h3 := Real.log_le_log (Real.exp_pos _) (hE ▸ h2)
  rw [Real.log_exp, Real.log_pow] at h3
  push_cast at h3
  linarith

end Invariant

end ProbabilityTheory
