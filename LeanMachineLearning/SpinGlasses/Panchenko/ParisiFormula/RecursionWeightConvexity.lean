/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExpWeight
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpTangent
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature

/-!
# The Parisi recursion is convex in the weights and in the starting point

Let `f` be a convex Lipschitz function. The value of the Parisi recursion that starts from `f` is a
convex function of the pair of the weights and of the starting point. The weights are any numbers in
`[0, 1]`; they need not be monotone.

The proof uses the tangent `SpinGlasses.tangent_sub_le_parisiRecursion` at the convex combination of
the two pairs. In the convex combination of the two inequalities the linear terms cancel. What is
left is an error of the order `∑ p, δ p ^ 4`. If every level is divided into two levels with half of
the variance, the recursions do not change and the error is halved. So the error is `0`.

For the Sherrington-Kirkpatrick model the convexity is due to Auffinger and Chen, who use a
stochastic control problem in continuous time. Here no stochastic calculus is needed.

## Main results

* `SpinGlasses.abs_parisiRecursion_sub_weight_le`: the recursion is Lipschitz in the weights.
* `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_convexOn`: a bound of the second derivatives in
  the recursion of a convex function.
* `SpinGlasses.convexOn_parisiRecursion_weight`: the convexity.

## References

* A. Auffinger, W.-K. Chen, *The Parisi formula has a unique minimizer*, 2015.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {K : ℝ≥0} {D D₂ L a b : ℝ}

/-- **The recursion is Lipschitz in the weights:** for a function with the Lipschitz constant `K`
and nonnegative weights, `|U_ζ(x) - U_ζ'(x)| ≤ K² / 2 * ∑ p, δ p ^ 2 * |ζ p - ζ' p|`. -/
theorem abs_parisiRecursion_sub_weight_le (hf : LipschitzWith K f) :
    ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) → (∀ p < r, 0 ≤ ζ' p) → ∀ x,
      |parisiRecursion f r ζ δ x - parisiRecursion f r ζ' δ x| ≤
        K ^ 2 / 2 * ∑ p ∈ Finset.range r, δ p ^ 2 * |ζ p - ζ' p|
  | 0, _, _, _, _, _, _ => by simp [parisiRecursion_zero]
  | r + 1, ζ, ζ', δ, h, h', x => by
    have hU := lipschitzWith_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU' := lipschitzWith_parisiRecursion hf r (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have h1 := abs_logMeanExp_sub_le (t := ζ 0) (fun _ => hU.integrable_comp_add_mul_gaussianReal x
      (δ 0)) (hU.integrable_exp_mul_gaussianReal (ζ 0) x (δ 0))
      (fun _ => hU'.integrable_comp_add_mul_gaussianReal x (δ 0))
      (hU'.integrable_exp_mul_gaussianReal (ζ 0) x (δ 0)) (ae_of_all _ fun y =>
        abs_parisiRecursion_sub_weight_le hf (fun p => δ (p + 1))
          (fun p hp => h _ (Nat.succ_lt_succ hp)) (fun p hp => h' _ (Nat.succ_lt_succ hp))
          (x + δ 0 * y))
    have h2 := hU'.abs_logMeanExp_sub_weight_le (δ 0) x (h 0 r.succ_pos) (h' 0 r.succ_pos)
    rw [parisiRecursion_succ, parisiRecursion_succ, Finset.sum_range_succ']
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring

/-- **The second derivatives in the recursion of a convex function** with `|f'| ≤ D` and
`|f''| ≤ D₂` are at most `D₂ + D²`, for all weights in `[0, 1]`. -/
theorem abs_deriv_deriv_parisiRecursion_le_of_convexOn (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f) (r : ℕ) (ζ δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ D₂ + D ^ 2 := by
  have h0 (x : ℝ) : 0 ≤ deriv (deriv f) x :=
    (monotoneOn_univ.1 (hc.monotoneOn_deriv fun y _ => hf y)).deriv_nonneg
  have h1 (x : ℝ) : deriv (deriv f) x + deriv f x ^ 2 ≤ D₂ + D ^ 2 :=
    (le_abs_self _).trans (abs_deriv_deriv_add_sq_deriv_le hD hD₂ x)
  have hK : 0 ≤ D₂ + D ^ 2 := (add_nonneg (h0 0) (sq_nonneg _)).trans (h1 0)
  exact abs_deriv_deriv_parisiRecursion_le hf hD hf' hD₂ (fun x => by linarith [h0 x]) h1 δ hζ x

/-- Convexity up to the error of the tangent inequality, for positive weights. -/
private theorem parisiRecursion_combination_le_add_sum (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ) (h : ∀ p < r, ζ p ∈ Ioc (0 : ℝ) 1)
    (h' : ∀ p < r, ζ' p ∈ Ioc (0 : ℝ) 1) (x x' : ℝ) :
    parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ (a * x + b * x') ≤
      a * parisiRecursion f r ζ δ x + b * parisiRecursion f r ζ' δ x' +
        ∑ p ∈ Finset.range r, (a / (2 * ζ p) + b / (2 * ζ' p)) * (δ p ^ 4 * L ^ 2) := by
  have hz (p : ℕ) (hp : p < r) : a * ζ p + b * ζ' p ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) (Ioc_subset_Icc_self (h p hp)) (Ioc_subset_Icc_self (h' p hp)) ha hb hab
  have h1 := tangent_sub_le_parisiRecursion hf hD hf' hD₂ hc hL δ (fun p hp => (h p hp).1) hz x
    (a * x + b * x')
  have h2 := tangent_sub_le_parisiRecursion hf hD hf' hD₂ hc hL δ (fun p hp => (h' p hp).1) hz x'
    (a * x + b * x')
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  set U := parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ with hU
  set G := fun p => parisiDerivSecondMoment f r (fun p => a * ζ p + b * ζ' p) δ p (a * x + b * x')
  have hcancel : a * ∑ p ∈ Finset.range r, (ζ p - (a * ζ p + b * ζ' p)) / 2 * δ p ^ 2 * G p +
      b * ∑ p ∈ Finset.range r, (ζ' p - (a * ζ p + b * ζ' p)) / 2 * δ p ^ 2 * G p = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    linear_combination (-(a * ζ p + b * ζ' p) / 2 * δ p ^ 2 * G p) * hab
  have hE : a * ∑ p ∈ Finset.range r, (a * ζ p + b * ζ' p) ^ 2 / (2 * ζ p) * (δ p ^ 4 * L ^ 2) +
      b * ∑ p ∈ Finset.range r, (a * ζ p + b * ζ' p) ^ 2 / (2 * ζ' p) * (δ p ^ 4 * L ^ 2) ≤
        ∑ p ∈ Finset.range r, (a / (2 * ζ p) + b / (2 * ζ' p)) * (δ p ^ 4 * L ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp := Finset.mem_range.1 hp
    have h4 : (a * ζ p + b * ζ' p) ^ 2 ≤ 1 := pow_le_one₀ (hz p hp).1 (hz p hp).2
    have h5 : 0 ≤ (a / (2 * ζ p) + b / (2 * ζ' p)) * (δ p ^ 4 * L ^ 2) := by
      have := (h p hp).1; have := (h' p hp).1
      positivity
    refine (le_of_eq ?_).trans (mul_le_of_le_one_left h5 h4)
    ring
  have hlin : a * (U (a * x + b * x') + deriv U (a * x + b * x') * (x - (a * x + b * x'))) +
      b * (U (a * x + b * x') + deriv U (a * x + b * x') * (x' - (a * x + b * x'))) =
        U (a * x + b * x') := by
    linear_combination (U (a * x + b * x') - deriv U (a * x + b * x') * (a * x + b * x')) * hab
  linarith

/-- The error is halved if all the levels are divided into two halves. So it can be made small by
`n` divisions. -/
private theorem parisiRecursion_combination_le_add_div_two_pow (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x x' : ℝ) (n : ℕ) : ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ),
      (∀ p < r, ζ p ∈ Ioc (0 : ℝ) 1) → (∀ p < r, ζ' p ∈ Ioc (0 : ℝ) 1) →
      parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ (a * x + b * x') ≤
        a * parisiRecursion f r ζ δ x + b * parisiRecursion f r ζ' δ x' +
          (∑ p ∈ Finset.range r, (a / (2 * ζ p) + b / (2 * ζ' p)) *
            (δ p ^ 4 * (D₂ + D ^ 2) ^ 2)) / 2 ^ n := by
  induction n with
  | zero =>
    intro r ζ ζ' δ h h'
    rw [pow_zero, div_one]
    exact parisiRecursion_combination_le_add_sum hf hD hf' hD₂ hc
      (abs_deriv_deriv_parisiRecursion_le_of_convexOn hf hD hf' hD₂ hc) ha hb hab δ h h' x x'
  | succ n ih =>
    intro r ζ ζ' δ h h'
    have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
    have hsub (ξ : ℕ → ℝ) : parisiRecursion f (2 * r) (fun P => ξ (P / 2))
        (fun P => δ (P / 2) / √2) = parisiRecursion f r ξ δ :=
      parisiRecursion_eq_of_subdivision hf.continuous.measurable hO
        (fun p _ => ⟨by simp, congrArg ξ (by omega)⟩) fun p _ => by
          rw [show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega, div_pow,
            Real.sq_sqrt zero_le_two, add_halves]
    have h1 := ih (r := 2 * r) (ζ := fun P => ζ (P / 2)) (ζ' := fun P => ζ' (P / 2))
      (fun P => δ (P / 2) / √2) (fun P hP => h _ (by omega)) fun P hP => h' _ (by omega)
    rw [hsub fun p => a * ζ p + b * ζ' p, hsub, hsub] at h1
    have hpair (F : ℕ → ℝ) (r : ℕ) : ∑ P ∈ Finset.range (2 * r), F (P / 2) =
        2 * ∑ p ∈ Finset.range r, F p := by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ihr, show 2 * r / 2 = r by omega,
          show (2 * r + 1) / 2 = r by omega]
        ring
    have h4 : √(2 : ℝ) ^ 4 = 4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
      norm_num
    rw [hpair fun p => (a / (2 * ζ p) + b / (2 * ζ' p)) *
      ((δ p / √2) ^ 4 * (D₂ + D ^ 2) ^ 2)] at h1
    simp only [div_pow, h4] at h1
    refine h1.trans_eq (congrArg _ ?_)
    rw [pow_succ, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- Convexity for a function with two bounded derivatives. The weights may vanish. -/
private theorem parisiRecursion_combination_le_of_differentiable (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : ConvexOn ℝ univ f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ) (h : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1)
    (h' : ∀ p < r, ζ' p ∈ Icc (0 : ℝ) 1) (x x' : ℝ) :
    parisiRecursion f r (fun p => a * ζ p + b * ζ' p) δ (a * x + b * x') ≤
      a * parisiRecursion f r ζ δ x + b * parisiRecursion f r ζ' δ x' := by
  have hK := hf.lipschitzWith_of_abs_deriv_le hD
  have hmem {ξ : ℕ → ℝ} (hξ : ∀ p < r, ξ p ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
      ∀ p < r, (1 - ε) * ξ p + ε ∈ Ioc (0 : ℝ) 1 := fun p hp =>
    ⟨by linarith [mul_nonneg (sub_nonneg.2 hε.2) (hξ p hp).1, hε.1],
      by linarith [mul_le_of_le_one_right (sub_nonneg.2 hε.2) (hξ p hp).2]⟩
  have hlim {ξ : ℕ → ℝ} (hξ : ∀ p < r, ξ p ∈ Icc (0 : ℝ) 1) (y : ℝ) :
      Tendsto (fun ε => parisiRecursion f r (fun p => (1 - ε) * ξ p + ε) δ y) (𝓝[>] 0)
        (𝓝 (parisiRecursion f r ξ δ y)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 from Ioc_mem_nhdsGT one_pos).mono fun ε hε =>
        abs_parisiRecursion_sub_weight_le hK δ (fun p hp => (hmem hξ hε p hp).1.le)
          (fun p hp => (hξ p hp).1) y) (tendsto_nhdsWithin_of_tendsto_nhds ?_))
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hz (p : ℕ) (hp : p < r) : a * ζ p + b * ζ' p ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) (h p hp) (h' p hp) ha hb hab
  refine le_of_tendsto_of_tendsto (hlim hz _) (((hlim h x).const_mul a).add
    ((hlim h' x').const_mul b)) ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 from
      Ioc_mem_nhdsGT one_pos).mono fun ε hε => ?_)
  have hn := fun n => parisiRecursion_combination_le_add_div_two_pow hf hD hf' hD₂ hc ha hb hab
    x x' n δ (hmem h hε) (hmem h' hε)
  have h0 := ge_of_tendsto' (tendsto_const_nhds.add ((tendsto_const_nhds (x := ∑ p ∈
    Finset.range r, (a / (2 * ((1 - ε) * ζ p + ε)) + b / (2 * ((1 - ε) * ζ' p + ε))) *
      (δ p ^ 4 * (D₂ + D ^ 2) ^ 2))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))) hn
  rw [add_zero] at h0
  refine (le_of_eq ?_).trans h0
  refine congrArg (parisiRecursion f r · δ _) (funext fun p => ?_)
  linear_combination -ε * hab

/-- **The Parisi recursion is convex in the weights and in the starting point together,** if the
terminal function is convex and Lipschitz. The weights are in `[0, 1]`. They need not be monotone,
and the standard deviations `δ` of the levels are fixed. -/
theorem convexOn_parisiRecursion_weight (hf : LipschitzWith K f) (hc : ConvexOn ℝ univ f) (r : ℕ)
    (δ : ℕ → ℝ) : ConvexOn ℝ {z : (ℕ → ℝ) × ℝ | ∀ p < r, z.1 p ∈ Icc (0 : ℝ) 1}
      fun z => parisiRecursion f r z.1 δ z.2 := by
  refine ⟨fun z hz w hw a b ha hb hab p hp => convex_Icc (0 : ℝ) 1 (hz p hp) (hw p hp) ha hb hab,
    fun z hz w hw a b ha hb hab => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨g, hg, hgK, hgf, ⟨D₂, hD₂⟩, hgc⟩ :=
    hf.exists_contDiff_convexOn_abs_sub_le hc (half_pos hε)
  have hg' : ContDiff ℝ 1 (deriv g) := (contDiff_infty_iff_deriv.1 hg).2.of_le (by simp)
  have h1 := parisiRecursion_combination_le_of_differentiable (hg.differentiable (by simp))
    (fun x => norm_deriv_le_of_lipschitz hgK) (hg'.differentiable one_ne_zero)
    (fun x => norm_deriv_le_of_lipschitz hD₂) hgc ha hb hab δ hz hw z.2 w.2
  have h2 (ζ : ℕ → ℝ) (x : ℝ) := abs_le.1 (abs_parisiRecursion_sub_le hgK.continuous.measurable
    hgK.isBigO_one_add_abs hf.continuous.measurable hf.isBigO_one_add_abs hgf r ζ δ x)
  have h3 := (h2 (a • z + b • w).1 (a • z + b • w).2).1
  have h4 := add_le_add (mul_le_mul_of_nonneg_left (h2 z.1 z.2).2 ha)
    (mul_le_mul_of_nonneg_left (h2 w.1 w.2).2 hb)
  have h5 : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  change parisiRecursion g r (a • z + b • w).1 δ (a • z + b • w).2 ≤ _ at h1
  simp only [smul_eq_mul]
  linarith

end SpinGlasses
