/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpTangent
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

/-!
# The tangent of the two path functionals at a constant path

For a convex function `f` the value `V(q)` of the recursion is a convex function of the distribution
function of the path `q`. This file gives the inequality of the tangent at a constant path `c`:
`V(q) ≥ V(c) - ½ ∫ (∫ g over [c, q(u)]) du`,
where `g` is the second moment of the derivative along the recursion of the constant path. The
function `log cosh` is convex, so the field functional `ℓ` satisfies the same inequality.

## Main definitions

* `SpinGlasses.fieldSecondMoment r t`: the function `g` for the field functional at the constant
  field path `r`. It does not depend on the total variance.

## Main results

* `SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_convexOn`: a bound of the second derivatives in
  the recursion of a convex function.
* `SpinGlasses.IsStepPath.stepPathRecursion_const_sub_le`: the tangent of `V` at a constant path.
* `SpinGlasses.IsStepPath.isingFieldFunctional_const_sub_le`: the tangent of `ℓ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L T c r t : ℝ} {k : ℕ} {ζ q h : ℕ → ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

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

/-- Summation by parts for weights from `ζ 0 = 0` to `ζ k = 1`. -/
private theorem sum_mul_sub_eq (ζ G : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ Finset.range k, ζ p * (G (p + 1) - G p) =
      ζ k * G k - ζ 0 * G 0 - ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * G (p + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **The tangent of `V` at a constant path:** for a convex function `f`, the value of a path `q` is
at least the value of the constant path `c` minus half of the mean of `∫ g` over `[c, q(u)]`, where
`g` is the second moment of the derivative along the recursion of the constant path. -/
theorem IsStepPath.stepPathRecursion_const_sub_le (hq : IsStepPath k ζ q)
    (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hconv : ConvexOn ℝ univ f) (hqT : q k ≤ T)
    (hc : c ∈ Icc 0 T) :
    stepPathRecursion f T 1 (fun p => p) κ[c] -
        (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
          ∫ t in c..q (p + 1), oneJumpSecondMoment f T c t) / 2 ≤
      stepPathRecursion f T k ζ q := by
  have hL := abs_deriv_deriv_parisiRecursion_le_of_convexOn hf hD hf' hD₂ hconv
  have hτ (p : ℕ) (hp : p < k + 1) : Function.update q (k + 1) T p = q p :=
    Function.update_of_ne hp.ne _ _
  have hT : Function.update q (k + 1) T (k + 1) = T := Function.update_self _ _ _
  have h := oneJump_tangent_le_parisiRecursion hf hD hf' hD₂ hconv hL (N := k) (c := c)
    (τ := Function.update q (k + 1) T) (ζ := ζ)
    (fun p hp => by
      rw [hτ p hp]
      exact sub_nonneg.1 (hq.increment_nonneg hqT hp))
    ((hτ 0 k.succ_pos).trans hq.value_zero) (by rwa [hT])
    (by rw [hq.weight_zero]; simp)
    fun p hp => ⟨hq.weight_zero ▸ hq.strictMonoOn_weight (mem_Iic.2 k.zero_le) (mem_Iic.2 hp)
      p.succ_pos, hq.weight_le_one hp⟩
  rw [hT] at h
  have hmem (p : ℕ) (hp : p < k + 1) : q p ∈ Icc 0 T := by
    have hp := Nat.lt_succ_iff.1 hp
    exact ⟨hq.value_nonneg hp, (hq.monotoneOn_value hp self_mem_Iic hp).trans hqT⟩
  have hi {v : ℝ} (hv : v ∈ Icc 0 T) :=
    intervalIntegrable_oneJumpSecondMoment hf hD hf' hD₂ hL hc hc hv
  have hsum : ∑ p ∈ Finset.range (k + 1), ζ p * (∫ t in Function.update q (k + 1) T p..
      Function.update q (k + 1) T (p + 1), oneJumpSecondMoment f T c t) =
      (∫ t in c..T, oneJumpSecondMoment f T c t) - ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
        ∫ t in c..q (p + 1), oneJumpSecondMoment f T c t := by
    have h1 := sum_mul_sub_eq ζ (fun p => ∫ t in c..q p, oneJumpSecondMoment f T c t) k
    rw [hq.weight_zero, hq.weight_last, zero_mul, sub_zero, one_mul] at h1
    rw [Finset.sum_range_succ, hT, hτ k k.lt_succ_self, hq.weight_last, one_mul,
      ← intervalIntegral.integral_interval_sub_left (hi ⟨hc.1.trans hc.2, le_rfl⟩)
        (hi (hmem k k.lt_succ_self)), Finset.sum_congr rfl fun p hp => by
          have hp := Finset.mem_range.1 hp
          rw [hτ p (by omega), hτ (p + 1) (by omega),
            ← intervalIntegral.integral_interval_sub_left (hi (hmem (p + 1) (by omega)))
              (hi (hmem p (by omega)))], h1]
    ring
  have e1 : stepPathRecursion f T 1 (fun p => p) κ[c] =
      parisiRecursion f 2 (fun p => if p < 1 then 0 else 1)
        (fun p => √(if p = 0 then c else T - c)) 0 := by
    rw [stepPathRecursion_def]
    refine congrFun (parisiRecursion_congr f (fun p hp => ?_) fun p hp => ?_) 0 <;>
      interval_cases p <;> simp
  have e2 : stepPathRecursion f T k ζ q = parisiRecursion f (k + 1) ζ
      (fun p => √(Function.update q (k + 1) T (p + 1) - Function.update q (k + 1) T p)) 0 := by
    rw [stepPathRecursion_def]
    exact congrFun (parisiRecursion_congr f (fun _ _ => rfl) fun p hp => by rw [hτ p hp]) 0
  rw [hsum] at h
  rw [e1, e2]
  linarith

/-! ### The field functional -/

/-- **The second moment for the field functional** at the constant field path `r`: the second moment
of the derivative at the time `t` along the recursion that starts from `log cosh` and has the weight
`0` before the time `r` and `1` after it. The total variance is `max r t`, and every larger total
variance gives the same number. -/
noncomputable def fieldSecondMoment (r t : ℝ) : ℝ :=
  oneJumpSecondMoment (fun x => Real.log (Real.cosh x)) (max r t) r t

theorem fieldSecondMoment_def (r t : ℝ) : fieldSecondMoment r t =
    oneJumpSecondMoment (fun x => Real.log (Real.cosh x)) (max r t) r t := rfl

/-- The last level has the weight `1`, so it only adds a constant to `log cosh`. -/
private theorem parisiDerivSecondMoment_log_cosh_sub (a : ℝ) {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (h : ζ 2 = 1) {p : ℕ} (hp : p ≤ 2) :
    parisiDerivSecondMoment (fun x => Real.log (Real.cosh x) - a) 3 ζ δ p =
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) 2 ζ δ p := by
  have hL := Real.lipschitzWith_log_cosh
  have e : parisiRecursion (fun x => Real.log (Real.cosh x) - a) 1 (fun q => ζ (2 + q))
      (fun q => δ (2 + q)) = fun x => Real.log (Real.cosh x) + (δ 2 ^ 2 / 2 - a) := by
    funext x
    have h1 := logMeanExp_add_const (t := 1) (c := -a)
      (fun _ => hL.integrable_comp_add_mul_gaussianReal x (δ 2))
      (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 x (δ 2))
    rw [logMeanExp_log_cosh_gaussianReal] at h1
    simp only [parisiRecursion_succ, parisiRecursion_zero, add_zero, h, sub_eq_add_neg, h1]
    ring
  rw [show 3 = 2 + 1 from rfl, parisiDerivSecondMoment_add_levels _ hp, e,
    parisiDerivSecondMoment_add_const hL.continuous.measurable hL.isBigO_one_add_abs]

/-- **The total variance has no effect** on the second moment for the field functional, and the
constant in the terminal function has no effect either. -/
theorem oneJumpSecondMoment_log_cosh_sub (T r t a : ℝ) :
    oneJumpSecondMoment (fun x => Real.log (Real.cosh x) - a) T r t = fieldSecondMoment r t := by
  have key (δ : ℕ → ℝ) (ζ : ℕ → ℝ) (h : ζ 2 = 1) (p : ℕ) (hp : p ≤ 2) :
      parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) 3 ζ δ p =
        parisiDerivSecondMoment (fun x => Real.log (Real.cosh x)) 2 ζ δ p := by
    simpa only [sub_zero] using parisiDerivSecondMoment_log_cosh_sub 0 δ h hp
  rw [fieldSecondMoment_def]
  rcases lt_or_ge t r with h | h
  · rw [oneJumpSecondMoment_of_lt _ _ h, oneJumpSecondMoment_of_lt _ _ h,
      parisiDerivSecondMoment_log_cosh_sub a _ (by simp) one_le_two, key _ _ (by simp) 1 one_le_two]
    refine congrFun (parisiDerivSecondMoment_congr _ one_le_two (fun _ _ => rfl) fun q hq => ?_) 0
    interval_cases q <;> simp
  · rw [oneJumpSecondMoment_of_le _ _ h, oneJumpSecondMoment_of_le _ _ h,
      parisiDerivSecondMoment_log_cosh_sub a _ (by simp) le_rfl, key _ _ (by simp) 2 le_rfl]
    refine congrFun (parisiDerivSecondMoment_congr _ le_rfl (fun _ _ => rfl) fun q hq => ?_) 0
    interval_cases q <;> simp

/-- **The tangent of the field functional at a constant field path** `r ≥ 0`: the value of a path
`h` is at least the value at `r` minus half of the mean of `∫ γ` over `[r, h(u)]`, where `γ` is
`fieldSecondMoment r`. -/
theorem IsStepPath.isingFieldFunctional_const_sub_le (hh : IsStepPath k ζ h) (hr : 0 ≤ r) :
    isingFieldFunctional 1 (fun p => p) κ[r] -
        (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
          ∫ t in r..h (p + 1), fieldSecondMoment r t) / 2 ≤
      isingFieldFunctional k ζ h := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (Max.max r (h k) / 2)
  have hconv : ConvexOn ℝ univ fun x => Real.log (Real.cosh x) - Max.max r (h k) / 2 := by
    simp only [sub_eq_add_neg]
    exact Real.convexOn_log_cosh.add_const _
  have := hh.stepPathRecursion_const_sub_le h1 h2 h3 h4 hconv (le_max_right r _)
    ⟨hr, le_max_left _ (h k)⟩
  simp only [oneJumpSecondMoment_log_cosh_sub] at this
  rwa [← isingFieldFunctional_eq_stepPathRecursion hh (le_max_right _ _),
    ← isingFieldFunctional_eq_stepPathRecursion (isStepPath_const hr) (by simp)] at this

/-- The second moment for the field functional is a continuous function of the time. -/
theorem continuousOn_fieldSecondMoment (hr : 0 ≤ r) :
    ContinuousOn (fieldSecondMoment r) (Ici 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  have hconv : ConvexOn ℝ univ fun x => Real.log (Real.cosh x) - 0 := by
    simpa only [sub_zero] using Real.convexOn_log_cosh
  have hL := abs_deriv_deriv_parisiRecursion_le_of_convexOn h1 h2 h3 h4 hconv
  intro t ht
  have hT : t < max r t + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  have h := continuousOn_oneJumpSecondMoment h1 h2 h3 h4 hL
    (c := r) (T := max r t + 1) ⟨hr, (le_max_left _ _).trans (lt_add_one _).le⟩ t ⟨ht, hT.le⟩
  rw [show oneJumpSecondMoment (fun x => Real.log (Real.cosh x) - 0) (max r t + 1) r =
    fieldSecondMoment r from funext fun t => oneJumpSecondMoment_log_cosh_sub _ r t 0] at h
  exact h.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hT)) fun _ hs => ⟨hs.1, hs.2.le⟩)

/-- **The explicit second moment after the time `r`:** a mean of `tanh²` for a Gaussian measure that
is tilted by `cosh`. -/
theorem fieldSecondMoment_of_le (h : r ≤ t) : fieldSecondMoment r t =
    ∫ x, ∫ y, Real.tanh (√r * x + √(t - r) * y) ^ 2 ∂(gaussianReal 0 1).tilted
      (fun y => Real.log (Real.cosh (√r * x + √(t - r) * y))) ∂gaussianReal 0 1 := by
  rw [← oneJumpSecondMoment_log_cosh_sub (max r t) r t 0, oneJumpSecondMoment_of_le _ _ h,
    parisiDerivSecondMoment_log_cosh_sub 0 _ (by simp) le_rfl]
  simp [parisiDerivSecondMoment_def, parisiRecursionMean_succ, parisiRecursionMean_zero,
    parisiRecursion_zero, Real.deriv_log_cosh]

/-- **The explicit second moment before the time `r`.** -/
theorem fieldSecondMoment_of_lt (h : t < r) : fieldSecondMoment r t =
    ∫ x, (∫ y, Real.tanh (√t * x + √(r - t) * y) ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  rw [← oneJumpSecondMoment_log_cosh_sub (max r t) r t 0, oneJumpSecondMoment_of_lt _ _ h,
    parisiDerivSecondMoment_log_cosh_sub 0 _ (by simp) one_le_two, parisiDerivSecondMoment_def]
  refine (parisiRecursionMean_succ _ _ 0 _ _ _).trans ?_
  simp [(deriv_parisiRecursion h1 h2 _ _ _).2.2,
    parisiRecursionMean_succ, parisiRecursionMean_zero, Real.deriv_log_cosh]

/-- At `t = r` the second moment is `𝔼 tanh² (√r Z)`. -/
theorem fieldSecondMoment_self (r : ℝ) :
    fieldSecondMoment r r = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  simp [fieldSecondMoment_of_le le_rfl, mul_comm]

/-- **Monotonicity and Lipschitz bound:** `0 ≤ γ(s) - γ(t) ≤ s - t` for `0 ≤ t ≤ s`. -/
theorem fieldSecondMoment_sub_mem_Icc (hr : 0 ≤ r) {s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    fieldSecondMoment r s - fieldSecondMoment r t ∈ Icc 0 (s - t) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  have h := oneJumpSecondMoment_sub_mem_Icc h1 h2 h3 h4
    (abs_deriv_deriv_parisiRecursion_log_cosh_sub_le 0) (c := r) (T := max r s)
    ⟨hr, le_max_left _ _⟩ ht hts (le_max_right _ _)
  simpa only [oneJumpSecondMoment_log_cosh_sub, one_pow, one_mul] using h

/-- **A quadratic bound of the integral:** `∫ γ over [r, t] ≤ γ(r) (t - r) + (t - r)² / 2`. -/
theorem integral_fieldSecondMoment_le (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∫ s in r..t, fieldSecondMoment r s ≤
      (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) * (t - r) + (t - r) ^ 2 / 2 := by
  rw [← fieldSecondMoment_self]
  have hint : IntervalIntegrable (fieldSecondMoment r) volume r t :=
    ((continuousOn_fieldSecondMoment hr).mono fun x (hx : x ∈ uIcc r t) =>
      (le_min hr ht).trans hx.1).intervalIntegrable
  have hint' : IntervalIntegrable (fun s => fieldSecondMoment r r + (s - r)) volume r t :=
    (by fun_prop : Continuous fun s => fieldSecondMoment r r + (s - r)).intervalIntegrable _ _
  have e : ∫ s in r..t, (fieldSecondMoment r r + (s - r)) =
      fieldSecondMoment r r * (t - r) + (t - r) ^ 2 / 2 := by
    rw [intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun s : ℝ => s - r).intervalIntegrable _ _),
      intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← e]
  rcases le_total r t with h | h
  · exact intervalIntegral.integral_mono_on h hint hint' fun s hs => by
      linarith [(fieldSecondMoment_sub_mem_Icc hr hr hs.1).2]
  · rw [intervalIntegral.integral_symm t r, intervalIntegral.integral_symm t r]
    exact neg_le_neg (intervalIntegral.integral_mono_on h hint'.symm hint.symm fun s hs => by
      linarith [(fieldSecondMoment_sub_mem_Icc hr (ht.trans hs.1) hs.2).2])

end SpinGlasses
