/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.TiltedDerivativeSquare
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# Convexity of the variational functional at constant paths, up to a quadratic function

The variational functional of the perceptron is `α V(q) + S(q)`, where `V` is the value of a
recursion and `S` is an entropy. This file studies `V(c)` and the field functional `ℓ(r)` at the
constant paths `c` and `r`.

The derivative of `V(c)` is `-ρ(c) / 2`, where `ρ(c) = 𝔼 A'(√c z) ^ 2` and `A` is the smoothing of
`f` with the variance `T - c`. For a function `f ≤ 0` such that all smoothings have a second
derivative of absolute value at most `L` it is proved that

* `ρ(c) ≤ -2 L V(c)`, because a function `A ≤ 0` with `A'' ≥ -L` satisfies `A' ^ 2 ≤ -2 L A`;
* `ρ(b) - ρ(a) ≤ (L² + 4 L sup ρ) (b - a)` for `a ≤ b`.

So `V(c) + (L² + 8 L² E) c² / 4` is convex, if `-E` is a lower bound of `V`. The constants do not
contain a bound of `f'`. The proof of the second item compares the plain Gaussian mean of `A' ^ 2`
over a small increment of the path with the mean for the tilted law; the difference has the order of
the increment, and the errors of higher order are removed by a subdivision.

## Main results

* `SpinGlasses.stepPathRecursion_const_le_const`: `V` is nonincreasing at constant paths.
* `SpinGlasses.hasDerivWithinAt_stepPathRecursion_const`,
  `SpinGlasses.hasDerivAt_stepPathRecursion_const`,
  `SpinGlasses.hasDerivAt_isingFieldFunctional_const`: the derivatives of `V(c)` and `ℓ(r)`.
* `SpinGlasses.convexOn_stepPathRecursion_const_add_sq_of_sub_le`: a criterion in terms of the
  increments of the second moments of the derivative.
* `SpinGlasses.convexOn_isingFieldFunctional_const_add_sq`: `ℓ(r) + r² / 4` is convex.
* `SpinGlasses.stepPathDerivSecondMoment_const_le`: `ρ(c) ≤ -2 L V(c)`.
* `SpinGlasses.convexOn_stepPathRecursion_const_add_sq`: `V(c) + (L² + 8 L² E) c² / 4` is convex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ E L M T c r m : ℝ}

/-- The value at constant paths is nonincreasing. -/
theorem stepPathRecursion_const_le_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    stepPathRecursion f T 1 (fun p => p) κ[b] ≤
      stepPathRecursion f T 1 (fun p => p) κ[a] := by
  refine stepPathRecursion_le_of_forall_integral_le hf hO (isStepPath_const ha)
    (isStepPath_const (ha.trans hab)) (by simpa using hab.trans hb) (by simpa using hb)
      fun s hs => ?_
  rw [integral_congr_of_eqOn_Ico (g' := fun _ => a) (fun u hu => stepPath_const a hu.1) hs,
    integral_congr_of_eqOn_Ico (g' := fun _ => b) (fun u hu => stepPath_const b hu.1) hs,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  exact mul_le_mul_of_nonneg_left hab (sub_nonneg.2 hs.2)

/-- **The derivative of the recursion at constant paths:** `V'(c) = -ρ(c) / 2`, also one-sided at
the end points of `[0, T]`. -/
theorem hasDerivWithinAt_stepPathRecursion_const (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hc : c ∈ Icc 0 T) :
    HasDerivWithinAt (fun c => stepPathRecursion f T 1 (fun p => p) κ[c])
      (-(stepPathDerivSecondMoment f T 1 (fun p => p) κ[c] 1) / 2) (Icc 0 T) c := by
  have e' (a : ℝ) : (fun p : ℕ => κ[(0 : ℝ)] p + a * (κ[T] p - κ[(0 : ℝ)] p)) = κ[a * T] :=
    funext fun p => by by_cases hp : p = 0 <;> simp [hp]
  have hmem {x : ℝ} (hx : x ∈ Icc 0 T) : x / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hT.le, (div_le_one hT).2 hx.2⟩
  have h := hasDerivWithinAt_stepPathRecursion_segment hf hD hf' hD₂ (isStepPath_const le_rfl)
    (isStepPath_const hT.le) (by simpa using hT.le) (by simp) (hmem hc)
  simp only [e'] at h
  have h1 := h.comp c ((hasDerivWithinAt_id c (Icc 0 T)).div_const T) fun x hx => hmem hx
  refine (h1.congr_of_eventuallyEq (.of_forall fun x => ?_) ?_).congr_deriv ?_
  · simp [div_mul_cancel₀ _ hT.ne']
  · simp [div_mul_cancel₀ _ hT.ne']
  · simp [div_mul_cancel₀ _ hT.ne']
    field_simp

/-- The derivative of the recursion at constant paths, in the interior of `[0, T]`. -/
theorem hasDerivAt_stepPathRecursion_const (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hc : c ∈ Ioo 0 T) :
    HasDerivAt (fun c => stepPathRecursion f T 1 (fun p => p) κ[c])
      (-(stepPathDerivSecondMoment f T 1 (fun p => p) κ[c] 1) / 2) c :=
  (hasDerivWithinAt_stepPathRecursion_const hf hD hf' hD₂ (hc.1.trans hc.2)
    (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)

/-- **Convexity at constant paths, up to a quadratic function.** If the second moments of the
derivative at the constant paths increase at most with the slope `M`, then `V(c) + M c² / 4` is a
convex function of the constant `c ∈ [0, T]`. -/
theorem convexOn_stepPathRecursion_const_add_sq_of_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hM : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → stepPathDerivSecondMoment f T 1 (fun p => p) κ[b] 1 -
      stepPathDerivSecondMoment f T 1 (fun p => p) κ[a] 1 ≤ M * (b - a)) :
    ConvexOn ℝ (Icc 0 T) fun c => stepPathRecursion f T 1 (fun p => p) κ[c] + M / 4 * c ^ 2 := by
  have e (c : ℝ) : (fun p : ℕ => κ[(0 : ℝ)] p + c * (κ[(1 : ℝ)] p - κ[(0 : ℝ)] p)) = κ[c] :=
    funext fun p => by by_cases hp : p = 0 <;> simp [hp]
  have h := continuous_stepPathRecursion_segment (hf.lipschitzWith_of_abs_deriv_le hD) T 1
    (fun p => p) κ[0] κ[1]
  simp only [e] at h
  exact convexOn_add_mul_sq_of_hasDerivAt h.continuousOn
    (fun c hc => hasDerivAt_stepPathRecursion_const hf hD hf' hD₂ hc) hM

/-! ### The field functional -/

/-- The second moment of the derivative at a constant field path is the overlap
`𝔼 tanh² (z √r)`. -/
private theorem stepPathDerivSecondMoment_log_cosh_const (hr : 0 ≤ r) :
    stepPathDerivSecondMoment (fun x => Real.log (Real.cosh x) - T / 2) T 1 (fun p => p) κ[r] 1 =
      ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  have hp := isStepPath_const hr
  rw [stepPathDerivSecondMoment_log_cosh_sub hp le_rfl,
    ← fieldOverlapPath_const hr (left_mem_Ico.2 one_pos),
    fieldOverlapPath_of_mem_Ico hp zero_lt_one (by simp)]

/-- **The derivative of the field functional at constant paths:** `ℓ'(r) = -𝔼 tanh² (z √r) / 2`. -/
theorem hasDerivAt_isingFieldFunctional_const (hr : 0 < r) :
    HasDerivAt (fun r => isingFieldFunctional 1 (fun p => p) κ[r])
      (-(∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) / 2) r := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds ((r + 1) / 2)
  have hr1 : r ∈ Ioo 0 (r + 1) := ⟨hr, lt_add_one r⟩
  rw [← stepPathDerivSecondMoment_log_cosh_const hr.le]
  refine (hasDerivAt_stepPathRecursion_const h1 h2 h3 h4 hr1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr1.1 hr1.2] with x hx
  exact isingFieldFunctional_eq_stepPathRecursion (isStepPath_const hx.1.le)
    (by simpa using hx.2.le)

/-- **The field functional at constant paths** plus `r² / 4` is convex in the constant `r`. -/
theorem convexOn_isingFieldFunctional_const_add_sq (T : ℝ) :
    ConvexOn ℝ (Icc 0 T) fun r => isingFieldFunctional 1 (fun p => p) κ[r] + 1 / 4 * r ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (T / 2)
  refine (convexOn_stepPathRecursion_const_add_sq_of_sub_le (T := T) (M := 1) h1 h2 h3 h4
    fun a b ha hab hb => ?_).congr fun r hr => ?_
  · rw [stepPathDerivSecondMoment_log_cosh_const (ha.trans hab),
      stepPathDerivSecondMoment_log_cosh_const ha, one_mul]
    have h := lipschitzWith_one_integral_tanh_sq_sqrt.dist_le_mul b a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact (le_abs_self _).trans h
  · simp only
    rw [isingFieldFunctional_eq_stepPathRecursion (isStepPath_const hr.1) (T := T)
      (by simpa using hr.2)]

/-- **A quadratic lower bound of the field functional at constant paths:**
`ℓ(r) - (m / 2) (x - r) - (x - r)² / 4 ≤ ℓ(x)`, where `m = 𝔼 tanh² (z √r)`. -/
theorem sub_sq_le_isingFieldFunctional_const (hr : 0 < r)
    (hm : ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 = m) {x : ℝ} (hx : 0 ≤ x) :
    isingFieldFunctional 1 (fun p => p) κ[r] - m / 2 * (x - r) - (x - r) ^ 2 / 4 ≤
      isingFieldFunctional 1 (fun p => p) κ[x] := by
  have h := (convexOn_isingFieldFunctional_const_add_sq (max r x)).neg.le_add_mul_sub_of_hasDerivAt
    ⟨hr.le, le_max_left _ _⟩ ((hasDerivAt_isingFieldFunctional_const hr).fun_add
      (((hasDerivAt_id r).fun_pow 2).const_mul (1 / 4))).fun_neg ⟨hx, le_max_right _ _⟩
  rw [hm] at h
  simp only [Pi.neg_apply, id] at h
  norm_num at h
  linarith

/-! ### The second moment of the derivative without a bound of the derivative -/

/-- One level with the weight `1` and the variance `w`. -/
local macro "W[" f:term ", " w:term "]" : term =>
  `(parisiRecursion $f 1 (fun _ => 1) fun _ => √$w)

/-- The value of the recursion at a constant path, as a Gaussian integral. -/
theorem stepPathRecursion_const_eq (f : ℝ → ℝ) (T c : ℝ) :
    stepPathRecursion f T 1 (fun p => p) κ[c] = ∫ z, W[f, T - c] (√c * z) ∂gaussianReal 0 1 := by
  have h : parisiRecursion f 1 (fun q => ((q + 1 : ℕ) : ℝ)) (fun q =>
      √(Function.update κ[c] (1 + 1) T (q + 1 + 1) - κ[c] (q + 1))) = W[f, T - c] :=
    parisiRecursion_congr f (fun q hq => by simp [Nat.lt_one_iff.1 hq])
      (fun q hq => by simp [Nat.lt_one_iff.1 hq])
  rw [stepPathRecursion_def, parisiRecursion_succ, h]
  rw [Nat.cast_zero, logMeanExp_zero]
  simp

/-- The semigroup property of one level with the weight `1`. -/
private theorem parisiRecursion_one_add (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : W[f, w + v] = W[W[f, w], v] := by
  have h := parisiRecursion_eq_of_sum_sq_eq hf hO (r := 1) (r' := 1 + 1) (t := 1)
    (ζ := fun _ => 1) (ζ' := fun _ => 1) (δ := fun _ => √(w + v))
    (δ' := fun q => if q = 0 then √v else √w) (fun _ _ => rfl) (fun _ _ => rfl) (by
      simp [Finset.sum_range_succ, Real.sq_sqrt, hv, hw, add_nonneg, add_comm])
  rw [h, parisiRecursion_add_levels]
  refine (parisiRecursion_congr _ (fun _ _ => rfl) fun q hq => by simp [Nat.lt_one_iff.1 hq]).trans
    (congrArg (fun g => parisiRecursion g 1 (fun _ => 1) fun _ => √v) ?_)
  exact parisiRecursion_congr f (fun _ _ => rfl) fun q hq => by simp

/-- **The second moment of the derivative at a constant path is at most `-2 L V(c)`** for a function
`f ≤ 0`. The bound does not contain the supremum of the derivative. -/
theorem stepPathDerivSecondMoment_const_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ s x, |deriv (deriv (parisiRecursion f 1 (fun _ => 1) fun _ => s)) x| ≤ L)
    (T c : ℝ) : stepPathDerivSecondMoment f T 1 (fun p => p) κ[c] 1 ≤
      -(2 * L * stepPathRecursion f T 1 (fun p => p) κ[c]) := by
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ 1 (fun _ => 1)
    fun _ => √(T - c)
  have hW0 (x : ℝ) : W[f, T - c] x ≤ 0 := by
    refine (parisiRecursion_le_parisiRecursion hf.continuous.measurable
      (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs (g := fun _ => 0) measurable_const
      (isBigO_of_le ⊤ fun x => by simp) hf0 _ (fun _ _ => le_rfl) x).trans_eq ?_
    simp [parisiRecursion_succ, parisiRecursion_zero, logMeanExp_const]
  have hi : Integrable (fun z => W[f, T - c] (√c * z)) (gaussianReal 0 1) := by
    simpa using (h1.lipschitzWith_of_abs_deriv_le h2).integrable_comp_add_mul_gaussianReal 0 √c
  rw [stepPathDerivSecondMoment_const, ← parisiRecursion_one_weight_one,
    stepPathRecursion_const_eq]
  rw [← integral_const_mul, ← integral_neg]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul _).neg
    (ae_of_all _ fun z => sq_deriv_le_of_nonpos_of_neg_le_deriv_deriv h1 h3 hW0
      (fun x => (abs_le.1 (hL _ x)).1) _)

/-- The bound of the second derivatives after one more level with the weight `1`. -/
private theorem abs_deriv_deriv_parisiRecursion_one_parisiRecursion_le (hm : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {v : ℝ} (hm' : Measurable W[f, v])
    (hO' : W[f, v] =O[⊤] fun x => 1 + |x|)
    (hL : ∀ s x, |deriv (deriv (parisiRecursion f 1 (fun _ => 1) fun _ => s)) x| ≤ L)
    (hv : 0 ≤ v) (s x : ℝ) :
    |deriv (deriv (parisiRecursion W[f, v] 1 (fun _ => 1) fun _ => s)) x| ≤ L := by
  have h := parisiRecursion_eq_of_sum_sq_eq hm' hO' (r := 1) (r' := 1) (t := 1)
    (ζ := fun _ => 1) (ζ' := fun _ => 1) (δ := fun _ => s) (δ' := fun _ => √(s ^ 2))
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [Real.sq_sqrt (sq_nonneg s)])
  rw [h, ← parisiRecursion_one_add hm hO (sq_nonneg s) hv]
  exact hL _ x

/-- The increment of the second moments of the derivative at the constant paths, with an error of
the order `(b - a) ^ (3 / 2)`. -/
private theorem exists_stepPathDerivSecondMoment_const_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ s x, |deriv (deriv (parisiRecursion f 1 (fun _ => 1) fun _ => s)) x| ≤ L) :
    ∃ K : ℝ, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 1 →
      stepPathDerivSecondMoment f T 1 (fun p => p) κ[b] 1 -
        stepPathDerivSecondMoment f T 1 (fun p => p) κ[a] 1 ≤
          (L ^ 2 + 4 * L * stepPathDerivSecondMoment f T 1 (fun p => p) κ[b] 1) * (b - a) +
            K * √(b - a) ^ 3 := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  obtain ⟨K, -, hK⟩ := exists_integral_sq_deriv_sub_integral_tilted_le D L
  refine ⟨K, fun a b ha hab hb hba => ?_⟩
  have hba0 := sub_nonneg.2 hab
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ 1 (fun _ => 1)
    fun _ => √(T - b)
  have hW := parisiRecursion_one_add hm hO hba0 (sub_nonneg.2 hb)
  rw [sub_add_sub_cancel] at hW
  set V := W[f, T - b]
  have hV := abs_deriv_deriv_parisiRecursion_one_parisiRecursion_le hm hO h1.continuous.measurable
    (h1.lipschitzWith_of_abs_deriv_le h2).isBigO_one_add_abs hL (sub_nonneg.2 hb)
  have hz (z : ℝ) : ∫ y, deriv V (z + √(b - a) * y) ^ 2 ∂gaussianReal 0 1 -
      deriv W[f, T - a] z ^ 2 ≤ L ^ 2 * (b - a) + 4 * L * (b - a) *
        ∫ y, deriv V (z + √(b - a) * y) ^ 2 ∂gaussianReal 0 1 + K * √(b - a) ^ 3 := by
    have h5 := hK h1 h2 h3 (hL _) √(b - a) ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hba⟩ z
    have h6 := (parisiRecursionMean_sq_deriv_sub_sq_mem_Icc_of_forall h1 h2 h3 h4
      (right_mem_Icc.2 zero_le_one) (s := √(b - a)) (fun u _ => hV u) z).2
    rw [hW, (deriv_parisiRecursion h1 h2 1 _ _).2.2]
    simp only [Real.sq_sqrt hba0, parisiRecursionMean_succ, parisiRecursionMean_zero,
      parisiRecursion_zero, one_mul] at h5 h6 ⊢
    linarith
  have hbd {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ D) (x : ℝ) : ‖g x ^ 2‖ ≤ D ^ 2 := by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  obtain ⟨h7, h8⟩ := integrable_and_integral_comp_add_mul_prod_gaussianReal
    (F := fun x => deriv V x ^ 2) (h3.continuous.pow 2).measurable (x := 0) (a := √a)
    (b := √(b - a)) (c := √b)
    (by rw [Real.sq_sqrt ha, Real.sq_sqrt hba0, Real.sq_sqrt (ha.trans hab)]; ring)
    (.of_bound (((h3.continuous.pow 2).comp (by fun_prop)).aestronglyMeasurable) (D ^ 2)
      (ae_of_all _ fun y => hbd h2 _))
  obtain ⟨g1, g2, g3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ 1 (fun _ => 1)
    fun _ => √(T - a)
  have i1 := h7.integral_prod_left
  have i2 : Integrable (fun z => deriv W[f, T - a] (√a * z) ^ 2) (gaussianReal 0 1) :=
    .of_bound (((g3.continuous.pow 2).comp (by fun_prop)).aestronglyMeasurable) (D ^ 2)
      (ae_of_all _ fun y => hbd g2 _)
  simp only [zero_add] at h8 i1
  rw [stepPathDerivSecondMoment_const, stepPathDerivSecondMoment_const,
    ← parisiRecursion_one_weight_one, ← parisiRecursion_one_weight_one]
  rw [← h8, ← integral_sub i1 i2]
  have i3 := i1.const_mul (4 * L * (b - a))
  have i4 : Integrable (fun z => L ^ 2 * (b - a) + 4 * L * (b - a) *
      ∫ y, deriv V (√a * z + √(b - a) * y) ^ 2 ∂gaussianReal 0 1) (gaussianReal 0 1) :=
    (integrable_const _).add i3
  refine (integral_mono (g := fun z => L ^ 2 * (b - a) + 4 * L * (b - a) *
    (∫ y, deriv V (√a * z + √(b - a) * y) ^ 2 ∂gaussianReal 0 1) + K * √(b - a) ^ 3) (i1.sub i2)
      (i4.add (integrable_const _)) fun z => hz (√a * z)).trans_eq ?_
  rw [integral_add i4 (integrable_const _), integral_add (integrable_const _) i3]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- **Convexity at constant paths, up to an explicit quadratic function.** Let `f ≤ 0`, let `L`
bound the second derivatives after one level with the weight `1`, and let `-E` be a lower bound of
the value at the constant path `T`. Then `V(c) + (L² + 8 L² E) c² / 4` is a convex function of the
constant `c ∈ [0, T]`. The supremum of the derivative of `f` does not enter. -/
theorem convexOn_stepPathRecursion_const_add_sq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf0 : ∀ x, f x ≤ 0)
    (hL : ∀ s x, |deriv (deriv (parisiRecursion f 1 (fun _ => 1) fun _ => s)) x| ≤ L)
    (hE : -E ≤ stepPathRecursion f T 1 (fun p => p) κ[T]) :
    ConvexOn ℝ (Icc 0 T) fun c =>
      stepPathRecursion f T 1 (fun p => p) κ[c] + (L ^ 2 + 8 * L ^ 2 * E) / 4 * c ^ 2 := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0 0)
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  obtain ⟨K, hK⟩ := exists_stepPathDerivSecondMoment_const_sub_le (T := T) hf hD hf' hD₂ hL
  refine convexOn_stepPathRecursion_const_add_sq_of_sub_le hf hD hf' hD₂ fun a b ha hab hb =>
    sub_le_mul_of_forall_sub_le_add_sqrt_pow
      (φ := fun c => stepPathDerivSecondMoment f T 1 (fun p => p) κ[c] 1) (K := K) hab
        fun x y hx hxy hy hyx => (hK x y (ha.trans hx) hxy (hy.trans hb) hyx).trans ?_
  have hy0 := ha.trans (hx.trans hxy)
  have h1 := stepPathDerivSecondMoment_const_le hf hD hf' hD₂ hf0 hL T y
  have h2 := hE.trans (stepPathRecursion_const_le_const hf.continuous.measurable hO hy0
    (hy.trans hb) le_rfl)
  have h3 : stepPathDerivSecondMoment f T 1 (fun p => p) κ[y] 1 ≤ 2 * L * E := by
    linarith [mul_le_mul_of_nonneg_left h2 hL0]
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hL0) (sub_nonneg.2 hxy)
  linarith

end SpinGlasses
