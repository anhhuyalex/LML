/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothingOscillation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath

/-!
# Instability of the replica-symmetric solution beyond the Almeida–Thouless line

Let `q = 𝔼 tanh² (z √r)` and `F x = log 𝔼 exp f(x + √(1 - q) ξ)`. The Almeida–Thouless number of
the Ising perceptron is

`AT = α 𝔼 F''(√q z) ^ 2 𝔼 (1 - tanh² (z √r)) ^ 2`.

If `AT > 1`, then a path with two values near `q` gives a smaller value than the constant path `q`
in the variational formula. So the variational value is strictly smaller than the replica-symmetric
functional at `(r, q)`, and the constant path `q` is not a minimizer.

## Main results

* `SpinGlasses.perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt`: the strict inequality.
* `SpinGlasses.mul_integral_mul_integral_le_one_of_const_minimizer`: a constant minimizer
  has `AT ≤ 1`.

## References

* E. Bolthausen, S. Nakajima, N. Sun, C. Xu, *Gardner formula for Ising perceptron models at small
  densities*, arXiv:2111.02855, Eq. (3.18).
* T. Obuchi, Y. Kabashima, arXiv:0910.2281, Eq. (34) at `n = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {C T α a b q r ε : ℝ} {k : ℕ} {ζ p : ℕ → ℝ}

/-- The partition of the unit interval into two halves. -/
local notation "halves" => fun p : ℕ => (p : ℝ) / 2

/-! ### The overlap of a constant field path -/

/-- **The overlap `𝔼 tanh² (z √r)` is strictly increasing** in `r ≥ 0`. -/
theorem strictMonoOn_integral_tanh_sq_sqrt :
    StrictMonoOn (fun r : ℝ => ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (Ici 0) := by
  intro r hr s hs hrs
  have hi : ∀ r : ℝ, Integrable (fun z => Real.tanh (z * √r) ^ 2) (gaussianReal 0 1) := fun r =>
    .of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (Real.tanh_sq_lt_one _).le)
  have hlt := Real.sqrt_lt_sqrt hr hrs
  have habs : ∀ z : ℝ, |Real.tanh (z * √r)| ≤ |Real.tanh (z * √s)| := fun z => by
    rw [Real.abs_tanh, Real.abs_tanh]
    refine Real.tanh_strictMono.monotone ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hlt.le (abs_nonneg z)
  have h := integral_pos_of_integrable_nonneg_ne_zero (μ := gaussianReal 0 1) (x := 1)
    (f := fun z => Real.tanh (z * √s) ^ 2 - Real.tanh (z * √r) ^ 2) (by fun_prop)
    ((hi s).sub (hi r)) (fun z => sub_nonneg.2 (sq_le_sq.2 (habs z))) (by
      have h0 : 0 ≤ Real.tanh √r := by
        rw [← Real.tanh_zero]; exact Real.tanh_strictMono.monotone (Real.sqrt_nonneg r)
      simp only [one_mul]
      exact (sub_pos.2 (pow_lt_pow_left₀ (Real.tanh_strictMono hlt) h0 two_ne_zero)).ne')
  rw [integral_sub (hi s) (hi r)] at h
  exact sub_pos.1 h

/-- The two values of the overlap path of a field path with two values are continuous. -/
private theorem continuous_fieldDerivSecondMoment_two_values (i : ℕ) : Continuous fun z : ℝ × ℝ =>
    fieldDerivSecondMoment 2 halves (twoValues z.1 z.2) i := by
  obtain ⟨h1, h2, h3, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3
  have hc : ∀ p, Continuous fun z : ℝ × ℝ => twoValues z.1 z.2 p
    | 0 => continuous_const
    | 1 => continuous_fst
    | _ + 2 => continuous_snd
  exact continuous_parisiDerivSecondMoment h1 h2 h3.continuous 2 halves
    (δ := fun (z : ℝ × ℝ) p => √(twoValues z.1 z.2 (p + 1) - twoValues z.1 z.2 p))
    (continuous_pi fun p => ((hc (p + 1)).sub (hc p)).sqrt) i 0

/-- For equal values, the overlap path is the constant path `𝔼 tanh² (z √r)`. -/
private theorem fieldDerivSecondMoment_two_equal_values (hr : 0 ≤ r) {i : ℕ} (hi : i < 2) :
    fieldDerivSecondMoment 2 halves (twoValues r r) (i + 1) =
      ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  have hs := isStepPath_two_values hr le_rfl
  have hi' : (i : ℝ) + 1 ≤ 2 := by exact_mod_cast hi
  have hu : (i : ℝ) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have h1 := fieldOverlapPath_of_mem_Ico hs hi (u := (i : ℝ) / 2)
    ⟨le_rfl, by push_cast; linarith⟩
  rw [← h1, ← fieldOverlapPath_const hr hu]
  refine fieldOverlapPath_eq_of_ae_eq hs (isStepPath_const hr) ?_ hu
  refine (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_
  rw [stepPath_const _ hu.1.le, stepPath_two_values _ _ _ hu.1.le, ite_self]

/-- **A perturbation that keeps the value of a function:** if `g(·, 0)` takes values on both sides
of `g(r, 0)` near `r`, then there are points `(x, d)` near `(r, 0)` with `d > 0` and
`g(x, d) = g(r, 0)`. -/
theorem exists_pos_and_eq_of_eventually_lt {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hlt : ∀ᶠ κ in 𝓝[>] (0 : ℝ), g (r - κ, 0) < g (r, 0) ∧ g (r, 0) < g (r + κ, 0))
    {E : ℝ × ℝ → Prop} (hE : ∀ᶠ z in 𝓝 (r, (0 : ℝ)), E z) :
    ∃ x d : ℝ, 0 < d ∧ E (x, d) ∧ g (x, d) = g (r, 0) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hE
  obtain ⟨κ, ⟨h1, h2⟩, hκ0, hκ⟩ := (hlt.and (Ioo_mem_nhdsGT hρ)).exists
  have h3 : ∀ x, Tendsto (fun d : ℝ => g (x, d)) (𝓝[>] 0) (𝓝 (g (x, 0))) := fun x =>
    ((hg.comp (by fun_prop : Continuous fun d : ℝ => (x, d))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨d, ⟨h4, h5⟩, hd0, hd⟩ := (((h3 _).eventually_lt_const h1).and
    ((h3 _).eventually_const_lt h2) |>.and (Ioo_mem_nhdsGT hρ)).exists
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (by linarith : r - κ ≤ r + κ)
    (hg.comp (by fun_prop : Continuous fun x : ℝ => (x, d))).continuousOn ⟨h4.le, h5.le⟩
  refine ⟨x, d, hd0, hball ?_, hx'⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hd0]
  exact ⟨abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩, hd⟩

/-! ### Smoothing of the activation -/

/-- A function of bounded oscillation has linear growth. -/
private theorem isBigO_of_oscillation (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) :
    f =O[⊤] fun x => 1 + |x| :=
  Asymptotics.isBigO_top.2 ⟨|f 0| + |C|, fun x => by
    have h1 := (hC x 0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    rw [sub_zero] at h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (f 0)) (abs_nonneg x)]⟩

/-- **The semigroup property for the last level.** -/
private theorem log_integral_exp_log_integral_exp (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {c : ℝ} (hc : c ≤ T) (hT : T ≤ 1) (x : ℝ) :
    Real.log (∫ y, Real.exp (Real.log (∫ ξ, Real.exp (f (x + √(T - c) * y + √(1 - T) * ξ))
      ∂gaussianReal 0 1)) ∂gaussianReal 0 1) =
        Real.log (∫ y, Real.exp (f (x + √(1 - c) * y)) ∂gaussianReal 0 1) := by
  have h := logMeanExp_logMeanExp_comp_gaussianReal hf (t := 1) (x := x) (a := √(T - c))
    (b := √(1 - T)) (c := √(1 - c)) (by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring)
    (fun h => absurd h one_ne_zero) (integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 x _)
  simpa only [logMeanExp_one] using h

/-- **The activation can be replaced by its smoothing** for paths with values at most `T ≤ 1`. -/
theorem stepPathRecursion_eq_of_smoothing (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsStepPath k ζ p) (hp : p k ≤ T) (hT : T ≤ 1) :
    stepPathRecursion f 1 k ζ p = stepPathRecursion
      (fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - T) * ξ)) ∂gaussianReal 0 1)) T k ζ p := by
  simp only [stepPathRecursion_eq_parisiRecursion _ _ h,
    log_integral_exp_log_integral_exp hf hO hp hT]

/-- **The second variation at a constant path for an activation of bounded oscillation.** The
statement is as in `eventually_stepPathRecursion_two_values_le`, and `f` may be discontinuous. -/
theorem eventually_stepPathRecursion_two_values_le_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hq : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (q, q), 0 ≤ z.1 → z.1 ≤ z.2 →
      stepPathRecursion f 1 2 halves (twoValues z.1 z.2) ≤
        stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else (z.1 + z.2) / 2) -
          (z.2 - z.1) ^ 2 / 4 * ((∫ x, deriv (deriv fun x => Real.log (∫ y,
            Real.exp (f (x + √(1 - q) * y)) ∂gaussianReal 0 1)) (√q * x) ^ 2 ∂gaussianReal 0 1) / 4
              - ε) := by
  have hO := isBigO_of_oscillation hC
  have hT : (1 + q) / 2 ≤ 1 := by linarith
  have hqT : q < (1 + q) / 2 := by linarith
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - (1 + q) / 2)) (Real.sqrt_pos.2 (by linarith)).ne'
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h1
  obtain ⟨h5, -, h6⟩ := (contDiff_succ_iff_deriv (n := 0)).1 h4
  have h := eventually_stepPathRecursion_two_values_le h3 (fun x => (h2 x).1) h5 (fun x => (h2 x).2)
    h6.continuous ((1 + q) / 2) hq hε
  simp only [log_integral_exp_log_integral_exp hf hO hqT.le hT] at h
  filter_upwards [h, (continuous_snd.tendsto (q, q)).eventually_lt_const hqT] with z hz hz1 h7 h8
  rw [stepPathRecursion_eq_of_smoothing hf hO (isStepPath_two_values h7 h8) hz1.le hT,
    stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const (by linarith)) (T := (1 + q) / 2)
      (by simp only [one_ne_zero, ite_false]; linarith) hT]
  exact hz h7 h8 hz1.le

/-! ### The gain in the second order -/

/-- If `α A B > 1`, then the second-order term is negative up to a small error. -/
private theorem exists_pos_error {A B : ℝ} (hB : 0 < B) (h : 1 < α * A * B) :
    ∃ ε > 0, ε < B ∧ 0 < α * (B - ε) ^ 2 * (A / 4 - ε) - B / 4 - 3 * ε / 2 := by
  have hc : Continuous fun ε : ℝ => α * (B - ε) ^ 2 * (A / 4 - ε) - B / 4 - 3 * ε / 2 := by
    fun_prop
  have h0 : 0 < α * (B - 0) ^ 2 * (A / 4 - 0) - B / 4 - 3 * 0 / 2 := by
    nlinarith [mul_pos hB (sub_pos.2 h)]
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt h0
    |>.and (nhdsWithin_le_nhds (eventually_lt_nhds hB)) |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, h3, h2, h1⟩

/-- The two second-order terms for an increment `e` of the field path and `δ` of the overlap path.
-/
private theorem second_order_gain {A B e δ : ℝ} (hB : ε < B)
    (h : 0 < α * (B - ε) ^ 2 * (A / 4 - ε) - B / 4 - 3 * ε / 2) (hε : 0 < ε) (he : 0 < e)
    (hδ : |δ - e * B| ≤ ε * e) :
    e * δ / 2 < α * (δ ^ 2 * (A / 4 - ε)) + e ^ 2 * (B / 4 - ε) := by
  have hA : 0 ≤ α * (A / 4 - ε) := by
    have h1 : 0 < (B - ε) ^ 2 := pow_pos (sub_pos.2 hB) 2
    by_contra hn
    nlinarith [mul_neg_of_pos_of_neg h1 (not_le.1 hn), hε.trans hB]
  obtain ⟨h1, h2⟩ := abs_le.1 hδ
  have h3 : 0 ≤ e * (B - ε) := mul_nonneg he.le (sub_pos.2 hB).le
  have h4 : (e * (B - ε)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h3 (by linarith) 2
  have h5 := mul_le_mul_of_nonneg_left h4 hA
  have h6 := mul_le_mul_of_nonneg_left (show δ ≤ e * (B + ε) by linarith) he.le
  have h7 := mul_pos (pow_pos he 2) h
  linarith

/-- The comparison of a path with two values and the constant path with the same mean. Here `V₂` and
`V₁` are the values of the recursion, and `L₂` and `L₁` those of the field functional. -/
private theorem lt_of_second_order_gain {A B P R V₁ V₂ L₁ L₂ ρ₁ ρ₂ : ℝ} (hα : 0 ≤ α)
    (hV : V₂ ≤ V₁ - (ρ₂ - ρ₁) ^ 2 / 4 * (A / 4 - ε)) (hL : L₂ ≤ L₁ - (b - a) ^ 2 / 4 * (B / 4 - ε))
    (hP : P ≤ α * V₂ + (L₂ + (a * ρ₁ + b * ρ₂) / 4)) (hR : α * V₁ + (L₁ + (a + b) / 2 * q / 2) ≤ R)
    (hq : (ρ₁ + ρ₂) / 2 = q) (h : (b - a) * (ρ₂ - ρ₁) / 2 <
      α * ((ρ₂ - ρ₁) ^ 2 * (A / 4 - ε)) + (b - a) ^ 2 * (B / 4 - ε)) : P < R := by
  subst hq
  linarith [mul_le_mul_of_nonneg_left hV hα]

/-- The variational value is at most the value at the overlap path of a field path with two values.
-/
private theorem perceptronParisiValue_le_two_values (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α) (ha : 0 ≤ a) (hab : a ≤ b) :
    perceptronParisiValue f α ≤ α * stepPathRecursion f 1 2 halves
        (twoValues (fieldDerivSecondMoment 2 halves (twoValues a b) 1)
          (fieldDerivSecondMoment 2 halves (twoValues a b) 2)) +
      (isingFieldFunctional 2 halves (twoValues a b) +
        (a * fieldDerivSecondMoment 2 halves (twoValues a b) 1 +
          b * fieldDerivSecondMoment 2 halves (twoValues a b) 2) / 4) := by
  have h1 := fieldDerivSecondMoment_mem_Icc 2 halves (twoValues a b)
  rw [← EReal.coe_le_coe_iff, coe_perceptronParisiValue hf hO hα, EReal.coe_add,
    ← isingEntropy_two_values ha hab]
  exact iInf_le_of_le 2 (iInf_le_of_le _ (iInf_le_of_le _ (iInf₂_le_of_le (isStepPath_two_values
    (h1 1).1 (fieldDerivSecondMoment_le_succ _ _ one_lt_two)) (h1 2).2 le_rfl)))

/-- The constant field path `r` is optimal for the constant path `q = 𝔼 tanh² (z √r)`. -/
private theorem add_isingFieldFunctional_const_le (f : ℝ → ℝ) (α : ℝ) (hr : 0 ≤ r)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) {x : ℝ} (hx : 0 ≤ x) :
    α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) +
      (isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else x) + x * q / 2) ≤
        perceptronRSFunctional f α r q - Real.log 2 := by
  have hq0 : 0 ≤ q := hq ▸ (integral_tanh_sq_sqrt_mem_Icc r).1
  have h := perceptronRSFunctional_sub_log_two_le f α hx hq0
  rw [← coe_perceptronRSFunctional_sub_log_two f α hr hq, EReal.coe_le_coe_iff,
    perceptronRSFunctional_eq_stepPathRecursion_add f α hx hq0] at h
  linarith

/-- **Two field values with a given mean overlap:** near `(r, r)` there are values `a < b` such that
the mean value of the overlap path of `(a, b)` is the overlap `𝔼 tanh² (z √r)` of `r`. -/
private theorem exists_field_values_with_mean_overlap (hr : 0 < r) {E : ℝ × ℝ → Prop}
    (hE : ∀ᶠ z in 𝓝 (r, r), E z) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ E (a, b) ∧
      (fieldDerivSecondMoment 2 halves (twoValues a b) 1 +
        fieldDerivSecondMoment 2 halves (twoValues a b) 2) / 2 =
          ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  have hρc := continuous_fieldDerivSecondMoment_two_values
  have hc : Continuous fun z : ℝ × ℝ => (z.1 - z.2, z.1 + z.2) := by fun_prop
  have hg : ∀ x, 0 ≤ x → (fieldDerivSecondMoment 2 halves (twoValues (x - 0) (x + 0)) 1 +
      fieldDerivSecondMoment 2 halves (twoValues (x - 0) (x + 0)) 2) / 2 =
        ∫ z, Real.tanh (z * √x) ^ 2 ∂gaussianReal 0 1 := fun x hx => by
    rw [sub_zero, add_zero, fieldDerivSecondMoment_two_equal_values hx two_pos,
      fieldDerivSecondMoment_two_equal_values hx one_lt_two]
    ring
  have ht := hc.tendsto (r, 0)
  simp only [sub_zero, add_zero] at ht
  obtain ⟨x, d, hd, ⟨h1, h2⟩, h3⟩ := exists_pos_and_eq_of_eventually_lt (r := r)
    (g := fun z => (fieldDerivSecondMoment 2 halves (twoValues (z.1 - z.2) (z.1 + z.2)) 1 +
      fieldDerivSecondMoment 2 halves (twoValues (z.1 - z.2) (z.1 + z.2)) 2) / 2)
    ((((hρc 1).comp hc).add ((hρc 2).comp hc)).div_const 2) (by
      filter_upwards [Ioo_mem_nhdsGT hr] with κ hκ
      rw [hg _ (by linarith [hκ.2]), hg _ hr.le, hg _ (by linarith [hκ.1])]
      exact ⟨strictMonoOn_integral_tanh_sq_sqrt (mem_Ici.2 (by linarith [hκ.2])) hr.le
          (by linarith [hκ.1]),
        strictMonoOn_integral_tanh_sq_sqrt hr.le (mem_Ici.2 (by linarith [hκ.1]))
          (by linarith [hκ.1])⟩)
    (ht.eventually (hE.and ((continuous_fst.tendsto (r, r)).eventually_const_lt hr)))
  exact ⟨x - d, x + d, h2.le, by linarith, h1, h3.trans (hg r hr.le)⟩

/-- The strict inequality for a positive field parameter `r`. -/
private theorem perceptronParisiValue_lt_of_pos (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hα : 0 ≤ α) (hr : 0 < r)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hB : 0 < ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1)
    (hAT : 1 < α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) *
        ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1) :
    perceptronParisiValue f α < perceptronRSFunctional f α r q - Real.log 2 := by
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Ioo hr
  obtain ⟨ε, hε, hεB, hgain⟩ := exists_pos_error hB hAT
  have hρc := continuous_fieldDerivSecondMoment_two_values
  have hV := (((hρc 1).prodMk (hρc 2)).tendsto (r, r)).eventually (by
    rw [show (fieldDerivSecondMoment 2 halves (twoValues r r) 1,
      fieldDerivSecondMoment 2 halves (twoValues r r) 2) = (q, q) from
        Prod.ext ((fieldDerivSecondMoment_two_equal_values hr.le two_pos).trans hq.symm)
          ((fieldDerivSecondMoment_two_equal_values hr.le one_lt_two).trans hq.symm)]
    exact eventually_stepPathRecursion_two_values_le_of_oscillation hf hC hq01.1.le hq01.2 hε)
  obtain ⟨a, b, ha, hab, ⟨h1, h2⟩, h3⟩ := exists_field_values_with_mean_overlap hr
    (hV.and (eventually_isingFieldFunctional_two_values hr.le hε))
  dsimp only at h1 h2
  have h4 := h1 (fieldDerivSecondMoment_mem_Icc 2 halves (twoValues a b) 1).1
    (fieldDerivSecondMoment_le_succ halves (twoValues a b) (p := 1) one_lt_two)
  obtain ⟨h5, h6⟩ := h2 ha hab.le
  have h7 := perceptronParisiValue_le_two_values hf (isBigO_of_oscillation hC) hα ha hab.le
  have h8 := add_isingFieldFunctional_const_le f α hr.le hq (x := (a + b) / 2) (by linarith)
  have h9 := second_order_gain hεB hgain hε (sub_pos.2 hab) h6
  have h10 := h3.trans hq.symm
  rw [h10] at h4
  exact lt_of_second_order_gain hα h4 h5 h7 h8 h10 h9

/-! ### The zero solution -/

/-- The constant paths depend continuously on their value. -/
private theorem continuous_const_path :
    Continuous fun (s : ℝ) (p : ℕ) => if p = 0 then (0 : ℝ) else s :=
  continuous_pi fun p => by split_ifs <;> fun_prop

/-- **The recursion at a small constant path,** for a function with bounded derivatives: the value
at the constant path `s` is smaller than the value at the zero path by at least
`s ^ 2 (F''(0) ^ 2 / 4 - ε)`, for `F x = log 𝔼 exp f(x + √T ξ)`. -/
theorem eventually_stepPathRecursion_const_le {D D₂ : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hf'' : Continuous (deriv (deriv f))) (T : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s → s ≤ T →
      stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else s) ≤
        stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else 0) -
          s ^ 2 * (deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √T * y))
            ∂gaussianReal 0 1)) 0 ^ 2 / 4 - ε) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  have h := eventually_stepPathRecursion_le_sub_update hf hD hf' hD₂ hf'' T (k := 1)
    (ζ := fun p => p) (q₀ := fun p => if p = 0 then 0 else 0) le_rfl (ite_self _) (ite_self _) hε
  filter_upwards [(continuous_const_path.tendsto 0).eventually h] with s hs h1 h2
  have hp := isStepPath_const h1
  have h3 := hs hp (by simpa using h2)
  have h4 : stepPathRecursion f T 1 (fun p => p)
      (Function.update (fun p => if p = 0 then 0 else s) 1 0) =
        stepPathRecursion f T 1 (fun p => p) (fun p => if p = 0 then 0 else 0) := by
    refine stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs
      hp.update_one_zero (isStepPath_const le_rfl) (by simpa using h1.trans h2)
      (by simpa using h1.trans h2) (ae_of_all _ fun u => ?_)
    simp [stepPath_def]
  rw [h4, stepPathSecondDerivSecondMoment_of_one_interval f T (isStepPath_const le_rfl) (by simp)]
    at h3
  simpa using h3

/-- **The recursion at a small constant path for an activation of bounded oscillation.** The
statement is as in `eventually_stepPathRecursion_const_le`, and `f` may be discontinuous. -/
theorem eventually_stepPathRecursion_const_le_of_oscillation (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s →
      stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else s) ≤
        stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else 0) -
          s ^ 2 * (deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y))
            ∂gaussianReal 0 1)) 0 ^ 2 / 4 - ε) := by
  have hO := isBigO_of_oscillation hC
  have hT : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hf hC
    (s := √(1 - 1 / 2)) (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h1
  obtain ⟨h5, -, h6⟩ := (contDiff_succ_iff_deriv (n := 0)).1 h4
  have h := eventually_stepPathRecursion_const_le h3 (fun x => (h2 x).1) h5 (fun x => (h2 x).2)
    h6.continuous (1 / 2) hε
  have e := fun x => log_integral_exp_log_integral_exp hf hO (c := 0) one_half_pos.le hT x
  simp only [sub_zero, Real.sqrt_one, one_mul] at e
  simp only [e] at h
  filter_upwards [h, eventually_lt_nhds (one_half_pos (α := ℝ))] with s hs hs1 h7
  rw [stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const h7) (by simpa using hs1.le) hT,
    stepPathRecursion_eq_of_smoothing hf hO (isStepPath_const le_rfl) (T := 1 / 2) (by simp) hT]
  exact hs h7 hs1.le

/-- The field functional and the overlap at a small constant field path. -/
private theorem eventually_isingFieldFunctional_const (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s →
      isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else s) ≤
          isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else 0) -
            s ^ 2 * (1 / 4 - ε) ∧
        s * (1 - ε) ≤ ∫ z, Real.tanh (z * √s) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (1 / 2)
  have h5 := continuous_deriv_deriv_log_cosh_sub_const (1 / 2)
  have hM := deriv_deriv_log_integral_exp_log_cosh_sub (zero_le_one (α := ℝ)) 0
  simp only [sub_zero, Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hM
  have h6 := eventually_stepPathRecursion_const_le h1 h2 h3 h4 h5 1 hε
  have h7 := (continuous_const_path.tendsto 0).eventually (eventually_nhdsWithin_iff.1
    ((stepPathDerivSecondMoment_succ_sub_isLittleO h1 h2 h3 h4 h5 1 (k := 1) (p := 0) one_pos
      (fun p => p) (q₀ := fun p => if p = 0 then 0 else 0) rfl).def hε))
  filter_upwards [h6, h7, eventually_lt_nhds (one_pos (α := ℝ))] with s hs hs' hs1 h8
  have hp := isStepPath_const h8
  constructor
  · rw [isingFieldFunctional_eq_stepPathRecursion hp (T := 1) (by simpa using hs1.le),
      isingFieldFunctional_eq_stepPathRecursion (isStepPath_const le_rfl) (T := 1) (by simp)]
    have h9 := hs h8 hs1.le
    rwa [hM, one_pow] at h9
  · have h9 := hs' (by simpa using h8)
    rw [stepPathSecondDerivSecondMoment_of_one_interval _ _ (isStepPath_const le_rfl) (by simp),
      hM, stepPathDerivSecondMoment_log_cosh_sub hp (by simpa using hs1.le) le_rfl] at h9
    have h10 : fieldDerivSecondMoment 1 (fun p => p) (fun p => if p = 0 then 0 else s) 1 =
        ∫ z, Real.tanh (z * √s) ^ 2 ∂gaussianReal 0 1 := by
      rw [← fieldOverlapPath_const h8 (left_mem_Ico.2 one_pos),
        fieldOverlapPath_of_mem_Ico hp zero_lt_one (by simp)]
    have h11 : 0 ≤ stepPathDerivSecondMoment (fun x => Real.log (Real.cosh x) - 1 / 2) 1 1
        (fun p => p) (fun p => if p = 0 then 0 else s) 0 :=
      parisiDerivSecondMoment_nonneg _ _ _ _ _ _
    simp only [zero_add, h10, one_ne_zero, ite_false, ite_true, sub_zero, one_pow, mul_one,
      Real.norm_eq_abs, abs_of_nonneg h8] at h9
    linarith [(abs_le.1 h9).1]

/-- The strict inequality at the zero solution `r = 0`, `q = 0`. -/
private theorem perceptronParisiValue_lt_of_zero (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hα : 0 ≤ α)
    (hAT : 1 < α * deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + y))
      ∂gaussianReal 0 1)) 0 ^ 2) :
    perceptronParisiValue f α < perceptronRSFunctional f α 0 0 - Real.log 2 := by
  obtain ⟨ε, hε, hε1, hgain⟩ := exists_pos_error one_pos (by rwa [mul_one])
  have hφ := continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)
  have hφ0 : ∫ z, Real.tanh (z * √(0 : ℝ)) ^ 2 ∂gaussianReal 0 1 = 0 := by simp
  have hφt := hφ.tendsto 0
  rw [hφ0] at hφt
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((hφt.eventually
    (eventually_stepPathRecursion_const_le_of_oscillation hf hC hε)).and
      (eventually_isingFieldFunctional_const hε)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs : 0 < s := hs
  obtain ⟨h3, h4⟩ := h2 hs.le
  set t := ∫ z, Real.tanh (z * √s) ^ 2 ∂gaussianReal 0 1 with ht
  have ht0 : 0 ≤ t := (integral_tanh_sq_sqrt_mem_Icc s).1
  have ht1 : t ≤ s := integral_tanh_sq_sqrt_le hs.le
  have h5 := second_order_gain hε1 hgain hε hs (δ := t)
    (abs_le.2 ⟨by linarith, by linarith [mul_nonneg hε.le hs.le]⟩)
  have hO := isBigO_of_oscillation hC
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf hO
  have h6 := perceptronParisiValue_le_perceptronRSFunctional_sub_log_two hf hi he hα hs.le ht
  rw [perceptronRSFunctional_eq_stepPathRecursion_add f α hs.le ht0] at h6
  rw [perceptronRSFunctional_eq_stepPathRecursion_add f α le_rfl le_rfl]
  linarith [mul_le_mul_of_nonneg_left (h1 ht0) hα]

/-! ### The main theorem -/

/-- **Instability of the replica-symmetric solution.** Let `f` be measurable with
`|f x - f y| ≤ C (1 + |x - y|)`; this includes bounded functions and Lipschitz functions. Let
`r ≥ 0` and `q = 𝔼 tanh² (z √r)`, and let `F x = log 𝔼 exp f(x + √(1 - q) ξ)`. If
`α 𝔼 F''(√q z) ^ 2 𝔼 (1 - tanh² (z √r)) ^ 2 > 1`, then the variational value is strictly smaller
than the replica-symmetric functional at `(r, q)`, up to the constant `log 2` between the sum and
the mean over the spins. The second replica-symmetric equation is not needed. -/
theorem perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hr : 0 ≤ r)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hAT : 1 < α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) *
        ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1) :
    perceptronParisiValue f α < perceptronRSFunctional f α r q - Real.log 2 := by
  have hA : 0 ≤ ∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1 :=
    integral_nonneg fun _ => sq_nonneg _
  have hα : 0 ≤ α := by
    by_contra h
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hA) hB]
  rcases hr.eq_or_lt with rfl | hr
  · obtain rfl : q = 0 := by simpa using hq
    exact perceptronParisiValue_lt_of_zero hf hC hα (by simpa using hAT)
  · refine perceptronParisiValue_lt_of_pos hf hC hα hr hq
      (hB.lt_of_ne fun h => ?_) hAT
    rw [← h, mul_zero] at hAT
    exact absurd hAT (by norm_num)

/-- **A constant minimizer satisfies the Almeida–Thouless condition.** If `r ≥ 0`,
`q = 𝔼 tanh² (z √r)`, and the variational value is attained at the constant path `q`, then
`α 𝔼 F''(√q z) ^ 2 𝔼 (1 - tanh² (z √r)) ^ 2 ≤ 1`. -/
theorem mul_integral_mul_integral_le_one_of_const_minimizer (hf : Measurable f)
    (hC : ∀ x y, |f x - f y| ≤ C * (1 + |x - y|)) (hr : 0 ≤ r)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hmin : (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else q)) :
    α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - q) * y))
      ∂gaussianReal 0 1)) (√q * z) ^ 2 ∂gaussianReal 0 1) *
        ∫ z, (1 - Real.tanh (z * √r) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  by_contra h
  have h1 := perceptronParisiValue_lt_perceptronRSFunctional_of_one_lt hf hC hr hq (not_le.1 h)
  rw [← coe_perceptronRSFunctional_sub_log_two f α hr hq, EReal.coe_eq_coe_iff] at hmin
  exact h1.ne hmin

end SpinGlasses
