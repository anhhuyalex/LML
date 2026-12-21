/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
public import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexFunctionalApproximation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

/-!
# Approximation of the function in the recursion of step paths

The value `V(q)` of the recursion of a step path is convex in the function `f`, because the weights
are nonnegative, and it is between `𝔼 f(√T G)` and `log 𝔼 exp f(√T G)`. So an approximation of `f`
almost everywhere, with a common bound of linear growth, approximates `V(q)` uniformly over all step
paths `q` with values at most `T`. In particular `f` may be replaced by a `C^∞` function with
compact support.

The source uses for this step that the recursion integrates `f` against a probability density that
is bounded by `exp (2 C)` if `|f| ≤ C` (Lemma 8.1). The convexity argument needs no bounded function
and no density.

## Main declarations

* `SpinGlasses.convexOn_stepPathRecursion`: convexity in the function.
* `SpinGlasses.abs_stepPathRecursion_sub_le_of_forall_abs_sub_le`: contraction in the supremum norm.
* `SpinGlasses.eventually_forall_abs_stepPathRecursion_sub_lt`: uniform approximation.
* `SpinGlasses.exists_contDiff_forall_abs_stepPathRecursion_sub_lt`: approximation by smooth
  functions with compact support.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped ContDiff NNReal

namespace SpinGlasses

variable {f g : ℝ → ℝ} {T : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- **The value of a step path is convex in the function.** -/
theorem convexOn_stepPathRecursion (h : IsStepPath k ζ q) (T : ℝ) :
    ConvexOn ℝ (measurableLinearGrowth : Set (ℝ → ℝ)) fun f => stepPathRecursion f T k ζ q :=
  convexOn_parisiRecursion_left _ 0 fun _ hp => h.weight_nonneg (Nat.lt_succ_iff.1 hp)

/-- **The value of a step path is a contraction in the supremum norm of the function.** -/
theorem abs_stepPathRecursion_sub_le_of_forall_abs_sub_le (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) {C : ℝ}
    (h : ∀ x, |f x - g x| ≤ C) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    |stepPathRecursion f T k ζ q - stepPathRecursion g T k ζ q| ≤ C :=
  abs_parisiRecursion_sub_le hf hfO hg hgO h _ _ _ _

/-- **Uniform approximation over all step paths.** If the measurable functions `g n` converge to `f`
almost everywhere under the Gaussian law with the variance `T`, and `|g n x| ≤ C (1 + |x|)`, then
the values `V(q)` for `g n` converge to the values for `f`, uniformly over the step paths `q` with
values at most `T`. -/
theorem eventually_forall_abs_stepPathRecursion_sub_lt (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) {g : ℕ → ℝ → ℝ} (hg : ∀ n, Measurable (g n)) {C : ℝ}
    (hgC : ∀ n x, |g n x| ≤ C * (1 + |x|)) (hT : 0 ≤ T)
    (hlim : ∀ᵐ x ∂gaussianReal 0 T.toNNReal, Tendsto (fun n => g n x) atTop (𝓝 (f x))) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ T →
      |stepPathRecursion (g n) T k ζ q - stepPathRecursion f T k ζ q| < ε := by
  have hmap : gaussianReal 0 T.toNNReal = (gaussianReal 0 1).map (√T * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg _ (NNReal.eq (by simp [hT]))
  have e : ∀ {F : ℝ → ℝ}, Measurable F →
      ∫ x, F x ∂gaussianReal 0 T.toNNReal = ∫ y, F (√T * y) ∂gaussianReal 0 1 := fun hF => by
    rw [hmap, integral_map (by fun_prop) hF.aestronglyMeasurable]
  have hB : ∀ t, Integrable (fun x => Real.exp (t * (C * (1 + |x|)))) (gaussianReal 0 T.toNNReal) :=
    fun t => by
      rw [hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
      simpa only [zero_add, Function.comp_def] using integrable_exp_mul_comp_gaussianReal_of_isBigO
        (U := fun x => C * (1 + |x|)) (by fun_prop) ((isBigO_refl _ _).const_mul_left C) t 0 √T
  have h := tendstoUniformly_of_convexOn_of_tendsto_ae (μ := gaussianReal 0 T.toNNReal)
    (ι := {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧ p.2.2 p.1 ≤ T})
    (V := measurableLinearGrowth)
    (Φ := fun p f => stepPathRecursion f T p.val.1 p.val.2.1 p.val.2.2)
    (fun p => convexOn_stepPathRecursion p.property.1 T)
    (fun p g hg => by
      rw [e hg.1]
      exact integral_le_stepPathRecursion hg.1 hg.2 p.property.1 p.property.2)
    (fun p g hg => by
      rw [e hg.1.exp]
      exact stepPathRecursion_le_log_integral_exp hg.1 hg.2 p.property.1 p.property.2)
    (f := f) (g := g) (B := fun x => C * (1 + |x|)) ⟨hf, hfO⟩
    (fun n => ⟨hg n, isBigO_top.2 ⟨C, fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)]
        using hgC n x⟩⟩) (fun n => (hg n).aestronglyMeasurable) (fun n => ae_of_all _ (hgC n))
    hB hlim
  filter_upwards [Metric.tendstoUniformly_iff.1 h ε hε] with n hn k ζ q hq hqT
  simpa only [Real.dist_eq, abs_sub_comm] using hn ⟨(k, ζ, q), hq, hqT⟩

/-- A measurable function of linear growth is the limit, almost everywhere, of `C^∞` functions with
compact support that satisfy one bound of linear growth. -/
theorem exists_seq_contDiff_tendsto_ae_of_isBigO (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) :
    ∃ (g : ℕ → ℝ → ℝ) (C : ℝ), (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ C * (1 + |x|)) ∧ ∀ᵐ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨C, hC, hfC⟩ := hfO.exists_abs_le_one_add_abs
  have hfl : LocallyIntegrable f volume :=
    (Continuous.locallyIntegrable (f := fun x : ℝ => C * (1 + |x|)) (by fun_prop)).mono
      hf.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * (1 + |x|))]
          using hfC x)
  obtain ⟨g, hg, hgc, hgb, hlim⟩ := hfl.exists_seq_contDiff_tendsto_ae
  refine ⟨g, 2 * C, hg, hgc, fun n x => hgb n x _ fun y hy => ?_, hlim⟩
  have h1 : |y| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub y x
    linarith [(Real.dist_eq y x ▸ Metric.mem_ball.1 hy : |y - x| < 1)]
  refine (hfC y).trans ?_
  have := mul_le_mul_of_nonneg_left h1 hC
  nlinarith [abs_nonneg x]

/-- **Smooth functions with compact support are enough:** for a measurable function `f` of linear
growth, a total variance `T > 0` and `ε > 0` there is a `C^∞` function with compact support whose
values `V(q)` are within `ε` of those of `f`, for all step paths `q` with values at most `T`. -/
theorem exists_contDiff_forall_abs_stepPathRecursion_sub_lt (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ T →
        |stepPathRecursion g T k ζ q - stepPathRecursion f T k ζ q| < ε := by
  obtain ⟨g, C, hg, hgc, hgC, hlim⟩ := exists_seq_contDiff_tendsto_ae_of_isBigO hf hfO
  obtain ⟨n, hn⟩ := (eventually_forall_abs_stepPathRecursion_sub_lt hf hfO
    (fun n => (hg n).continuous.measurable) hgC hT.le
    ((gaussianReal_absolutelyContinuous 0 (by simpa using hT)).ae_le hlim) hε).exists
  exact ⟨g n, hg n, hgc n, hn⟩

end SpinGlasses
