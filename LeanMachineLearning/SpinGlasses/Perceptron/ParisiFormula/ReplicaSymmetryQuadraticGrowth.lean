/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.ForMathlib.Analysis.Calculus.LipschitzApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDominatedConvergence
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionQuadraticCurvature
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Curvature bounds for activations of quadratic growth

Let `f` be twice differentiable. There are two cases in which `f` has a curvature bound in the sense
of `HasCurvatureBound` without a bound of `f'`.

* If `|f''| ≤ L` and `L < 1`, then `L / (1 - L)` is a curvature bound. The condition `L < 1` ensures
  that `exp f(G)` is integrable, and the function `f x = L x² / 2` shows that the bound is sharp.
* If `f` is concave with `-L ≤ f'' ≤ 0`, then `L` is a curvature bound, for every `L`.

So the theorems on replica symmetry in `ReplicaSymmetryCurvature` hold for these activations: a
constant path is a minimizer if `α` times the square of the curvature bound is at most `1`, and the
variational value is annealed if `f` is also even. The proof approximates `f` by Lipschitz functions
with the same bounds of the second derivative.

## Main results

* `SpinGlasses.HasCurvatureBound.of_abs_deriv_deriv_le`: the bound `L / (1 - L)`.
* `SpinGlasses.HasCurvatureBound.of_deriv_deriv_mem_Icc_neg`: concave functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {A B L : ℝ}

/-- A function between `-(a + b |x| + A x² / 2)` and `a + b |x| + B x² / 2` with `B < 1` and its
exponential are integrable for the Gaussian law. The two bounds have the same property. -/
private theorem integrable_quadratic_envelope (a b : ℝ) (hB : B < 1) :
    Integrable (fun x => a + b * |x| + A / 2 * x ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun x => Real.exp (a + b * |x| + B / 2 * x ^ 2)) (gaussianReal 0 1) := by
  have h1 := (TauCeti.integrable_pow_gaussianReal 0 1 1).abs
  have h2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  simp only [pow_one] at h1
  refine ⟨((integrable_const a).add (h1.const_mul b)).add (h2.const_mul _), ?_⟩
  -- `b |x| ≤ b² / (1 - B) + (1 - B) x² / 4`
  have hB' : 0 < 1 - B := sub_pos.2 hB
  refine ((integrable_exp_mul_sq_gaussianReal (l := (1 + B) / 4) (by linarith)).const_mul
    (Real.exp (a + b ^ 2 / (1 - B)))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : b * |x| ≤ b ^ 2 / (1 - B) + (1 - B) / 4 * x ^ 2 := by
    have h4 : 0 ≤ (b - (1 - B) / 2 * |x|) ^ 2 / (1 - B) := by positivity
    have h5 : (b - (1 - B) / 2 * |x|) ^ 2 / (1 - B) =
        b ^ 2 / (1 - B) + (1 - B) / 4 * x ^ 2 - b * |x| := by
      rw [← sq_abs x]
      field_simp
      ring
    linarith
  linarith

/-- **Curvature bounds pass to functions of quadratic growth.** Let `-A ≤ f'' ≤ B` with `0 ≤ A` and
`0 ≤ B < 1`. If `L` is a curvature bound for all smooth Lipschitz functions whose second derivatives
have the same bounds `-A` and `B`, then `L` is a curvature bound for `f`. -/
theorem HasCurvatureBound.of_forall_lipschitz (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B < 1)
    (hAB : ∀ x, deriv (deriv f) x ∈ Icc (-A) B)
    (h : ∀ (g : ℝ → ℝ) (D : ℝ), Differentiable ℝ g → (∀ x, |deriv g x| ≤ D) →
      Differentiable ℝ (deriv g) → (∀ x, deriv (deriv g) x ∈ Icc (-A) B) →
        ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
          ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1 → ∀ x,
            |deriv (deriv (parisiRecursion g r ζ δ)) x| ≤ L) :
    HasCurvatureBound f L := by
  have hfb := mem_Icc_of_deriv_deriv_mem_Icc hf hf' hAB le_rfl le_rfl
  obtain ⟨g, hg, hlim⟩ := exists_lipschitz_approximation_of_deriv_deriv_mem_Icc hf hf' hA hB hAB
  have hm := hf.continuous.measurable
  have hl := (integrable_quadratic_envelope (A := A) |f 0| |deriv f 0| hB1).1.neg
  obtain ⟨hu, hue⟩ := integrable_quadratic_envelope (A := B) |f 0| |deriv f 0| hB1
  refine ⟨hm, integrable_of_le_of_le hm.aestronglyMeasurable (ae_of_all _ fun x => (hfb x).1)
    (ae_of_all _ fun x => (hfb x).2) hl hu, hue.mono' hm.exp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_), g, fun n => ?_, fun k ζ q hq hq1 => ?_⟩
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (hfb x).2
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hg n
    exact ⟨h1, h2, ⟨_, h3⟩, h4, h _ _ h2 h3 h4 h5⟩
  · simp only [stepPathRecursion_def]
    have hs : ∑ p ∈ Finset.range (k + 1), √(Function.update q (k + 1) 1 (p + 1) - q p) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun p hp => Real.sq_sqrt (hq.increment_nonneg hq1
        (Finset.mem_range.1 hp))).trans hq.sum_increment
    exact tendsto_parisiRecursion_of_dominated (fun n => (hg n).2.1.continuous.measurable) hm
      (by fun_prop) (by fun_prop) (fun n x => ((hg n).2.2.2.2.2 x).1)
      (fun n x => ((hg n).2.2.2.2.2 x).2) hlim _ hq.weight_mem_Icc
      (by simpa only [hs, Real.sqrt_one, one_mul, zero_add, Pi.neg_def] using hl)
      (by simpa only [hs, Real.sqrt_one, one_mul, zero_add] using hu)
      (by simpa only [hs, Real.sqrt_one, one_mul, zero_add] using hue)

/-- **The curvature bound for `|f''| ≤ L < 1`** is `L / (1 - L)`. The function `f` need not be even
or convex, and it may have quadratic growth. -/
theorem HasCurvatureBound.of_abs_deriv_deriv_le (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hL : ∀ x, |deriv (deriv f) x| ≤ L) (hL1 : L < 1) :
    HasCurvatureBound f (L / (1 - L)) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  refine .of_forall_lipschitz hf hf' hL0 hL0 hL1 (fun x => abs_le.1 (hL x))
    fun g D h1 h2 h3 h4 r ζ δ hζ hδ x => ?_
  have h5 := mul_le_of_le_one_left hL0 hδ
  exact (abs_deriv_deriv_parisiRecursion_le_div h1 h2 h3 (fun x => abs_le.2 (h4 x)) δ hζ
    (h5.trans_lt hL1) x).trans (div_le_div_of_nonneg_left hL0 (sub_pos.2 hL1) (by linarith))

/-- **The curvature bound for a concave function** with `-L ≤ f'' ≤ 0` is `L`. The number `L` may be
larger than `1`. -/
theorem HasCurvatureBound.of_deriv_deriv_mem_Icc_neg (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hL : ∀ x, deriv (deriv f) x ∈ Icc (-L) 0) :
    HasCurvatureBound f L := by
  have hL0 : 0 ≤ L := by linarith [(hL 0).1, (hL 0).2]
  refine .of_forall_lipschitz hf hf' hL0 le_rfl one_pos hL
    fun g D h1 h2 h3 h4 r ζ δ hζ _ x => ?_
  exact abs_deriv_deriv_parisiRecursion_le_of_concaveOn h1 h2 h3
    (fun x => abs_le.2 ⟨(h4 x).1, (h4 x).2.trans hL0⟩)
    (concaveOn_univ_of_deriv2_nonpos h1 h3 fun x => (h4 x).2) (fun x => (h4 x).1) δ
    (fun p hp => (hζ p hp).1) x

end SpinGlasses
