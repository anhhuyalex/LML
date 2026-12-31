/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SmoothApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.DerivativeTensorization
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzCutoff
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Real.Sqrt

/-!
# Inequalities of Bobkov's type: products and Lipschitz functions

Let `α` be a nonnegative continuous function. We consider the inequality
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for a probability measure `μ` and functions `f` with
values in `[0, 1]`. If it holds on the line for the measures `ν i`, then it holds on a Euclidean
space for the product measure in the coordinates of an orthonormal basis. If it holds for
continuously differentiable functions with a bounded derivative, and `μ` has no singular part, then
it holds for Lipschitz functions, and for locally Lipschitz functions with an integrable derivative.

For the Gaussian isoperimetric function `α` and the standard Gaussian measure this is Bobkov's
inequality. For `α (x) = c x (1 - x)` it gives bounds for the Cheeger constants of product measures.

## Main results

* `MeasureTheory.apply_integral_map_pi_orthonormalBasis_le`: product measures.
* `MeasureTheory.apply_integral_le_of_lipschitzWith`: Lipschitz functions.
* `MeasureTheory.apply_integral_le_of_locallyLipschitz`: locally Lipschitz functions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 10.13.
-/

public section

open Filter Set Function
open scoped NNReal Topology

namespace MeasureTheory

/-- **Inequalities of Bobkov's type for product measures.** Let the measures `ν i` on the line
satisfy `α (∫ g ∂ν i) ≤ ∫ √(α (g) ^ 2 + g' ^ 2) ∂ν i` for the continuously differentiable functions
`g` with values in `[0, 1]` and with a bounded derivative. Let `μ` be the law of `∑ i, x i • b i`
for an orthonormal basis `b` and independent coordinates `x i` with the laws `ν i`. Then
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for the functions `f` of the same type on the Euclidean
space. -/
theorem apply_integral_map_pi_orthonormalBasis_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (b : OrthonormalBasis ι ℝ E)
    {α : ℝ → ℝ} (hα : Continuous α) (hαn : ∀ x, 0 ≤ α x) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (h1 : ∀ i (g : ℝ → ℝ), ContDiff ℝ 1 g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      (∃ K, ∀ x, |deriv g x| ≤ K) →
        α (∫ x, g x ∂ν i) ≤ ∫ x, √(α (g x) ^ 2 + deriv g x ^ 2) ∂ν i)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hK : ∃ K, ∀ x, ‖fderiv ℝ f x‖ ≤ K) :
    α (∫ x, f x ∂(Measure.pi ν).map fun x => ∑ i, x i • b i) ≤
      ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂(Measure.pi ν).map fun x => ∑ i, x i • b i := by
  classical
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  obtain ⟨K, hK⟩ := hK
  obtain ⟨y, -, hy⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hα.continuousOn
  let T : (ι → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i).smulRight (b i)
  have hT : ⇑T = fun x => ∑ i, x i • b i := by ext x; simp [T]
  have hTs (i) : T (Pi.single i 1) = b i := by simp [hT, Pi.single_apply, ite_smul]
  have hd (x) : fderiv ℝ (f ∘ T) x = (fderiv ℝ f (T x)).comp T :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp x T.hasFDerivAt).fderiv
  have hn (x i) : ‖(fderiv ℝ (f ∘ T) x).comp (.single ℝ (fun _ => ℝ) i)‖ =
      ‖fderiv ℝ f (T x) (b i)‖ := by
    rw [← ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℝ) (fderiv ℝ f (T x) (b i))]
    congr 1
    ext
    simp [hd, hTs]
  have key := apply_integral_pi_le_of_contDiff hα.measurable hαn (fun x hx => hy hx) (K := K) ν
    (fun i g hg hg01 hgK => by
      simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using
        h1 i g hg hg01 ⟨K, fun y => by
          simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] using hgK y⟩)
    (hf.comp T.contDiff) (fun x => h01 _) fun i x => by
      rw [hn]
      exact ((fderiv ℝ f (T x)).le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hK _)
  simp only [hn, b.sum_sq_norm_apply_eq_norm_sq, comp_apply] at key
  have hfc := hf.continuous
  have hdc := hf.continuous_fderiv one_ne_zero
  rw [← hT, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ μ : Measure E} [μ₀.IsAddHaarMeasure]
  [IsProbabilityMeasure μ] {α : ℝ → ℝ} {f : E → ℝ}

/-- **From smooth functions to Lipschitz functions.** Let `μ` be absolutely continuous. If
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ‖f'‖ ^ 2) ∂μ` for all continuously differentiable functions `f` with
values in `[0, 1]` and with a bounded derivative, then this holds for all Lipschitz functions with
values in `[0, 1]`. The derivative exists almost everywhere by Rademacher's theorem. -/
theorem apply_integral_le_of_lipschitzWith (hμ : μ ≪ μ₀) (hα : Continuous α) (hαn : ∀ x, 0 ≤ α x)
    (hC1 : ∀ g : E → ℝ, ContDiff ℝ 1 g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      (∃ K, ∀ x, ‖fderiv ℝ g x‖ ≤ K) →
        α (∫ x, g x ∂μ) ≤ ∫ x, √(α (g x) ^ 2 + ‖fderiv ℝ g x‖ ^ 2) ∂μ)
    {K : ℝ≥0} (hf : LipschitzWith K f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    α (∫ x, f x ∂μ) ≤ ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ := by
  obtain ⟨y, -, hy⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hα.continuousOn
  obtain ⟨g, hgC, hgL, hgs, hg, hg'⟩ := hf.exists_seq_contDiff_tendsto μ₀
  have hg01 := hgs _ (convex_Icc 0 1) isClosed_Icc h01
  have hgK (n x) : ‖fderiv ℝ (g n) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hgL n)
  refine le_of_tendsto_of_tendsto' ((hα.tendsto _).comp
    (tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hgC n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => ?_) (.of_forall hg)))
    (tendsto_integral_of_dominated_convergence (fun _ => √(α y ^ 2 + K ^ 2))
      (fun n => ?_) (integrable_const _) (fun n => .of_forall fun x => ?_) ?_)
    fun n => hC1 _ ((hgC n).of_le (by simp)) (hg01 n) ⟨K, hgK n⟩
  · rw [Real.norm_of_nonneg (hg01 n x).1]
    exact (hg01 n x).2
  · have h1 := (hgC n).continuous
    have h2 := (hgC n).continuous_fderiv (by simp)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (hαn _) (hy (hg01 n x)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hgK n x) 2))
  · filter_upwards [hμ.ae_le hg'] with x hx
    exact ((((hα.tendsto _).comp (hg x)).pow 2).add (hx.norm.pow 2)).sqrt

/-- **From smooth functions to locally Lipschitz functions.** The conclusion of
`MeasureTheory.apply_integral_le_of_lipschitzWith` holds for a locally Lipschitz function with an
integrable derivative. If the derivative is not integrable, the right side of the inequality is
infinite, but the Bochner integral is zero. -/
theorem apply_integral_le_of_locallyLipschitz (hμ : μ ≪ μ₀) (hα : Continuous α)
    (hαn : ∀ x, 0 ≤ α x)
    (hC1 : ∀ g : E → ℝ, ContDiff ℝ 1 g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      (∃ K, ∀ x, ‖fderiv ℝ g x‖ ≤ K) →
        α (∫ x, g x ∂μ) ≤ ∫ x, √(α (g x) ^ 2 + ‖fderiv ℝ g x‖ ^ 2) ∂μ)
    (hf : LocallyLipschitz f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hi : Integrable (fun x => ‖fderiv ℝ f x‖) μ) :
    α (∫ x, f x ∂μ) ≤ ∫ x, √(α (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ := by
  obtain ⟨y, -, hy⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hα.continuousOn
  obtain ⟨φ, hφ, hφc, hφ1, hφe⟩ := exists_seq_lipschitzWith_hasCompactSupport_eventuallyEq_one E
  have hF (n) : ∃ K, LipschitzWith K fun x => φ n x • f x :=
    hf.exists_lipschitzWith_smul (hφ n).locallyLipschitz (hφc n)
  have hF01 (n x) : φ n x • f x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hφ1 n x).1 (h01 x).1,
      (mul_le_of_le_one_left (h01 x).1 (hφ1 n x).2).trans (h01 x).2⟩
  have hFc (n) : Continuous fun x => φ n x • f x := (hφ n).continuous.smul hf.continuous
  have he (x) : ∀ᶠ n in atTop, (fun x => φ n x • f x) =ᶠ[𝓝 x] f :=
    (hφe x).mono fun n h => h.mono fun y hy => by simp [hy]
  have hD : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ ∀ n, DifferentiableAt ℝ (φ n) x :=
    hμ.ae_le ((hf.locallyLipschitzOn.ae_differentiableAt_of_mem
      isOpen_univ |>.mono fun x h => h (mem_univ x)).and
        (ae_all_iff.2 fun n => (hφ n).ae_differentiableAt))
  refine le_of_tendsto_of_tendsto' ((hα.tendsto _).comp
    (tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hFc n).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => tendsto_nhds_of_eventually_eq ((he x).mono fun n h => h.eq_of_nhds))))
    (tendsto_integral_of_dominated_convergence
      (fun x => α y + (‖fderiv ℝ f x‖ + 1)) (fun n => ?_)
      ((integrable_const _).add (hi.add (integrable_const _))) (fun n => ?_)
      (.of_forall fun x => tendsto_nhds_of_eventually_eq
        ((he x).mono fun n h => by rw [h.eq_of_nhds, h.fderiv_eq])))
    fun n => apply_integral_le_of_lipschitzWith hμ hα hαn hC1
      (hF n).choose_spec (hF01 n)
  · rw [Real.norm_of_nonneg (hF01 n x).1]
    exact (hF01 n x).2
  · have h1 := (hFc n).measurable
    have h2 := (measurable_fderiv ℝ fun x => φ n x • f x).norm
    have h3 := hα.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hD] with x hx
    have h : ‖fderiv ℝ (fun x => φ n x • f x) x‖ ≤ ‖fderiv ℝ f x‖ + 1 := by
      rw [fderiv_fun_smul (hx.2 n) hx.1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hφ1 n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 n x).2
      · rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_of_nonneg (h01 x).1]
        exact (mul_le_of_le_one_left (h01 x).1 (norm_fderiv_le_of_lipschitz ℝ (hφ n))).trans
          (h01 x).2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_add_le_add_sqrt _ _).trans ?_
    rw [Real.sqrt_sq (hαn _), Real.sqrt_sq (norm_nonneg _)]
    exact add_le_add (hy (hF01 n x)) h

end MeasureTheory
