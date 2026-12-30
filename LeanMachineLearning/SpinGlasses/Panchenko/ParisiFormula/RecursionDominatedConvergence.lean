/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Algebra.Order.Group.AbsBetween
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable

/-!
# Dominated convergence for the Parisi recursion

Let the functions `F i` converge pointwise to `f`, and let `h ≤ F i ≤ g`, where `h`, `g` and `exp g`
are integrable for the Gaussian law of the last level. Then the values of the Parisi recursion for
`F i` converge to the value for `f`. The functions need not have linear growth: for example, `h` may
be a multiple of `-(1 + x ^ 2)`, such as the logarithm of a Gaussian tail.

## Main results

* `SpinGlasses.tendsto_parisiRecursion_of_dominated`: the convergence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

/-- If `v ≤ g` and `exp g(x + s y)` is integrable for a standard Gaussian `y`, then `exp v(x + s y)`
is integrable. -/
private theorem integrable_exp_comp_of_le {v g : ℝ → ℝ} (hv : Measurable v) (hvg : ∀ x, v x ≤ g x)
    {x s : ℝ} (hg : Integrable (fun y => Real.exp (g (x + s * y))) (gaussianReal 0 1)) :
    Integrable (fun y => Real.exp (v (x + s * y))) (gaussianReal 0 1) :=
  hg.mono' (hv.comp (by fun_prop)).exp.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (hvg _))

/-- **Dominated convergence for the Parisi recursion.** Let `S ^ 2` be the sum of the variances, and
let the weights be in `[0, 1]`. If `F i → f` pointwise and `h ≤ F i ≤ g`, where `h(x + S y)`,
`g(x + S y)` and `exp g(x + S y)` are integrable for a standard Gaussian `y`, then the values of the
recursion at `x` for `F i` converge to the value for `f`. -/
theorem tendsto_parisiRecursion_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} {f g h : ℝ → ℝ} (hF : ∀ i, Measurable (F i)) (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hhF : ∀ i x, h x ≤ F i x) (hFg : ∀ i x, F i x ≤ g x)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) {x : ℝ}, (∀ p < r, ζ p ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (fun y => h (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (g (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Tendsto (fun i => parisiRecursion (F i) r ζ δ x) l (𝓝 (parisiRecursion f r ζ δ x))
  | 0, _, _, x, _, _, _, _ => hlim x
  | r + 1, ζ, δ, x, hζ, hhi, hgi, hge => by
    rcases l.eq_or_neBot with rfl | _
    · exact tendsto_bot
    have hhf (x : ℝ) : h x ≤ f x := ge_of_tendsto' (hlim x) fun i => hhF i x
    have hfg (x : ℝ) : f x ≤ g x := le_of_tendsto' (hlim x) fun i => hFg i x
    have h0 := hζ 0 r.succ_pos
    have hhe := integrable_exp_comp_of_le hh (fun x => (hhf x).trans (hfg x)) hge
    obtain ⟨h1, -⟩ := (parisiRecursion_mem_Icc_of_integrable hh δ hζ hhi hhe).2 r rfl
    obtain ⟨h3, h4⟩ := (parisiRecursion_mem_Icc_of_integrable hg δ hζ hgi hge).2 r rfl
    have h4' := integrable_exp_mul_of_integrable_exp h4 h0
    have hsq := sq_sqrt_sum_range_succ r δ
    -- at almost every point of the first step the functions are integrable for the other steps
    have hae := ((integrable_and_integral_comp_add_mul_prod_gaussianReal hh hsq
      hhi).1.prod_right_ae.and (integrable_and_integral_comp_add_mul_prod_gaussianReal hg hsq
        hgi).1.prod_right_ae).and (integrable_and_integral_comp_add_mul_prod_gaussianReal hg.exp hsq
          hge).1.prod_right_ae
    have hζ' : ∀ p < r, ζ (p + 1) ∈ Set.Icc (0 : ℝ) 1 := fun p hp => hζ _ (Nat.succ_lt_succ hp)
    have hbd {v : ℝ → ℝ} (hv : Measurable v) (hhv : ∀ x, h x ≤ v x) (hvg : ∀ x, v x ≤ g x) :
        ∀ᵐ y ∂gaussianReal 0 1, parisiRecursion h r (fun p => ζ (p + 1)) (fun p => δ (p + 1))
            (x + δ 0 * y) ≤ parisiRecursion v r (fun p => ζ (p + 1)) (fun p => δ (p + 1))
              (x + δ 0 * y) ∧
          parisiRecursion v r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y) ≤
            parisiRecursion g r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y) := by
      filter_upwards [hae] with y ⟨⟨h5, h6⟩, h7⟩
      have hvi := integrable_of_le_of_le (hv.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ => hhv _) (ae_of_all _ fun _ => hvg _) h5 h6
      exact ⟨parisiRecursion_le_parisiRecursion_of_integrable hh hv hhv _ hζ' h5 hvi
        (integrable_exp_comp_of_le hv hvg h7),
        parisiRecursion_le_parisiRecursion_of_integrable hv hg hvg _ hζ' hvi h6 h7⟩
    simp only [parisiRecursion_succ]
    refine tendsto_logMeanExp_of_dominated (.of_forall fun i =>
      ((measurable_parisiRecursion (hF i) _ _ _).comp (by fun_prop)).aestronglyMeasurable)
      (fun _ => h1.abs.add h3.abs) h4' (.of_forall fun i => ?_) (.of_forall fun i => ?_) ?_ ?_
    · filter_upwards [hbd (hF i) (hhF i) (hFg i)] with y hy
      exact abs_le_abs_add_abs_of_le_of_le hy.1 hy.2
    · filter_upwards [hbd (hF i) (hhF i) (hFg i)] with y hy
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 h0.1)
    · refine h4'.mono' (((measurable_parisiRecursion hf _ _ _).comp
        (by fun_prop)).const_mul _).exp.aestronglyMeasurable ?_
      filter_upwards [hbd hf hhf hfg] with y hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 h0.1)
    · filter_upwards [hae] with y ⟨⟨h5, h6⟩, h7⟩
      exact tendsto_parisiRecursion_of_dominated hF hf hg hh hhF hFg hlim _ hζ' h5 h6 h7

end SpinGlasses
