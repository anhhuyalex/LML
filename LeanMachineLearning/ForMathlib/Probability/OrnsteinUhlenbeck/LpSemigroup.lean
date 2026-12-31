/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.MarkovChain.KernelSemigroup
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Smoothing
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.BackwardEquation
import TauCeti.Probability.OrnsteinUhlenbeck.Mehler
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.OrnsteinUhlenbeck.Variance

/-!
# The Ornstein–Uhlenbeck semigroup on `L^p` of the Gaussian law

Let `γ` be the standard Gaussian law of `ℝⁿ`. The Ornstein–Uhlenbeck kernels form a strongly
continuous contraction semigroup on `L^p(γ)` for `1 ≤ p < ∞`. This file identifies its generator on
the functions `f` of class `C²` whose second derivative has polynomial growth: they are in the
domain, and the generator maps `f` to `Δ f - ⟪x, ∇ f⟫`. For `p = 2` the generator is symmetric, the
Poincaré inequality `Var f ≤ -⟪A f, f⟫` holds on its whole domain, and the variance of every square
integrable function is the integral over time of the Dirichlet form.

## Main definitions

* `ProbabilityTheory.ouLpSemigroup`: the semigroup.

## Main results

* `ProbabilityTheory.toLp_mem_graph_generator_ouLpSemigroup`: the generator on `C²` functions.
* `ProbabilityTheory.variance_le_neg_inner_generator_ouLpSemigroup`: the Poincaré inequality on the
  domain of the generator.
* `ProbabilityTheory.exists_integral_neg_two_mul_inner_ouLpSemigroup_eq_variance`: the variance as
  an integral of the Dirichlet form.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 2.22 and
  Corollary 2.30.
-/

public section

open MeasureTheory Filter TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- As `t → 0`, the averages of a bounded continuous function under the Ornstein–Uhlenbeck kernels
converge to the function. -/
theorem tendsto_integral_ouKernel_zero (g : EuclideanSpace ℝ ι →ᵇ E) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun t : ℝ ↦ ∫ y, g y ∂ouKernel t x) (𝓝 0) (𝓝 (g x)) := by
  rw [show g x = ∫ _, g x ∂stdGaussian (EuclideanSpace ℝ ι) by simp]
  simp only [integral_ouKernel_eq_integral_stdGaussian]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖g‖)
    (.of_forall fun t ↦ (g.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun t ↦ .of_forall fun z ↦ g.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun z ↦ ?_)
  have h : Continuous fun t : ℝ ↦
      g (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z) := g.continuous.comp (by fun_prop)
  exact h.tendsto' 0 _ (by simp)

/-- **The Ornstein–Uhlenbeck semigroup on `L^p(γ)`**, `1 ≤ p < ∞`, for the standard Gaussian law
`γ`. -/
noncomputable def ouLpSemigroup (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    StronglyContinuousSemigroup (Lp E p (stdGaussian (EuclideanSpace ℝ ι))) :=
  Kernel.lpSemigroup (κ := fun t : ℝ≥0 ↦ ouKernel (ι := ι) t) hp
    (fun t ↦ invariant_ouKernel t.coe_nonneg)
    (fun s t ↦ by rw [ouKernel_comp t.coe_nonneg s.coe_nonneg, NNReal.coe_add, add_comm])
    (fun g ↦ .of_forall fun x ↦
      (tendsto_integral_ouKernel_zero g x).comp (NNReal.continuous_coe.tendsto' 0 0 rfl))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

/-- The values of the Ornstein–Uhlenbeck semigroup on `L^p(γ)`. -/
theorem coeFn_ouLpSemigroup (t : ℝ≥0) (f : Lp E p (stdGaussian (EuclideanSpace ℝ ι))) :
    ouLpSemigroup ι E hp t f =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun x ↦ ∫ y, f y ∂ouKernel t x :=
  Kernel.coeFn_lpSemigroup ..

/-- The Ornstein–Uhlenbeck semigroup consists of contractions. -/
theorem norm_ouLpSemigroup_le_one (t : ℝ≥0) : ‖ouLpSemigroup ι E hp t‖ ≤ 1 :=
  Kernel.norm_lpSemigroup_le_one ..

/-- Growth of the increments of the semigroup: if `f` is of class `C²` and its second derivative has
polynomial growth, then `|P_t f x - f x| ≤ t D (2 + ‖x‖) ^ k`. -/
theorem exists_abs_ouSemigroup_sub_le {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ}
    {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∃ D : ℝ, ∃ k : ℕ, 0 ≤ D ∧ ∀ t, 0 ≤ t → ∀ x,
      ‖ouSemigroup t f x - f x‖ ≤ D * (2 + ‖x‖) ^ k * t := by
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_fderiv_le_mul_one_add_norm_pow_succ hf₂
  have hL := norm_ouGenerator_le hf₁ hf₂
  set K := Fintype.card ι * C + (‖fderiv ℝ f 0‖ + C)
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hL 0)
  refine ⟨K * ∫ z, (1 + ‖z‖) ^ max m (m + 1 + 1) ∂stdGaussian (EuclideanSpace ℝ ι),
    max m (m + 1 + 1), mul_nonneg hK (integral_nonneg fun z ↦ by positivity), fun t ht x ↦ ?_⟩
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ hasDerivWithinAt_ouSemigroup hf hf₂ hs x)
    (fun s hs ↦ by
      rw [ouSemigroup_def]
      exact norm_integral_ouKernel_le_of_growth hL hs x) Set.self_mem_Ici ht
  rwa [sub_zero, Real.norm_of_nonneg ht, ouSemigroup_zero] at h

omit [Fact (1 ≤ p)] in
/-- If `f` is of class `C²` and its second derivative has polynomial growth, then `f` and
`L f = Δ f - ⟪x, ∇ f⟫` are in `L^p(γ)` for every finite `p`. -/
theorem memLp_and_memLp_ouGenerator (hp : p ≠ ∞) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} {m : ℕ}
    (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) :
    MemLp f p (stdGaussian (EuclideanSpace ℝ ι)) ∧
      MemLp (ouGenerator f) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hf₁ := ((hf.fderiv_right (m := 1) le_rfl).differentiable
    one_ne_zero).norm_fderiv_le_mul_one_add_norm_pow_succ hf₂
  exact ⟨IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      hf.continuous.aestronglyMeasurable
      ((hf.differentiable two_ne_zero).norm_le_mul_one_add_norm_pow_succ hf₁) hp,
    IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      hf.continuous_ouGenerator.aestronglyMeasurable (norm_ouGenerator_le hf₁ hf₂) hp⟩

/-- **The generator of the Ornstein–Uhlenbeck semigroup.** A function `f` of class `C²` whose second
derivative has polynomial growth is in the domain of the generator on `L^p(γ)`, `1 ≤ p < ∞`, and its
image is `L f = Δ f - ⟪x, ∇ f⟫`. -/
theorem toLp_mem_graph_generator_ouLpSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C : ℝ} {m : ℕ} (hf₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ((memLp_and_memLp_ouGenerator hp hf hf₂).1.toLp f,
      (memLp_and_memLp_ouGenerator hp hf hf₂).2.toLp (ouGenerator f)) ∈
        (ouLpSemigroup ι ℝ hp).generator.graph := by
  obtain ⟨D, k, hD, h⟩ := exists_abs_ouSemigroup_sub_le hf hf₂
  have hM : MemLp (fun x : EuclideanSpace ℝ ι ↦ D * (2 + ‖x‖) ^ k) p
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
      (g := fun x : EuclideanSpace ℝ ι ↦ D * (2 + ‖x‖) ^ k) (C := D * 2 ^ k) (m := k)
      (by fun_prop) (fun x ↦ ?_) hp
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow]
    gcongr
    linarith [norm_nonneg x]
  refine Kernel.toLp_mem_graph_generator_lpSemigroup _ _ _ _ _ _ hM.eNorm ?_
    (.of_forall fun x ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine .of_forall fun x ↦ eNorm_le_iff_norm_le.2 ?_
    have ht' : (0 : ℝ) < t := ht
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le]
    rw [inv_mul_le_iff₀ ht', ← ouSemigroup_def, mul_comm (t : ℝ)]
    exact (h t ht'.le x).trans (by gcongr; exact Real.le_norm_self _)
  · have h0 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
      (hasDerivWithinAt_ouSemigroup hf hf₂ le_rfl x).Ioi_of_Ici
    have h1 := h0.comp (NNReal.map_coe_nhdsGT 0).le
    simpa only [slope_def_module, Function.comp_def, ouSemigroup_zero, sub_zero,
      ouSemigroup_def (_ : ℝ≥0)] using h1

section L2

/-- The generator of the Ornstein–Uhlenbeck semigroup on `L²(γ)` is symmetric. -/
theorem isFormalAdjoint_generator_ouLpSemigroup :
    (ouLpSemigroup ι ℝ (p := 2) ENNReal.ofNat_ne_top).generator.IsFormalAdjoint
      (ouLpSemigroup ι ℝ (p := 2) ENNReal.ofNat_ne_top).generator :=
  Kernel.isFormalAdjoint_generator_lpSemigroup (fun t ↦ isReversible_ouKernel t.coe_nonneg) _ _

/-- **Gaussian Poincaré inequality on the domain of the generator**: `Var f ≤ -⟪A f, f⟫` for every
`f` in the domain of the generator `A` of the Ornstein–Uhlenbeck semigroup on `L²(γ)`. -/
theorem variance_le_neg_inner_generator_ouLpSemigroup
    (f : (ouLpSemigroup ι ℝ (p := 2) ENNReal.ofNat_ne_top).generator.domain) :
    Var[(f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))); stdGaussian (EuclideanSpace ℝ ι)] ≤
      -⟪(ouLpSemigroup ι ℝ (p := 2) ENNReal.ofNat_ne_top).generator f,
        (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι)))⟫ := by
  have h := (Kernel.variance_integral_le_exp_iff (κ := fun t : ℝ≥0 ↦ ouKernel (ι := ι) t)
    (fun t ↦ invariant_ouKernel t.coe_nonneg) _ _ 1).1 (fun t f hf ↦ ?_) f
  · rw [one_mul] at h
    exact h
  · simpa [funext (ouSemigroup_def (t : ℝ) f)] using variance_ouSemigroup_le t.coe_nonneg hf

/-- **Integral representation of the Gaussian variance**, for every square integrable `f`:
`Var f = 2 ∫₀^∞ -⟪A P_t f, P_t f⟫ dt`, where `A` is the generator of the Ornstein–Uhlenbeck
semigroup `P_t` on `L²(γ)`. -/
theorem exists_integral_neg_two_mul_inner_ouLpSemigroup_eq_variance
    (f : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    let S := ouLpSemigroup ι ℝ (p := 2) ENNReal.ofNat_ne_top
    ∃ u : ℝ → Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι)),
      (∀ t, 0 < t → (S.realOperator t f, u t) ∈ S.generator.graph) ∧
      IntegrableOn (fun t ↦ -2 * ⟪u t, S.realOperator t f⟫) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, -2 * ⟪u t, S.realOperator t f⟫ =
        Var[f; stdGaussian (EuclideanSpace ℝ ι)] := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  refine Kernel.exists_integral_neg_two_mul_inner_eq_variance
    (fun t ↦ isReversible_ouKernel t.coe_nonneg) _ _ ?_
  have hf := Lp.memLp f
  have hvar : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * t) * Var[f; γ]) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ≥0 ↦ -2 * (t : ℝ)) atTop atBot :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h).mul_const Var[f; γ]
  have h2 : Tendsto (fun t : ℝ≥0 ↦ eVar[ouSemigroup t f; γ]) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hvar)
      (fun _ ↦ zero_le) fun t ↦ ?_
    have hm := memLp_ouSemigroup t.coe_nonneg one_le_two hf
    rw [← hm.ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (variance_ouSemigroup_le t.coe_nonneg hf)
  have h3 := h2.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  refine h3.congr fun t ↦ ?_
  have hm := memLp_ouSemigroup t.coe_nonneg one_le_two hf
  rw [hm.aestronglyMeasurable.evariance_eq_eLpNorm_sub_integral_sq, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul,
    integral_ouSemigroup t.coe_nonneg (hf.integrable one_le_two)]
  norm_num [γ, ouSemigroup_def]

end L2

end ProbabilityTheory
