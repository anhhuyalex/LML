/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LocationDerivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.Commutation

/-!
# Smoothing by the Ornstein–Uhlenbeck semigroup

At a positive time `t`, the Ornstein–Uhlenbeck semigroup `P_t` averages a function against a
nondegenerate Gaussian law. So `P_t f` is of class `C^∞` for every measurable `f` of polynomial
growth, and the backward equation `∂_t P_t f = L (P_t f)` holds without any regularity of `f`. For a
`K`-Lipschitz `f`, the first derivative of `P_t f` is at most `K e^(-t)`, and the second derivative
is at most `K √(2/π) e^(-2t) / √(1 - e^(-2t))` in operator norm, in any dimension.

## Main results

* `ProbabilityTheory.contDiff_ouSemigroup`: smoothness at positive times.
* `ProbabilityTheory.hasDerivAt_ouSemigroup_of_growth`: the backward equation.
* `ProbabilityTheory.norm_fderiv_ouSemigroup_le` and
  `ProbabilityTheory.norm_fderiv_fderiv_ouSemigroup_le`: the bounds for Lipschitz functions.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 9.11.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter TauCeti.Probability
open scoped Topology RealInnerProductSpace NNReal ContDiff

namespace ProbabilityTheory

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The noise level `√(1 - e^(-2t))` is positive at positive times. -/
private theorem sqrt_one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < √(1 - exp (-2 * t)) :=
  Real.sqrt_pos.2 (by simpa using ht)

/-- A polynomial weight is dominated by an exponential. -/
private theorem one_add_pow_le_exp {C : ℝ} (hC : 0 ≤ C) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    C * (1 + u) ^ m ≤ C * exp (m * u) := by
  rw [exp_natCast_mul]
  gcongr
  linarith [add_one_le_exp u]

/-- Polynomial growth passes to averages against the Ornstein–Uhlenbeck kernel, with a constant
which does not depend on the time `t ≥ 0`. -/
theorem norm_integral_ouKernel_le_of_growth {g : EuclideanSpace ℝ ι → F} {C : ℝ} {m : ℕ}
    (hgC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ ι) :
    ‖∫ y, g y ∂ouKernel t x‖ ≤
      C * (∫ z, (1 + ‖z‖) ^ m ∂stdGaussian (EuclideanSpace ℝ ι)) * (2 + ‖x‖) ^ m := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC 0)
  have hi := IsGaussian.integrable_one_add_norm_pow (μ := stdGaussian (EuclideanSpace ℝ ι)) m
  rw [integral_ouKernel_eq_integral_stdGaussian]
  calc _ ≤ ∫ z, C * (2 + ‖x‖) ^ m * (1 + ‖z‖) ^ m ∂stdGaussian (EuclideanSpace ℝ ι) := by
        refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun z ↦ (hgC _).trans ?_)
        rw [mul_assoc, ← mul_pow]
        gcongr
        simpa using one_add_norm_exp_neg_smul_add_sqrt_smul_le
          (exp_le_one_iff.2 (neg_nonpos.2 ht)) x z
    _ = _ := by
        rw [integral_const_mul]
        ring

/-- **Smoothing by the Ornstein–Uhlenbeck kernel.** For a measurable `g` of polynomial growth and
`t > 0`, the average `x ↦ ∫ g d(ouKernel t x)` is differentiable, and its derivative does not
involve a derivative of `g`: with `σ = √(1 - e^(-2t))`, it is
`v ↦ (e^(-t) / σ) 𝔼 [⟪Z, v⟫ g(e^(-t) x + σ Z)]`. -/
theorem hasFDerivAt_integral_ouKernel_of_growth {g : EuclideanSpace ℝ ι → F}
    (hg : StronglyMeasurable g) {C : ℝ} {m : ℕ} (hgC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x ↦ ∫ y, g y ∂ouKernel t x)
      ((exp (-t) * (√(1 - exp (-2 * t)))⁻¹) •
        ∫ z, (innerSL ℝ z).smulRight (g (exp (-t) • x + √(1 - exp (-2 * t)) • z))
          ∂stdGaussian (EuclideanSpace ℝ ι)) x := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC 0)
  simp only [integral_ouKernel_eq_integral_stdGaussian]
  have h := (hasFDerivAt_integral_comp_add_smul_stdGaussian hg
    (fun y ↦ (hgC y).trans (one_add_pow_le_exp hC m (norm_nonneg y)))
    (sqrt_one_sub_exp_pos ht).ne' (exp (-t) • x)).comp x
      ((hasFDerivAt_id x).const_smul (exp (-t)))
  refine h.congr_fderiv ?_
  ext v
  simp [smul_smul]

/-- **The smoothing bound of the Ornstein–Uhlenbeck semigroup.** If `‖g‖ ≤ M`, the derivative of
`x ↦ ∫ g d(ouKernel t x)` has norm at most `√(2/π) M e^(-t) / √(1 - e^(-2t))`, in any dimension. -/
theorem norm_fderiv_integral_ouKernel_le {g : EuclideanSpace ℝ ι → F}
    (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fun x ↦ ∫ y, g y ∂ouKernel t x) x‖ ≤
      exp (-t) * (√(1 - exp (-2 * t)))⁻¹ * (√(2 / π) * M) := by
  have h := hasFDerivAt_integral_ouKernel_of_growth (C := M) (m := 0) hg (by simpa using hM) ht x
  rw [h.fderiv, norm_smul, norm_of_nonneg (by positivity)]
  gcongr
  exact norm_integral_innerSL_smulRight_stdGaussian_le fun z ↦ hM _

/-- Polynomial growth passes to the derivative of `x ↦ ∫ g d(ouKernel t x)`, with the same
exponent. -/
theorem exists_norm_fderiv_integral_ouKernel_le {g : EuclideanSpace ℝ ι → F}
    (hg : StronglyMeasurable g) {C : ℝ} {m : ℕ} (hgC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m)
    {t : ℝ} (ht : 0 < t) :
    ∃ D, ∀ x, ‖fderiv ℝ (fun x ↦ ∫ y, g y ∂ouKernel t x) x‖ ≤ D * (1 + ‖x‖) ^ m := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC 0)
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set a := exp (-t) * (√(1 - exp (-2 * t)))⁻¹
  refine ⟨a * (C * 2 ^ m * ∫ z, (1 + ‖z‖) ^ (m + 1) ∂γ), fun x ↦ ?_⟩
  rw [(hasFDerivAt_integral_ouKernel_of_growth hg hgC ht x).fderiv, norm_smul,
    norm_of_nonneg (by positivity), mul_assoc a]
  gcongr
  calc _ ≤ ∫ z, C * (2 * (1 + ‖x‖)) ^ m * (1 + ‖z‖) ^ (m + 1) ∂γ := by
        refine norm_integral_le_of_norm_le
          ((IsGaussian.integrable_one_add_norm_pow (m + 1)).const_mul _) (.of_forall fun z ↦ ?_)
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
        have h := one_add_norm_exp_neg_smul_add_sqrt_smul_le (R := 1)
          (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) x z
        calc _ ≤ (1 + ‖z‖) * (C * ((2 + 1 * ‖x‖) * (1 + ‖z‖)) ^ m) := by
              gcongr
              · linarith
              · exact (hgC _).trans (by gcongr)
          _ ≤ (1 + ‖z‖) * (C * ((2 * (1 + ‖x‖)) * (1 + ‖z‖)) ^ m) := by
              gcongr
              linarith [norm_nonneg x]
          _ = _ := by rw [mul_pow]; ring
    _ = _ := by rw [integral_const_mul, mul_pow]; ring

omit [NormedSpace ℝ F] in
/-- A function of polynomial growth is integrable for the Ornstein–Uhlenbeck kernel. -/
private theorem integrable_ouKernel_of_growth {g : EuclideanSpace ℝ ι → F}
    (hg : StronglyMeasurable g) {C : ℝ} {m : ℕ} (hgC : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ m)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : Integrable g (ouKernel t x) := by
  classical
  rw [ouKernel_apply]
  exact IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow hg.aestronglyMeasurable hgC

variable {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {m : ℕ}

/-- For a measurable `f` of polynomial growth, `P_t f` is differentiable at positive times. -/
theorem differentiable_ouSemigroup_of_growth (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (ouSemigroup t f) := by
  rw [funext (ouSemigroup_def t f)]
  exact fun x ↦ (hasFDerivAt_integral_ouKernel_of_growth hf hfC ht x).differentiableAt

/-- Polynomial growth passes to the derivative of `P_t f`, `t > 0`. -/
theorem exists_norm_fderiv_ouSemigroup_le (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t) :
    ∃ D, ∀ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ≤ D * (1 + ‖x‖) ^ m := by
  rw [funext (ouSemigroup_def t f)]
  exact exists_norm_fderiv_integral_ouKernel_le hf hfC ht

/-- The semigroup law for a measurable function of polynomial growth. -/
private theorem ouSemigroup_ouSemigroup_of_growth (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouSemigroup t (ouSemigroup s f) = ouSemigroup (s + t) f :=
  funext fun x ↦ ouSemigroup_ouSemigroup hs ht (integrable_ouKernel_of_growth hf hfC _ x)

/-- At positive times the derivative of `P_(s+t) f` is the average of the derivative of `P_s f`. -/
private theorem fderiv_ouSemigroup_add (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    fderiv ℝ (ouSemigroup (s + t) f) = fun x ↦
      exp (-t) • ∫ y, fderiv ℝ (ouSemigroup s f) y ∂ouKernel t x := by
  obtain ⟨D, hD⟩ := exists_norm_fderiv_ouSemigroup_le hf hfC hs
  ext1 x
  rw [← ouSemigroup_ouSemigroup_of_growth hf hfC hs.le ht]
  exact fderiv_ouSemigroup (differentiable_ouSemigroup_of_growth hf hfC hs) hD t x

/-- **The semigroup makes functions smooth.** For a measurable `f` of polynomial growth and
`t > 0`, `P_t f` is of class `C^∞`. -/
theorem contDiff_ouSemigroup (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (ouSemigroup t f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f C t with
  | zero =>
    simp only [CharP.cast_eq_zero, contDiff_zero]
    exact (differentiable_ouSemigroup_of_growth hf hfC ht).continuous
  | succ n ih =>
    have ht2 : 0 < t / 2 := by linarith
    obtain ⟨D, hD⟩ := exists_norm_fderiv_ouSemigroup_le hf hfC ht2
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
    refine ⟨differentiable_ouSemigroup_of_growth hf hfC ht, by simp, fun v ↦ ?_⟩
    have heq : (fun x ↦ fderiv ℝ (ouSemigroup t f) x v) = fun x ↦
        exp (-(t / 2)) * ouSemigroup (t / 2) (fun y ↦ fderiv ℝ (ouSemigroup (t / 2) f) y v) x := by
      ext x
      rw [← fderiv_ouSemigroup_apply (differentiable_ouSemigroup_of_growth hf hfC ht2) hD,
        ouSemigroup_ouSemigroup_of_growth hf hfC ht2.le ht2.le, add_halves]
    rw [heq]
    refine contDiff_const.mul (ih (C := D * ‖v‖) ?_ (fun y ↦ ?_) ht2)
    · exact (measurable_fderiv_apply_const ℝ _ v).stronglyMeasurable
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [mul_right_comm]
      gcongr
      exact hD y

/-- Polynomial growth passes to the second derivative of `P_t f`, `t > 0`. -/
theorem exists_norm_iteratedFDeriv_two_ouSemigroup_le (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t) :
    ∃ D, ∀ x, ‖iteratedFDeriv ℝ 2 (ouSemigroup t f) x‖ ≤ D * (1 + ‖x‖) ^ m := by
  have ht2 : 0 < t / 2 := by linarith
  obtain ⟨D₁, hD₁⟩ := exists_norm_fderiv_ouSemigroup_le hf hfC ht2
  have hm : StronglyMeasurable (fderiv ℝ (ouSemigroup (t / 2) f)) :=
    (measurable_fderiv ℝ _).stronglyMeasurable
  obtain ⟨D₂, hD₂⟩ := exists_norm_fderiv_integral_ouKernel_le hm hD₁ ht2
  refine ⟨exp (-(t / 2)) * D₂, fun x ↦ ?_⟩
  have heq := fderiv_ouSemigroup_add hf hfC ht2 ht2.le
  rw [add_halves] at heq
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, mul_assoc]
  rw [heq, fderiv_fun_const_smul
    (hasFDerivAt_integral_ouKernel_of_growth hm hD₁ ht2 x).differentiableAt]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [norm_of_nonneg (exp_nonneg _)]
  gcongr
  exact hD₂ x

/-- **The backward equation without regularity of the initial function.** For a measurable `f` of
polynomial growth and `t > 0`, `s ↦ P_s f x` has derivative `L (P_t f) x` at `t`. -/
theorem hasDerivAt_ouSemigroup_of_growth (hf : StronglyMeasurable f)
    (hfC : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ m) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ ouSemigroup s f x) (ouGenerator (ouSemigroup t f) x) t := by
  have ht2 : 0 < t / 2 := by linarith
  obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_two_ouSemigroup_le hf hfC ht2
  have hc : ContDiff ℝ 2 (ouSemigroup (t / 2) f) :=
    (contDiff_ouSemigroup hf hfC ht2).of_le (by simp)
  have hL : ouGenerator (ouSemigroup t f) x =
      ouSemigroup (t / 2) (ouGenerator (ouSemigroup (t / 2) f)) x := by
    rw [← ouGenerator_ouSemigroup (hc.differentiable (by simp))
        ((hc.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) hD ht2.le,
      ouSemigroup_ouSemigroup_of_growth hf hfC ht2.le ht2.le, add_halves]
  have h := hasDerivAt_ouSemigroup hc hD ht2 x
  rw [hL]
  refine (HasDerivAt.comp_sub_const t (t / 2)
    (by simpa only [sub_half] using h)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  rw [ouSemigroup_ouSemigroup_of_growth hf hfC ht2.le (sub_nonneg.2 hs.le), add_sub_cancel]

section Lipschitz

variable {K : ℝ≥0}

/-- The semigroup contracts Lipschitz constants by `e^(-t)`. -/
theorem lipschitzWith_ouSemigroup (hf : LipschitzWith K f) (t : ℝ) :
    LipschitzWith (K * (exp (-t)).toNNReal) (ouSemigroup t f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hint (x) := integrable_ouKernel_of_growth hf.continuous.stronglyMeasurable
    (hf.norm_le_max_mul_one_add_norm_pow one_ne_zero) t x
  simp only [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian, dist_eq_norm]
  have hint' (x : EuclideanSpace ℝ ι) : Integrable
      (fun z ↦ f (exp (-t) • x + √(1 - exp (-2 * t)) • z))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have h := hint x
    rw [ouKernel_apply_eq_map] at h
    exact h.comp_measurable (by fun_prop)
  rw [← integral_sub (hint' x) (hint' y)]
  refine (norm_integral_le_of_norm_le_const (C := K * (exp (-t) * ‖x - y‖))
    (.of_forall fun z ↦ ?_)).trans_eq ?_
  · refine (hf.norm_sub_le _ _).trans_eq ?_
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, norm_of_nonneg (exp_nonneg _)]
  · simp [exp_nonneg, mul_assoc]

/-- The derivative of `P_t f` is at most `K e^(-t)` for a `K`-Lipschitz function `f`. -/
theorem norm_fderiv_ouSemigroup_le (hf : LipschitzWith K f) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (ouSemigroup t f) x‖ ≤ K * exp (-t) := by
  simpa [exp_nonneg] using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_ouSemigroup hf t)

/-- **The Hessian of the semigroup on Lipschitz functions.** If `f` is `K`-Lipschitz, then for
`t > 0` the second derivative of `P_t f` has operator norm at most
`K √(2/π) e^(-2t) / √(1 - e^(-2t))`, in any dimension. -/
theorem norm_fderiv_fderiv_ouSemigroup_le (hf : LipschitzWith K f) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x‖ ≤
      K * √(2 / π) * (exp (-2 * t) / √(1 - exp (-2 * t))) := by
  have hfm := hf.continuous.stronglyMeasurable
  have hfC := hf.norm_le_max_mul_one_add_norm_pow one_ne_zero
  -- split `t = s + (t - s)`: the factor `P_s` makes `f` smooth and the factor `P_(t-s)` gives the
  -- bound; then let `s` tend to `0`
  have key : ∀ s ∈ Set.Ioo 0 t, ‖fderiv ℝ (fderiv ℝ (ouSemigroup t f)) x‖ ≤
      exp (-(t - s)) * (exp (-(t - s)) * (√(1 - exp (-2 * (t - s))))⁻¹ *
        (√(2 / π) * (K * exp (-s)))) := by
    intro s ⟨hs, hst⟩
    have hm : StronglyMeasurable (fderiv ℝ (ouSemigroup s f)) :=
      (measurable_fderiv ℝ _).stronglyMeasurable
    have hb := norm_fderiv_ouSemigroup_le hf s
    conv_lhs => rw [← add_sub_cancel s t]
    rw [fderiv_ouSemigroup_add hfm hfC hs (sub_nonneg.2 hst.le), fderiv_fun_const_smul
      (hasFDerivAt_integral_ouKernel_of_growth (m := 0) hm (by simpa using hb)
        (sub_pos.2 hst) x).differentiableAt]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_of_nonneg (exp_nonneg _)]
    gcongr
    exact norm_fderiv_integral_ouKernel_le hm hb (sub_pos.2 hst) x
  have hlim : Tendsto (fun s ↦ exp (-(t - s)) * (exp (-(t - s)) *
      (√(1 - exp (-2 * (t - s))))⁻¹ * (√(2 / π) * (K * exp (-s))))) (𝓝[>] 0)
      (𝓝 (exp (-(t - 0)) * (exp (-(t - 0)) *
        (√(1 - exp (-2 * (t - 0))))⁻¹ * (√(2 / π) * (K * exp (-0)))))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    have h0 : √(1 - exp (-2 * (t - 0))) ≠ 0 := by simpa using (sqrt_one_sub_exp_pos ht).ne'
    fun_prop (disch := assumption)
  refine (ge_of_tendsto hlim ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT ht] with s hs using key s hs
  · rw [show -2 * t = -t + -t by ring, exp_add]
    simp only [sub_zero, neg_zero, exp_zero, div_eq_mul_inv]
    rw [show -2 * t = -t + -t by ring, exp_add]
    ring

end Lipschitz

end ProbabilityTheory
