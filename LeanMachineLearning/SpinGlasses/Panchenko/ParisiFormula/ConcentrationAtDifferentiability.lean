/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableDerivativeInterval
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GaussianPerturbation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison

/-!
# The Ghirlanda–Guerra identities without a perturbation

If the limit of the free energies is differentiable in the coefficient of one term of the energy,
then this term is concentrated for the Gibbs measure. If the term is Gaussian, then Gaussian
integration by parts gives the Ghirlanda–Guerra identities for the covariance of this term. The
results hold for all random energies on finite sets, along any filter.

The book first compares two replicas and then the Gibbs mean with its expectation. Here the term is
compared with the derivative of the limit, by the bounds of `ObservableDerivativeInterval.lean`.
They do not need the convexity of the free energy.

## Main declarations

* `ProbabilityTheory.tendsto_div_integral_integral_abs_sub_count_tilted`: Theorem 3.8 for a general
  energy.
* `ProbabilityTheory.tendsto_div_integral_integral_abs_sub_count_tilted_of_affine`: the same if an
  affine function of the coefficient is subtracted from the free energy.
* `ProbabilityTheory.tendsto_div_sqrt_integral_integral_abs_sub_gaussian`: Theorem 3.8 for a
  Gaussian term.
* `SpinGlasses.tendsto_gibbs_replica_defect_of_differentiableAt`: Corollary 3.2.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace ProbabilityTheory

section

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {Ω₀ Ω : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)] [∀ i, MeasurableSpace (Ω i)]
  {P₀ : ∀ i, Measure (Ω₀ i)} [∀ i, IsProbabilityMeasure (P₀ i)] {P : ∀ i, Measure (Ω i)}

/-- **The energy of one term is concentrated at a point of differentiability of the limiting free
energy** (Panchenko, Theorem 3.8). Let `φ i x` be the free energy of `X i + x b i`, for random
functions `X i` and `b i` on finite sets, and let `n i → ∞`. Suppose that `𝔼 φ i x / n i` converges
to `p x` for every `x`, that `𝔼|φ i x - 𝔼 φ i x| = o(n i)` for every `x`, and that `p` is
differentiable at `t`. Then `𝔼⟨|b i - 𝔼⟨b i⟩|⟩ = o(n i)` for the Gibbs measure with the coefficient
`t`. -/
theorem tendsto_div_integral_integral_abs_sub_count_tilted
    {X b : ∀ i, Ω₀ i → α i → ℝ}
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P₀ i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P₀ i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P₀ i))
    {φ : ∀ i, ℝ → Ω₀ i → ℝ}
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a))) {n : ι → ℝ}
    (hn : Tendsto n l atTop) {p : ℝ → ℝ} {t : ℝ}
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P₀ i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P₀ i| ∂P₀ i) / n i) l (𝓝 0))
    (hd : DifferentiableAt ℝ p t) {m : ι → ℝ}
    (hm : ∀ i, m i = ∫ ω, ∫ a, b i ω a
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P₀ i) :
    Tendsto (fun i => (∫ ω, ∫ a, |b i ω a - m i|
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P₀ i) / n i) l (𝓝 0) := by
  have h := (tendsto_integral_integral_abs_div_sub_of_hasDerivAt hX hb hZ hφ hn hp hv
    hd.hasDerivAt).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hn.eventually_ge_atTop 0] with i hi
    exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) hi
  filter_upwards [hn.eventually_gt_atTop 0, hX, hb] with i hi hX hb
  rw [div_le_iff₀ hi, hm]
  refine (integral_integral_abs_sub_integral_count_tilted_le
    (E := fun ω c => X i ω c + t * b i ω c)
    (fun a => (hX a).add ((hb a).aemeasurable.const_mul t)) hb (n i * deriv p t)).trans_eq ?_
  have hscale (z : ℝ) : |z - n i * deriv p t| = n i * |z / n i - deriv p t| := by
    rw [← abs_of_pos hi, ← abs_mul, abs_of_pos hi]
    congr 1
    field_simp
  simp only [hscale, integral_const_mul]
  rw [mul_left_comm, mul_comm (n i)]

/-- **The energy of one term is concentrated, after the subtraction of an affine function.** This is
`tendsto_div_integral_integral_abs_sub_count_tilted` if only the difference of the mean free energy
and an affine function `c i + x d i` has the order `n i`. The means `c i` and `d i` of the energies
may be of larger order: they change neither the Gibbs measure nor the fluctuations. -/
theorem tendsto_div_integral_integral_abs_sub_count_tilted_of_affine [∀ i, Nonempty (α i)]
    {X b : ∀ i, Ω₀ i → α i → ℝ} (c d : ι → ℝ)
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P₀ i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P₀ i))
    {φ : ∀ i, ℝ → Ω₀ i → ℝ}
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hφi : ∀ᶠ i in l, ∀ x, Integrable (φ i x) (P₀ i)) {n : ι → ℝ}
    (hn : Tendsto n l atTop) {p : ℝ → ℝ} {t : ℝ}
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P₀ i - (c i + x * d i)) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P₀ i| ∂P₀ i) / n i) l (𝓝 0))
    (hd : DifferentiableAt ℝ p t) {m : ι → ℝ}
    (hm : ∀ i, m i = ∫ ω, ∫ a, b i ω a
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P₀ i) :
    Tendsto (fun i => (∫ ω, ∫ a, |b i ω a - m i|
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P₀ i) / n i) l (𝓝 0) := by
  have e (i x ω a) : X i ω a - c i + x * (b i ω a - d i) =
      X i ω a + x * b i ω a + -(c i + x * d i) := by ring
  have hG (i ω) : (Measure.count.tilted fun a => X i ω a - c i + t * (b i ω a - d i)) =
      Measure.count.tilted fun a => X i ω a + t * b i ω a := by
    simp only [e]
    exact Measure.tilted_add_const _ _ _
  have hφ' (i x ω) : φ i x ω - (c i + x * d i) =
      Real.log (∑ a, Real.exp (X i ω a - c i + x * (b i ω a - d i))) := by
    simp only [e]
    rw [Finset.log_sum_exp_add_const _ univ_nonempty, hφ, sub_eq_add_neg]
  have hφm : ∀ᶠ i in l, ∀ x, ∫ ω, (φ i x ω - (c i + x * d i)) ∂P₀ i =
      ∫ ω, φ i x ω ∂P₀ i - (c i + x * d i) := hφi.mono fun i hi x => by
    rw [integral_sub (hi x) (integrable_const _), integral_const, probReal_univ, one_smul]
  have key := tendsto_div_integral_integral_abs_sub_count_tilted (P₀ := P₀) (t := t) (p := p)
    (X := fun i ω a => X i ω a - c i) (b := fun i ω a => b i ω a - d i)
    (hX.mono fun i hi a => (hi a).sub_const _)
    (hb.mono fun i hi a => (hi a).sub (integrable_const _))
    (hφi.mono fun i hi => ((hi 0).sub (integrable_const (c i + 0 * d i))).congr
      (ae_of_all _ fun ω => (hφ' i 0 ω).trans (by simp only [zero_mul, add_zero])))
    (φ := fun i x ω => φ i x ω - (c i + x * d i)) hφ' hn
    (hp.mono fun x hx => hx.congr' (hφm.mono fun i hi => congrArg (· / n i) (hi x).symm))
    (hv.mono fun x hx => hx.congr' (hφm.mono fun i hi => by
      simp only [hi, sub_sub_sub_cancel_right])) hd (m := fun i => ∫ ω, ∫ a, (b i ω a - d i)
        ∂(Measure.count.tilted fun a => X i ω a - c i + t * (b i ω a - d i)) ∂P₀ i) fun _ => rfl
  refine key.congr' ?_
  filter_upwards [hX, hb] with i hX hb
  have hp (ω) : IsProbabilityMeasure (Measure.count.tilted fun a => X i ω a + t * b i ω a) :=
    isProbabilityMeasure_tilted .of_finite
  have hi := integrable_integral_count_tilted_of_integrable
    (E := fun ω a => X i ω a + t * b i ω a)
    (fun a => (hX a).add ((hb a).aemeasurable.const_mul t)) hb
  have h (ω) : ∫ a, (b i ω a - d i) ∂(Measure.count.tilted fun a => X i ω a + t * b i ω a) =
      ∫ a, b i ω a ∂(Measure.count.tilted fun a => X i ω a + t * b i ω a) - d i := by
    rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul]
  simp only [hG, h]
  rw [integral_sub hi (integrable_const _), ← hm]
  simp only [integral_const, probReal_univ, one_smul]
  simp only [sub_sub_sub_cancel_right]

/-- **A Gaussian term of the energy is concentrated at a point of differentiability of the limiting
free energy** (Panchenko, Theorem 3.8). For every `i` let `X i` be a Gaussian field on a finite set
with second moments at most `κ n i`, and let `g i` be an independent centered Gaussian field with
the variance `1`. Let `n i → ∞`, and suppose that the mean free energy of `X i + x √(n i) g i`,
divided by `n i`, converges to `p x` for every `x` near `t`. If `p` is differentiable at `t`, then
`𝔼⟨|g i - 𝔼⟨g i⟩|⟩ = o(√(n i))` for the Gibbs measure with the coefficient `t`. -/
theorem tendsto_div_sqrt_integral_integral_abs_sub_gaussian [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω₀ i → α i → ℝ} {g : ∀ i, α i → Ω i → ℝ} {n : ι → ℝ} {κ : ℝ}
    (hX : ∀ᶠ i in l, HasGaussianLaw (fun ω a => X i ω a) (P₀ i))
    (hκ : ∀ᶠ i in l, ∀ a, ∫ ω, X i ω a ^ 2 ∂P₀ i ≤ κ * n i)
    (hg : ∀ᶠ i in l, HasGaussianLaw (fun ω a => g i a ω) (P i))
    (hg0 : ∀ᶠ i in l, ∀ a, ∫ ω, g i a ω ∂P i = 0)
    (hg1 : ∀ᶠ i in l, ∀ a, ∫ ω, g i a ω ^ 2 ∂P i = 1) (hn : Tendsto n l atTop) {p : ℝ → ℝ}
    {t : ℝ} (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, Real.log (∑ a, Real.exp (X i ω.1 a +
      x * (√(n i) * g i a ω.2))) ∂(P₀ i).prod (P i)) / n i) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t) {m : ι → ℝ}
    (hm : ∀ i, m i = ∫ ω, ∫ a, g i a ω.2
      ∂(Measure.count.tilted fun c => X i ω.1 c + t * (√(n i) * g i c ω.2)) ∂(P₀ i).prod (P i)) :
    Tendsto (fun i => (∫ ω, ∫ a, |g i a ω.2 - m i|
      ∂(Measure.count.tilted fun c => X i ω.1 c + t * (√(n i) * g i c ω.2)) ∂(P₀ i).prod (P i)) /
        √(n i)) l (𝓝 0) := by
  -- the general theorem for the observables `√(n i) g i`
  have key := tendsto_div_integral_integral_abs_sub_count_tilted (l := l)
    (P₀ := fun i => (P₀ i).prod (P i)) (X := fun i ω a => X i ω.1 a)
    (b := fun i ω a => √(n i) * g i a ω.2) ?_ ?_ ?_ (fun _ _ _ => rfl) hn hp
    (.of_forall fun x => ?_) hd
    (m := fun i => √(n i) * m i) fun i => by simp only [hm, integral_const_mul]
  · refine key.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    simp only [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt hi.le]
    exact mul_div_mul_left _ _ (Real.sqrt_pos.2 hi).ne'
  · filter_upwards [hX] with i hX a
    exact (hX.eval a).aemeasurable.comp_fst
  · filter_upwards [hg] with i hg a
    exact ((hg.eval a).integrable.comp_snd (P₀ i)).const_mul _
  · filter_upwards [hX] with i hX
    exact (integrable_log_sum_exp fun a => (hX.eval a).integrable).comp_fst (P i)
  · -- the fluctuations of the free energy are of the order `√(n i)`
    have hlim : Tendsto (fun i => √(κ + x ^ 2) / √(n i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
    refine squeeze_zero' (hn.eventually_ge_atTop 0 |>.mono fun i hi =>
      div_nonneg (integral_nonneg fun _ => abs_nonneg _) hi) ?_ hlim
    filter_upwards [hX, hκ, hg, hg0, hg1, hn.eventually_gt_atTop 0] with i hX hκ hg hg0 hg1 hi
    rcases isEmpty_or_nonempty (α i) with _ | _
    · simpa using div_nonneg (Real.sqrt_nonneg (κ + x ^ 2)) (Real.sqrt_nonneg (n i))
    have hgx : HasGaussianLaw (fun ω a => x * (√(n i) * g i a ω)) (P i) :=
      (hg.mul fun _ => √(n i)).mul fun _ => x
    have hL := hX.add_prod hgx id id
    have hv := integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw (v := (κ + x ^ 2) * n i)
      (g := fun a (ω : Ω₀ i × Ω i) => X i ω.1 a + x * (√(n i) * g i a ω.2)) hL (fun a => by
        rw [integral_sq_add_prod (hX.eval a).memLp_two (hgx.eval a).memLp_two
          (by simp only [integral_const_mul, hg0, mul_zero]), add_mul]
        simp only [mul_pow, integral_const_mul, hg1, Real.sq_sqrt hi.le, mul_one]
        exact add_le_add_left (hκ a) _) fun _ => 0
    simp only [add_zero] at hv
    rw [div_le_iff₀ hi]
    refine hv.trans_eq ?_
    rw [Real.sqrt_mul' _ hi.le]
    nth_rewrite 3 [← Real.mul_self_sqrt hi.le]
    field_simp

end

end ProbabilityTheory

namespace SpinGlasses

open ProbabilityTheory

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {D C : ∀ i, Matrix (α i) (α i) ℝ} {n : ι → ℝ} {κ t : ℝ} {p : ℝ → ℝ}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → α i → ℝ}

/-- The mean free energy of the centered Gaussian field with the covariance `D + x² n C` is the mean
free energy of `X + x √n g`, where `X` and `g` are independent and have the covariances `D` and
`C`. -/
private lemma integral_log_sum_exp_multivariateGaussian_add_smul {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {D C : Matrix α α ℝ} (hD : D.PosSemidef) (hC : C.PosSemidef)
    (x : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    ∫ ω, Real.log (∑ a, Real.exp (ω a)) ∂multivariateGaussian 0 (D + (x ^ 2 * n) • C) =
      ∫ ω, Real.log (∑ a, Real.exp (ω.1 a + x * (√n * ω.2 a)))
        ∂(multivariateGaussian 0 D).prod (multivariateGaussian 0 C) := by
  obtain ⟨h1, h2, h3⟩ := (hasGaussianLaw_ofLp_multivariateGaussian D).add_mul_sqrt_mul_prod
    (hasGaussianLaw_ofLp_multivariateGaussian C)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) x hn
  have h := abs_integral_log_sum_exp_sub_le_of_covariance (δ := 0)
    (X := fun a (ω : EuclideanSpace ℝ α) => ω a)
    (hasGaussianLaw_ofLp_multivariateGaussian (D + (x ^ 2 * n) • C)) h1
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) h2 (fun a b => by
      rw [h3, integral_mul_eval_multivariateGaussian (hD.add (hC.smul (by positivity))),
        integral_mul_eval_multivariateGaussian hD, integral_mul_eval_multivariateGaussian hC]
      simp) fun _ => 0
  simp only [add_zero] at h
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 h)).symm

/-- **The Ghirlanda–Guerra identities at a point of differentiability of the limiting free energy**
(Panchenko, Corollary 3.2). Consider centered Gaussian fields on finite sets with the covariances
`D i + x² n i C i`, where `C i` has the diagonal `1`, the diagonal of `D i` is at most `κ n i`, and
`n i → ∞`. Let their mean free energies, divided by `n i`, converge to `p x` for every `x`. If `p`
is differentiable at `t > 0`, then the identities for the kernel `C i` hold asymptotically for the
Gibbs measures of every Gaussian field `H i` with the covariance `D i + t² n i C i`. The functions
`Φ i` of the replicas may depend on `i`, if `|Φ i| ≤ 1`. -/
theorem tendsto_gibbs_replica_defect_of_differentiableAt (hD : ∀ i, (D i).PosSemidef)
    (hC : ∀ i, (C i).PosSemidef) (hC1 : ∀ᶠ i in l, ∀ a, C i a a = 1)
    (hκ : ∀ᶠ i in l, ∀ a, D i a a ≤ κ * n i) (hn : Tendsto n l atTop)
    (hp : ∀ x, Tendsto (fun i => (∫ ω, Real.log (∑ a, Real.exp (ω a))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i)) / n i) l (𝓝 (p x))) (ht : 0 < t)
    (hd : DifferentiableAt ℝ p t) (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω a => H i ω a) (μ i))
    (hH0 : ∀ᶠ i in l, ∀ a, ∫ ω, H i ω a ∂μ i = 0)
    (hHc : ∀ᶠ i in l, ∀ a b, ∫ ω, H i ω a * H i ω b ∂μ i = D i a b + t ^ 2 * n i * C i a b)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : ∀ i, (R → α i) → ℝ}
    (hΦ : ∀ i σ, |Φ i σ| ≤ 1) :
    Tendsto (fun i =>
      (∫ ω, ∫ σ, Φ i (fun r => σ (some r)) * (∑ r ∈ univ.erase r₀, C i (σ (some r₀)) (σ (some r)) -
        Fintype.card R * C i (σ (some r₀)) (σ none))
          ∂(Measure.pi fun _ : Option R => Measure.count.tilted (H i ω)) ∂μ i) +
      (∫ ω, ∫ σ, Φ i σ ∂(Measure.pi fun _ : R => Measure.count.tilted (H i ω)) ∂μ i) *
        ∫ ω, ∫ σ, C i (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H i ω)) ∂μ i)
      l (𝓝 0) := by
  have hG : ∀ i (S : Matrix (α i) (α i) ℝ), HasGaussianLaw
      (fun (x : EuclideanSpace ℝ (α i)) a => x a) (multivariateGaussian 0 S) := fun i =>
    hasGaussianLaw_ofLp_multivariateGaussian
  have key := tendsto_div_sqrt_integral_integral_abs_sub_gaussian (l := l) (n := n) (κ := κ)
    (P₀ := fun i => multivariateGaussian 0 (D i)) (P := fun i => multivariateGaussian 0 (C i))
    (X := fun i ω a => ω a) (g := fun i a ω => ω a) (p := p) (t := t) (.of_forall fun i => hG i _)
    (hκ.mono fun i h a => by
      simp only [sq]
      rw [integral_mul_eval_multivariateGaussian (hD i)]
      exact h a) (.of_forall fun i => hG i _)
    (.of_forall fun i => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (hC1.mono fun i h a => by
      simp only [sq]
      rw [integral_mul_eval_multivariateGaussian (hC i), h]) hn
    (.of_forall fun x => ?_) hd fun _ => rfl
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := key.div_const t
    rw [zero_div] at hlim
    refine squeeze_zero' (.of_forall fun i => abs_nonneg _) ?_ hlim
    filter_upwards [hn.eventually_gt_atTop 0, hC1, hH, hH0, hHc] with i hi hC1 hH hH0 hHc
    obtain ⟨h1, h2, h3⟩ := (hG i (D i)).add_mul_sqrt_mul_prod (hG i (C i))
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) t hi.le
    simp only [integral_mul_eval_multivariateGaussian (hD i),
      integral_mul_eval_multivariateGaussian (hC i)] at h3
    have hs := Real.sqrt_pos.2 hi
    have hdef := abs_gibbs_replica_defect_le (P₀ := multivariateGaussian 0 (D i))
      (P := multivariateGaussian 0 (C i)) (X := fun ω a => ω a) (g := fun a ω => ω a) (C := C i)
      (fun a => ((hG i _).eval a).aemeasurable) (hG i _)
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (fun a b => (integral_mul_eval_multivariateGaussian (hC i) a b).symm) hC1 (x := t)
      (s := √(n i)) (by positivity) (fun _ => rfl) rfl r₀ (hΦ i)
    have hcov := fun a b => (h3 a b).trans (hHc a b).symm
    have e1 := integral_pi_count_tilted_eq_of_covariance (X := fun a ω => H i ω a) hH h1 hH0 h2 hcov
      (fun _ => 0) (Φ i)
    have e2 := integral_pi_count_tilted_eq_of_covariance (X := fun a ω => H i ω a) hH h1 hH0 h2 hcov
      (fun _ => 0) fun σ : Fin 2 → α i => C i (σ 0) (σ 1)
    have e3 := integral_pi_count_tilted_eq_of_covariance (X := fun a ω => H i ω a) hH h1 hH0 h2 hcov
      (fun _ => 0) fun σ : Option R → α i => Φ i (fun r => σ (some r)) *
        (∑ r ∈ univ.erase r₀, C i (σ (some r₀)) (σ (some r)) -
          Fintype.card R * C i (σ (some r₀)) (σ none))
    simp only [add_zero] at e1 e2 e3
    rw [e1, e2, e3] at hdef
    refine (le_div_iff₀' ht).2 ((le_div_iff₀' hs).2 (le_of_eq_of_le ?_ hdef))
    rw [← mul_assoc, mul_comm t]
    rfl
  · refine (hp x).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    rw [integral_log_sum_exp_multivariateGaussian_add_smul (hD i) (hC i) x hi.le]

end SpinGlasses
