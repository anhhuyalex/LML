/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianShift
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The posterior mean of a Gaussian channel beats every linear estimator

A signal `z` with law `ν` is observed as `o = A z + ξ`, where `ξ` is standard Gaussian. With the
likelihood ratio `Λ(o, z) = exp (⟪o, A z⟫ - ‖A z‖² / 2)`, the posterior mean of `g z` given `o` is
`(∫ Λ g ∂ν) / (∫ Λ ∂ν)`. Its second moment is at least `2 𝔼 [g(z) ⟪o, w⟫] - 𝔼 ⟪o, w⟫²` for every
vector `w`, because the posterior mean is the best estimator of `g z`. No assumption is made on
`ν` beyond second moments.

## Main results

* `ProbabilityTheory.integral_exp_inner_sub_mul_stdGaussian`: the Cameron–Martin formula
  `∫ Λ(o, ·) h(o) = ∫ h(o + a)` for the standard Gaussian measure.
* `ProbabilityTheory.integrable_posteriorMean_sq_and_ge`: the lower bound on the second moment of
  the posterior mean.
* `ProbabilityTheory.stronglyMeasurable_integral_posteriorMean_mul`: measurability in a label.

## References

* The bound is the orthogonality principle of Bayesian estimation. We know no numbered source for
  this form.
-/

public section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The **Cameron–Martin formula** for the standard Gaussian measure: weighting by the likelihood
ratio of the shift `a` is the same as shifting by `a`. -/
theorem integral_exp_inner_sub_mul_stdGaussian (a : F) (h : F → ℝ) :
    ∫ o, exp (⟪o, a⟫ - ‖a‖ ^ 2 / 2) * h o ∂(stdGaussian F)
      = ∫ x, h (x + a) ∂(stdGaussian F) := by
  have key := integral_smul_exp_inner_map_inv_sqrt_smul_stdGaussian (s := 1) one_pos a h
  simp only [Real.sqrt_one, inv_one, one_smul, mul_one, smul_eq_mul] at key
  rw [Measure.map_id'] at key
  have h1 : (fun o => exp (⟪o, a⟫ - ‖a‖ ^ 2 / 2) * h o)
      = fun o => exp (-(‖a‖ ^ 2 / 2)) * (exp ⟪a, o⟫ * h o) := by
    funext o
    rw [← mul_assoc, ← exp_add, real_inner_comm, sub_eq_neg_add]
  rw [h1, integral_const_mul, key, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

variable (ν : Measure E) [IsProbabilityMeasure ν] (A : E →L[ℝ] F)

/-- The likelihood ratio of the observation `o` for the signal `z`. -/
local notation "Λ[" o ", " z "]" => exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2)

/-- Integrating a function of the observation against the output density. -/
private lemma integral_mul_likelihood {g : E → ℝ} {h : F → ℝ} (hg : AEStronglyMeasurable g ν)
    (hm : Measurable h) (hh : MemLp h 2 (stdGaussian F))
    (hb : Integrable (fun z => |g z| * ∫ x, |h (x + A z)| ∂(stdGaussian F)) ν) :
    Integrable (fun o => h o * ∫ z, Λ[o, z] * g z ∂ν) (stdGaussian F) ∧
      ∫ o, h o * ∫ z, Λ[o, z] * g z ∂ν ∂(stdGaussian F)
        = ∫ z, g z * ∫ x, h (x + A z) ∂(stdGaussian F) ∂ν := by
  set f : F × E → ℝ := fun p => Λ[p.1, p.2] * h p.1 * g p.2 with hf
  have hfm : AEStronglyMeasurable f ((stdGaussian F).prod ν) :=
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hm.comp measurable_fst).aestronglyMeasurable).mul hg.comp_snd
  have hsec (z : E) : Integrable (fun o => Λ[o, z] * h o) (stdGaussian F) := by
    have he : MemLp (fun o : F => exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2)) 2 (stdGaussian F) := by
      refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2 ?_
      refine ((integrable_exp_inner_stdGaussian ((2 : ℝ) • A z)).mul_const
        (exp (-‖A z‖ ^ 2))).congr (ae_of_all _ fun o => ?_)
      simp only
      rw [← exp_natCast_mul, ← exp_add, real_inner_smul_left, real_inner_comm]
      congr 1
      push_cast
      ring
    exact he.integrable_mul hh
  have hfi : Integrable f ((stdGaussian F).prod ν) := by
    refine (integrable_prod_iff' hfm).2
      ⟨ae_of_all _ fun z => (hsec z).mul_const (g z), hb.congr (ae_of_all _ fun z => ?_)⟩
    simp only [hf, norm_mul, Real.norm_eq_abs, abs_exp]
    rw [integral_mul_const, integral_exp_inner_sub_mul_stdGaussian (A z) fun o => |h o|, mul_comm]
  have h1 (o : F) : ∫ z, f (o, z) ∂ν = h o * ∫ z, Λ[o, z] * g z ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [hf]; ring)
  have h2 (z : E) : ∫ o, f (o, z) ∂(stdGaussian F) = g z * ∫ x, h (x + A z) ∂(stdGaussian F) := by
    simp only [hf]
    rw [integral_mul_const, integral_exp_inner_sub_mul_stdGaussian, mul_comm]
  refine ⟨hfi.integral_prod_left.congr (ae_of_all _ h1), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ h1), integral_integral_swap hfi]
  exact integral_congr_ae (ae_of_all _ h2)

omit [SecondCountableTopology E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [IsProbabilityMeasure ν] in
/-- The likelihood ratio is bounded in the signal, so it preserves integrability. -/
theorem integrable_exp_inner_clm_sub_mul (o : F) {g : E → ℝ} (hg : Integrable g ν) :
    Integrable (fun z => Λ[o, z] * g z) ν := by
  refine hg.bdd_mul (c := exp (‖o‖ ^ 2 / 2)) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_exp]
  refine exp_le_exp.2 ?_
  nlinarith [real_inner_le_norm o (A z), sq_nonneg (‖o‖ - ‖A z‖)]

omit [SecondCountableTopology E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Jensen's inequality for the posterior: `N² / D ≤ M`. -/
private lemma sq_integral_likelihood_div_le (o : F) {g : E → ℝ} (hg : MemLp g 2 ν) :
    (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν ≤ ∫ z, Λ[o, z] * g z ^ 2 ∂ν := by
  set φ : E → ℝ := fun z => ⟪o, A z⟫ - ‖A z‖ ^ 2 / 2 with hφ
  have he : Integrable (fun z => exp (φ z)) ν := by
    simpa using integrable_exp_inner_clm_sub_mul ν A o (integrable_const (1 : ℝ))
  have hD : 0 < ∫ z, exp (φ z) ∂ν := integral_exp_pos he
  have := isProbabilityMeasure_tilted he
  have htilt (k : E → ℝ) : ∫ z, k z ∂ν.tilted φ
      = (∫ z, exp (φ z) * k z ∂ν) / ∫ z, exp (φ z) ∂ν := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)
  have hsq : Integrable (fun z => g z ^ 2) (ν.tilted φ) := by
    rw [integrable_tilted_iff he]
    exact integrable_exp_inner_clm_sub_mul ν A o hg.integrable_sq
  have h := MeasureTheory.sq_integral_le_integral_sq hsq
  rw [htilt, htilt, div_pow, sq (∫ z, exp (φ z) ∂ν), ← div_div,
    div_le_div_iff_of_pos_right hD] at h
  exact h

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure ν] in
/-- A linear functional of the transformed signal is square integrable. -/
private lemma memLp_inner_clm (hz : MemLp (fun z => ‖z‖) 2 ν) (w : F) :
    MemLp (fun z => ⟪A z, w⟫) 2 ν :=
  (hz.of_le_mul (c := ‖A‖) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => by simpa using A.le_opNorm z)).inner_const w

/-- Linear functionals of a standard Gaussian vector are square integrable. -/
private lemma memLp_inner_stdGaussian (w : F) :
    MemLp (fun x : F => ⟪x, w⟫) 2 (stdGaussian F) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian F)).inner_const w

/-- The squares of linear functionals of a standard Gaussian vector are square integrable. -/
private lemma memLp_inner_sq_stdGaussian (w : F) :
    MemLp (fun x : F => ⟪x, w⟫ ^ 2) 2 (stdGaussian F) := by
  have h4 : MemLp (fun x : F => ⟪x, w⟫) 4 (stdGaussian F) :=
    (IsGaussian.memLp_id (stdGaussian F) 4 (by simp)).inner_const w
  refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2 ?_
  refine (h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, ← pow_mul]
  exact Even.pow_abs ⟨2, rfl⟩ _

/-- The mean of a shifted linear functional. -/
private lemma integral_inner_add_stdGaussian (a w : F) :
    ∫ x, ⟪x + a, w⟫ ∂(stdGaussian F) = ⟪a, w⟫ := by
  have hmean : ∫ x : F, ⟪x, w⟫ ∂(stdGaussian F) = 0 := by
    have h := integral_strongDual_stdGaussian (innerSL ℝ w)
    simpa only [innerSL_apply_apply, real_inner_comm] using h
  simp only [inner_add_left]
  rw [integral_add ((memLp_inner_stdGaussian w).integrable one_le_two) (integrable_const _),
    hmean, integral_const, probReal_univ, one_smul, zero_add]

/-- The second moment of a shifted linear functional. -/
private lemma integral_inner_add_sq_stdGaussian (a w : F) :
    ∫ x, ⟪x + a, w⟫ ^ 2 ∂(stdGaussian F) = ‖w‖ ^ 2 + ⟪a, w⟫ ^ 2 := by
  have hX := memLp_inner_stdGaussian w
  have hx := hX.integrable one_le_two
  have hmean : ∫ x : F, ⟪x, w⟫ ∂(stdGaussian F) = 0 := by
    simpa using integral_inner_add_stdGaussian 0 w
  have hw : ∫ x : F, ⟪x, w⟫ ^ 2 ∂(stdGaussian F) = ‖w‖ ^ 2 := by
    have h := integral_inner_mul_inner_stdGaussian w w
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [sq, real_inner_comm])
  simp only [inner_add_left, add_sq]
  rw [integral_add, integral_add, integral_mul_const, integral_const_mul, hw, hmean,
    integral_const, probReal_univ, one_smul]
  · ring
  exacts [hX.integrable_sq, (hx.const_mul 2).mul_const _,
    hX.integrable_sq.add ((hx.const_mul 2).mul_const _), integrable_const _]

/-- Integrability of a signal weight against the absolute value of a shifted linear functional. -/
private lemma integrable_abs_mul_integral_abs_inner {g : E → ℝ} (hg : MemLp g 2 ν)
    (hz : MemLp (fun z => ‖z‖) 2 ν) (w : F) :
    Integrable (fun z => |g z| * ∫ x : F, |⟪x + A z, w⟫| ∂(stdGaussian F)) ν := by
  have hX := memLp_inner_stdGaussian w
  have hAz := memLp_inner_clm ν A hz w
  set C := ∫ x : F, |⟪x, w⟫| ∂(stdGaussian F) with hC
  have hg1 := (hg.integrable one_le_two).abs
  refine ((hg1.mul_const C).add (hg.abs.integrable_mul hAz.abs)).mono'
    (hg1.aestronglyMeasurable.mul (StronglyMeasurable.integral_prod_right
      (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  have h : ∫ x : F, |⟪x + A z, w⟫| ∂(stdGaussian F) ≤ C + |⟪A z, w⟫| := by
    have hx := (hX.integrable one_le_two).abs
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      (hx.add (integrable_const |⟪A z, w⟫|)) (ae_of_all _ fun x => ?_)).trans_eq ?_
    · simpa only [Pi.add_apply, inner_add_left] using abs_add_le _ _
    · rw [integral_add' hx (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  rw [mul_add]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
  [BorelSpace F] [IsProbabilityMeasure ν] in
/-- Against the constant function, the bound needed for Fubini is integrability of the weight. -/
private lemma integrable_abs_mul_integral_abs_one {k : E → ℝ} (hk : Integrable k ν) :
    Integrable (fun z => |k z| * ∫ _ : F, |(1 : ℝ)| ∂(stdGaussian F)) ν := by
  simpa using hk.abs

omit [SecondCountableTopology E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The posterior normalisation is positive. -/
private lemma integral_likelihood_pos (o : F) : 0 < ∫ z, Λ[o, z] ∂ν :=
  integral_exp_pos
    (by simpa using integrable_exp_inner_clm_sub_mul ν A o (integrable_const (1 : ℝ)))

/-- The second moment of the posterior mean is finite and at most `𝔼 g²`. -/
private lemma integrable_posteriorMean_sq {g : E → ℝ} (hg : MemLp g 2 ν) :
    Integrable (fun o => (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν) (stdGaussian F) ∧
      ∫ o, (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν ∂(stdGaussian F)
        ≤ ∫ z, g z ^ 2 ∂ν := by
  have hone : MemLp (fun _ : F => (1 : ℝ)) 2 (stdGaussian F) := memLp_const 1
  have hN := integral_mul_likelihood ν A (g := g) (h := fun _ => 1) hg.aestronglyMeasurable
    measurable_const hone (integrable_abs_mul_integral_abs_one ν (hg.integrable one_le_two))
  have hD := integral_mul_likelihood ν A (g := fun _ => 1) (h := fun _ => 1)
    aestronglyMeasurable_const measurable_const hone
    (integrable_abs_mul_integral_abs_one ν (integrable_const _))
  have hM := integral_mul_likelihood ν A (g := fun z => g z ^ 2) (h := fun _ => 1)
    (hg.aestronglyMeasurable.pow 2) measurable_const hone
    (integrable_abs_mul_integral_abs_one ν hg.integrable_sq)
  simp only [one_mul, mul_one] at hN hD hM
  have hR : Integrable (fun o => (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν)
      (stdGaussian F) := by
    refine hM.1.mono' (((hN.1.aestronglyMeasurable.aemeasurable.pow_const 2).div
      hD.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun o => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (integral_likelihood_pos ν A o).le)]
    exact sq_integral_likelihood_div_le ν A o hg
  refine ⟨hR, (integral_mono hR hM.1 fun o => sq_integral_likelihood_div_le ν A o hg).trans_eq ?_⟩
  simpa using hM.2

/-- **The posterior mean beats every linear estimator.** The second moment of the posterior mean
of `g z` given `o = A z + ξ` is finite, at most `𝔼 g²`, and at least
`2 𝔼 [g(z) ⟪o, w⟫] - 𝔼 ⟪o, w⟫²`, here written out in terms of the signal. -/
theorem integrable_posteriorMean_sq_and_ge {g : E → ℝ} (hg : MemLp g 2 ν)
    (hz : MemLp (fun z => ‖z‖) 2 ν) (w : F) :
    Integrable (fun o => (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν) (stdGaussian F) ∧
      ∫ o, (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν ∂(stdGaussian F)
        ≤ ∫ z, g z ^ 2 ∂ν ∧
      2 * ∫ z, g z * ⟪A z, w⟫ ∂ν - (‖w‖ ^ 2 + ∫ z, ⟪A z, w⟫ ^ 2 ∂ν)
        ≤ ∫ o, (∫ z, Λ[o, z] * g z ∂ν) ^ 2 / ∫ z, Λ[o, z] ∂ν ∂(stdGaussian F) := by
  obtain ⟨hR, hle⟩ := integrable_posteriorMean_sq ν A hg
  refine ⟨hR, hle, ?_⟩
  have hAz := memLp_inner_clm ν A hz w
  have hbX2 : Integrable
      (fun z => |(1 : ℝ)| * ∫ x : F, |⟪x + A z, w⟫ ^ 2| ∂(stdGaussian F)) ν := by
    simpa only [abs_one, one_mul, abs_sq, integral_inner_add_sq_stdGaussian, Pi.add_def] using
      (integrable_const (‖w‖ ^ 2)).add hAz.integrable_sq
  have hNh := integral_mul_likelihood ν A (g := g) (h := fun x => ⟪x, w⟫)
    hg.aestronglyMeasurable (Continuous.measurable (by fun_prop)) (memLp_inner_stdGaussian w)
    (integrable_abs_mul_integral_abs_inner ν A hg hz w)
  have hDh := integral_mul_likelihood ν A (g := fun _ => 1) (h := fun x => ⟪x, w⟫ ^ 2)
    aestronglyMeasurable_const (Continuous.measurable (by fun_prop))
    (memLp_inner_sq_stdGaussian w) hbX2
  simp only [integral_inner_add_stdGaussian] at hNh
  simp only [mul_one, one_mul, integral_inner_add_sq_stdGaussian] at hDh
  have h2N := hNh.1.const_mul 2
  have hsum : ∫ z, (‖w‖ ^ 2 + ⟪A z, w⟫ ^ 2) ∂ν = ‖w‖ ^ 2 + ∫ z, ⟪A z, w⟫ ^ 2 ∂ν := by
    rw [integral_add (integrable_const _) hAz.integrable_sq, integral_const, probReal_univ,
      one_smul]
  rw [← hNh.2, ← hsum, ← hDh.2, ← integral_const_mul, ← integral_sub h2N hDh.1]
  refine integral_mono (h2N.sub hDh.1) hR fun o => ?_
  rw [le_div_iff₀ (integral_likelihood_pos ν A o)]
  nlinarith [sq_nonneg (∫ z, Λ[o, z] * g z ∂ν - ⟪o, w⟫ * ∫ z, Λ[o, z] ∂ν)]

omit [SecondCountableTopology E] in
/-- The second moments of posterior means are measurable in a label on which the law of the signal
depends. -/
theorem stronglyMeasurable_integral_posteriorMean_mul {Y : Type*} [MeasurableSpace Y]
    (ν : Kernel Y E) [IsMarkovKernel ν]
    (A : E →L[ℝ] F)
    {g k : E → ℝ} (hg : Measurable g) (hk : Measurable k) :
    StronglyMeasurable fun y => ∫ o, (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * g z ∂ν y)
      * (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) * k z ∂ν y)
      / (∫ z, exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν y) ∂(stdGaussian F) := by
  have hm (f : E → ℝ) (hf : Measurable f) : StronglyMeasurable fun p : Y × F =>
      ∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * f z ∂ν p.1 :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := ν.comap Prod.fst measurable_fst)
      (f := fun q : (Y × F) × E => exp (⟪q.1.2, A q.2⟫ - ‖A q.2‖ ^ 2 / 2) * f q.2)
      (by fun_prop : Measurable _).stronglyMeasurable
  have hD : StronglyMeasurable fun p : Y × F =>
      ∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν p.1 := by
    simpa using hm (fun _ => 1) measurable_const
  refine StronglyMeasurable.integral_prod_right' (ν := stdGaussian F) (f := fun p : Y × F =>
    (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * g z ∂ν p.1)
      * (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) * k z ∂ν p.1)
      / (∫ z, exp (⟪p.2, A z⟫ - ‖A z‖ ^ 2 / 2) ∂ν p.1)) ?_
  exact (((hm g hg).measurable.mul (hm k hk).measurable).div
    hD.measurable).stronglyMeasurable

end ProbabilityTheory
