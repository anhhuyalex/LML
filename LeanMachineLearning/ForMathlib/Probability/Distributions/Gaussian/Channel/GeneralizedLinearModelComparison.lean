/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyMixtureComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# Comparison of two generalized linear models

The free entropy of a generalized linear model is continuous in the prior and in the output channel.
Let the densities `f` and `g` of two output channels be at most `K`, and let the coordinates of the
two signals be given as random variables `X` and `X'` on the same space. Then the free entropies
differ at most by a constant times the number of observations times the square root of the mean
distance in `L¹` between the two densities of one observation. The constant depends only on `K` and
on the total mass of the reference measure. No lower bound for the densities and no regularity in
the input is needed. The same bound holds for the free entropy of the output channel with a Gaussian
input, which occurs in the replica-symmetric formula.

Both bounds follow from a comparison of the integrals of `Z * log Z` for two mixtures of product
densities, see `EntropyMixtureComparison.lean`.

## Main results

* `ProbabilityTheory.glmLikelihood_map`: the likelihood for coordinates given as random variables.
* `ProbabilityTheory.abs_glmFreeEntropy_map_sub_le`: the comparison of the free entropies.
* `ProbabilityTheory.abs_outputFreeEntropy_sub_le_of_density`: the comparison for one input.

## References

* No source found for these bounds. They are used for the relaxation of the hypotheses of Theorem 1
  in J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f g : Y → ℝ → ℝ}
  {K : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X X' : Ω → ℝ}

section Model

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The likelihood if the coordinates of the signal are given as random variables. -/
theorem glmLikelihood_map (hfm : Measurable (Function.uncurry f)) (hX : Measurable X)
    (Φ : Matrix κ ι ℝ) (y : κ → Y) : glmLikelihood (P.map X) f Φ y =
      ∫ ω : ι → Ω, ∏ k, f (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * X (ω i))
        ∂Measure.pi fun _ => P := by
  have hm (k : κ) : Measurable (f (y k)) := hfm.of_uncurry_left
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable (μ := P)).2 inferInstance
  rw [glmLikelihood_def, ← Measure.pi_map_pi fun _ => hX.aemeasurable]
  have hXm : Measurable fun (ω : ι → Ω) i => X (ω i) := by fun_prop
  exact integral_map hXm.aemeasurable (Finset.measurable_fun_prod _ fun k _ =>
    (hm k).comp (by fun_prop)).aestronglyMeasurable

/-- The integral of `Z * log Z` is an integrable function of the design. -/
private theorem integrable_integral_glmLikelihood_mul_log
    (hfm : Measurable (Function.uncurry f)) (hf : ∀ y s, f y s ∈ Icc 0 K) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    Integrable (fun Φ : κ → ι → ℝ => ∫ y, glmLikelihood μ f (.of Φ) y *
        log (glmLikelihood μ f (.of Φ) y) ∂(Measure.pi fun _ : κ => ν))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  have hm : Measurable fun q : (κ → ι → ℝ) × (κ → Y) => glmLikelihood μ f (.of q.1) q.2 := by
    simp only [glmLikelihood_def, Matrix.of_apply]
    refine Measurable.integral_prod_right' (f := fun p : ((κ → ι → ℝ) × (κ → Y)) × (ι → ℝ) =>
      ∏ k, f (p.1.2 k) ((√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 k i * p.2 i)) ?_
    exact Finset.measurable_fun_prod _ fun k _ => hfm.comp
      (f := fun p : ((κ → ι → ℝ) × (κ → Y)) × (ι → ℝ) =>
        (p.1.2 k, (√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 k i * p.2 i)) (by fun_prop)
  have hb (Φ : κ → ι → ℝ) (y : κ → Y) : 0 ≤ glmLikelihood μ f (.of Φ) y ∧
      glmLikelihood μ f (.of Φ) y ≤ K ^ Fintype.card κ := by
    have h0 (x : ι → ℝ) := Finset.prod_nonneg (s := Finset.univ) fun k _ =>
      (hf (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)).1
    have h1 (x : ι → ℝ) := Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ =>
      (hf (y k) ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)).1) fun k _ => (hf _ _).2
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ)
      (.of_forall fun x => (norm_of_nonneg (h0 x)).trans_le (h1 x))
    rw [glmLikelihood_def]
    refine ⟨integral_nonneg h0, (le_abs_self _).trans (h.trans_eq (by simp))⟩
  refine .of_bound (Measurable.integral_prod_right' (f := fun q : (κ → ι → ℝ) × (κ → Y) =>
      glmLikelihood μ f (.of q.1) q.2 * log (glmLikelihood μ f (.of q.1) q.2))
        (hm.mul hm.log)).aestronglyMeasurable
    ((1 + (K ^ Fintype.card κ) ^ 2) * (Measure.pi fun _ : κ => ν).real univ)
    (.of_forall fun Φ => norm_integral_le_of_norm_le_const (.of_forall fun y => ?_))
  exact (abs_mul_log_le_one_add_sq _).trans
    (add_le_add_right (pow_le_pow_left₀ (hb Φ y).1 (hb Φ y).2 2) _)

/-- The mean distance in `L¹` of the densities of one observation is an integrable function of the
row of the design. -/
private theorem integrable_integral_abs_density_sub (hfm : Measurable (Function.uncurry f))
    (hgm : Measurable (Function.uncurry g)) (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hg : ∀ y s, g y s ∈ Icc 0 K) (hX : Measurable X) (hX' : Measurable X') :
    Integrable (fun u : ι → ℝ => ∫ ω : ι → Ω, ∫ y,
      |f y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X (ω i)) -
        g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X' (ω i))| ∂ν ∂(Measure.pi fun _ => P))
      (Measure.pi fun _ => gaussianReal 0 1) := by
  have h : Measurable fun p : ((ι → ℝ) × (ι → Ω)) × Y =>
      |f p.2 ((√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 i * X (p.1.2 i)) -
        g p.2 ((√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 i * X' (p.1.2 i))| :=
    continuous_abs.measurable.comp ((hfm.comp (f := fun p : ((ι → ℝ) × (ι → Ω)) × Y =>
      (p.2, (√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 i * X (p.1.2 i))) (by fun_prop)).sub
        (hgm.comp (f := fun p : ((ι → ℝ) × (ι → Ω)) × Y =>
          (p.2, (√(Fintype.card ι))⁻¹ * ∑ i, p.1.1 i * X' (p.1.2 i))) (by fun_prop)))
  refine .of_bound h.integral_prod_right'.integral_prod_right'.aestronglyMeasurable
    (K * ν.real univ) (.of_forall fun u => ?_)
  refine (norm_integral_le_of_norm_le_const (.of_forall fun ω =>
    norm_integral_le_of_norm_le_const (C := K) (.of_forall fun y => ?_))).trans_eq (by simp)
  rw [norm_eq_abs, abs_abs]
  exact abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hg _ _).1 (hg _ _).2

/-- **The free entropy of a generalized linear model is continuous in the prior and the channel.**
The coordinates of the two signals are independent copies of the pair `(X, X')`, and `f, g ≤ K` are
the densities of the two output channels with respect to a finite measure `ν`. The difference of
the free entropies is at most a constant times the number of observations times the square root of
the mean distance in `L¹` of the densities of one observation. -/
theorem abs_glmFreeEntropy_map_sub_le (hK : 1 ≤ K) (hfm : Measurable (Function.uncurry f))
    (hgm : Measurable (Function.uncurry g)) (hf : ∀ y s, f y s ∈ Icc 0 K)
    (hg : ∀ y s, g y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1) (hg1 : ∀ s, ∫ y, g y s ∂ν = 1)
    (hX : Measurable X) (hX' : Measurable X') :
    |glmFreeEntropy κ ι (P.map X) ν f - glmFreeEntropy κ ι (P.map X') ν g| ≤
      Fintype.card κ * ((1 + √K * (1 + log K)) * √(ν.real univ) *
        √(∫ u : ι → ℝ, ∫ ω : ι → Ω, ∫ y, |f y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X (ω i)) -
            g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X' (ω i))| ∂ν ∂(Measure.pi fun _ => P)
          ∂Measure.pi fun _ => gaussianReal 0 1)) := by
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable (μ := P)).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hX'.aemeasurable (μ := P)).2 inferInstance
  have hKc := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (sqrt_nonneg K)
    (add_nonneg zero_le_one (log_nonneg hK)))) (sqrt_nonneg (ν.real univ))
  -- the distance of the densities of one observation as a function of its row of the design
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → ℝ, ∀ u, D u = ∫ ω : ι → Ω, ∫ y,
      |f y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X (ω i)) -
        g y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * X' (ω i))| ∂ν ∂(Measure.pi fun _ => P) :=
    ⟨_, fun _ => rfl⟩
  have hinp {V : Ω → ℝ} (hV : Measurable V) {h : Y → ℝ → ℝ}
      (hh : Measurable (Function.uncurry h)) (u : ι → ℝ) :
      Measurable (Function.uncurry fun (y : Y) (ω : ι → Ω) =>
        h y ((√(Fintype.card ι))⁻¹ * ∑ i, u i * V (ω i))) :=
    hh.comp (f := fun p : Y × (ι → Ω) => (p.1, (√(Fintype.card ι))⁻¹ * ∑ i, u i * V (p.2 i)))
      (by fun_prop)
  have h1 (Φ : κ → ι → ℝ) := abs_integral_pi_mixture_mul_log_sub_le
    (ρ := fun _ : κ => ν) (μ := Measure.pi fun _ : ι => P) hK (fun k => hinp hX hfm (Φ k))
    (fun k => hinp hX' hgm (Φ k)) (fun _ _ _ => hf _ _) (fun _ _ _ => hg _ _)
    (fun _ _ => hf1 _) (fun _ _ => hg1 _)
  simp only [← hD, ← Finset.mul_sum, ← mul_assoc] at h1
  have hL {V : Ω → ℝ} (hV : Measurable V) {h : Y → ℝ → ℝ} (hh : Measurable (Function.uncurry h))
      (Φ : κ → ι → ℝ) (y : κ → Y) := glmLikelihood_map (P := P) hh hV (.of Φ) y
  simp only [Matrix.of_apply] at hL
  simp only [← hL hX hfm, ← hL hX' hgm] at h1
  have hD0 (u : ι → ℝ) : 0 ≤ D u :=
    (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _).trans_eq (hD u).symm
  have hDi : Integrable D (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    by
    simp only [funext hD]
    exact integrable_integral_abs_density_sub hfm hgm hf hg hX hX'
  have hsi : Integrable (fun u => √(D u)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (memLp_two_sqrt_of_integrable hDi (.of_forall hD0)).integrable one_le_two
  have hk := measurePreserving_eval (fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
  have h2 (k : κ) : Integrable (fun Φ : κ → ι → ℝ => √(D (Φ k)))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    (hk k).integrable_comp_of_integrable hsi
  have h3 (k : κ) : ∫ Φ : κ → ι → ℝ, √(D (Φ k))
      ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
        ∫ u, √(D u) ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
    (hk k).integral_comp_of_aestronglyMeasurable hsi.aestronglyMeasurable
  rw [glmFreeEntropy_def, glmFreeEntropy_def,
    ← integral_sub (integrable_integral_glmLikelihood_mul_log hfm hf)
      (integrable_integral_glmLikelihood_mul_log hgm hg), ← norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum Finset.univ fun k _ =>
    h2 k).const_mul _) (.of_forall h1)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => h2 k]
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hD]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_sqrt_le_sqrt_integral_of_integrable hDi (.of_forall hD0)) hKc) (Nat.cast_nonneg _)

end Model

/-- The free entropy of an output channel is the entropy of a mixture, in which the known part of
the input belongs to the observation. -/
private theorem outputFreeEntropy_eq_integral_prod {h : Y → ℝ → ℝ}
    (hhm : Measurable (Function.uncurry h)) (hh : ∀ y s, h y s ∈ Icc 0 K) (d : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : outputFreeEntropy ν h (d ^ 2) (t * d ^ 2) = ∫ p : Y × ℝ,
      (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1) *
        log (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1)
          ∂ν.prod (gaussianReal 0 1) := by
  have h1 := outputFreeEntropy_add_sq (ν := ν) (fun y => hhm.of_uncurry_left (x := y))
    (√t * d) (√(1 - t) * d)
  have h2 (v w : ℝ) : √t * d * v + √(1 - t) * d * w = d * (√t * v + √(1 - t) * w) := by ring
  have h3 : (√t * d) ^ 2 + (√(1 - t) * d) ^ 2 = d ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]
    ring
  rw [h3, mul_pow √t, sq_sqrt ht.1] at h1
  simp only [h2] at h1
  rw [h1]
  refine (integral_prod (fun p : Y × ℝ =>
    (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1) *
      log (∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1)) ?_).symm
  have h3 : Measurable fun p : Y × ℝ =>
      ∫ w, h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂gaussianReal 0 1 :=
    (hhm.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, d * (√t * q.1.2 + √(1 - t) * q.2)))
      (by fun_prop)).integral_prod_right'
  refine .of_bound (h3.mul h3.log).aestronglyMeasurable (1 + K ^ 2) (.of_forall fun p => ?_)
  have h4 := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun w => h p.1 (d * (√t * p.2 + √(1 - t) * w))) (C := K)
    (.of_forall fun w => (norm_of_nonneg (hh _ _).1).trans_le (hh _ _).2)
  rw [probReal_univ, mul_one] at h4
  exact (abs_mul_log_le_one_add_sq _).trans (add_le_add_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => (hh _ _).1) ((le_abs_self _).trans h4) 2) _)

/-- A standard Gaussian variable is the sum of two independent ones with the variances `t` and
`1 - t`. -/
private theorem integral_integral_prod_split_gaussianReal {H : Y → ℝ → ℝ}
    (hH : Measurable (Function.uncurry H)) (hb : ∀ y z, |H y z| ≤ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ w, ∫ p : Y × ℝ, H p.1 (√t * p.2 + √(1 - t) * w) ∂ν.prod (gaussianReal 0 1) ∂gaussianReal 0 1 =
      ∫ z, ∫ y, H y z ∂ν ∂gaussianReal 0 1 := by
  have h1 := map_mul_add_mul_prod_gaussianReal (a := √t) (b := √(1 - t)) (c := 1)
    (by rw [sq_sqrt ht.1, sq_sqrt (sub_nonneg.2 ht.2)]; ring)
  have h2 : Measurable fun z => ∫ y, H y z ∂ν := (hH.comp measurable_swap).integral_prod_right'
  have h3 := integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (φ := fun z : ℝ × ℝ => √t * z.1 + √(1 - t) * z.2) (by fun_prop) h2.aestronglyMeasurable
  have h4 : Integrable (fun z : ℝ × ℝ => ∫ y, H y (√t * z.1 + √(1 - t) * z.2) ∂ν)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    .of_bound (h2.comp (f := fun z : ℝ × ℝ => √t * z.1 + √(1 - t) * z.2)
      (by fun_prop)).aestronglyMeasurable (K * ν.real univ) (.of_forall fun z =>
        norm_integral_le_of_norm_le_const (.of_forall fun y => hb _ _))
  have h5 : Integrable (fun q : ℝ × Y × ℝ => H q.2.1 (√t * q.2.2 + √(1 - t) * q.1))
      ((gaussianReal 0 1).prod (ν.prod (gaussianReal 0 1))) :=
    .of_bound (hH.comp (f := fun q : ℝ × Y × ℝ => (q.2.1, √t * q.2.2 + √(1 - t) * q.1))
      (by fun_prop)).aestronglyMeasurable K (.of_forall fun q => hb _ _)
  simp only [h1, one_mul, Measure.map_id'] at h3
  rw [h3, integral_prod_symm _ h4]
  exact integral_congr_ae (h5.prod_right_ae.mono fun w hw => integral_prod_symm _ hw)

/-- **The free entropy of an output channel is continuous in the channel and in the variance of the
input.** The densities `f, g ≤ K` are with respect to a finite measure `ν`, and the variances of the
Gaussian inputs are `a ^ 2` and `b ^ 2`. The same fraction `t` of the variance is known in both
channels. The bound does not depend on `t`. -/
theorem abs_outputFreeEntropy_sub_le_of_density (hK : 1 ≤ K)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ y s, f y s ∈ Icc 0 K) (hg : ∀ y s, g y s ∈ Icc 0 K) (hf1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hg1 : ∀ s, ∫ y, g y s ∂ν = 1) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |outputFreeEntropy ν f (a ^ 2) (t * a ^ 2) - outputFreeEntropy ν g (b ^ 2) (t * b ^ 2)| ≤
      (1 + √K * (1 + log K)) * √(ν.real univ) *
        √(∫ z, ∫ y, |f y (a * z) - g y (b * z)| ∂ν ∂gaussianReal 0 1) := by
  have hm {h : Y → ℝ → ℝ} (hhm : Measurable (Function.uncurry h)) (d : ℝ) :
      Measurable (Function.uncurry fun (p : Y × ℝ) w => h p.1 (d * (√t * p.2 + √(1 - t) * w))) :=
    hhm.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, d * (√t * q.1.2 + √(1 - t) * q.2)))
      (by fun_prop)
  have h1 {h : Y → ℝ → ℝ} (hhm : Measurable (Function.uncurry h)) (hh : ∀ y s, h y s ∈ Icc 0 K)
      (hh1 : ∀ s, ∫ y, h y s ∂ν = 1) (d w : ℝ) : ∫ p : Y × ℝ,
        h p.1 (d * (√t * p.2 + √(1 - t) * w)) ∂ν.prod (gaussianReal 0 1) = 1 := by
    rw [integral_prod_symm _ (.of_bound ((hm hhm d).of_uncurry_right).aestronglyMeasurable K
      (.of_forall fun p => (norm_of_nonneg (hh _ _).1).trans_le (hh _ _).2))]
    simp [hh1]
  rw [outputFreeEntropy_eq_integral_prod hfm hf a ht,
    outputFreeEntropy_eq_integral_prod hgm hg b ht]
  refine (abs_integral_mixture_mul_log_sub_le_of_le (ν := ν.prod (gaussianReal 0 1))
    (μ := gaussianReal 0 1) hK (hm hfm a) (hm hgm b) (fun _ _ => hf _ _) (fun _ _ => hg _ _)
    (h1 hfm hf hf1 a) (h1 hgm hg hg1 b)).trans_eq ?_
  have h2 := integral_integral_prod_split_gaussianReal (ν := ν)
    (H := fun y z => |f y (a * z) - g y (b * z)|) (K := K)
    (continuous_abs.measurable.comp ((hfm.comp (f := fun q : Y × ℝ => (q.1, a * q.2))
      (by fun_prop)).sub (hgm.comp (f := fun q : Y × ℝ => (q.1, b * q.2)) (by fun_prop))))
    (fun y z => by
      rw [abs_abs]
      exact abs_sub_le_of_nonneg_of_le (hf _ _).1 (hf _ _).2 (hg _ _).1 (hg _ _).2) ht
  have h3 : (ν.prod (gaussianReal 0 1)).real univ = ν.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod, probReal_univ (μ := gaussianReal 0 1), mul_one]
  rw [h2, h3]

end ProbabilityTheory
