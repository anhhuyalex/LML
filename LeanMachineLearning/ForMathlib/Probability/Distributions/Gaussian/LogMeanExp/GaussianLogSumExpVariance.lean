/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Centering
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianCholesky
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Variance of a log-partition function under a Gaussian field

Let `α` be a finite nonempty set of states, `c : α → ℝ` a fixed energy and `v : α → F` a family
of vectors in a real inner product space. The log-partition function of the energy
`c a + ⟪v a, y⟫` in the Gaussian field `y` is
`F y = log ∑ₐ exp (c a + ⟪v a, y⟫)`.
Its gradient is the Gibbs average of the vectors `v a`, so `‖∇F‖ ≤ max_a ‖v a‖`, and the Gaussian
Poincaré inequality gives, for any Gaussian law `G = (stdGaussian E).map (m + T ·)`,
`Var[F; G] ≤ ‖T‖² R²` whenever `‖v a‖ ≤ R` for all `a`.

For the random field Ising model, `y` is the vector of fields, `v σ = β σ` and `R = β √N`
(Krzakala--Zdeborová, Theorem 7, `SpinGlasses.variance_rfim_free_entropy_le`).

* `hasFDerivAt_log_sum_exp_inner`: the gradient is the Gibbs average of `v`.
* `norm_fderiv_log_sum_exp_inner_le`: its norm is at most `R`.
* `ProbabilityTheory.variance_log_sum_exp_inner_le`: the variance bound.
* `ProbabilityTheory.variance_log_sum_exp_le_of_hasGaussianLaw`: a Gaussian field `g` on a
  finite set with `𝔼 g a² ≤ v` has `Var log ∑ₐ exp (g a + h a) ≤ v` (Panchenko, Theorem 1.2).
* `ProbabilityTheory.integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw`: the mean absolute
  deviation is at most `√v`.
* `ProbabilityTheory.variance_log_sum_exp_sum_mul_pi_gaussianReal_le`: the same for i.i.d.
  `N(0, v)` coordinates, `Var ≤ v R²` when `∑ᵢ (s a i)² ≤ R²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

section Gradient

variable {α F : Type*} [Fintype α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The log-partition function `y ↦ log ∑ₐ exp (c a + ⟪v a, y⟫)` has as gradient the Gibbs
average `∑ₐ w a • ⟪v a, ·⟫` with weights `w a = exp (c a + ⟪v a, y⟫) / ∑_b exp (c b + ⟪v b, y⟫)`. -/
theorem hasFDerivAt_log_sum_exp_inner [Nonempty α] (c : α → ℝ) (v : α → F) (y : F) :
    HasFDerivAt (fun y : F => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫)))
      (∑ a, (Real.exp (c a + ⟪v a, y⟫) / ∑ b, Real.exp (c b + ⟪v b, y⟫)) •
        innerSL ℝ (v a)) y := by
  have h := (hasFDerivAt_log_sum_exp c fun a => ⟪v a, y⟫).comp y
    (ContinuousLinearMap.pi fun a => innerSL ℝ (v a)).hasFDerivAt
  convert h using 1
  · funext z
    simp [add_comm]
  · ext z
    simp [add_comm]

/-- The log-partition function of a Gaussian field is smooth. -/
theorem contDiff_log_sum_exp_inner [Nonempty α] (c : α → ℝ) (v : α → F) :
    ContDiff ℝ 1 (fun y : F => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫))) := by
  convert (contDiff_log_sum_exp c).comp
    (ContinuousLinearMap.pi fun a => innerSL ℝ (v a)).contDiff using 1
  funext y
  simp [add_comm]

/-- **The gradient of a log-partition function is a Gibbs average:** if `‖v a‖ ≤ R` for all `a`,
then `‖∇ log ∑ₐ exp (c a + ⟪v a, y⟫)‖ ≤ R`. -/
theorem norm_fderiv_log_sum_exp_inner_le [Nonempty α] (c : α → ℝ) (v : α → F) {R : ℝ}
    (hv : ∀ a, ‖v a‖ ≤ R) (y : F) :
    ‖fderiv ℝ (fun y : F => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫))) y‖ ≤ R := by
  rw [(hasFDerivAt_log_sum_exp_inner c v y).fderiv]
  set Z : ℝ := ∑ b, Real.exp (c b + ⟪v b, y⟫) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hw : ∀ a, 0 ≤ Real.exp (c a + ⟪v a, y⟫) / Z := fun a => by positivity
  have hsum : ∑ a, Real.exp (c a + ⟪v a, y⟫) / Z = 1 := by
    rw [← Finset.sum_div, div_self hZpos.ne']
  calc ‖∑ a, (Real.exp (c a + ⟪v a, y⟫) / Z) • innerSL ℝ (v a)‖
      ≤ ∑ a, ‖(Real.exp (c a + ⟪v a, y⟫) / Z) • innerSL ℝ (v a)‖ := norm_sum_le _ _
    _ ≤ ∑ a, (Real.exp (c a + ⟪v a, y⟫) / Z) * R := Finset.sum_le_sum fun a _ => by
        rw [norm_smul, Real.norm_of_nonneg (hw a), innerSL_apply_norm]
        exact mul_le_mul_of_nonneg_left (hv a) (hw a)
    _ = R := by rw [← Finset.sum_mul, hsum, one_mul]

end Gradient

namespace ProbabilityTheory

variable {α : Type*} [Fintype α]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Variance of a log-partition function in a Gaussian field** (Gaussian Poincaré inequality):
for `G` the law of `m + T x` with `x` a standard Gaussian, a fixed energy `c` and vectors `v a` of
norm at most `R`,
`Var[y ↦ log ∑ₐ exp (c a + ⟪v a, y⟫); G] ≤ ‖T‖² R²`. -/
theorem variance_log_sum_exp_inner_le (c : α → ℝ) (v : α → F) {R : ℝ} (hv : ∀ a, ‖v a‖ ≤ R)
    (m : F) (T : E →L[ℝ] F) :
    Var[fun y : F => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫));
        (stdGaussian E).map (fun x => m + T x)] ≤ ‖T‖ ^ 2 * R ^ 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have h0 : (fun y : F => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫))) = 0 := by
      funext y; simp
    rw [h0, variance_zero]
    positivity
  set f : F → ℝ := fun y => Real.log (∑ a, Real.exp (c a + ⟪v a, y⟫)) with hf
  have hcd : ContDiff ℝ 1 f := contDiff_log_sum_exp_inner c v
  have hR : 0 ≤ R := by
    obtain ⟨a⟩ := hα
    exact (norm_nonneg _).trans (hv a)
  have hbd : ∀ y, ‖fderiv ℝ f y‖ ≤ R := norm_fderiv_log_sum_exp_inner_le c v hv
  have hlip : LipschitzWith ⟨R, hR⟩ f :=
    lipschitzWith_of_nnNorm_fderiv_le (fun y => hcd.differentiable (by norm_num) y)
      (fun y => by exact_mod_cast hbd y)
  set G : Measure F := (stdGaussian E).map (fun x => m + T x) with hG
  have : IsProbabilityMeasure G := by rw [hG]; infer_instance
  have hint : Integrable (fun y => ‖fderiv ℝ f y‖ ^ 2) G := by
    refine Integrable.mono' (integrable_const (R ^ 2))
      ((hcd.continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
  have h := (memLp_and_variance_le_integral_norm_fderiv_sq_map_stdGaussian m T
    hlip.locallyLipschitz (Filter.Eventually.of_forall fun y => hcd.differentiable (by norm_num) y)
    hint).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂G ≤ ∫ _y, R ^ 2 ∂G :=
        integral_mono hint (integrable_const _) fun y => pow_le_pow_left₀ (norm_nonneg _) (hbd y) 2
    _ = R ^ 2 := by simp

/-- **Variance of a log-partition function in i.i.d. Gaussian fields:** for `y` with independent
`N(0, v)` coordinates, a fixed energy `c` and coupling vectors `s a` with `∑ᵢ (s a i)² ≤ R²`,
`Var[log ∑ₐ exp (c a + ∑ᵢ s a i * y i)] ≤ v R²`. -/
theorem variance_log_sum_exp_sum_mul_pi_gaussianReal_le {κ : Type*} [Fintype κ] (c : α → ℝ)
    (s : α → κ → ℝ) {R : ℝ} (hs : ∀ a, ∑ i, s a i ^ 2 ≤ R ^ 2) (v : ℝ≥0) :
    Var[fun y : κ → ℝ => Real.log (∑ a, Real.exp (c a + ∑ i, s a i * y i));
        Measure.pi fun _ : κ => gaussianReal 0 v] ≤ v * R ^ 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have h0 : (fun y : κ → ℝ => Real.log (∑ a, Real.exp (c a + ∑ i, s a i * y i))) = 0 := by
      funext y; simp
    rw [h0, variance_zero]
    positivity
  set f : EuclideanSpace ℝ κ → ℝ := fun y =>
    Real.log (∑ a, Real.exp (c a + ⟪WithLp.toLp 2 (s a), y⟫)) with hf
  have hfy : (fun y : κ → ℝ => Real.log (∑ a, Real.exp (c a + ∑ i, s a i * y i))) =
      f ∘ WithLp.toLp 2 := by
    ext y
    simp only [hf, Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    simp [mul_comm]
  have hvn : ∀ a, ‖WithLp.toLp 2 (s a)‖ ≤ |R| := fun a => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨abs_nonneg R, ?_⟩
    simpa [sq_abs] using hs a
  have hT : ‖(Real.sqrt v : ℝ) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖ ≤
      Real.sqrt v := by
    refine (norm_smul_le (Real.sqrt v) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))).trans ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le
  have hmeas : AEMeasurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ)
      (Measure.pi fun _ : κ => gaussianReal 0 v) := (WithLp.measurable_toLp 2 _).aemeasurable
  have hfm : AEMeasurable f ((Measure.pi fun _ : κ => gaussianReal 0 v).map (WithLp.toLp 2)) := by
    refine (contDiff_log_sum_exp_inner c (fun a => WithLp.toLp 2 (s a))).continuous.measurable
      |>.aemeasurable
  rw [hfy, ← variance_map hfm hmeas, TauCeti.Probability.map_toLp_pi_gaussianReal_zero]
  have h := variance_log_sum_exp_inner_le (E := EuclideanSpace ℝ κ) c
    (fun a => WithLp.toLp 2 (s a)) hvn 0 ((Real.sqrt v : ℝ) • ContinuousLinearMap.id ℝ _)
  simp only [zero_add, smul_apply, ContinuousLinearMap.id_apply] at h
  refine h.trans ?_
  calc ‖(Real.sqrt v : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)‖ ^ 2 * |R| ^ 2
      ≤ Real.sqrt v ^ 2 * |R| ^ 2 := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT 2) (sq_nonneg _)
    _ = v * R ^ 2 := by rw [Real.sq_sqrt (NNReal.coe_nonneg v), sq_abs]

/-- The centered measurable case of `variance_log_sum_exp_le_of_hasGaussianLaw`. -/
private theorem variance_log_sum_exp_le_of_centered [Nonempty α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : α → Ω → ℝ}
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hm : ∀ a, Measurable (g a))
    (h0 : ∀ a, ∫ ω, g a ω ∂P = 0) {v : ℝ} (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) :
    Var[fun ω => Real.log (∑ a, Real.exp (g a ω + h a)); P] ≤ v := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨u, hu⟩ := Matrix.posSemidef_iff_exists_eq_gram.mp
    (posSemidef_covariance fun a => (hg.eval a).memLp_two)
  have hcov : ∀ a b, ∫ ω, g a ω * g b ω ∂P = ⟪u a, u b⟫ := fun a b => by
    have h1 := congrFun (congrFun hu a) b
    simp only [Matrix.of_apply, Matrix.gram_apply] at h1
    rw [← h1, covariance_eq_sub (hg.eval a).memLp_two (hg.eval b).memLp_two, h0 a, h0 b]
    simp
  have hu2 : ∀ a, ‖u a‖ ≤ Real.sqrt v := fun a => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← hcov a a]
    simpa [sq] using hv a
  have hlaw := map_eq_of_integral_mul_eq (X := g) (Y := fun a (x : EuclideanSpace ℝ α) => ⟪u a, x⟫)
    hg (hasGaussianLaw_inner_family_stdGaussian u) h0
    (fun a => integral_strongDual_stdGaussian (innerSL ℝ _))
    (fun a b => by rw [hcov a b, integral_inner_mul_inner_stdGaussian])
  set Fv : (α → ℝ) → ℝ := fun z => Real.log (∑ a, Real.exp (z a + h a)) with hFv
  have hFm : Measurable Fv := by
    simp only [hFv]; fun_prop
  have hgm : Measurable (fun ω a => g a ω) := Measurable.of_eval hm
  have hYm : Measurable (fun (x : EuclideanSpace ℝ α) a => ⟪u a, x⟫) :=
    Measurable.of_eval fun a => (innerSL ℝ (u a)).continuous.measurable
  have h1 : Var[fun ω => Real.log (∑ a, Real.exp (g a ω + h a)); P] =
      Var[Fv; (stdGaussian (EuclideanSpace ℝ α)).map (fun x a => ⟪u a, x⟫)] := by
    rw [← hlaw, variance_map hFm.aemeasurable hgm.aemeasurable]
    rfl
  rw [h1, variance_map hFm.aemeasurable hYm.aemeasurable]
  have h2 := variance_log_sum_exp_inner_le (E := EuclideanSpace ℝ α) h u hu2 0
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α))
  simp only [zero_add, ContinuousLinearMap.id_apply, Measure.map_id'] at h2
  refine (le_of_eq ?_).trans (h2.trans ?_)
  · congr 1
    funext x
    simp [hFv, Function.comp, add_comm]
  · have hv0 : 0 ≤ v := by
      obtain ⟨a⟩ := ‹Nonempty α›
      exact (integral_nonneg fun _ => sq_nonneg _).trans (hv a)
    calc ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α)‖ ^ 2 * Real.sqrt v ^ 2
        ≤ 1 ^ 2 * Real.sqrt v ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            ContinuousLinearMap.norm_id_le 2) (sq_nonneg _)
      _ = v := by rw [Real.sq_sqrt hv0]; ring

/-- The log-partition function of a finite Gaussian family is square-integrable. -/
theorem HasGaussianLaw.memLp_log_sum_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g : α → Ω → ℝ}
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (h : α → ℝ) :
    MemLp (fun ω => Real.log (∑ a, Real.exp (g a ω + h a))) 2 P := by
  have hP := hg.isProbabilityMeasure
  have hgm : ∀ a, AEMeasurable (g a) P := fun a => hg.aemeasurable.eval a
  refine ((memLp_const |Real.log (∑ a, Real.exp (h a))|).add
    (memLp_finsetSum Finset.univ fun a _ => (hg.eval a).memLp_two.abs)).mono'
    (Finset.aemeasurable_fun_sum _ fun a _ => ((hgm a).add_const _).exp).log.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simpa using abs_log_sum_exp_le h fun a => g a ω

/-- **Variance of the free energy of a Gaussian field** (Panchenko, *The Sherrington--Kirkpatrick
model*, Theorem 1.2, variance form). Let `g` be a Gaussian field on a finite set with
`𝔼 g a² ≤ v` and `h` a deterministic bias. Then `Var [log ∑ₐ exp (g a + h a)] ≤ v`.
Panchenko's route gives the constant `2 v`; the Gaussian Poincaré inequality gives `v`. The
covariance of `g` is a Gram matrix `⟪u a, u b⟫`, so `g` has the law of `a ↦ ⟪u a, x⟫` for a standard
Gaussian `x`, and `‖u a‖² = 𝔼 g a² ≤ v`. The field need not be
centered, because its mean can be moved into `h`. -/
theorem variance_log_sum_exp_le_of_hasGaussianLaw [Nonempty α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ}
    (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) :
    Var[fun ω => Real.log (∑ a, Real.exp (g a ω + h a)); P] ≤ v := by
  obtain ⟨f, m, hf, hfm, hf0, hfv, hgf⟩ := hg.exists_measurable_centered
  rw [variance_congr (Y := fun ω => Real.log (∑ a, Real.exp (f a ω + (m a + h a))))
    (hgf.mono fun ω hω => by simp only [hω, add_assoc])]
  exact variance_log_sum_exp_le_of_centered hf hfm hf0
    (fun a => (hfv a).trans_le (hg.variance_le_of_integral_sq_le hv a)) _

/-- **The mean absolute deviation of the free energy of a Gaussian field** with `𝔼 g a² ≤ v` is at
most `√v`, for every deterministic bias `h`. -/
theorem integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw [Nonempty α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P)
    {v : ℝ} (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (h : α → ℝ) :
    ∫ ω, |Real.log (∑ a, Real.exp (g a ω + h a)) -
      ∫ ω', Real.log (∑ a, Real.exp (g a ω' + h a)) ∂P| ∂P ≤ √v :=
  have := hg.isProbabilityMeasure
  (TauCeti.integral_abs_sub_integral_le_sqrt_variance (hg.memLp_log_sum_exp h)).trans
    (Real.sqrt_le_sqrt (variance_log_sum_exp_le_of_hasGaussianLaw hg hv h))

/-- The mean square deviation of the rescaled free energy `c log ∑ₐ exp (g a)` of a Gaussian field
with `𝔼 g a² ≤ v` is at most `c² v`. With `c = N⁻¹` this is the variance of the free energy per
site. -/
theorem integral_sq_mul_log_sum_exp_sub_le [Nonempty α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P) {v : ℝ}
    (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) (c : ℝ) :
    ∫ ω, (c * Real.log (∑ a, Real.exp (g a ω)) -
      c * ∫ ω', Real.log (∑ a, Real.exp (g a ω')) ∂P) ^ 2 ∂P ≤ c ^ 2 * v := by
  have h := variance_log_sum_exp_le_of_hasGaussianLaw hg hv fun _ => 0
  have hm := (hg.memLp_log_sum_exp fun _ => 0).aestronglyMeasurable.aemeasurable
  simp only [add_zero] at h hm
  rw [variance_eq_integral hm] at h
  simp only [← mul_sub, mul_pow, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

end ProbabilityTheory
