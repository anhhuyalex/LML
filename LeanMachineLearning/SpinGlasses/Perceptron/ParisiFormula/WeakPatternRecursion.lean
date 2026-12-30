/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardPair
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.AveragedCumulantExpansion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.CorrelatedMeanContinuity

/-!
# The pattern recursion for a weak activation function

Let `u` be a bounded measurable function, and let `K r` be the mean of `u X u Y` for two standard
Gaussian variables with the covariance `r`. For an activation function `t u` with a small factor
`t`, the value of the pattern recursion at a monotone path `p` is

`V_{t u}(p) = t 𝔼 u(G) + t² / 2 (𝔼 u(G)² - ∫ K(p(s)) ds) + O(t³)`,

uniformly in the path. So the second-order term is an average of the function `K` of the path. The
same formula holds for the mean of `log ⟨exp (t u(g))⟩` for any random probability measure and an
independent Gaussian field `g` with variance `1`; then `K` is averaged over the covariance of the
field at two independent points.

The function `K` is called the overlap function of `u`. It is continuous on `[-1, 1]` for every
bounded measurable `u`.

## Main results

* `SpinGlasses.continuousOn_overlapFunction`: the overlap function is continuous.
* `SpinGlasses.const_mul_weak_properties`: a factor `c θ` multiplies the overlap function by
  `c θ ^ 2`.
* `SpinGlasses.abs_integral_log_integral_exp_const_mul_sub_le`: the expansion for a fixed
  probability measure and a Gaussian field.
* `SpinGlasses.abs_integral_integral_tilted_const_mul_sub_le`: the expansion of the tilted mean.
* `SpinGlasses.abs_monotonePathRecursion_const_mul_sub_le`: the expansion of the recursion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SpinGlasses

variable {u K : ℝ → ℝ} {B : ℝ}

/-! ### The overlap function -/

/-- **The overlap function is continuous on** `[-1, 1]`, for a bounded measurable function `u`. -/
theorem continuousOn_overlapFunction (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r) : ContinuousOn K (Icc (-1) 1) := by
  have h : MemLp u 2 (gaussianReal 0 1) := .of_bound hu.aestronglyMeasurable B (ae_of_all _ hB)
  exact (continuousOn_integral_mul_gaussianReal_correlated h h).congr fun r hr => (hK r hr).symm

/-- The overlap function of a function with `|u| ≤ B` is at most `B²`. -/
theorem abs_overlapFunction_le (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    |K r| ≤ B ^ 2 := by
  rw [← hK r hr, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_ae_norm_le (C := B ^ 2) (ae_of_all _ fun z => ?_))
  rw [norm_mul, sq B]
  exact mul_le_mul (hB _) (hB _) (norm_nonneg _) ((abs_nonneg _).trans (hB 0))

/-- **Weak functions with changed strengths.** Let `|u θ x| ≤ B` and `|c θ| ≤ C`. Then the functions
`c θ * u θ` are jointly measurable and bounded by `C B`, and their overlap functions are
`c θ ^ 2 * K θ`. -/
theorem const_mul_weak_properties {Θ : Type*} [MeasurableSpace Θ] {u K : Θ → ℝ → ℝ} {c : Θ → ℝ}
    {C : ℝ} (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B) (hc : Measurable c)
    (hC : ∀ θ, |c θ| ≤ C)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) :
    Measurable (uncurry fun θ x => c θ * u θ x) ∧ (∀ θ x, |c θ * u θ x| ≤ C * B) ∧
      ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, c θ * u θ z.1 *
        (c θ * u θ (r * z.1 + √(1 - r ^ 2) * z.2))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = c θ ^ 2 * K θ r := by
  refine ⟨(hc.comp measurable_fst).mul hu, fun θ x => abs_mul_le_mul_of_abs_le (hC θ) (hB θ x),
    fun θ r hr => ?_⟩
  rw [← hK θ r hr, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- The strengths `1 + (y - 1) s` with `|s| ≤ 1` are at most `1 + |y - 1|`. -/
theorem abs_one_add_sub_one_mul_le {s : ℝ} (hs : |s| ≤ 1) (y : ℝ) :
    |1 + (y - 1) * s| ≤ 1 + |y - 1| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul]
  exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hs) 1

/-- The overlap function of `u θ` is jointly measurable in the type `θ` and in the overlap. -/
theorem measurable_overlapFunction {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {u K : Θ → ℝ → ℝ} (hu : Measurable (uncurry u))
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) {t : X → Θ} (ht : Measurable t)
    {r : X → ℝ} (hr : Measurable r) (hrI : ∀ x, r x ∈ Icc (-1 : ℝ) 1) :
    Measurable fun x => K (t x) (r x) := by
  simp only [← hK _ _ (hrI _)]
  have h1 : Measurable fun w : X × ℝ × ℝ => u (t w.1) w.2.1 :=
    hu.comp (by fun_prop : Measurable fun w : X × ℝ × ℝ => (t w.1, w.2.1))
  have h2 : Measurable fun w : X × ℝ × ℝ =>
      u (t w.1) (r w.1 * w.2.1 + √(1 - r w.1 ^ 2) * w.2.2) :=
    hu.comp (by fun_prop : Measurable fun w : X × ℝ × ℝ =>
      (t w.1, r w.1 * w.2.1 + √(1 - r w.1 ^ 2) * w.2.2))
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable

section Field

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω} {g : S → Ω → ℝ}
  {q : S → S → ℝ}

omit [MeasurableSpace S] in
/-- The first two moments of a bounded function of a Gaussian field with variance `1`. -/
theorem integral_comp_field_moments (hu : Measurable u)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
    (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) (hq : ∀ s, q s s = 1) (s s' : S) :
    ∫ ω, u (g s ω) ∂P = ∫ y, u y ∂gaussianReal 0 1 ∧
      ∫ ω, u (g s ω) ^ 2 ∂P = ∫ y, u y ^ 2 ∂gaussianReal 0 1 ∧
      ∫ ω, u (g s ω) * u (g s' ω) ∂P = K (q s s') := by
  have h2 (s : S) : ∫ ω, g s ω ^ 2 ∂P = 1 := by simpa only [sq, hq] using hgq s s
  have h := hg.hasGaussianLaw_prodMk (s := s) (t := s')
  have hlaw : P.map (g s) = gaussianReal 0 1 := by
    rw [(hg.hasGaussianLaw_eval s).map_eq_gaussianReal, hg0,
      variance_of_integral_eq_zero (hg.hasGaussianLaw_eval s).aemeasurable (hg0 s), h2 s]
    simp
  have hm := (hg.hasGaussianLaw_eval s).aemeasurable
  obtain ⟨hr, h3⟩ := h.integral_comp_prodMk_eq (hg0 s) (hg0 s') (h2 s) (h2 s') (hgq s s')
    (F := fun z => u z.1 * u z.2) (Measurable.stronglyMeasurable (by fun_prop))
  refine ⟨?_, ?_, h3.trans (hK _ hr)⟩
  · rw [← hlaw, integral_map hm hu.aestronglyMeasurable]
  · rw [← hlaw, integral_map hm (hu.pow_const 2).aestronglyMeasurable]

variable {G : Measure S} [IsProbabilityMeasure G]

/-- **The mean free energy of a weak function of a Gaussian field.** Let `G` be a probability
measure on `S`, and let `g` be a centered Gaussian field on `S` with variance `1` and covariance
`q`. Then `𝔼 log ⟨exp (t u(g))⟩` is given up to `O(t³)` by the first two moments of `u(G)` and by
the mean of `K(q s s')` for two independent points. -/
theorem abs_integral_log_integral_exp_const_mul_sub_le (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    (hgm : Measurable (uncurry g)) (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
    (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) (hq : ∀ s, q s s = 1) (t : ℝ) :
    |∫ ω, Real.log (∫ s, Real.exp (t * u (g s ω)) ∂G) ∂P - (t * (∫ y, u y ∂gaussianReal 0 1) +
      t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) - ∫ s, ∫ s', K (q s s') ∂G ∂G))| ≤
        B ^ 3 / 3 * |t| ^ 3 := by
  have := hg.isProbabilityMeasure
  have h := abs_integral_cgf_sub_le (G := G) (P := P) (Y := fun s ω => u (g s ω))
    (hu.comp hgm) (fun _ _ => hB _) t
  have hm := integral_comp_field_moments hu hK hg hg0 hgq hq
  simpa only [cgf, mgf, fun s => (hm s s).1, fun s => (hm s s).2.1, (hm _ _).2.2, integral_const,
    probReal_univ, one_smul] using h

/-- **The tilted mean of a weak function of a Gaussian field,** in the situation of
`abs_integral_log_integral_exp_const_mul_sub_le`. -/
theorem abs_integral_integral_tilted_const_mul_sub_le (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    (hgm : Measurable (uncurry g)) (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
    (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) (hq : ∀ s, q s s = 1) (t : ℝ) :
    |∫ ω, ∫ s, u (g s ω) ∂G.tilted (fun s => t * u (g s ω)) ∂P -
      ((∫ y, u y ∂gaussianReal 0 1) + t * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ s, ∫ s', K (q s s') ∂G ∂G))| ≤ B ^ 3 * t ^ 2 := by
  have := hg.isProbabilityMeasure
  have h := abs_integral_integral_tilted_mul_sub_le (G := G) (P := P) (Y := fun s ω => u (g s ω))
    (hu.comp hgm) (fun _ _ => hB _) t
  have hm := integral_comp_field_moments hu hK hg hg0 hgq hq
  simpa only [fun s => (hm s s).1, fun s => (hm s s).2.1, (hm _ _).2.2, integral_const,
    probReal_univ, one_smul] using h

end Field

/-- The expansion averaged over a random probability measure `G a`, in terms of the law `Λ` of the
covariance array of a sample from `G`. -/
private theorem abs_integral_integral_log_integral_exp_const_mul_sub_le {S A Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω] {P : Measure Ω} {g : S → Ω → ℝ}
    {q : S → S → ℝ} (hqm : Measurable (uncurry q)) {μ : Measure A} [IsProbabilityMeasure μ]
    {G : Kernel A S} [IsMarkovKernel G] (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hKc : Continuous K)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    (hgm : Measurable (uncurry g)) (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
    (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) (hq : ∀ s, q s s = 1) (t : ℝ)
    (hi : Integrable (fun a => ∫ ω, Real.log (∫ s, Real.exp (t * u (g s ω)) ∂G a) ∂P) μ) :
    |∫ a, ∫ ω, Real.log (∫ s, Real.exp (t * u (g s ω)) ∂G a) ∂P ∂μ -
      (t * (∫ y, u y ∂gaussianReal 0 1) + t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ R, K (R 0 1) ∂((μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
          fun σ (l l' : ℕ) => q (σ l) (σ l'))))| ≤ B ^ 3 / 3 * |t| ^ 3 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    hKc.continuousOn
  have hqI (s s' : S) : ‖K (q s s')‖ ≤ C := by
    have h2 (s : S) : ∫ ω, g s ω ^ 2 ∂P = 1 := by simpa only [sq, hq] using hgq s s
    exact hC _ ((hg.hasGaussianLaw_prodMk (s := s) (t := s')).integral_comp_prodMk_eq (hg0 s)
      (hg0 s') (h2 s) (h2 s') (hgq s s') (F := fun _ => (0 : ℝ)) stronglyMeasurable_const).1
  have hKq : StronglyMeasurable fun z : S × S => K (q z.1 z.2) :=
    (hKc.measurable.comp hqm).stronglyMeasurable
  have hint (a : A) : ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a) = ∫ s, ∫ s', K (q s s') ∂G a ∂G a := by
    rw [Kernel.prod_apply, integral_prod _ (.of_bound hKq.aestronglyMeasurable C
      (ae_of_all _ fun z => hqI _ _))]
  have hΛ : ∫ R, K (R 0 1) ∂((μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
      fun σ (l l' : ℕ) => q (σ l) (σ l')) = ∫ a, ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a) ∂μ := by
    refine (integral_map_bind_infinitePi_comp (P := μ) (G := fun a => G a) G.measurable hqm
      (S := Fin 2) (e := Fin.val) Fin.val_injective (g := fun R => K (R 0 1))
      (hKc.measurable.comp (by fun_prop)).stronglyMeasurable (C := C) fun σ => hqI _ _).trans ?_
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [Kernel.prod_apply]
    exact (measurePreserving_finTwoArrow (G a)).integral_comp' (fun z : S × S => K (q z.1 z.2))
  have hk : Integrable (fun a => ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a)) μ :=
    .of_bound hKq.integral_kernel.aestronglyMeasurable C (ae_of_all _ fun a => by
      simpa using norm_integral_le_of_norm_le_const (μ := (G ×ₖ G) a) (ae_of_all _ fun z =>
        hqI z.1 z.2))
  have e : (∫ a, ∫ ω, Real.log (∫ s, Real.exp (t * u (g s ω)) ∂G a) ∂P ∂μ) -
      (t * (∫ y, u y ∂gaussianReal 0 1) + t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ a, ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a) ∂μ)) =
      ∫ a, (∫ ω, Real.log (∫ s, Real.exp (t * u (g s ω)) ∂G a) ∂P) -
        (t * (∫ y, u y ∂gaussianReal 0 1) + t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
          ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a))) ∂μ := by
    have h2 : Integrable (fun a => t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a))) μ := ((integrable_const _).sub hk).const_mul _
    have h3 : Integrable (fun a => t * (∫ y, u y ∂gaussianReal 0 1) + t ^ 2 / 2 *
        ((∫ y, u y ^ 2 ∂gaussianReal 0 1) - ∫ z, K (q z.1 z.2) ∂((G ×ₖ G) a))) μ :=
      (integrable_const _).add h2
    rw [integral_sub hi h3, integral_add (integrable_const _) h2,
      integral_const_mul (t ^ 2 / 2), integral_sub (integrable_const _) hk]
    simp only [integral_const, probReal_univ, one_smul]
  rw [hΛ, e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_ae_norm_le (ae_of_all _ fun a => ?_)
  rw [hint]
  exact abs_integral_log_integral_exp_const_mul_sub_le hu hB hK hgm hg hg0 hgq hq t

/-- The expansion of the recursion, if the overlap function is continuous on the whole line. -/
private theorem abs_monotonePathRecursion_const_mul_sub_le_of_continuous (hu : Measurable u)
    (hB : ∀ x, |u x| ≤ B) (hKc : Continuous K)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (t : ℝ) :
    |monotonePathRecursion (fun x => t * u x) 1 p - (t * (∫ y, u y ∂gaussianReal 0 1) +
      t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) - ∫ s in (0 : ℝ)..1, K (p s)))| ≤
        B ^ 3 / 3 * |t| ^ 3 := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_continuousMap_eq_monotonePathRecursion (hu.const_mul t)
    (isBigO_one_add_abs_of_forall_abs_le fun x => (abs_mul t (u x)).trans_le
      (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)))
  obtain ⟨Γ, hΓ, hΓp⟩ := hp.exists_isGhirlandaGuerraOverlapLaw
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hKc.continuousOn
  have hlim := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hΓ' (g := fun R => K (R 0 1))
    (hKc.comp (by fun_prop)) (K := C) (.of_forall fun n =>
      (h n).1.ae_apply_zero_one_mem_Icc.mono fun R hR => hC _ hR)).2
  have hK' : ∫ R, K (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) = ∫ s in (0 : ℝ)..1, K (p s) :=
    (hΓp.integral_comp hKc.stronglyMeasurable).symm
  rw [← hΦ' Γ hΓ p hΓp, ← hK']
  refine le_of_tendsto (((Φ.continuous.tendsto Γ).comp hΓ').sub ((hlim.const_sub _).const_mul _
    |>.const_add _)).abs (.of_forall fun n => ?_)
  obtain ⟨hΓg, r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h n
  obtain ⟨G, hGp, -, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq hζ0 hζ1 hmono
    hq.monotoneOn hq0 (by simpa only [hqr] using hΓg) h01
  obtain ⟨hgm, hg, hg0, hcov⟩ := isGaussianProcess_cascadeField hq.monotoneOn hq0
  have hq1 (α : Fin r → ℕ) : q (Fin.prefixOverlap α α) = 1 := by
    rw [Fin.prefixOverlap_self, Fin.val_last, hqr]
  obtain ⟨hi, hval⟩ := hΦ (Fin r → ℕ) (fun α β => q (Fin.prefixOverlap α β))
    (measurable_of_countable _) hq1 _ cascadeLaw(ζ) G G.measurable _
      labelLaw(fun _ => gaussianReal 0 1) _ hgm hg hg0 hcov
  have key := abs_integral_integral_log_integral_exp_const_mul_sub_le (μ := cascadeLaw(ζ)) (G := G)
    (measurable_of_countable _) hu hB hKc hK hgm hg hg0 hcov hq1 t hi
  simpa only [Function.comp_apply, hval (Γ' n) hΓeq, hΓeq] using key

/-- **The pattern recursion for a weak activation function** `t u`, at any monotone path. The
remainder is at most `B³ |t|³ / 3` if `|u| ≤ B`. -/
theorem abs_monotonePathRecursion_const_mul_sub_le (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (t : ℝ) :
    |monotonePathRecursion (fun x => t * u x) 1 p - (t * (∫ y, u y ∂gaussianReal 0 1) +
      t ^ 2 / 2 * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) - ∫ s in (0 : ℝ)..1, K (p s)))| ≤
        B ^ 3 / 3 * |t| ^ 3 := by
  -- only the values of `K` in `[-1, 1]` are relevant
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have h2 (r : ℝ)
  (hr : r ∈ Icc (-1 : ℝ) 1) : IccExtend h1 ((Icc (-1 : ℝ) 1).domRestrict K) r = K r :=
    IccExtend_of_mem h1 _ hr
  have h := abs_monotonePathRecursion_const_mul_sub_le_of_continuous hu hB
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_overlapFunction hu hB hK)).Icc_extend'
    (fun r hr => (hK r hr).trans (h2 r hr).symm) hp t
  have e : ∫ s in (0 : ℝ)..1, IccExtend h1 ((Icc (-1 : ℝ) 1).domRestrict K) (p s) =
      ∫ s in (0 : ℝ)..1, K (p s) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      h2 _ (Icc_subset_Icc_left (by norm_num) (hp.mem_Icc s hs))
  rwa [e] at h

end SpinGlasses
