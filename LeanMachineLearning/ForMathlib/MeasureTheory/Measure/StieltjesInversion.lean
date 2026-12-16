/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Inversion of the Stieltjes transform and Sokhotsky's formula

For a finite measure `ν` on `ℝ`, the Stieltjes transform `S ν z = ∫ (x - z)⁻¹ dν(x)` is
`MeasureTheory.resolventTransform ν z` (Mathlib).  On the line `z = l + i ε` its imaginary part is
the density of the smoothing of `ν` by the Cauchy kernel of width `ε`:
`π⁻¹ Im S ν (l + i ε) = ∫ cauchyPDFReal l ε x dν(x)` (`im_resolventTransform`).  As `ε → 0` these
smoothings converge weakly to `ν` (`tendsto_integral_mul_integral_cauchyPDFReal`, the inversion
formula `ν = π⁻¹ lim Im S ν (· + i ε)` of random matrix theory).  For `ν = δ_{x₀}` this is
**Sokhotsky's formula** `δ(x - x₀) = -π⁻¹ lim Im (x - x₀ + i ε)⁻¹` as distributions
(`tendsto_integral_mul_neg_im_inv`).  Krzakala--Zdeborová, Section 3.1.

* `im_resolventTransform`: the imaginary part is a Cauchy smoothing.
* `tendsto_integral_mul_integral_cauchyPDFReal`: weak convergence of the smoothings.
* `tendsto_integral_mul_im_resolventTransform`: the inversion formula in terms of `S ν`.
* `tendsto_integral_mul_neg_im_inv`: Sokhotsky's formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal

namespace MeasureTheory


/-- The resolvent of a complex number at a real point is the inverse of the difference. -/
theorem resolvent_ofReal (z : ℂ) (x : ℝ) : resolvent z x = ((x : ℂ) - z)⁻¹ := by
  simp [resolvent, Ring.inverse_eq_inv']

/-- The imaginary part of the resolvent at `l + i ε` is the Lorentzian
`ε / ((x - l)² + ε²)`. -/
theorem im_resolvent_eq (l : ℝ) {ε : ℝ≥0} (x : ℝ) :
    (resolvent ((l : ℂ) + ε * I) x).im = ε * ((x - l) ^ 2 + (ε : ℝ) ^ 2)⁻¹ := by
  rw [resolvent_ofReal, Complex.inv_im]
  simp [Complex.normSq_apply]
  ring

/-- **The imaginary part of the Stieltjes transform is a Cauchy smoothing.** For a finite measure
`ν` on `ℝ` and `ε ≠ 0`, `Im S ν (l + i ε) = π ∫ cauchyPDFReal l ε x dν(x)`. -/
theorem im_resolventTransform {ν : Measure ℝ} [IsFiniteMeasure ν] (l : ℝ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    (resolventTransform (A := ℂ) ν ((l : ℂ) + ε * I)).im =
      Real.pi * ∫ x, cauchyPDFReal l ε x ∂ν := by
  have hz : ((l : ℂ) + ε * I) ∉ algebraMap ℝ ℂ '' ν.support := by
    rintro ⟨x, -, hx⟩
    have := congrArg Complex.im hx
    simp at this
    exact hε (by exact_mod_cast this.symm)
  have hint := integrable_resolvent (μ := ν) hz
  have h := integral_im hint
  simp only [RCLike.im_to_complex] at h
  rw [resolventTransform_apply, ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only []
  rw [im_resolvent_eq, cauchyPDFReal_def]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


/-- **Rescaling a kernel.** Integrating `f` against the kernel `ε⁻¹ q ((t - x) / ε)` of width `ε`
centred at `x` is averaging `f (x + ε u)` against `q`. -/
lemma integral_mul_inv_mul_comp_div (f q : ℝ → ℝ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t, f t * (ε⁻¹ * q ((t - x) / ε)) = ∫ u, f (x + ε * u) * q u := by
  have h1 : ∫ t, f t * (ε⁻¹ * q ((t - x) / ε)) = ∫ s, f (x + s) * (ε⁻¹ * q (s / ε)) := by
    rw [← integral_add_left_eq_self (fun t => f t * (ε⁻¹ * q ((t - x) / ε))) x]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [add_sub_cancel_left]
  rw [h1]
  have h2 := Measure.integral_comp_mul_left (fun s => f (x + s) * (ε⁻¹ * q (s / ε))) ε
  have h3 : (fun u : ℝ => f (x + ε * u) * (ε⁻¹ * q (ε * u / ε))) =
      fun u => ε⁻¹ * (f (x + ε * u) * q u) := by
    funext u
    rw [mul_div_cancel_left₀ _ hε.ne']
    ring
  simp only [h3, integral_const_mul, smul_eq_mul, abs_inv, abs_of_pos hε] at h2
  field_simp at h2 ⊢
  linarith

/-- **Approximate identity for bounded continuous test functions.** If `q` is integrable with
integral one and `f` is bounded and continuous, then `∫ f (x + ε u) q u du → f x` as `ε → 0`. This
is `tendsto_integral_comp_smul_smul_of_integrable` of Mathlib with a bounded test function instead
of an integrable one. -/
lemma tendsto_integral_comp_add_mul_mul {q : ℝ → ℝ} (hq : Integrable q) (hq1 : ∫ u, q u = 1)
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    Tendsto (fun ε : ℝ≥0 => ∫ u, f (x + ε * u) * q u) (𝓝 0) (𝓝 (f x)) := by
  have key : Tendsto (fun ε : ℝ≥0 => ∫ u, f (x + ε * u) * q u) (𝓝 0)
      (𝓝 (∫ u, f x * q u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖q u‖)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun u => ?_)
      (hq.norm.const_mul C) (ae_of_all _ fun u => ?_)
    · exact ((hf.comp (by fun_prop)).aestronglyMeasurable).mul hq.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (q u)]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · have : Continuous fun ε : ℝ≥0 => f (x + ε * u) * q u :=
        (hf.comp (continuous_const.add (NNReal.continuous_coe.mul continuous_const))).mul
          continuous_const
      simpa using this.tendsto 0
  rwa [integral_const_mul, hq1, mul_one] at key

end MeasureTheory

namespace ProbabilityTheory

/-- The Cauchy kernel of width `ε` is the standard one rescaled. -/
lemma cauchyPDFReal_eq_scale (x : ℝ) (ε : ℝ≥0) (t : ℝ) :
    cauchyPDFReal x ε t = (ε : ℝ)⁻¹ * cauchyPDFReal 0 1 ((t - x) / ε) := by
  rw [cauchyPDFReal_def', cauchyPDFReal_def']
  simp only [NNReal.coe_one, inv_one, mul_one, sub_zero, div_one, NNReal.coe_inv]
  ring

/-- The Cauchy kernel is symmetric in its centre and its argument. -/
lemma cauchyPDFReal_symm (x t : ℝ) (ε : ℝ≥0) : cauchyPDFReal x ε t = cauchyPDFReal t ε x := by
  rw [cauchyPDFReal_def, cauchyPDFReal_def]
  ring_nf

/-- Integrating against the Cauchy kernel of width `ε` centred at `x` is averaging `f` at
`x + ε u` against the standard kernel. -/
lemma integral_mul_cauchyPDFReal (f : ℝ → ℝ) (x : ℝ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∫ t, f t * cauchyPDFReal x ε t = ∫ u, f (x + ε * u) * cauchyPDFReal 0 1 u := by
  simp only [cauchyPDFReal_eq_scale x ε]
  exact integral_mul_inv_mul_comp_div f _ x (lt_of_le_of_ne ε.2 (Ne.symm (by exact_mod_cast hε)))

/-- Pointwise: smoothing a bounded continuous function by the Cauchy kernel recovers it. -/
lemma tendsto_integral_mul_cauchyPDFReal {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    Tendsto (fun ε : ℝ≥0 => ∫ t, f t * cauchyPDFReal x ε t) (𝓝[≠] 0) (𝓝 (f x)) := by
  have key := (tendsto_integral_comp_add_mul_mul (integrable_cauchyPDFReal 0)
    (integral_cauchyPDFReal_eq_one 0 one_ne_zero) hf hC x).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_mul_cauchyPDFReal f x hε).symm

/-- The Cauchy kernel is jointly measurable in its argument and centre. -/
lemma measurable_cauchyPDFReal_uncurry (ε : ℝ≥0) :
    Measurable fun p : ℝ × ℝ => cauchyPDFReal p.2 ε p.1 := by
  simp only [cauchyPDFReal_def]
  exact measurable_const.mul
    ((((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const).inv)

/-- The Cauchy kernel is integrable on the product of Lebesgue measure and a finite
measure. -/
lemma integrable_cauchyPDFReal_prod (ν : Measure ℝ) [IsFiniteMeasure ν] {ε : ℝ≥0} (hε : ε ≠ 0) :
    Integrable (fun p : ℝ × ℝ => cauchyPDFReal p.2 ε p.1) (volume.prod ν) := by
  have hm := measurable_cauchyPDFReal_uncurry ε
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => integrable_cauchyPDFReal x, ?_⟩
  have : (fun x => ∫ l, ‖cauchyPDFReal x ε l‖) = fun _ => 1 := by
    funext x
    have : ∀ l, ‖cauchyPDFReal x ε l‖ = cauchyPDFReal x ε l := fun l =>
      Real.norm_of_nonneg (cauchyPDF_pos x hε l).le
    simp only [this, integral_cauchyPDFReal_eq_one x hε]
  simp only [this]
  exact integrable_const 1

/-- The Cauchy kernel is jointly measurable in its centre and argument. -/
lemma measurable_cauchyPDFReal_uncurry' (ε : ℝ≥0) :
    Measurable fun p : ℝ × ℝ => cauchyPDFReal p.1 ε p.2 := by
  simp only [cauchyPDFReal_def]
  exact measurable_const.mul
    ((((measurable_snd.sub measurable_fst).pow_const 2).add measurable_const).inv)

end ProbabilityTheory

namespace MeasureTheory

/-- **Weak convergence of Cauchy smoothings**: smoothing a finite measure by the Cauchy kernel
converges weakly to the measure. -/
theorem tendsto_integral_mul_integral_cauchyPDFReal {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ l, f l * ∫ x, cauchyPDFReal l ε x ∂ν) (𝓝[≠] 0)
      (𝓝 (∫ x, f x ∂ν)) := by
  have hswap : ∀ ε : ℝ≥0, ε ≠ 0 → ∫ l, f l * ∫ x, cauchyPDFReal l ε x ∂ν =
      ∫ x, (∫ l, f l * cauchyPDFReal x ε l) ∂ν := fun ε hε => by
    have hint : Integrable (Function.uncurry fun (l x : ℝ) => f l * cauchyPDFReal x ε l)
        (volume.prod ν) := by
      refine ((integrable_cauchyPDFReal_prod ν hε).const_mul C).mono'
        ((hf.measurable.comp measurable_fst).mul
          (measurable_cauchyPDFReal_uncurry ε)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
        abs_of_pos (cauchyPDF_pos p.2 hε p.1)]
      exact mul_le_mul_of_nonneg_right (hC _) (cauchyPDF_pos p.2 hε p.1).le
    calc ∫ l, f l * ∫ x, cauchyPDFReal l ε x ∂ν
        = ∫ l, ∫ x, f l * cauchyPDFReal x ε l ∂ν := integral_congr_ae (ae_of_all _ fun l => by
          dsimp only
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x => by
            dsimp only; rw [cauchyPDFReal_symm l x ε]))
      _ = ∫ x, (∫ l, f l * cauchyPDFReal x ε l) ∂ν := integral_integral_swap hint
  have hF : ∀ᶠ ε : ℝ≥0 in 𝓝[≠] 0, ∫ l, f l * ∫ x, cauchyPDFReal l ε x ∂ν =
      ∫ x, (∫ l, f l * cauchyPDFReal x ε l) ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using hswap ε hε
  refine Tendsto.congr' (EventuallyEq.symm hF) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun ε => ?_) ?_ (integrable_const C)
    (ae_of_all _ fun x => tendsto_integral_mul_cauchyPDFReal hf hC x)
  · exact (StronglyMeasurable.integral_prod_right (f := fun (x l : ℝ) => f l * cauchyPDFReal x ε l)
      ((hf.measurable.comp measurable_snd).mul
        (measurable_cauchyPDFReal_uncurry' ε)).stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun x => ?_
    calc ‖∫ l, f l * cauchyPDFReal x ε l‖ ≤ ∫ l, C * cauchyPDFReal x ε l :=
          norm_integral_le_of_norm_le ((integrable_cauchyPDFReal x).const_mul C)
            (ae_of_all _ fun l => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos x hε l)]
              exact mul_le_mul_of_nonneg_right (hC _) (cauchyPDF_pos x hε l).le)
      _ = C := by rw [integral_const_mul, integral_cauchyPDFReal_eq_one x hε, mul_one]

/-- **Inversion of the Stieltjes transform, weak form.** For a finite measure `ν` and a bounded
continuous `f`, `∫ f(l) π⁻¹ Im S ν (l + i ε) dl → ∫ f dν` as `ε → 0`. -/
theorem tendsto_integral_mul_im_resolventTransform {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun ε : ℝ≥0 =>
        ∫ l, f l * (Real.pi⁻¹ * (resolventTransform (A := ℂ) ν ((l : ℂ) + ε * I)).im))
      (𝓝[≠] 0) (𝓝 (∫ x, f x ∂ν)) := by
  refine (tendsto_integral_mul_integral_cauchyPDFReal (ν := ν) hf hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  rw [im_resolventTransform l hε]
  field_simp [Real.pi_ne_zero]

/-- **Sokhotsky's formula**, `δ(x - x₀) = -π⁻¹ lim_{ε → 0} Im (x - x₀ + i ε)⁻¹`, in the sense of
distributions against bounded continuous test functions. -/
theorem tendsto_integral_mul_neg_im_inv {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x₀ : ℝ) :
    Tendsto (fun ε : ℝ≥0 =>
        ∫ l, f l * (-(Real.pi⁻¹ * (((l : ℂ) - x₀ + ε * I)⁻¹).im)))
      (𝓝[≠] 0) (𝓝 (f x₀)) := by
  have h := tendsto_integral_mul_im_resolventTransform (ν := Measure.dirac x₀) hf hC
  rw [integral_dirac] at h
  refine h.congr fun ε => integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  have h2 : (x₀ : ℂ) - ((l : ℂ) + ε * I) = -((l : ℂ) - x₀ + ε * I) := by ring
  rw [resolventTransform_dirac, resolvent_ofReal, h2, inv_neg, Complex.neg_im]
  ring

end MeasureTheory
