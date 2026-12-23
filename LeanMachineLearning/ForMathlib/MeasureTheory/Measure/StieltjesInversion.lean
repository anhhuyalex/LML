/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Inversion of the Stieltjes transform and Sokhotsky's formula

For a finite measure `ν` on `ℝ`, the Stieltjes transform `S ν z = ∫ (x - z)⁻¹ dν(x)` is
`MeasureTheory.resolventTransform ν z` (Mathlib).  On the line `z = l + i ε` its imaginary part is
the density of the smoothing of `ν` by the Cauchy kernel of width `ε`:
`π⁻¹ Im S ν (l + i ε) = ∫ cauchyPDFReal l ε x dν(x)` (`im_resolventTransform_ofReal_add_mul_I`).  As
`ε → 0` these smoothings converge weakly to `ν` (`tendsto_integral_mul_integral_cauchyPDFReal`, the
inversion formula `ν = π⁻¹ lim Im S ν (· + i ε)` of random matrix theory).  For `ν = δ_{x₀}` this is
**Sokhotsky's formula** `δ(x - x₀) = -π⁻¹ lim Im (x - x₀ + i ε)⁻¹` as distributions
(`tendsto_integral_mul_neg_im_inv`).  Krzakala--Zdeborová, Section 3.1.

* `im_resolventTransform_ofReal_add_mul_I`: the imaginary part is a Cauchy smoothing.
* `tendsto_integral_mul_integral_cauchyPDFReal`: weak convergence of the smoothings.
* `tendsto_integral_mul_im_resolventTransform`: the inversion formula in terms of `S ν`, for
  test functions with values in any Banach space (`ℝ`, `ℂ`, ...).
* `tendsto_integral_comp_add_mul_mul`, `tendsto_integral_mul_cauchyPDFReal`: the approximate
  identity, jointly in the centre and the width of the kernel.
* `tendsto_im_resolventTransform_withDensity`: pointwise inversion `π⁻¹ Im S ν (x₀ + i ε) → g x₀`
  at a continuity point `x₀` of the density `g` of `ν`.
* `tendsto_im_resolventTransform_of_notMem_support`: `Im S ν (x₀ + i ε) → 0` off the support.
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

/-- A nonreal number is not a real number. -/
theorem notMem_algebraMap_image_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (s : Set ℝ) :
    z ∉ algebraMap ℝ ℂ '' s := by
  rintro ⟨x, -, rfl⟩
  exact hz (ofReal_im x)

/-- The Stieltjes transform is additive in the measure off the real axis. -/
theorem resolventTransform_add_measure (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (A := ℂ) (μ + ν) z =
      resolventTransform (A := ℂ) μ z + resolventTransform (A := ℂ) ν z := by
  simp only [resolventTransform_apply]
  exact integral_add_measure
    (integrable_resolvent (notMem_algebraMap_image_of_im_ne_zero hz _))
    (integrable_resolvent (notMem_algebraMap_image_of_im_ne_zero hz _))

/-- **The imaginary part of the Stieltjes transform is a Cauchy smoothing.** For a finite measure
`ν` on `ℝ` and `ε ≠ 0`, `Im S ν (l + i ε) = π ∫ cauchyPDFReal l ε x dν(x)`. -/
theorem im_resolventTransform_ofReal_add_mul_I {ν : Measure ℝ} [IsFiniteMeasure ν] (l : ℝ)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    (resolventTransform (A := ℂ) ν ((l : ℂ) + ε * I)).im =
      Real.pi * ∫ x, cauchyPDFReal l ε x ∂ν := by
  have hz : ((l : ℂ) + ε * I).im ≠ 0 := by simpa using NNReal.coe_ne_zero.2 hε
  have hint := integrable_resolvent (μ := ν) (notMem_algebraMap_image_of_im_ne_zero hz _)
  have h := integral_im hint
  simp only [RCLike.im_to_complex] at h
  rw [resolventTransform_apply, ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only []
  rw [im_resolvent_eq, cauchyPDFReal_def]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rescaling a kernel.** Integrating `f` against the kernel `ε⁻¹ q ((t - x) / ε)` of width `ε`
centred at `x` is averaging `f (x + ε u)` against `q`. -/
lemma integral_mul_inv_mul_comp_div (f : ℝ → E) (q : ℝ → ℝ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t, (ε⁻¹ * q ((t - x) / ε)) • f t = ∫ u, q u • f (x + ε * u) := by
  have h1 : ∫ t, (ε⁻¹ * q ((t - x) / ε)) • f t = ∫ s, (ε⁻¹ * q (s / ε)) • f (x + s) := by
    rw [← integral_add_left_eq_self (fun t => (ε⁻¹ * q ((t - x) / ε)) • f t) x]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [add_sub_cancel_left]
  have h2 := Measure.integral_comp_mul_left (fun s => (ε⁻¹ * q (s / ε)) • f (x + s)) ε
  have h3 : (fun u : ℝ => (ε⁻¹ * q (ε * u / ε)) • f (x + ε * u)) =
      fun u => ε⁻¹ • (q u • f (x + ε * u)) := by
    funext u
    rw [mul_div_cancel_left₀ _ hε.ne', mul_smul]
  simp only [h3, integral_smul, abs_inv, abs_of_pos hε] at h2
  rw [h1]
  exact (smul_right_injective E (inv_ne_zero hε.ne') h2).symm

/-- **Approximate identity for bounded continuous test functions.** If `q` is integrable with
integral one and `f` is bounded and continuous, then `∫ q u • f (x + ε u) du → f x₀` as
`(x, ε) → (x₀, 0)` along any countably generated filter. Taking the filter `𝓝 x₀ ×ˢ 𝓝 0` gives
convergence jointly in the centre and the width. This is
`tendsto_integral_comp_smul_smul_of_integrable` of Mathlib with a bounded test function instead of
an integrable one. -/
lemma tendsto_integral_comp_add_mul_mul [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {q : ℝ → ℝ} (hq : Integrable q) (hq1 : ∫ u, q u = 1)
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {x : α → ℝ} {ε : α → ℝ≥0} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun a => ∫ u, q u • f (x a + ε a * u)) l (𝓝 (f x₀)) := by
  have hε' : Tendsto (fun a => (ε a : ℝ)) l (𝓝 0) := by
    simpa using NNReal.tendsto_coe.2 hε
  have key : Tendsto (fun a => ∫ u, q u • f (x a + ε a * u)) l (𝓝 (∫ u, q u • f x₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖q u‖ * C)
      (Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ae_of_all _ fun u => ?_)
      (hq.norm.mul_const C) (ae_of_all _ fun u => ?_)
    · exact hq.aestronglyMeasurable.smul
        ((hf.comp (by fun_prop : Continuous fun u : ℝ => x a + (ε a : ℝ) * u)).aestronglyMeasurable)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · have hc : Tendsto (fun a => x a + (ε a : ℝ) * u) l (𝓝 (x₀ + 0 * u)) :=
        hx.add (hε'.mul_const u)
      simpa using ((hf.tendsto _).comp hc).const_smul (q u)
  rwa [integral_smul_const, hq1, one_smul] at key

end Kernel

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

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating against the Cauchy kernel of width `ε` centred at `x` is averaging `f` at
`x + ε u` against the standard kernel. -/
lemma integral_mul_cauchyPDFReal (f : ℝ → E) (x : ℝ) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∫ t, cauchyPDFReal x ε t • f t = ∫ u, cauchyPDFReal 0 1 u • f (x + ε * u) := by
  simp only [cauchyPDFReal_eq_scale x ε]
  exact integral_mul_inv_mul_comp_div f _ x (lt_of_le_of_ne ε.val_nonneg
      (Ne.symm (by exact_mod_cast hε)))

/-- Smoothing a bounded continuous function by the Cauchy kernel recovers it, jointly in the
centre and the width: `∫ cauchyPDFReal x ε t • f t dt → f x₀` as `(x, ε) → (x₀, 0)` with `ε ≠ 0`,
along any countably generated filter. -/
lemma tendsto_integral_mul_cauchyPDFReal [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    {x : α → ℝ} {ε : α → ℝ≥0} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hε : Tendsto ε l (𝓝 0))
    (hε0 : ∀ᶠ a in l, ε a ≠ 0) :
    Tendsto (fun a => ∫ t, cauchyPDFReal (x a) (ε a) t • f t) l (𝓝 (f x₀)) := by
  refine (tendsto_integral_comp_add_mul_mul (integrable_cauchyPDFReal 0)
    (integral_cauchyPDFReal_eq_one 0 one_ne_zero) hf hC hx hε).congr' ?_
  filter_upwards [hε0] with a ha
  exact (integral_mul_cauchyPDFReal f (x a) ha).symm

/-- The standard Cauchy kernel is even. -/
lemma cauchyPDFReal_neg (u : ℝ) : cauchyPDFReal 0 1 (-u) = cauchyPDFReal 0 1 u := by
  simp only [cauchyPDFReal_def, sub_zero, neg_sq]

/-- **Pointwise Cauchy smoothing at a continuity point.** If `g` is integrable and continuous at
`x₀`, then `∫ cauchyPDFReal x₀ ε t • g t dt → g x₀` as `ε → 0`. This is
`tendsto_integral_comp_smul_smul_of_integrable'` of Mathlib for the standard Cauchy kernel, whose
decay `‖u‖ φ u → 0` is the hypothesis there. -/
lemma tendsto_integral_mul_cauchyPDFReal_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : Integrable g) {x₀ : ℝ}
    (hc : ContinuousAt g x₀) :
    Tendsto (fun ε : ℝ≥0 => ∫ t, cauchyPDFReal x₀ ε t • g t) (𝓝[≠] 0) (𝓝 (g x₀)) := by
  have hdecay : Tendsto (fun u : ℝ => ‖u‖ ^ Module.finrank ℝ ℝ * cauchyPDFReal 0 1 u)
      (Bornology.cobounded ℝ) (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ => Real.pi⁻¹ * ‖u‖⁻¹) (Bornology.cobounded ℝ) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul Real.pi⁻¹
    refine squeeze_zero (fun u => by
        have := (cauchyPDF_pos 0 one_ne_zero u).le
        positivity) (fun u => ?_) hlim
    rw [Module.finrank_self, pow_one, cauchyPDFReal_def]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hsq : ‖u‖ ^ 2 = u ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    simp only [NNReal.coe_one, one_pow, sub_zero]
    have h1 : ‖u‖ * (u ^ 2 + 1)⁻¹ ≤ ‖u‖⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hu']
      nlinarith
    calc ‖u‖ * (Real.pi⁻¹ * 1 * (u ^ 2 + 1)⁻¹) = Real.pi⁻¹ * (‖u‖ * (u ^ 2 + 1)⁻¹) := by ring
      _ ≤ Real.pi⁻¹ * ‖u‖⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpeak := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (fun u => (cauchyPDF_pos 0 one_ne_zero u).le) (integral_cauchyPDFReal_eq_one 0 one_ne_zero)
    hdecay hg hc
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ)) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  refine (hpeak.comp (tendsto_inv_nhdsGT_zero.comp hcoe)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (ε : ℝ) ≠ 0 := by exact_mod_cast hε
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h1 : (ε : ℝ)⁻¹ • (x₀ - t) = -((t - x₀) / ε) := by
    rw [smul_eq_mul]
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [cauchyPDFReal_eq_scale x₀ ε t, Module.finrank_self, pow_one, h1, cauchyPDFReal_neg]

end Smoothing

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

/-- **Fubini for the Cauchy smoothing**: smoothing the measure or smoothing the test function. -/
theorem integral_cauchyPDFReal_smul_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → E} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∫ l, (∫ x, cauchyPDFReal l ε x ∂ν) • f l = ∫ x, (∫ l, cauchyPDFReal x ε l • f l) ∂ν := by
  have hint : Integrable (Function.uncurry fun (l x : ℝ) => cauchyPDFReal x ε l • f l)
      (volume.prod ν) := by
    refine ((integrable_cauchyPDFReal_prod ν hε).const_mul C).mono'
      ((measurable_cauchyPDFReal_uncurry ε).aestronglyMeasurable.smul
        (hf.comp continuous_fst).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair, norm_smul, Real.norm_of_nonneg (cauchyPDF_pos p.2 hε p.1).le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (cauchyPDF_pos p.2 hε p.1).le
  calc ∫ l, (∫ x, cauchyPDFReal l ε x ∂ν) • f l
      = ∫ l, ∫ x, cauchyPDFReal x ε l • f l ∂ν := integral_congr_ae (ae_of_all _ fun l => by
        dsimp only
        rw [← integral_smul_const]
        exact integral_congr_ae (ae_of_all _ fun x => by
          dsimp only; rw [cauchyPDFReal_symm l x ε]))
    _ = ∫ x, (∫ l, cauchyPDFReal x ε l • f l) ∂ν := integral_integral_swap hint

/-- **Weak convergence of Cauchy smoothings**: smoothing a finite measure by the Cauchy kernel
converges weakly to the measure, against bounded continuous test functions with values in any
Banach space (real, complex, vector valued). -/
theorem tendsto_integral_mul_integral_cauchyPDFReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun ε : ℝ≥0 => ∫ l, (∫ x, cauchyPDFReal l ε x ∂ν) • f l) (𝓝[≠] 0)
      (𝓝 (∫ x, f x ∂ν)) := by
  have hF : ∀ᶠ ε : ℝ≥0 in 𝓝[≠] 0, ∫ l, (∫ x, cauchyPDFReal l ε x ∂ν) • f l =
      ∫ x, (∫ l, cauchyPDFReal x ε l • f l) ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using integral_cauchyPDFReal_smul_swap hf hC hε
  refine Tendsto.congr' (EventuallyEq.symm hF) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun ε => ?_) ?_ (integrable_const C)
    (ae_of_all _ fun x => tendsto_integral_mul_cauchyPDFReal hf hC tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin)
  · exact (StronglyMeasurable.integral_prod_right
      (f := fun (x l : ℝ) => cauchyPDFReal x ε l • f l)
      ((measurable_cauchyPDFReal_uncurry' ε).stronglyMeasurable.smul
        (hf.comp continuous_snd).stronglyMeasurable)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun x => ?_
    calc ‖∫ l, cauchyPDFReal x ε l • f l‖ ≤ ∫ l, C * cauchyPDFReal x ε l :=
          norm_integral_le_of_norm_le ((integrable_cauchyPDFReal x).const_mul C)
            (ae_of_all _ fun l => by
              rw [norm_smul, Real.norm_of_nonneg (cauchyPDF_pos x hε l).le, mul_comm]
              exact mul_le_mul_of_nonneg_right (hC _) (cauchyPDF_pos x hε l).le)
      _ = C := by rw [integral_const_mul, integral_cauchyPDFReal_eq_one x hε, mul_one]

/-- **Inversion of the Stieltjes transform, weak form.** For a finite measure `ν` and a bounded
continuous `f` with values in a Banach space (for instance `ℝ` or `ℂ`),
`∫ π⁻¹ Im S ν (l + i ε) • f(l) dl → ∫ f dν` as `ε → 0`. -/
theorem tendsto_integral_mul_im_resolventTransform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun ε : ℝ≥0 =>
        ∫ l : ℝ, (Real.pi⁻¹ * (resolventTransform (A := ℂ) ν ((l : ℂ) + ε * I)).im) • f l)
      (𝓝[≠] 0) (𝓝 (∫ x, f x ∂ν)) := by
  refine (tendsto_integral_mul_integral_cauchyPDFReal (ν := ν) hf hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  rw [im_resolventTransform_ofReal_add_mul_I l hε, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- **Pointwise inversion of the Stieltjes transform at a continuity point.** If `ν` has an
integrable nonnegative density `g` with respect to Lebesgue measure and `g` is continuous at `x₀`,
then `π⁻¹ Im S ν (x₀ + i ε) → g x₀` as `ε → 0`. -/
theorem tendsto_im_resolventTransform_withDensity {g : ℝ → ℝ} (hg : Integrable g)
    (hg0 : ∀ x, 0 ≤ g x) {x₀ : ℝ} (hc : ContinuousAt g x₀) :
    Tendsto (fun ε : ℝ≥0 => Real.pi⁻¹ * (resolventTransform (A := ℂ)
        (volume.withDensity fun x => ENNReal.ofReal (g x)) ((x₀ : ℂ) + ε * I)).im)
      (𝓝[≠] 0) (𝓝 (g x₀)) := by
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  refine (tendsto_integral_mul_cauchyPDFReal_of_integrable hg hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [im_resolventTransform_ofReal_add_mul_I x₀ hε, inv_mul_cancel_left₀ Real.pi_ne_zero,
    integral_withDensity_eq_integral_toReal_smul₀
      hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ENNReal.toReal_ofReal (hg0 t), smul_eq_mul, cauchyPDFReal_symm x₀ t ε, mul_comm]

/-- **The imaginary part of the Stieltjes transform vanishes off the support**: there the transform
is continuous up to the real axis, and real on it. With
`tendsto_im_resolventTransform_withDensity`, this inverts the transform of a density plus a
singular part supported away from the point. -/
theorem tendsto_im_resolventTransform_of_notMem_support {ν : Measure ℝ} [IsFiniteMeasure ν]
    {x₀ : ℝ} (hx : x₀ ∉ ν.support) :
    Tendsto (fun ε : ℝ≥0 => (resolventTransform (A := ℂ) ν ((x₀ : ℂ) + ε * I)).im) (𝓝 0)
      (𝓝 0) := by
  have hcl : IsClosed (algebraMap ℝ ℂ '' ν.support) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ Measure.isClosed_support
  have hx₀ : (x₀ : ℂ) ∈ (algebraMap ℝ ℂ '' ν.support)ᶜ := by
    rintro ⟨y, hy, h⟩
    exact hx (Complex.ofReal_injective h ▸ hy)
  have hc : ContinuousAt (resolventTransform (A := ℂ) ν) x₀ :=
    analyticOn_resolventTransform.continuousOn.continuousAt (hcl.isOpen_compl.mem_nhds hx₀)
  have hreal : (resolventTransform (A := ℂ) ν x₀).im = 0 := by
    have h : resolventTransform (A := ℂ) ν x₀ = ((∫ t, (t - x₀)⁻¹ ∂ν : ℝ) : ℂ) := by
      rw [resolventTransform_apply, ← integral_complex_ofReal]
      simp only [resolvent_ofReal, ofReal_inv, ofReal_sub]
    rw [h, ofReal_im]
  have hε : Tendsto (fun ε : ℝ≥0 => (x₀ : ℂ) + ε * I) (𝓝 0) (𝓝 x₀) := by
    have h : Continuous fun ε : ℝ≥0 => (x₀ : ℂ) + ε * I := by fun_prop
    simpa using h.tendsto 0
  rw [← hreal]
  exact (Complex.continuous_im.tendsto _).comp (hc.tendsto.comp hε)

/-- **Sokhotsky's formula**, `δ(x - x₀) = -π⁻¹ lim_{ε → 0} Im (x - x₀ + i ε)⁻¹`, in the sense of
distributions against bounded continuous test functions with values in a Banach space. -/
theorem tendsto_integral_mul_neg_im_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x₀ : ℝ) :
    Tendsto (fun ε : ℝ≥0 =>
        ∫ l : ℝ, (-(Real.pi⁻¹ * (((l : ℂ) - x₀ + ε * I)⁻¹).im)) • f l)
      (𝓝[≠] 0) (𝓝 (f x₀)) := by
  have h := tendsto_integral_mul_im_resolventTransform (ν := Measure.dirac x₀) hf hC
  rw [integral_dirac] at h
  refine h.congr fun ε => integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  have h2 : (x₀ : ℂ) - ((l : ℂ) + ε * I) = -((l : ℂ) - x₀ + ε * I) := by ring
  rw [resolventTransform_dirac, resolvent_ofReal, h2, inv_neg, Complex.neg_im, mul_neg]

end MeasureTheory
