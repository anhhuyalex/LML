/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.VagueConvergence
public import Mathlib.Analysis.Normed.Group.Bounded
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# The Stieltjes continuity theorem

If the Stieltjes transforms of random probability measures `μ i ω` on `ℝ` converge in mean to that
of a probability measure `ρ` at every point of the upper half plane, then `μ i → ρ` weakly in mean:
`E |∫ f dμ i - ∫ f dρ| → 0` for every bounded continuous `f`
(`tendsto_integral_norm_integral_sub_of_resolventTransform`). This is how limit spectral densities
are read off resolvents in random matrix theory.

The proof smooths the test function by the Cauchy kernel:

* `tendstoUniformly_integral_cauchyPDFReal`: the smoothing of a bounded uniformly continuous
  function converges uniformly.
* `norm_integral_sub_integral_le_of_resolventTransform`: two probability measures are compared
  through `∫ ‖f t‖ ‖S₁ (t + i ε) - S₂ (t + i ε)‖ dt`, a deterministic inequality.
* Tightness is inherited from the limit (`VagueConvergence.lean`), so compactly supported test
  functions suffice.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The resolvent at a real point is bounded by `1 / |Im z|`. -/
theorem norm_resolvent_ofReal_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ‖resolvent z x‖ ≤ |z.im|⁻¹ := by
  rw [resolvent_ofReal, norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  simpa using abs_im_le_norm ((x : ℂ) - z)


/-- **The Cauchy smoothing of a bounded uniformly continuous function converges uniformly.** -/
theorem tendstoUniformly_integral_cauchyPDFReal {f : ℝ → E} (hf : UniformContinuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    TendstoUniformly (fun (ε : ℝ≥0) x => ∫ t, cauchyPDFReal x ε t • f t) f (𝓝[≠] 0) := by
  have hq : Integrable (cauchyPDFReal 0 1) := integrable_cauchyPDFReal 0
  have h0 : Tendsto (fun p : ℝ≥0 × ℝ => ∫ u, cauchyPDFReal 0 1 u • (f (p.2 + p.1 * u) - f p.2))
      (𝓝[≠] 0 ×ˢ ⊤) (𝓝 (∫ _ : ℝ, (0 : E))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => cauchyPDFReal 0 1 u * (C + C)) (Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ae_of_all _ fun u => ?_) (hq.mul_const _)
      (ae_of_all _ fun u => ?_)
    · exact hq.aestronglyMeasurable.smul ((hf.continuous.comp
        (by fun_prop : Continuous fun u : ℝ => p.2 + (p.1 : ℝ) * u)).sub
          continuous_const).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (cauchyPDF_pos 0 one_ne_zero u).le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))
        (cauchyPDF_pos 0 one_ne_zero u).le
    · have hε : Tendsto (fun p : ℝ≥0 × ℝ => (p.1 : ℝ) * u) (𝓝[≠] 0 ×ˢ ⊤) (𝓝 0) := by
        have h := (NNReal.continuous_coe.tendsto 0).comp
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).comp
            (tendsto_fst (f := 𝓝[≠] (0 : ℝ≥0)) (g := (⊤ : Filter ℝ))))
        simpa using h.mul_const u
      have h : Tendsto (fun p : ℝ≥0 × ℝ => f (p.2 + p.1 * u) - f p.2) (𝓝[≠] 0 ×ˢ ⊤) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        obtain ⟨r, hr, hfr⟩ := Metric.uniformContinuous_iff.1 hf δ hδ
        filter_upwards [Metric.tendsto_nhds.1 hε r hr] with p hp
        rw [dist_zero_right, ← dist_eq_norm]
        refine hfr ?_
        rwa [dist_self_add_left, ← dist_zero_right]
      simpa using h.const_smul (cauchyPDFReal 0 1 u)
  rw [integral_zero] at h0
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  filter_upwards [mem_prod_top.1 (Metric.tendsto_nhds.1 h0 δ hδ), self_mem_nhdsWithin]
    with ε hε hε0 x
  have h := hε x
  have hi : Integrable fun u => cauchyPDFReal 0 1 u • f (x + ε * u) :=
    hq.smul_bdd C (hf.continuous.comp
      (by fun_prop : Continuous fun u : ℝ => x + (ε : ℝ) * u)).aestronglyMeasurable
      (ae_of_all _ fun u => hC _)
  rw [dist_comm, dist_eq_norm, integral_mul_cauchyPDFReal f x hε0]
  simp only [smul_sub] at h
  rwa [integral_sub hi (hq.smul_const _), integral_smul_const,
    integral_cauchyPDFReal_eq_one 0 one_ne_zero, one_smul, dist_zero_right] at h

/-- The resolvent transform of a finite measure is continuous along the line `Im z = ε`. -/
theorem continuous_resolventTransform_ofReal_add_mul_I (m : Measure ℝ) [IsFiniteMeasure m]
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    Continuous fun t : ℝ => resolventTransform (A := ℂ) m (t + ε * I) :=
  continuous_iff_continuousAt.2 fun t =>
    (continuousAt_resolventTransform_of_im_ne_zero (z := t + ε * I) (by simpa using hε)).comp
      (f := fun t : ℝ => (t : ℂ) + ε * I) (by fun_prop : Continuous _).continuousAt

/-- The resolvent transform of a probability measure is at most `ε⁻¹` on the line `Im z = ε`. -/
theorem norm_resolventTransform_ofReal_add_mul_I_le (m : Measure ℝ) [IsProbabilityMeasure m]
    {ε : ℝ≥0} (hε : ε ≠ 0) (t : ℝ) :
    ‖resolventTransform (A := ℂ) m (t + ε * I)‖ ≤ (ε : ℝ)⁻¹ := by
  simpa using norm_resolventTransform_le (μ := m) (z := t + ε * I) (by simpa using hε)

/-- Integrating the Cauchy smoothing of `f` against `m` gives the integral of `f` against the
imaginary part of the resolvent transform of `m` on the line `Im z = ε`. -/
private theorem integral_integral_cauchyPDFReal_smul_eq (m : Measure ℝ) [IsProbabilityMeasure m]
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∫ x, (∫ t, cauchyPDFReal x ε t • f t) ∂m =
      ∫ t : ℝ, (Real.pi⁻¹ * (resolventTransform (A := ℂ) m (t + ε * I)).im) • f t := by
  rw [← integral_cauchyPDFReal_smul_swap hf hC hε]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [im_resolventTransform_ofReal_add_mul_I t hε, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- **Comparing two probability measures through their Stieltjes transforms** on the line
`Im z = ε`, up to the error `η` of the Cauchy smoothing of the test function. -/
theorem norm_integral_sub_integral_le_of_resolventTransform {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {f : ℝ → E} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hfi : Integrable f) {ε : ℝ≥0} (hε : ε ≠ 0) {η : ℝ}
    (hη : ∀ x, ‖(∫ t, cauchyPDFReal x ε t • f t) - f x‖ ≤ η) :
    ‖∫ x, f x ∂ν - ∫ x, f x ∂ρ‖ ≤ 2 * η + Real.pi⁻¹ * ∫ t : ℝ, ‖f t‖ *
      ‖resolventTransform (A := ℂ) ν (t + ε * I) - resolventTransform (A := ℂ) ρ (t + ε * I)‖ := by
  set S : Measure ℝ → ℝ → ℂ := fun m t => resolventTransform (A := ℂ) m (t + ε * I) with hS
  set g : ℝ → E := fun x => ∫ t, cauchyPDFReal x ε t • f t with hg
  have hSc := fun (m : Measure ℝ) (_ : IsProbabilityMeasure m) =>
    continuous_resolventTransform_ofReal_add_mul_I m hε
  have hint : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      Integrable fun t => (Real.pi⁻¹ * (S m t).im) • f t := fun m _ => by
    refine hfi.bdd_smul (Real.pi⁻¹ * (ε : ℝ)⁻¹)
      (continuous_const.mul (continuous_im.comp (hSc m ‹_›))).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans
      (norm_resolventTransform_ofReal_add_mul_I_le m hε t)) (inv_nonneg.2 Real.pi_pos.le)
  have hgm : StronglyMeasurable g := StronglyMeasurable.integral_prod_right
      (f := fun (x t : ℝ) => cauchyPDFReal x ε t • f t)
      ((measurable_cauchyPDFReal_uncurry' ε).stronglyMeasurable.smul
        (hf.comp continuous_snd).stronglyMeasurable)
  have hgi : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], Integrable g m := fun m _ =>
    .of_bound hgm.aestronglyMeasurable (η + C) <| ae_of_all _ fun x =>
      (norm_le_norm_sub_add _ (f x)).trans (add_le_add (hη x) (hC x))
  have happ : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], ‖∫ x, f x ∂m - ∫ x, g x ∂m‖ ≤ η :=
    fun m _ => by
      rw [← integral_sub (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)) (hgi m)]
      simpa using norm_integral_le_of_norm_le_const (μ := m) (C := η)
        (ae_of_all m fun x => (norm_sub_rev _ _).trans_le (hη x))
  have hmid : ‖∫ x, g x ∂ν - ∫ x, g x ∂ρ‖ ≤
      Real.pi⁻¹ * ∫ t, ‖f t‖ * ‖S ν t - S ρ t‖ := by
    rw [integral_integral_cauchyPDFReal_smul_eq ν hf hC hε,
      integral_integral_cauchyPDFReal_smul_eq ρ hf hC hε, ← integral_sub (hint ν) (hint ρ),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun t => ?_)
    · refine (hfi.norm.mul_bdd (c := (ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)
        ((hSc ν ‹_›).sub (hSc ρ ‹_›)).norm.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).const_mul _
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_resolventTransform_ofReal_add_mul_I_le ν hε t)
        (norm_resolventTransform_ofReal_add_mul_I_le ρ hε t))
    · have e : (Real.pi⁻¹ * (S ν t).im) • f t - (Real.pi⁻¹ * (S ρ t).im) • f t =
          (Real.pi⁻¹ * (S ν t - S ρ t).im) • f t := by rw [← sub_smul, ← mul_sub, sub_im]
      calc _ = Real.pi⁻¹ * (‖f t‖ * |(S ν t - S ρ t).im|) := by
            rw [e, norm_smul, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
            simp only [Real.norm_eq_abs]
            ring
        _ ≤ _ := by gcongr; exact abs_im_le_norm _
  linarith [happ ν, (norm_sub_rev _ _).trans_le (happ ρ),
    norm_sub_le_norm_sub_add_norm_sub (∫ x, f x ∂ν) (∫ x, g x ∂ν) (∫ x, f x ∂ρ),
    norm_sub_le_norm_sub_add_norm_sub (∫ x, g x ∂ν) (∫ x, g x ∂ρ) (∫ x, f x ∂ρ)]

section Random

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {μ : (i : ι) → Ω i → Measure ℝ} [∀ i ω, IsProbabilityMeasure (μ i ω)]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The resolvent transform of a random probability measure on the line `Im z = ε` is jointly
measurable. -/
theorem measurable_resolventTransform_ofReal_add_mul_I {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Measure ℝ} (hμ : Measurable μ) [∀ ω, IsProbabilityMeasure (μ ω)] (ε : ℝ≥0) :
    Measurable fun p : Ω × ℝ => resolventTransform (A := ℂ) (μ p.1) (p.2 + ε * I) := by
  have hres : Measurable (Function.uncurry fun (p : Ω × ℝ) (x : ℝ) =>
      resolvent ((p.2 : ℂ) + ε * I) x) := by
    simp only [Function.uncurry_def, resolvent_ofReal]
    fun_prop
  set κ : Kernel (Ω × ℝ) ℝ := ⟨fun p => μ p.1, hμ.comp measurable_fst⟩ with hκ
  have : IsMarkovKernel κ := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (μ p.1))⟩
  simp only [resolventTransform_apply]
  exact (hres.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable

omit [CompleteSpace E] in
omit [NormedSpace ℝ E] in
/-- If the resolvent transforms converge in mean at each point of the line `Im z = ε`, their
distance converges to `0` in the mean of the integral against `‖f‖`, for `f` integrable. -/
private theorem tendsto_integral_integral_mul_norm_resolventTransform_sub
    (hμ : ∀ i, Measurable (μ i)) {ε : ℝ≥0} (hε : ε ≠ 0)
    (h : ∀ t : ℝ, Tendsto (fun i => ∫ ω, ‖resolventTransform (A := ℂ) (μ i ω) (t + ε * I) -
      resolventTransform (A := ℂ) ρ (t + ε * I)‖ ∂P i) l (𝓝 0))
    {f : ℝ → E} (hf : Continuous f) (hfi : Integrable f) :
    (∀ i, Integrable (fun ω => ∫ t : ℝ, ‖f t‖ * ‖resolventTransform (A := ℂ) (μ i ω) (t + ε * I) -
      resolventTransform (A := ℂ) ρ (t + ε * I)‖) (P i)) ∧
    Tendsto (fun i => ∫ ω, (∫ t : ℝ, ‖f t‖ * ‖resolventTransform (A := ℂ) (μ i ω) (t + ε * I) -
      resolventTransform (A := ℂ) ρ (t + ε * I)‖) ∂P i) l (𝓝 0) := by
  set D : (i : ι) → Ω i → ℝ → ℝ := fun i ω t => ‖f t‖ *
    ‖resolventTransform (A := ℂ) (μ i ω) (t + ε * I) -
      resolventTransform (A := ℂ) ρ (t + ε * I)‖ with hD
  have hDm : ∀ i, Measurable (Function.uncurry (D i)) := fun i =>
    (hf.norm.measurable.comp measurable_snd).mul
      ((measurable_resolventTransform_ofReal_add_mul_I (hμ i) ε).sub
        ((continuous_resolventTransform_ofReal_add_mul_I ρ hε).measurable.comp
          measurable_snd)).norm
  have hDb : ∀ i ω t, D i ω t ≤ ‖f t‖ * ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹) := fun i ω t =>
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (norm_resolventTransform_ofReal_add_mul_I_le _ hε t)
      (norm_resolventTransform_ofReal_add_mul_I_le _ hε t))) (norm_nonneg _)
  have hD0 : ∀ i ω t, 0 ≤ D i ω t := fun i ω t => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDi : ∀ i, Integrable (Function.uncurry (D i)) ((P i).prod volume) := fun i => by
    refine ((hfi.norm.mul_const ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)).comp_snd (P i)).mono'
      (hDm i).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_def, Real.norm_of_nonneg (hD0 i p.1 p.2)]
    exact hDb i p.1 p.2
  refine ⟨fun i => (hDi i).integral_prod_left, ?_⟩
  rw [show (fun i => ∫ ω, (∫ t, D i ω t) ∂P i) = fun i => ∫ t, (∫ ω, D i ω t ∂P i) from
    funext fun i => integral_integral_swap (hDi i)]
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖f t‖ * ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)) (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => ae_of_all _ fun t => ?_) (hfi.norm.mul_const _)
    (ae_of_all _ fun t => ?_)
  · exact (hDm i).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun ω => hD0 i ω t)]
    simpa using integral_mono_of_nonneg (ae_of_all (P i) fun ω => hD0 i ω t)
      (integrable_const _) (ae_of_all _ fun ω => hDb i ω t)
  · simp only [hD, integral_const_mul]
    simpa using (h t).const_mul ‖f t‖

/-- The continuity theorem for compactly supported test functions. -/
private theorem tendsto_integral_norm_integral_sub_of_hasCompactSupport
    (hμ : ∀ i, Measurable (μ i))
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i => ∫ ω, ‖resolventTransform (A := ℂ) (μ i ω) z -
      resolventTransform (A := ℂ) ρ z‖ ∂P i) l (𝓝 0))
    {f : ℝ → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  -- the width of the kernel
  have h1 := Metric.tendstoUniformly_iff.1 (tendstoUniformly_integral_cauchyPDFReal
    (hfc.uniformContinuous_of_continuous hf) hC) (δ / 4) (by positivity)
  obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hη : ∀ x, ‖(∫ t, cauchyPDFReal x ε t • f t) - f x‖ ≤ δ / 4 := fun x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hε x).le
  obtain ⟨hint, hlim⟩ := tendsto_integral_integral_mul_norm_resolventTransform_sub (P := P) hμ hε0
    (fun t => h (t + ε * I) (by simpa using pos_iff_ne_zero.2 hε0)) hf hfi
  have hlim' := (hlim.const_mul Real.pi⁻¹).const_add (2 * (δ / 4))
  rw [mul_zero, add_zero] at hlim'
  filter_upwards [hlim'.eventually_lt_const (by linarith : 2 * (δ / 4) < δ)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _)
    ((integrable_const (2 * (δ / 4))).add ((hint i).const_mul Real.pi⁻¹)) (ae_of_all _ fun ω =>
      norm_integral_sub_integral_le_of_resolventTransform hf hC hfi hε0 hη)).trans_lt
    (hi.trans_eq' ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((hint i).const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **The Stieltjes continuity theorem** for random probability measures on `ℝ`: convergence in
mean of the Stieltjes transforms on the upper half plane to that of a probability measure implies
`E |∫ f dμ i - ∫ f dρ| → 0` for every bounded continuous `f`. -/
theorem tendsto_integral_norm_integral_sub_of_resolventTransform (hμ : ∀ i, Measurable (μ i))
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i => ∫ ω, ‖resolventTransform (A := ℂ) (μ i ω) z -
      resolventTransform (A := ℂ) ρ z‖ ∂P i) l (𝓝 0))
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) :=
  tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport hμ
    (fun _ hχ hχc => tendsto_integral_norm_integral_sub_of_hasCompactSupport hμ h hχ hχc)
    (fun _ hg hgc => tendsto_integral_norm_integral_sub_of_hasCompactSupport hμ h hg hgc) hf hC

end Random

/-! ### Weak continuity -/

section WeakContinuity

variable {m : Measure ℝ} [IsFiniteMeasure m]

/-- The resolvent at a non-real point is square integrable on the line. -/
private theorem memLp_resolvent_ofReal {w : ℂ} (hw : w.im ≠ 0) :
    MemLp (fun x : ℝ => resolvent w x) 2 m := by
  refine MemLp.of_bound ?_ |w.im|⁻¹ (.of_forall (norm_resolvent_ofReal_le hw))
  simp_rw [resolvent_ofReal]
  fun_prop

/-- **Cauchy–Schwarz for the difference of two resolvent transforms.** It is sharper than the
Lipschitz bound `norm_resolventTransform_sub_le`, which it implies. -/
theorem norm_resolventTransform_sub_le_sqrt_integral {v w : ℂ} (hv : v.im ≠ 0) (hw : w.im ≠ 0) :
    ‖resolventTransform (A := ℂ) m v - resolventTransform (A := ℂ) m w‖ ≤
      ‖v - w‖ * (√(∫ x : ℝ, ‖resolvent v x‖ ^ 2 ∂m) * √(∫ x : ℝ, ‖resolvent w x‖ ^ 2 ∂m)) := by
  rw [resolventTransform_sub_resolventTransform hv hw, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  simp_rw [norm_mul]
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := m) (f := fun x : ℝ => resolvent v x)
    (g := fun x : ℝ => resolvent w x) Real.HolderConjugate.two_two
    (by simpa using memLp_resolvent_ofReal hv) (by simpa using memLp_resolvent_ofReal hw)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- **Weak continuity of the resolvent transform**, jointly in the measure and in the point, away
from the real axis. -/
theorem tendsto_resolventTransform_of_finiteMeasure {K : Type*} {l : Filter K}
    {μ : K → FiniteMeasure ℝ} {μ₀ : FiniteMeasure ℝ} (hμ : Tendsto μ l (𝓝 μ₀)) {w : K → ℂ}
    {w₀ : ℂ} (hw : Tendsto w l (𝓝 w₀)) {η : ℝ} (hη : 0 < η) (hwk : ∀ k, η ≤ |(w k).im|)
    (hw₀ : η ≤ |w₀.im|) :
    Tendsto (fun k => resolventTransform (A := ℂ) (μ k : Measure ℝ) (w k)) l
      (𝓝 (resolventTransform (A := ℂ) (μ₀ : Measure ℝ) w₀)) := by
  have h0 : w₀.im ≠ 0 := abs_pos.1 (hη.trans_le hw₀)
  have hcont : Continuous fun x : ℝ => resolvent w₀ x := by
    simp_rw [resolvent_ofReal]
    refine (continuous_ofReal.sub continuous_const).inv₀ fun x hx => ?_
    exact h0 (by simpa using congrArg Complex.im hx)
  set f : BoundedContinuousFunction ℝ ℂ :=
    .ofNormedAddCommGroup _ hcont |w₀.im|⁻¹ (norm_resolvent_ofReal_le h0)
  have h1 : Tendsto (fun k => resolventTransform (A := ℂ) (μ k : Measure ℝ) w₀) l
      (𝓝 (resolventTransform (A := ℂ) (μ₀ : Measure ℝ) w₀)) := by
    simp only [resolventTransform_apply]
    exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ f
  have h2 : Tendsto (fun k => resolventTransform (A := ℂ) (μ k : Measure ℝ) (w k) -
      resolventTransform (A := ℂ) (μ k : Measure ℝ) w₀) l (𝓝 0) := by
    have hm : Tendsto (fun k => (μ k : Measure ℝ).real Set.univ) l
        (𝓝 ((μ₀ : Measure ℝ).real Set.univ)) := NNReal.tendsto_coe.2 hμ.mass
    refine squeeze_zero_norm (a := fun k => ‖w k - w₀‖ / (η * |w₀.im|) *
      (μ k : Measure ℝ).real Set.univ) (fun k => ?_) ?_
    · refine (norm_resolventTransform_sub_le (abs_pos.1 (hη.trans_le (hwk k))) h0).trans ?_
      have h4 := abs_pos.2 h0
      gcongr
      exact hwk k
    · have h3 := ((tendsto_iff_norm_sub_tendsto_zero.1 hw).div_const (η * |w₀.im|)).mul hm
      rwa [zero_div, zero_mul] at h3
  simpa using h2.add h1

end WeakContinuity

end MeasureTheory
