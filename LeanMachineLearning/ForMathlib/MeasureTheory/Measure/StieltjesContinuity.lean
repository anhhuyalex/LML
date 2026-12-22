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
are read off resolvents in random matrix theory. For deterministic measures it is an equivalence
(`ProbabilityMeasure.tendsto_iff_forall_tendsto_resolventTransform`).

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

/-- **Comparing two probability measures through their Stieltjes transforms** on the line
`Im z = ε`, up to the error `η` of the Cauchy smoothing of the test function. -/
theorem norm_integral_sub_integral_le_of_resolventTransform {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {f : ℝ → E} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (hfi : Integrable f) {ε : ℝ≥0} (hε : ε ≠ 0) {η : ℝ}
    (hη : ∀ x, ‖(∫ t, cauchyPDFReal x ε t • f t) - f x‖ ≤ η) :
    ‖∫ x, f x ∂ν - ∫ x, f x ∂ρ‖ ≤ 2 * η + Real.pi⁻¹ * ∫ t : ℝ, ‖f t‖ *
      ‖resolventTransform (A := ℂ) ν (t + ε * I) - resolventTransform (A := ℂ) ρ (t + ε * I)‖ := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  set S : Measure ℝ → ℝ → ℂ := fun m t => resolventTransform (A := ℂ) m (t + ε * I) with hS
  set g : ℝ → E := fun x => ∫ t, cauchyPDFReal x ε t • f t with hg
  have him : ∀ t : ℝ, ((t : ℂ) + ε * I).im = ε := fun t => by simp
  have hSm : ∀ m : Measure ℝ, IsProbabilityMeasure m → Measurable (S m) := fun m _ => by
    have h : StronglyMeasurable
        (Function.uncurry fun (t x : ℝ) => resolvent ((t : ℂ) + ε * I) x) := by
      simp only [Function.uncurry_def, resolvent_ofReal]
      exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
        ((p.2 : ℂ) - (p.1 + ε * I))⁻¹).stronglyMeasurable
    have hS' : S m = fun t : ℝ => ∫ x, resolvent ((t : ℂ) + ε * I) x ∂m :=
      funext fun t => by simp only [hS, resolventTransform_apply]
    rw [hS']
    exact (h.integral_prod_right (ν := m)).measurable
  have hSb : ∀ (m : Measure ℝ) [IsProbabilityMeasure m] (t : ℝ), ‖S m t‖ ≤ (ε : ℝ)⁻¹ :=
    fun m _ t => by
      have h := norm_resolventTransform_le (μ := m) (z := t + ε * I) (by rw [him]; exact hε'.ne')
      rwa [him, abs_of_pos hε', probReal_univ, mul_one] at h
  have hint : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      Integrable fun t => (Real.pi⁻¹ * (S m t).im) • f t := fun m _ => by
    refine hfi.bdd_smul (Real.pi⁻¹ * (ε : ℝ)⁻¹)
      (measurable_const.mul (measurable_im.comp (hSm m inferInstance))).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (hSb m t))
      (inv_nonneg.2 Real.pi_pos.le)
  -- the smoothed test function against a measure
  have hswap : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      ∫ x, g x ∂m = ∫ t, (Real.pi⁻¹ * (S m t).im) • f t := fun m _ => by
    rw [hg, ← integral_cauchyPDFReal_smul_swap hf hC hε]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hS]
    rw [im_resolventTransform_ofReal_add_mul_I t hε, inv_mul_cancel_left₀ Real.pi_ne_zero]
  have hgm : StronglyMeasurable g := by
    exact StronglyMeasurable.integral_prod_right
      (f := fun (x t : ℝ) => cauchyPDFReal x ε t • f t)
      ((measurable_cauchyPDFReal_uncurry' ε).stronglyMeasurable.smul
        (hf.comp continuous_snd).stronglyMeasurable)
  have hgi : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], Integrable g m := fun m _ => by
    refine Integrable.of_bound hgm.aestronglyMeasurable (η + C) (ae_of_all _ fun x => ?_)
    calc ‖g x‖ = ‖(g x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ η + C := (norm_add_le _ _).trans (add_le_add (hη x) (hC x))
  have hfm : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have happ : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], ‖∫ x, f x ∂m - ∫ x, g x ∂m‖ ≤ η :=
    fun m _ => by
      rw [← integral_sub (hfm m) (hgi m)]
      refine (norm_integral_le_of_norm_le_const (C := η) (ae_of_all m fun x => ?_)).trans_eq ?_
      · rw [norm_sub_rev]
        exact hη x
      · rw [probReal_univ, mul_one]
  have hmid : ‖∫ x, g x ∂ν - ∫ x, g x ∂ρ‖ ≤
      Real.pi⁻¹ * ∫ t, ‖f t‖ * ‖S ν t - S ρ t‖ := by
    rw [hswap ν, hswap ρ, ← integral_sub (hint ν) (hint ρ), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun t => ?_)
    · refine (hfi.norm.mul_bdd (c := (ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)
        ((hSm ν inferInstance).sub (hSm ρ inferInstance)).norm.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).const_mul _
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hSb ν t) (hSb ρ t))
    · rw [← sub_smul, norm_smul, ← mul_sub, ← sub_im, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le), Real.norm_eq_abs, mul_assoc,
        mul_comm ‖f t‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_im_le_norm _)
        (norm_nonneg _)) (inv_nonneg.2 Real.pi_pos.le)
  have h3 : ∫ x, f x ∂ν - ∫ x, f x ∂ρ = (∫ x, f x ∂ν - ∫ x, g x ∂ν) +
      (∫ x, g x ∂ν - ∫ x, g x ∂ρ) - (∫ x, f x ∂ρ - ∫ x, g x ∂ρ) := by abel
  rw [h3, two_mul]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith [happ ν, happ ρ, hmid]

section Random

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {μ : (i : ι) → Ω i → Measure ℝ} [∀ i ω, IsProbabilityMeasure (μ i ω)]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The continuity theorem for compactly supported test functions. -/
private theorem tendsto_integral_norm_integral_sub_of_hasCompactSupport
    (hμ : ∀ i, Measurable (μ i))
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i => ∫ ω, ‖resolventTransform (A := ℂ) (μ i ω) z -
      resolventTransform (A := ℂ) ρ z‖ ∂P i) l (𝓝 0))
    {f : ℝ → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have huc : UniformContinuous f := hfc.uniformContinuous_of_continuous hf
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- the width of the kernel
  have h1 := Metric.tendstoUniformly_iff.1 (tendstoUniformly_integral_cauchyPDFReal huc hC)
    (δ / 4) (by positivity)
  obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε0)
  have hη : ∀ x, ‖(∫ t, cauchyPDFReal x ε t • f t) - f x‖ ≤ δ / 4 := fun x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hε x).le
  have him : ∀ t : ℝ, ((t : ℂ) + ε * I).im = ε := fun t => by simp
  set D : (i : ι) → Ω i → ℝ → ℝ := fun i ω t => ‖f t‖ *
    ‖resolventTransform (A := ℂ) (μ i ω) (t + ε * I) -
      resolventTransform (A := ℂ) ρ (t + ε * I)‖ with hD
  have hDm : ∀ i, Measurable (Function.uncurry (D i)) := by
    intro i
    have hres : Measurable (Function.uncurry fun (p : Ω i × ℝ) (x : ℝ) =>
        resolvent ((p.2 : ℂ) + ε * I) x) := by
      simp only [Function.uncurry_def, resolvent_ofReal]
      fun_prop
    set κ : Kernel (Ω i × ℝ) ℝ := ⟨fun p => μ i p.1, (hμ i).comp measurable_fst⟩ with hκ
    have : IsMarkovKernel κ := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (μ i p.1))⟩
    have h1 : Measurable fun p : Ω i × ℝ =>
        resolventTransform (A := ℂ) (μ i p.1) (p.2 + ε * I) := by
      simp only [resolventTransform_apply]
      exact (hres.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable
    have h2 : Measurable fun p : Ω i × ℝ => resolventTransform (A := ℂ) ρ (p.2 + ε * I) := by
      have h : StronglyMeasurable
          (Function.uncurry fun (t x : ℝ) => resolvent ((t : ℂ) + ε * I) x) := by
        simp only [Function.uncurry_def, resolvent_ofReal]
        exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
          ((p.2 : ℂ) - (p.1 + ε * I))⁻¹).stronglyMeasurable
      simp only [resolventTransform_apply]
      exact (h.integral_prod_right (ν := ρ)).measurable.comp measurable_snd
    exact (hf.norm.measurable.comp measurable_snd).mul (h1.sub h2).norm
  have hDb : ∀ i ω t, D i ω t ≤ ‖f t‖ * ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹) := fun i ω t => by
    have hb : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
        ‖resolventTransform (A := ℂ) m (t + ε * I)‖ ≤ (ε : ℝ)⁻¹ := fun m _ => by
      have h := norm_resolventTransform_le (μ := m) (z := t + ε * I) (by rw [him]; exact hε'.ne')
      rwa [him, abs_of_pos hε', probReal_univ, mul_one] at h
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
      (norm_nonneg _)
  have hD0 : ∀ i ω t, 0 ≤ D i ω t := fun i ω t => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDi : ∀ i, Integrable (Function.uncurry (D i)) ((P i).prod volume) := by
    intro i
    refine ((hfi.norm.mul_const ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)).comp_snd (P i)).mono'
      (hDm i).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_def, Real.norm_of_nonneg (hD0 i p.1 p.2)]
    exact hDb i p.1 p.2
  -- the mean of the comparison integral vanishes
  have hlim : Tendsto (fun i => ∫ t, ∫ ω, D i ω t ∂P i) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖f t‖ * ((ε : ℝ)⁻¹ + (ε : ℝ)⁻¹)) (Eventually.of_forall fun i => ?_)
      (Eventually.of_forall fun i => ae_of_all _ fun t => ?_) (hfi.norm.mul_const _)
      (ae_of_all _ fun t => ?_)
    · exact (hDm i).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun ω => hD0 i ω t)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω => hD0 i ω t) (integrable_const _)
        (ae_of_all _ fun ω => hDb i ω t)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    · simp only [hD, integral_const_mul]
      simpa using (h (t + ε * I) (by rw [him]; exact hε')).const_mul ‖f t‖
  rw [integral_zero] at hlim
  filter_upwards [(Metric.tendsto_nhds.1 (hlim.const_mul Real.pi⁻¹)) (δ / 4)
    (by positivity)] with i hi
  rw [mul_zero, dist_zero_right] at hi
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  have hint : Integrable (fun ω => ∫ t, D i ω t) (P i) := (hDi i).integral_prod_left
  have hbound : ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i ≤
      2 * (δ / 4) + Real.pi⁻¹ * ∫ ω, (∫ t, D i ω t) ∂P i := by
    have hr : Integrable (fun ω => 2 * (δ / 4) + Real.pi⁻¹ * ∫ t, D i ω t) (P i) :=
      (integrable_const _).add (hint.const_mul _)
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hr
      (ae_of_all _ fun ω => ?_)).trans_eq ?_
    · exact norm_integral_sub_integral_le_of_resolventTransform hf hC hfi hε0 hη
    · rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
  rw [integral_integral_swap (hDi i)] at hbound
  have := (le_abs_self _).trans_lt hi
  linarith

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

/-- The Stieltjes transform of a probability measure is Lipschitz away from the real axis:
`‖S z - S w‖ ≤ ‖z - w‖ / (Im z · Im w)` in the upper half plane. -/
theorem norm_resolventTransform_sub_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform (A := ℂ) ρ z - resolventTransform (A := ℂ) ρ w‖ ≤
      ‖z - w‖ / (z.im * w.im) := by
  have hint (a : ℂ) (ha : a.im ≠ 0) : Integrable (fun x : ℝ => resolvent a x) ρ := by
    refine Integrable.of_bound ?_ |a.im|⁻¹ (ae_of_all _ fun x => norm_resolvent_ofReal_le ha x)
    simp only [resolvent_ofReal]
    exact (by fun_prop : Measurable fun x : ℝ => ((x : ℂ) - a)⁻¹).aestronglyMeasurable
  have hbound (x : ℝ) : ‖resolvent z x - resolvent w x‖ ≤ ‖z - w‖ / (z.im * w.im) := by
    have hne (a : ℂ) (ha : 0 < a.im) : (x : ℂ) - a ≠ 0 := fun h0 => ha.ne' <| by
      simpa using congrArg Complex.im h0
    have h1 := norm_resolvent_ofReal_le (z := z) hz.ne' x
    have h2 := norm_resolvent_ofReal_le (z := w) hw.ne' x
    rw [abs_of_pos hz] at h1
    rw [abs_of_pos hw] at h2
    have e : resolvent z x - resolvent w x = (z - w) * (resolvent z x * resolvent w x) := by
      simp only [resolvent_ofReal]
      have := hne z hz
      have := hne w hw
      field_simp
      ring
    rw [e, norm_mul, norm_mul, div_eq_mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  rw [resolventTransform_apply, resolventTransform_apply,
    ← integral_sub (hint z hz.ne') (hint w hw.ne')]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- **Convergence of Stieltjes transforms on a dense set** of the upper half plane implies
convergence at every point of it: the transforms of probability measures are uniformly Lipschitz
away from the real axis. -/
theorem tendsto_resolventTransform_of_dense {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ}
    [hμs : ∀ i, IsProbabilityMeasure (μs i)] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {D : Set {z : ℂ // 0 < z.im}} (hD : Dense D)
    (h : ∀ w ∈ D, Tendsto (fun i => resolventTransform (A := ℂ) (μs i) w) l
      (𝓝 (resolventTransform (A := ℂ) μ w))) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun i => resolventTransform (A := ℂ) (μs i) z) l
      (𝓝 (resolventTransform (A := ℂ) μ z)) := by
  have hlip (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (w : ℂ) (hw : z.im / 2 < w.im) :
      ‖resolventTransform (A := ℂ) ρ z - resolventTransform (A := ℂ) ρ w‖ ≤
        ‖z - w‖ * (2 / z.im ^ 2) := by
    have hw0 : 0 < w.im := lt_trans (by positivity) hw
    refine (norm_resolventTransform_sub_le ρ hz hw0).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hw.le hz.le)).trans_eq ?_
    field_simp
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := min (z.im / 2) (ε * z.im ^ 2 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨w, hwD, hwz⟩ := hD.exists_dist_lt (⟨z, hz⟩ : {z : ℂ // 0 < z.im}) hδ0
  have hd : ‖z - (w : ℂ)‖ < δ := by rwa [← dist_eq_norm]
  have hwim : z.im / 2 < (w : ℂ).im := by
    have h1 := (Complex.abs_im_le_norm (z - w)).trans_lt (hd.trans_le (min_le_left _ _))
    rw [Complex.sub_im] at h1
    linarith [(abs_lt.1 h1).2]
  have hsmall : ‖z - (w : ℂ)‖ * (2 / z.im ^ 2) ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_right (hd.le.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    field_simp
    ring
  filter_upwards [Metric.tendsto_nhds.1 (h w hwD) (ε / 4) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have e1 := (hlip (μs i) w hwim).trans hsmall
  have e2 := (hlip μ w hwim).trans hsmall
  rw [norm_sub_rev] at e2
  have := norm_add₃_le (a := resolventTransform (A := ℂ) (μs i) z -
    resolventTransform (A := ℂ) (μs i) w) (b := resolventTransform (A := ℂ) (μs i) w -
    resolventTransform (A := ℂ) μ w) (c := resolventTransform (A := ℂ) μ w -
    resolventTransform (A := ℂ) μ z)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at this
  linarith

/-- **The Stieltjes continuity theorem**: probability measures on `ℝ` converge weakly if and only if
their Stieltjes transforms converge at every point of the upper half plane. -/
theorem ProbabilityMeasure.tendsto_iff_forall_tendsto_resolventTransform {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} :
    Tendsto μs l (𝓝 μ) ↔ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i => resolventTransform (A := ℂ) (μs i : Measure ℝ) z) l
        (𝓝 (resolventTransform (A := ℂ) (μ : Measure ℝ) z)) := by
  constructor
  · intro h z hz
    have hc : Continuous fun x : ℝ => resolvent z x := by
      simp only [resolvent_ofReal]
      refine Continuous.inv₀ (by fun_prop) fun x hx => hz.ne' ?_
      simpa using congrArg Complex.im hx
    simp only [resolventTransform_apply]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hc _
        fun x => norm_resolvent_ofReal_le hz.ne' x)
  · intro h
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hf := tendsto_integral_norm_integral_sub_of_resolventTransform
      (P := fun _ : ι => Measure.dirac ()) (μ := fun i _ => (μs i : Measure ℝ))
      (ρ := (μ : Measure ℝ)) (fun _ => measurable_const) (fun z hz => by
        simpa only [integral_dirac] using tendsto_iff_norm_sub_tendsto_zero.1 (h z hz))
      f.continuous f.norm_coe_le_norm
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [integral_dirac] using hf)

end MeasureTheory
