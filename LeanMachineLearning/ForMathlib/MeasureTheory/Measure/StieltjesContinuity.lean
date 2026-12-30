/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.TendstoInDistributionConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.InProbability
public import Mathlib.Analysis.Normed.Group.Bounded
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The Stieltjes continuity theorem

If the Stieltjes transforms of random probability measures `μ i ω` on `ℝ` converge in mean to that
of a probability measure `ρ` at every point of the upper half plane, then `μ i → ρ` weakly in mean:
`E |∫ f dμ i - ∫ f dρ| → 0` for every bounded continuous `f`
(`tendsto_integral_norm_integral_sub_of_resolventTransform`). This is how limit spectral densities
are read off resolvents in random matrix theory.

It follows from Tau Ceti's theorem on convergence in probability
(`ProbabilityMeasure.tendsto_measure_notMem_nhds_iff_resolventTransform`): convergence in mean
of the transforms gives weak convergence in probability by Markov's inequality, and then the means
of bounded continuous functions of the measure converge. No countability of the filter is needed.

There is also a quantitative comparison of two measures, by smoothing with the Cauchy kernel:

* `tendstoUniformly_integral_cauchyPDFReal`: the smoothing of a bounded uniformly continuous
  function converges uniformly.
* `norm_integral_sub_integral_le_of_resolventTransform`: two probability measures are compared
  through `∫ ‖f t‖ ‖S₁ (t + i ε) - S₂ (t + i ε)‖ dt`, a deterministic inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped NNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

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

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {μ : (i : ι) → Ω i → Measure ℝ} [∀ i ω, IsProbabilityMeasure (μ i ω)]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

omit [CompleteSpace E] in
/-- **Stieltjes continuity theorem for random measures.** If the Stieltjes transforms of the random
probability measures `μ i` converge in mean to that of a probability measure `ρ` at every point of
the upper half plane, then `E ‖∫ f dμ i - ∫ f dρ‖ → 0` for every bounded continuous `f`.
By Markov's inequality the transforms converge in probability, hence `μ i → ρ` weakly in
probability, and the distance of the integrals is a bounded continuous function of the measure. -/
theorem tendsto_integral_norm_integral_sub_of_resolventTransform (hμ : ∀ i, Measurable (μ i))
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i => ∫ ω, ‖resolventTransform (A := ℂ) (μ i ω) z -
      resolventTransform (A := ℂ) ρ z‖ ∂P i) l (𝓝 0))
    {f : ℝ → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  let κ (i : ι) : Kernel (Ω i) ℝ := ⟨μ i, hμ i⟩
  let μs (i : ι) (ω : Ω i) : ProbabilityMeasure ℝ := ⟨μ i ω, inferInstance⟩
  let ρs : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  have hU := (ProbabilityMeasure.tendsto_measure_notMem_nhds_iff_resolventTransform P μs l ρs).2
    fun z hz ε hε => by
      have hc : Continuous fun x : ℝ => resolvent z x := by
        simp_rw [Complex.resolvent_real_eq_inv]
        exact (continuous_ofReal.sub continuous_const).inv₀ fun x hx =>
          hz.ne' (by simpa using congrArg Complex.im hx)
      have hint (i : ι) : Integrable (fun ω => |‖resolventTransform (A := ℂ) (μ i ω) z -
          resolventTransform (A := ℂ) ρ z‖|) (P i) := by
        simp only [abs_norm]
        refine .of_bound (C := |z.im|⁻¹ + |z.im|⁻¹) ?_ (ae_of_all _ fun ω => ?_)
        · simp only [resolventTransform_apply]
          exact ((StronglyMeasurable.integral_kernel (κ := κ i) hc.stronglyMeasurable).sub
            stronglyMeasurable_const).norm.aestronglyMeasurable
        · rw [norm_norm]
          exact (norm_sub_le _ _).trans (add_le_add
            (by simpa using norm_resolventTransform_le (μ := μ i ω) hz.ne')
            (by simpa using norm_resolventTransform_le (μ := ρ) hz.ne'))
      have h1 := ENNReal.tendsto_ofReal (tendsto_measureReal_le_abs_of_tendsto_integral_abs
        (.of_forall hint) (by simpa only [abs_norm] using h z hz) hε)
      simpa [μs, ρs] using h1
  let F : BoundedContinuousFunction ℝ E := .ofNormedAddCommGroup f hf C hC
  have hF : Continuous fun ν : ProbabilityMeasure ℝ => ‖∫ x, F x ∂(ν : Measure ℝ) - ∫ x, F x ∂ρ‖ :=
    ((continuous_iff_continuousAt.2 fun ν =>
      ProbabilityMeasure.tendsto_integral F tendsto_id).sub continuous_const).norm
  have h2 := tendsto_integral_of_tendsto_measure_notMem_nhds hU hF.continuousAt
    (fun i => ((StronglyMeasurable.integral_kernel (κ := κ i) hf.stronglyMeasurable).sub
      stronglyMeasurable_const).norm.aestronglyMeasurable) (C := C + C)
    (.of_forall fun i => ae_of_all _ fun ω => ?_)
  · simpa [μs, ρs, F] using h2
  · rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      (by simpa [F, μs] using norm_integral_le_of_norm_le_const (μ := μ i ω) (ae_of_all _ hC))
      (by simpa [F] using norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all _ hC)))

end Random

/-! ### Weak continuity -/

section WeakContinuity

variable {m : Measure ℝ} [IsFiniteMeasure m]

/-- The resolvent at a non-real point is square integrable on the line. -/
private theorem memLp_resolvent_ofReal {w : ℂ} (hw : w.im ≠ 0) :
    MemLp (fun x : ℝ => resolvent w x) 2 m := by
  refine MemLp.of_bound ?_ |w.im|⁻¹ (.of_forall fun x => Complex.norm_resolvent_real_le w x hw)
  simp_rw [Complex.resolvent_real_eq_inv]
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
    simp_rw [Complex.resolvent_real_eq_inv]
    refine (continuous_ofReal.sub continuous_const).inv₀ fun x hx => ?_
    exact h0 (by simpa using congrArg Complex.im hx)
  set f : BoundedContinuousFunction ℝ ℂ :=
    .ofNormedAddCommGroup _ hcont |w₀.im|⁻¹ (fun x => Complex.norm_resolvent_real_le w₀ x h0)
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
