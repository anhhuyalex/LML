/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuity
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.MeasureTheory.Integral.Bind
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UnitInterval

/-!
# The Stieltjes continuity theorem on the half line, from the negative axis

For random probability measures on `[0, ∞)`, convergence in mean of `∫ (x + λ)⁻¹ dμ` for every
`λ > 0` already gives the convergence of the measures: the functions `(x + λ)⁻¹` and `1` span a
dense subspace of the functions on `[0, ∞]`. If the limit `g λ` satisfies `λ g λ → 1`, so that no
mass escapes, then `g` is the Stieltjes transform of a probability measure.

The coordinate `t = (1 + x)⁻¹` identifies `[0, ∞]` with `[0, 1]`, and `(x + λ)⁻¹` with
`t / (1 - t + λ t)`.

## Main results

* `MeasureTheory.exists_measure_of_tendsto_integral_inv_add`: existence of the limit measure.
* `MeasureTheory.tendsto_integral_norm_integral_sub_of_inv_add`: convergence of the measures.
-/

public section

open Filter Set
open scoped Topology unitInterval NNReal

namespace MeasureTheory

/-- The resolvent `(x + lam)⁻¹` in the coordinate `t = (1 + x)⁻¹`. -/
private noncomputable def resolventCM (lam : Ioi (0 : ℝ)) : C(I, ℝ) where
  toFun t := t / (1 - t + lam * t)
  continuous_toFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have h0 := t.property.1
    have h1 := t.property.2
    have hl : (0 : ℝ) < lam := lam.property
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      simp
    · have := mul_pos hl h
      linarith

private lemma denom_pos {lam : ℝ} (hlam : 0 < lam) (t : I) : 0 < 1 - (t : ℝ) + lam * t := by
  rcases eq_or_lt_of_le t.property.1 with h | h
  · rw [← h]
    simp
  · have := mul_pos hlam h
    have := t.property.2
    linarith

private lemma continuous_resolventCM : Continuous resolventCM := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : Ioi (0 : ℝ) × I => (p.2 : ℝ) / (1 - p.2 + p.1 * p.2)
  exact Continuous.div (by fun_prop) (by fun_prop) fun p => (denom_pos p.1.property p.2).ne'

private lemma resolventCM_sub (a b : Ioi (0 : ℝ)) :
    resolventCM a - resolventCM b = ((b : ℝ) - a) • (resolventCM a * resolventCM b) := by
  ext t
  have ha := (denom_pos a.property t).ne'
  have hb := (denom_pos b.property t).ne'
  change (t : ℝ) / (1 - t + a * t) - t / (1 - t + b * t)
    = (b - a) * (t / (1 - t + a * t) * (t / (1 - t + b * t)))
  rw [div_sub_div _ _ ha hb, div_mul_div_comm, mul_div_assoc']
  ring_nf

/-- The product of two resolvents is a limit of combinations of resolvents. -/
private lemma resolventCM_mul_mem_closure (a b : Ioi (0 : ℝ)) :
    resolventCM a * resolventCM b
      ∈ (Submodule.span ℝ (insert 1 (range resolventCM))).topologicalClosure := by
  set S := Submodule.span ℝ (insert 1 (range resolventCM)) with hS
  have hr : ∀ a, resolventCM a ∈ S := fun a =>
    Submodule.subset_span (mem_insert_of_mem _ (mem_range_self a))
  have hne : ∀ a b : Ioi (0 : ℝ), a ≠ b → resolventCM a * resolventCM b ∈ S := fun a b hab => by
    have h0 : (b : ℝ) - a ≠ 0 := sub_ne_zero.2 fun h => hab (Subtype.ext h.symm)
    rw [show resolventCM a * resolventCM b
        = ((b : ℝ) - a)⁻¹ • (resolventCM a - resolventCM b) by
      rw [resolventCM_sub, inv_smul_smul₀ h0]]
    exact S.smul_mem _ (S.sub_mem (hr a) (hr b))
  have : (𝓝[≠] b).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have hb : (b : ℝ) ∈ closure (Ioi (b : ℝ)) := by
      rw [closure_Ioi]
      exact self_mem_Ici
    rw [closure_subtype]
    refine closure_mono (fun x hx => ?_) hb
    exact ⟨⟨x, b.property.trans hx⟩, fun h => hx.ne' (congrArg Subtype.val h), rfl⟩
  have hlim : Tendsto (fun c => resolventCM c * resolventCM b) (𝓝[≠] b)
      (𝓝 (resolventCM b * resolventCM b)) :=
    ((continuous_resolventCM.tendsto b).mono_left nhdsWithin_le_nhds).mul_const _
  by_cases hab : a = b
  · subst hab
    exact mem_closure_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun c hc => hne c a hc)
  · exact S.le_topologicalClosure (hne a b hab)

/-- **The resolvents and the constants span a dense subspace** of `C([0, 1])`. -/
private lemma topologicalClosure_span_resolventCM :
    (Submodule.span ℝ (insert 1 (range resolventCM))).topologicalClosure = ⊤ := by
  set S := Submodule.span ℝ (insert 1 (range resolventCM)) with hS
  have hr : ∀ a, resolventCM a ∈ S := fun a =>
    Submodule.subset_span (mem_insert_of_mem _ (mem_range_self a))
  have hprod := resolventCM_mul_mem_closure
  have hgen : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S.topologicalClosure := fun f hf g hg => by
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
        rcases hx with rfl | ⟨a, rfl⟩
        · rw [one_mul]
          exact S.le_topologicalClosure (Submodule.subset_span hy)
        rcases hy with rfl | ⟨b, rfl⟩
        · rw [mul_one]
          exact S.le_topologicalClosure (hr a)
        exact hprod a b
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ h1 h2 =>
        rw [add_mul]
        exact add_mem h1 h2
    | add_right x y z _ _ _ h1 h2 =>
        rw [mul_add]
        exact add_mem h1 h2
    | smul_left c x y _ _ h =>
        rw [smul_mul_assoc]
        exact S.topologicalClosure.smul_mem c h
    | smul_right c x y _ _ h =>
        rw [mul_smul_comm]
        exact S.topologicalClosure.smul_mem c h
  have hmul : ∀ f g, f ∈ S.topologicalClosure → g ∈ S.topologicalClosure →
      f * g ∈ S.topologicalClosure := fun f g hf hg => by
    have h := map_mem_closure₂ (f := fun a b : C(I, ℝ) => a * b) (by fun_prop) hf hg
      (u := (S.topologicalClosure : Set C(I, ℝ))) hgen
    rwa [S.isClosed_topologicalClosure.closure_eq] at h
  set A := S.topologicalClosure.toSubalgebra
    (S.le_topologicalClosure (Submodule.subset_span (mem_insert _ _))) hmul with hA
  have hsep : A.SeparatesPoints := fun s t hst => by
    refine ⟨_, ⟨resolventCM ⟨1, one_pos⟩, S.le_topologicalClosure (hr _), rfl⟩, ?_⟩
    change (s : ℝ) / (1 - s + 1 * s) ≠ t / (1 - t + 1 * t)
    simpa [Subtype.ext_iff] using hst
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ closure (A : Set C(I, ℝ)) := by
    change f ∈ A.topologicalClosure
    rw [h]
    trivial
  rw [show (A : Set C(I, ℝ)) = S.topologicalClosure from rfl,
    S.isClosed_topologicalClosure.closure_eq] at hf
  exact hf

/-- The coordinate `t = (1 + x)⁻¹` of the half line. -/
private noncomputable def coord (x : ℝ) : I :=
  ⟨(1 + max x 0)⁻¹, by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right
    (le_max_right x 0))⟩

private lemma measurable_coord : Measurable coord :=
  ((measurable_const.add (measurable_id.max measurable_const)).inv).subtype_mk

private lemma resolventCM_coord (lam : Ioi (0 : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    resolventCM lam (coord x) = (x + lam)⁻¹ := by
  have h1 : (1 + x) ≠ 0 := by positivity
  have h2 : x + (lam : ℝ) ≠ 0 := (add_pos_of_nonneg_of_pos hx lam.property).ne'
  change (1 + max x 0)⁻¹ / (1 - (1 + max x 0)⁻¹ + lam * (1 + max x 0)⁻¹) = _
  rw [max_eq_left hx, show 1 - (1 + x)⁻¹ + (lam : ℝ) * (1 + x)⁻¹ = (x + lam) * (1 + x)⁻¹ by
    field_simp
    ring]
  field_simp

private lemma integrable_comp_coord (f : C(I, ℝ)) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => f (coord x)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp measurable_coord).aestronglyMeasurable ‖f‖
    (.of_forall fun _ => f.norm_coe_le_norm _)

private lemma integral_resolventCM_coord (lam : Ioi (0 : ℝ)) {μ : Measure ℝ}
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∫ x, resolventCM lam (coord x) ∂μ = ∫ x, (x + lam)⁻¹ ∂μ :=
  integral_congr_ae (hμ.mono fun _ hx => resolventCM_coord lam hx)

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {μ : (i : ι) → Ω i → Measure ℝ} [∀ i ω, IsProbabilityMeasure (μ i ω)]

private lemma integrable_integral_coord (hμ : ∀ i, Measurable (μ i)) (f : C(I, ℝ)) (i : ι) :
    Integrable (fun ω => ∫ x, f (coord x) ∂μ i ω) (P i) := by
  refine Integrable.of_bound ?_ ‖f‖ (.of_forall fun ω => ?_)
  · have hm : Measurable fun x => f (coord x) := f.continuous.measurable.comp measurable_coord
    exact (hm.stronglyMeasurable.integral_kernel
      (κ := ⟨μ i, hμ i⟩)).aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun x => f.norm_coe_le_norm _)).trans ?_
    simp

/-- Convergence of the resolvents gives convergence on their linear span with the constants. -/
private lemma tendsto_integral_norm_coord_sub_of_mem_span (hμ : ∀ i, Measurable (μ i))
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 ≤ x)
    (hsupp : ∀ i ω, ∀ᵐ x ∂μ i ω, 0 ≤ x)
    (h : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ ω, ‖∫ x, (x + lam)⁻¹ ∂μ i ω
      - ∫ x, (x + lam)⁻¹ ∂ρ‖ ∂P i) l (𝓝 0)) (g : C(I, ℝ))
    (hg : g ∈ Submodule.span ℝ (insert 1 (range resolventCM))) :
    Tendsto (fun i => ∫ ω, ‖∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ‖ ∂P i) l (𝓝 0) := by
  set T : C(I, ℝ) → ι → ℝ := fun f i =>
    ∫ ω, ‖∫ x, f (coord x) ∂μ i ω - ∫ x, f (coord x) ∂ρ‖ ∂P i with hT
  have hint : ∀ (g : C(I, ℝ)) i,
      Integrable (fun ω => ‖∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ‖) (P i) :=
    fun g i => ((integrable_integral_coord hμ g i).sub (integrable_const _)).norm
  have h0 : ∀ (g : C(I, ℝ)) i, 0 ≤ T g i := fun g i => integral_nonneg fun _ => norm_nonneg _
  change Tendsto (T g) l (𝓝 0)
  induction hg using Submodule.span_induction with
  | mem x hx =>
      rcases hx with rfl | ⟨a, rfl⟩
      · simp [hT, one_apply, tendsto_const_nhds]
      refine (h a a.property).congr fun i => ?_
      simp only [hT, integral_resolventCM_coord a hρ,
        integral_resolventCM_coord a (hsupp i _)]
  | zero => simp [hT, zero_apply, tendsto_const_nhds]
  | add x y _ _ hx hy =>
      refine squeeze_zero (h0 _) (fun i => ?_) (by simpa using hx.add hy)
      simp only [hT]
      rw [← integral_add (hint x i) (hint y i)]
      refine integral_mono (hint _ i) ((hint x i).add (hint y i)) fun ω => ?_
      simp only [add_apply]
      rw [integral_add (integrable_comp_coord x _) (integrable_comp_coord y _),
        integral_add (integrable_comp_coord x _) (integrable_comp_coord y _), add_sub_add_comm]
      exact norm_add_le _ _
  | smul c x _ hx =>
      have e : T (c • x) = fun i => ‖c‖ * T x i := funext fun i => by
        simp only [hT, smul_apply, integral_smul, ← smul_sub, norm_smul,
          integral_const_mul]
      rw [e]
      simpa using hx.const_mul ‖c‖

/-- The observables on which the random measures converge to `ρ` form a closed subspace. -/
private lemma tendsto_integral_norm_coord_sub (hμ : ∀ i, Measurable (μ i)) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ i ω, ∀ᵐ x ∂μ i ω, 0 ≤ x)
    (h : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ ω, ‖∫ x, (x + lam)⁻¹ ∂μ i ω
      - ∫ x, (x + lam)⁻¹ ∂ρ‖ ∂P i) l (𝓝 0)) (f : C(I, ℝ)) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f (coord x) ∂μ i ω - ∫ x, f (coord x) ∂ρ‖ ∂P i) l (𝓝 0) := by
  set T : C(I, ℝ) → ι → ℝ := fun f i =>
    ∫ ω, ‖∫ x, f (coord x) ∂μ i ω - ∫ x, f (coord x) ∂ρ‖ ∂P i with hT
  have hint : ∀ (g : C(I, ℝ)) i,
      Integrable (fun ω => ‖∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ‖) (P i) :=
    fun g i => ((integrable_integral_coord hμ g i).sub (integrable_const _)).norm
  have h0 : ∀ (g : C(I, ℝ)) i, 0 ≤ T g i := fun g i => integral_nonneg fun _ => norm_nonneg _
  change Tendsto (T f) l (𝓝 0)
  have hf : f ∈ closure (Submodule.span ℝ (insert 1 (range resolventCM)) : Set C(I, ℝ)) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_resolventCM]
    trivial
  have hspan := tendsto_integral_norm_coord_sub_of_mem_span hμ hρ hsupp h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 4) (by positivity)
  have hclose : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ‖∫ x, f (coord x) ∂ν - ∫ x, g (coord x) ∂ν‖ ≤ ε / 4 := fun ν _ => by
    rw [← integral_sub (integrable_comp_coord f ν) (integrable_comp_coord g ν)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 4) (.of_forall fun x => ?_)).trans
      (by simp)
    rw [← sub_apply]
    exact ((f - g).norm_coe_le_norm _).trans (by rw [← dist_eq_norm]; exact hfg.le)
  filter_upwards [(hspan g hg).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))]
    with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 _ _)]
  have hle : T f i ≤ T g i + (ε / 4 + ε / 4) := by
    have e : T g i + (ε / 4 + ε / 4)
        = ∫ ω, (‖∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ‖ + (ε / 4 + ε / 4)) ∂P i := by
      rw [integral_add (hint g i) (integrable_const _)]
      simp [hT]
    rw [e]
    refine integral_mono (hint f i) ((hint g i).add (integrable_const _)) fun ω => ?_
    have h1 := hclose (μ i ω)
    have h2 := hclose ρ
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    simp only [Real.norm_eq_abs]
    have h3 := abs_le.1 (le_refl |∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ|)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  linarith

/-- The function `x ↦ (x - z)⁻¹`, `z` off the real axis, in the coordinate `t = (1 + x)⁻¹`. -/
private noncomputable def complexResolventCM (z : ℂ) (hz : 0 < z.im) : C(I, ℂ) where
  toFun t := (t : ℝ) / (1 - (t : ℝ) - z * (t : ℝ))
  continuous_toFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t h => ?_
    have h1 := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, sub_zero, mul_zero, zero_add, zero_sub, Complex.zero_im,
      neg_eq_zero, mul_eq_zero, hz.ne', false_or] at h1
    rw [h1] at h
    simp at h

private lemma resolvent_eq_complexResolventCM {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    resolvent z x = complexResolventCM z hz (coord x) := by
  have h1 : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + x ≠ 0)
  change Ring.inverse ((x : ℂ) - z)
    = (((1 + max x 0)⁻¹ : ℝ) : ℂ) / (1 - (((1 + max x 0)⁻¹ : ℝ) : ℂ)
      - z * (((1 + max x 0)⁻¹ : ℝ) : ℂ))
  rw [Ring.inverse_eq_inv', max_eq_left hx]
  push_cast
  rw [show 1 - (1 + (x : ℂ))⁻¹ - z * (1 + (x : ℂ))⁻¹ = (x - z) * (1 + (x : ℂ))⁻¹ by
    field_simp
    ring]
  rw [div_mul_cancel_right₀ (inv_ne_zero h1)]

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- **The Stieltjes continuity theorem on the half line.** If the resolvents of random probability
measures on `[0, ∞)` converge in mean at every negative real argument to those of `ρ`, then the
measures converge to `ρ` weakly, in mean. -/
theorem tendsto_integral_norm_integral_sub_of_inv_add (hμ : ∀ i, Measurable (μ i))
    (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ i ω, ∀ᵐ x ∂μ i ω, 0 ≤ x) [l.IsCountablyGenerated]
    (h : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ ω, ‖∫ x, (x + lam)⁻¹ ∂μ i ω
      - ∫ x, (x + lam)⁻¹ ∂ρ‖ ∂P i) l (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  refine tendsto_integral_norm_integral_sub_of_resolventTransform hμ (fun z hz => ?_) hf hC
  set F := complexResolventCM z hz
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, 0 ≤ x) →
      resolventTransform (A := ℂ) ν z = ∫ x, F (coord x) ∂ν := fun ν _ hν =>
    (resolventTransform_apply ν z).trans <|
      integral_congr_ae (hν.mono fun x hx => resolvent_eq_complexResolventCM hz hx)
  have hF : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x => F (coord x)) ν := fun ν _ =>
    Integrable.of_bound (F.continuous.measurable.comp measurable_coord).aestronglyMeasurable ‖F‖
      (.of_forall fun _ => F.norm_coe_le_norm _)
  set re : C(I, ℝ) := (⟨Complex.reCLM, Complex.reCLM.continuous⟩ : C(ℂ, ℝ)).comp F
  set im : C(I, ℝ) := (⟨Complex.imCLM, Complex.imCLM.continuous⟩ : C(ℂ, ℝ)).comp F
  have hre := tendsto_integral_norm_coord_sub hμ hρ hsupp h re
  have him := tendsto_integral_norm_coord_sub hμ hρ hsupp h im
  refine squeeze_zero (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    (by simpa using hre.add him)
  have hint : ∀ g : C(I, ℝ), Integrable
      (fun ω => ‖∫ x, g (coord x) ∂μ i ω - ∫ x, g (coord x) ∂ρ‖) (P i) := fun g =>
    ((integrable_integral_coord hμ g i).sub (integrable_const _)).norm
  simp only [Real.norm_eq_abs] at hint
  rw [← integral_add (hint re) (hint im)]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ((hint re).add (hint im))
    (.of_forall fun ω => ?_)
  dsimp only
  rw [key _ (hsupp i ω), key ρ hρ]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  have e : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∫ x, F (coord x) ∂ν).re = ∫ x, re (coord x) ∂ν
        ∧ (∫ x, F (coord x) ∂ν).im = ∫ x, im (coord x) ∂ν := fun ν _ =>
    ⟨(Complex.reCLM.integral_comp_comm (hF ν)).symm,
      (Complex.imCLM.integral_comp_comm (hF ν)).symm⟩
  rw [Complex.sub_re, Complex.sub_im, (e (μ i ω)).1, (e (μ i ω)).2, (e ρ).1, (e ρ).2]

/-- The limit of the mean measures in the coordinate `t = (1 + x)⁻¹`. -/
private lemma exists_probabilityMeasure_integral_resolventCM [l.NeBot]
    (hμ : ∀ i, Measurable (μ i)) (hsupp : ∀ i ω, ∀ᵐ x ∂μ i ω, 0 ≤ x) {g : ℝ → ℝ}
    (h : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ ω, ‖∫ x, (x + lam)⁻¹ ∂μ i ω - g lam‖ ∂P i)
      l (𝓝 0)) :
    ∃ ν : ProbabilityMeasure I, ∀ lam : Ioi (0 : ℝ),
      ∫ t, resolventCM lam t ∂(ν : Measure I) = g lam := by
  have hκ : ∀ i, Measurable fun ω => (μ i ω).map coord := fun i =>
    (Measure.measurable_map coord measurable_coord).comp (hμ i)
  have hprob : ∀ i, IsProbabilityMeasure ((P i).bind fun ω => (μ i ω).map coord) := fun i =>
    ⟨by
      rw [Measure.bind_apply .univ (hκ i).aemeasurable]
      simp [Measure.map_apply measurable_coord .univ]⟩
  set ν : ι → ProbabilityMeasure I := fun i => ⟨_, hprob i⟩ with hν
  set U := Ultrafilter.of l with hU
  have hUl : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨ν₀, -, hν₀⟩ := (isCompact_univ (X := ProbabilityMeasure I)).ultrafilter_le_nhds
    (U.map ν) (by simp)
  have hlim : Tendsto ν (U : Filter ι) (𝓝 ν₀) := hν₀
  refine ⟨ν₀, fun lam => ?_⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
    (BoundedContinuousFunction.mkOfCompact (resolventCM lam))
  have h2 : Tendsto (fun i => ∫ t, resolventCM lam t ∂(ν i : Measure I)) l (𝓝 (g lam)) := by
    have e : ∀ i, ∫ t, resolventCM lam t ∂(ν i : Measure I)
        = ∫ ω, (∫ x, (x + lam)⁻¹ ∂μ i ω) ∂P i := fun i => by
      change ∫ t, resolventCM lam t ∂((P i).bind fun ω => (μ i ω).map coord) = _
      rw [Measure.integral_bind (hκ i).aemeasurable
        ((resolventCM lam).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _))]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp only
      rw [integral_map measurable_coord.aemeasurable
        (resolventCM lam).continuous.aestronglyMeasurable,
        integral_resolventCM_coord lam (hsupp i ω)]
    simp_rw [e]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (h lam lam.property)
    have hi : Integrable (fun ω => ∫ x, (x + lam)⁻¹ ∂μ i ω) (P i) :=
      (integrable_integral_coord hμ (resolventCM lam) i).congr
        (.of_forall fun ω => integral_resolventCM_coord lam (hsupp i ω))
    have e' : (∫ ω, (∫ x, (x + lam)⁻¹ ∂μ i ω) ∂P i) - g lam
        = ∫ ω, ((∫ x, (x + lam)⁻¹ ∂μ i ω) - g lam) ∂P i := by
      rw [integral_sub hi (integrable_const _)]
      simp
    rw [e']
    exact norm_integral_le_integral_norm _
  exact tendsto_nhds_unique h1 (h2.mono_left hUl)

/-- No mass escapes to `t = 0` if `λ g λ → 1`. -/
private lemma ae_coord_ne_zero {ν : ProbabilityMeasure I} {g : ℝ → ℝ}
    (hν : ∀ lam : Ioi (0 : ℝ), ∫ t, resolventCM lam t ∂(ν : Measure I) = g lam)
    (htight : Tendsto (fun lam => lam * g lam) atTop (𝓝 1)) :
    ∀ᵐ t : I ∂(ν : Measure I), (t : ℝ) ≠ 0 := by
  have hlim : Tendsto (fun lam : ℝ => ∫ t : I, lam * ((t : ℝ) / (1 - t + lam * t))
      ∂(ν : Measure I)) atTop (𝓝 (∫ t : I, ({t : I | (t : ℝ) ≠ 0}.indicator 1 t : ℝ)
        ∂(ν : Measure I))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
      (integrable_const _) (.of_forall fun t => ?_)
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      refine .of_forall fun t => ?_
      have hd := denom_pos hlam t
      have := t.property.1
      have := t.property.2
      rw [Real.norm_of_nonneg (by positivity), mul_div_assoc', div_le_one hd]
      linarith
    rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · rw [indicator_of_notMem (show t ∉ {t : I | (t : ℝ) ≠ 0} from fun h => h ht)]
      simp [ht]
    have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 ht.symm
    have e : ∀ᶠ lam : ℝ in atTop, (t : ℝ) / ((1 - t) * lam⁻¹ + t)
        = lam * ((t : ℝ) / (1 - t + lam * t)) := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam
      have := (denom_pos hlam t).ne'
      field_simp
    have h3 : Tendsto (fun lam : ℝ => (t : ℝ) / ((1 - t) * lam⁻¹ + t)) atTop
        (𝓝 ((t : ℝ) / ((1 - t) * 0 + t))) :=
      tendsto_const_nhds.div ((tendsto_inv_atTop_zero.const_mul _).add_const _)
        (by simpa using ht)
    rw [mul_zero, zero_add, div_self ht] at h3
    rw [indicator_of_mem (show t ∈ {t : I | (t : ℝ) ≠ 0} from ht)]
    exact h3.congr' e
  have h1 : Tendsto (fun lam : ℝ => ∫ t : I, lam * ((t : ℝ) / (1 - t + lam * t))
      ∂(ν : Measure I)) atTop (𝓝 1) := by
    refine htight.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    rw [integral_const_mul, ← hν ⟨lam, hlam⟩]
    rfl
  have hm : MeasurableSet {t : I | (t : ℝ) ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage measurable_subtypeVal
  have h2 := tendsto_nhds_unique hlim h1
  rw [integral_indicator_one hm] at h2
  exact (mem_ae_iff_prob_eq_one hm).2
    ((ENNReal.toReal_eq_one_iff _).1 h2)

/-- **The limit of the resolvents is a Stieltjes transform** as soon as no mass escapes, that is
`λ g λ → 1` as `λ → ∞`. -/
theorem exists_measure_of_tendsto_integral_inv_add [l.NeBot] (hμ : ∀ i, Measurable (μ i))
    (hsupp : ∀ i ω, ∀ᵐ x ∂μ i ω, 0 ≤ x) {g : ℝ → ℝ}
    (h : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ ω, ‖∫ x, (x + lam)⁻¹ ∂μ i ω - g lam‖ ∂P i)
      l (𝓝 0)) (htight : Tendsto (fun lam => lam * g lam) atTop (𝓝 1)) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 ≤ x)
      ∧ ∀ lam : ℝ, 0 < lam → ∫ x, (x + lam)⁻¹ ∂ρ = g lam := by
  obtain ⟨ν, hν⟩ := exists_probabilityMeasure_integral_resolventCM hμ hsupp h
  have hpos := ae_coord_ne_zero (ν := ν) hν htight
  set φ : I → ℝ := fun t => (1 - (t : ℝ)) / t with hφ
  have hφm : Measurable φ := by fun_prop
  refine ⟨(ν : Measure I).map φ, (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2
      inferInstance, ?_,
    fun lam hlam => ?_⟩
  · refine (ae_map_iff hφm.aemeasurable measurableSet_Ici).2 (.of_forall fun t => ?_)
    exact div_nonneg (sub_nonneg.2 t.property.2) t.property.1
  have hm : Measurable fun x : ℝ => (x + lam)⁻¹ := by fun_prop
  rw [integral_map hφm.aemeasurable hm.aestronglyMeasurable, ← hν ⟨lam, hlam⟩]
  refine integral_congr_ae (hpos.mono fun t ht => ?_)
  change ((1 - (t : ℝ)) / t + lam)⁻¹ = (t : ℝ) / (1 - t + lam * t)
  rw [div_add' _ _ _ ht, inv_div]

/-- The Stieltjes transform of a finite measure on `[0, ∞)` is holomorphic on the slit plane. -/
theorem differentiableOn_integral_inv_add_slitPlane {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ x, (z + (x : ℂ))⁻¹ ∂ρ) Complex.slitPlane := by
  have e : (fun z : ℂ => ∫ x, (z + (x : ℂ))⁻¹ ∂ρ)
      = fun z => ∫ x, (z + ((x : ℝ) : ℂ))⁻¹ ∂(ρ.map Real.toNNReal) := by
    funext z
    have hm : AEStronglyMeasurable (fun x : ℝ≥0 => (z + ((x : ℝ) : ℂ))⁻¹) (ρ.map Real.toNNReal) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    rw [integral_map measurable_real_toNNReal.aemeasurable hm]
    exact integral_congr_ae (h0.mono fun x hx => by simp [Real.coe_toNNReal x hx])
  rw [e]
  exact fun z hz => (TauCeti.hasDerivAt_integral_inv_add
    (TauCeti.integrable_stieltjesWeight _) hz).differentiableAt.differentiableWithinAt

end MeasureTheory
