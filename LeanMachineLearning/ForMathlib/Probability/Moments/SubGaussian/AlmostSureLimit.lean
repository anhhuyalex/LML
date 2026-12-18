/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization

/-!
# Exponential moments and almost sure limits

Let `F n → Y` almost surely. Fatou's lemma for two independent copies shows that a bound on the
symmetrized exponential moments `𝔼 exp (t (F n - F n'))` passes to `Y`, although nothing is assumed
about the means of `F n`. The limit is along any countably generated filter.

## Main declarations

* `ProbabilityTheory.lintegral_le_of_tendsto_of_lintegral_le`: Fatou's lemma for a uniform bound.
* `ProbabilityTheory.lintegral_ofReal_le_of_tendsto_of_integral_le`,
  `ProbabilityTheory.integral_le_of_tendsto_of_integral_le`: Fatou's lemma for real integrals of
  eventually nonnegative, eventually integrable functions, after the TauCeti library
  (`TauCeti/MeasureTheory/Integral/Bochner/Fatou.lean`).
* `ProbabilityTheory.lintegral_exp_mul_prod_lintegral_exp_neg_le_of_tendsto`: the passage to the
  limit for the product `𝔼 exp (t Y) 𝔼 exp (-t Y)`.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_ae_tendsto`: if the symmetrized moments of
  `F n` are at most `exp (c t² / 2)`, then `Y - 𝔼 Y` is sub-Gaussian with parameter `c`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- **Fatou's lemma for a uniform bound:** if `F n → f` almost everywhere and `∫⁻ F n ≤ B` for all
`n`, then `∫⁻ f ≤ B`. -/
theorem lintegral_le_of_tendsto_of_lintegral_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {F : ι → Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞} {B : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (F n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hb : ∀ n, ∫⁻ x, F n x ∂μ ≤ B) : ∫⁻ x, f x ∂μ ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => F n x) l ∂μ :=
      lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) l := lintegral_liminf_le' hm
    _ ≤ B := liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently

/-- **Fatou's lemma for lower integrals of real functions.**  If, along a countably generated
filter, the real functions `F n` are eventually integrable and almost everywhere nonnegative,
converge almost everywhere to `f`, and frequently have `∫ F n ≤ B`, then
`∫⁻ ofReal f ≤ ofReal B`.  This is `TauCeti.lintegral_ofReal_le_of_tendsto_of_integral_le` of the
TauCeti library (`TauCeti/MeasureTheory/Integral/Bochner/Fatou.lean`), proved here through
`lintegral_le_of_tendsto_of_lintegral_le`. -/
theorem lintegral_ofReal_le_of_tendsto_of_integral_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}
    (hFi : ∀ᶠ n in l, Integrable (F n) μ) (hF0 : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hb : ∃ᶠ n in l, ∫ x, F n x ∂μ ≤ B) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hb.and_eventually (hFi.and hF0))
  refine lintegral_le_of_tendsto_of_lintegral_le (l := atTop)
    (F := fun n x => ENNReal.ofReal (F (u n) x)) (fun n => (h n).2.1.aemeasurable.ennreal_ofReal)
    (hlim.mono fun x hx => (ENNReal.continuous_ofReal.tendsto _).comp (hx.comp hu)) fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (h n).2.1 (h n).2.2]
  exact ENNReal.ofReal_le_ofReal (h n).1

/-- **Fatou's lemma for real integrals.**  If, along a countably generated filter, the real
functions `F n` are eventually integrable and almost everywhere nonnegative, converge almost
everywhere to `f`, and frequently have `∫ F n ≤ B`, then `∫ f ≤ B`.  No dominating function is
needed.  This is `TauCeti.integral_le_of_tendsto_of_integral_le` of the TauCeti library
(`TauCeti/MeasureTheory/Integral/Bochner/Fatou.lean`). -/
theorem integral_le_of_tendsto_of_integral_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → Ω → ℝ} {f : Ω → ℝ} {B : ℝ}
    (hFi : ∀ᶠ n in l, Integrable (F n) μ) (hF0 : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hb : ∃ᶠ n in l, ∫ x, F n x ∂μ ≤ B) : ∫ x, f x ∂μ ≤ B := by
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hb.and_eventually (hFi.and hF0))
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [hlim, ae_all_iff.2 fun n => (h n).2.2] with x hx hx0
    exact ge_of_tendsto' (hx.comp hu) hx0
  rw [integral_eq_lintegral_of_nonneg_ae hf0 (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h n).2.1.aestronglyMeasurable) (hlim.mono fun x hx => hx.comp hu))]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg_of_ae (h 0).2.2).trans (h 0).1)
    (lintegral_ofReal_le_of_tendsto_of_integral_le hFi hF0 hlim hb)

/-- The symmetrized exponential moment factorizes:
`𝔼 exp (t (g - g')) = 𝔼 exp (t g) 𝔼 exp (-t g)` for an independent copy `g'` of `g`. -/
theorem lintegral_exp_mul_sub_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) (t : ℝ) :
    (∫⁻ z : Ω × Ω, ENNReal.ofReal (Real.exp (t * (g z.1 - g z.2))) ∂μ.prod μ) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * g x)) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * g x))) ∂μ) := by
  simp only [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact lintegral_prod_mul (hg.const_mul t).exp.ennreal_ofReal
    (hg.const_mul t).neg.exp.ennreal_ofReal

/-- A bound on `𝔼 exp (t Y n) 𝔼 exp (-t Y n)` passes to almost sure limits, by Fatou's lemma for two
independent copies. No convergence of the means is needed. -/
theorem lintegral_exp_mul_prod_lintegral_exp_neg_le_of_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {X : Ω → ℝ} {Y : ι → Ω → ℝ} (hm : ∀ n, AEMeasurable (Y n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) l (𝓝 (X x)))
    {t : ℝ} {B : ℝ≥0∞}
    (hB : ∀ n, (∫⁻ x, ENNReal.ofReal (Real.exp (t * Y n x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * Y n x))) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≤ B := by
  let F (n : ι) (z : Ω × Ω) := ENNReal.ofReal (Real.exp (t * (Y n z.1 - Y n z.2)))
  let f (z : Ω × Ω) := ENNReal.ofReal (Real.exp (t * (X z.1 - X z.2)))
  have hFm (n : ι) : AEMeasurable (F n) (μ.prod μ) := by
    have hfst : AEMeasurable (fun z : Ω × Ω => Y n z.1) (μ.prod μ) := (hm n).comp_fst
    have hsnd : AEMeasurable (fun z : Ω × Ω => Y n z.2) (μ.prod μ) := (hm n).comp_snd
    exact ((hfst.sub hsnd).const_mul t).exp.ennreal_ofReal
  have hFlim : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => F n z) l (𝓝 (f z)) := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hlim
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hlim
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    have hc : Continuous fun s : ℝ => Real.exp (t * s) := by fun_prop
    exact ENNReal.tendsto_ofReal (hc.continuousAt.tendsto.comp (hz₁.sub hz₂))
  have hX : AEMeasurable X μ := aemeasurable_of_tendsto_metrizable_ae l hm hlim
  rw [← lintegral_exp_mul_sub_prod hX t]
  refine lintegral_le_of_tendsto_of_lintegral_le hFm hFlim fun n => ?_
  change (∫⁻ z : Ω × Ω, ENNReal.ofReal (Real.exp (t * (Y n z.1 - Y n z.2))) ∂μ.prod μ) ≤ B
  rw [lintegral_exp_mul_sub_prod (hm n) t]
  exact hB n

/-- An exponential moment is not zero. -/
theorem lintegral_exp_mul_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) ≠ 0 := by
  intro h
  have hz := (lintegral_eq_zero_iff' (hX.const_mul t).exp.ennreal_ofReal).mp h
  obtain ⟨x, hx⟩ := hz.exists
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (t * X x)))) hx

/-- If `𝔼 exp (t X) 𝔼 exp (-t X)` is finite, then both exponential moments are. -/
theorem integrable_exp_mul_of_lintegral_exp_mul_prod_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {t : ℝ}
    (h : (∫⁻ x, ENNReal.ofReal (Real.exp (t * X x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≠ ⊤) :
    Integrable (fun x => Real.exp (t * X x)) μ ∧
      Integrable (fun x => Real.exp (-(t * X x))) μ := by
  have hp := (hX.const_mul t).exp
  have hn := (hX.const_mul t).neg.exp
  have hp₀ := lintegral_exp_mul_ne_zero hX t
  have hn₀ : (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * X x))) ∂μ) ≠ 0 := by
    simpa only [neg_mul] using lintegral_exp_mul_ne_zero hX (-t)
  constructor
  · refine (lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp ?_
    intro ht
    exact h (by rw [ht, ENNReal.top_mul hn₀])
  · refine (lintegral_ofReal_ne_top_iff_integrable (by
      simpa only [Pi.neg_apply] using hn.aestronglyMeasurable)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp ?_
    intro ht
    exact h (by rw [ht, ENNReal.mul_top hp₀])

/-- **Centered sub-Gaussian bounds pass to almost sure limits.**  Suppose that `F n → Y` almost
surely and that the symmetrized exponential moments
`𝔼 exp (t (F n - F n'))`, with `F n'` an independent copy of `F n`, are at most `exp (c t² / 2)`.
Then `Y - 𝔼 Y` is sub-Gaussian with parameter `c`.  No convergence of the means is assumed: the
symmetrized bound passes to the limit by Fatou's lemma, and it implies the claim
(`hasSubgaussianMGF_sub_integral_of_integral_exp_sub_le`). -/
theorem hasSubgaussianMGF_sub_integral_of_ae_tendsto {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → Ω → ℝ} {Y : Ω → ℝ} {c : ℝ≥0}
    (hint : ∀ n t, Integrable (fun ω => Real.exp (t * F n ω)) μ)
    (h : ∀ n, ∀ t : ℝ,
      ∫ z, Real.exp (t * (F n z.1 - F n z.2)) ∂(μ.prod μ) ≤ Real.exp (c * t ^ 2 / 2))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) l (𝓝 (Y ω))) :
    HasSubgaussianMGF (fun ω => Y ω - ∫ ω', Y ω' ∂μ) c μ := by
  have hm : ∀ n, AEMeasurable (F n) μ := fun n => by
    simpa using (hint n 1).aemeasurable.log
  have hY := aemeasurable_of_tendsto_metrizable_ae l hm hlim
  have hprod : ∀ {Z : Ω → ℝ}, (∀ t, Integrable (fun ω => Real.exp (t * Z ω)) μ) → ∀ t,
      Integrable (fun z : Ω × Ω => Real.exp (t * (Z z.1 - Z z.2))) (μ.prod μ) := fun hZ t => by
    refine ((hZ t).mul_prod (hZ (-t))).congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← Real.exp_add]
    ring_nf
  have hB : ∀ t : ℝ, (∫⁻ x, ENNReal.ofReal (Real.exp (t * Y x)) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(t * Y x))) ∂μ) ≤
        ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := fun t => by
    refine lintegral_exp_mul_prod_lintegral_exp_neg_le_of_tendsto hm hlim fun n => ?_
    rw [← lintegral_exp_mul_sub_prod (hm n), ← ofReal_integral_eq_lintegral_ofReal
      (hprod (hint n) t) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (h n t)
  have hYi : ∀ t, Integrable (fun ω => Real.exp (t * Y ω)) μ := fun t =>
    (integrable_exp_mul_of_lintegral_exp_mul_prod_ne_top hY
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB t))).1
  refine hasSubgaussianMGF_sub_integral_of_integral_exp_sub_le hYi fun t => ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ofReal_integral_eq_lintegral_ofReal
    (hprod hYi t) (ae_of_all _ fun _ => (Real.exp_pos _).le), lintegral_exp_mul_sub_prod hY]
  exact hB t

end ProbabilityTheory
