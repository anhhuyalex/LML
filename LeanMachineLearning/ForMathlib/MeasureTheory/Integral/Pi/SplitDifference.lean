/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod

/-!
# Differences of integrals through a product splitting

* `MeasureTheory.integral_integral_eq_sub_of_measurePreserving_prod`: if a measure-preserving
  map splits the data into old and new parts and a function of the split data is a difference,
  its iterated integral is the difference of the two integrals.
* `MeasureTheory.log_integral_exp_add_sub_log_integral_exp`: adding a term to an exponent
  changes the log normalizer by the log of a tilted average.
* `MeasureTheory.integral_tilted_le_log_integral_exp_add_sub_log_integral_exp`: the Gibbs
  variational inequality, the change of the log normalizer is at least the tilted average.
* `MeasureTheory.abs_log_integral_integral_exp_sub_log_integral_exp_le`: for probability laws `μ`
  on `α` and `ν` on `β`, bounded measurable `F : α → β → ℝ` and `G : β → ℝ`,
  `|log ∫_ν ∫_μ exp F - log ∫_ν exp G| ≤ exp (2 B) ∫_μ ∫_ν |F - G|`.
-/

@[expose] public section

namespace MeasureTheory

/-- The iterated integral of `f` is a difference of integrals when `f ∘ e` is one, for a
measure-preserving `e`. Only a.e. strong measurability of `f` is needed. -/
theorem integral_integral_eq_sub_of_measurePreserving_prod {A B Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure A} [SFinite P] {ν : Measure B} [IsProbabilityMeasure ν]
    {Q : Measure Ω} {e : Ω → A × B} (he : MeasurePreserving e Q (P.prod ν)) {f : A × B → E}
    (hf : AEStronglyMeasurable f (P.prod ν)) {L : Ω → E} {L₀ : A → E} (hL : Integrable L Q)
    (hL₀ : Integrable L₀ P) (h : ∀ d, f (e d) = L d - L₀ (e d).1) :
    ∫ a, ∫ b, f (a, b) ∂ν ∂P = (∫ d, L d ∂Q) - ∫ a, L₀ a ∂P := by
  have hmp : MeasurePreserving (Prod.fst ∘ e) Q P := measurePreserving_fst.comp he
  have hold := hmp.integrable_comp_of_integrable hL₀
  have hfi : Integrable f (P.prod ν) :=
    (he.integrable_comp hf).1 ((hL.sub hold).congr (ae_of_all _ fun d => (h d).symm))
  have hmap : ∫ p, f p ∂(P.prod ν) = ∫ d, f (e d) ∂Q := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hf)]
  have hold' : ∫ d, L₀ (e d).1 ∂Q = ∫ a, L₀ a ∂P := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hL₀.aestronglyMeasurable)]
    rfl
  rw [← integral_prod f hfi, hmap, integral_congr_ae (ae_of_all _ h), ← hold']
  exact integral_sub hL hold

/-- The log normalizer changes by the log of a tilted average, over any measure.
This is the case `t = 1` of `ProbabilityTheory.cgf_tilted`, which uses TauCeti's MGF ratio
from `TauCeti/Probability/Moments/Tilted.lean`. -/
theorem log_integral_exp_add_sub_log_integral_exp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [NeZero μ] {e a : α → ℝ} (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : Integrable (fun x => Real.exp (e x + a x)) μ) :
    Real.log (∫ x, Real.exp (e x + a x) ∂μ) - Real.log (∫ x, Real.exp (e x) ∂μ) =
      Real.log (∫ x, Real.exp (a x) ∂(μ.tilted e)) := by
  simpa only [ProbabilityTheory.cgf, ProbabilityTheory.mgf, one_mul] using
    (ProbabilityTheory.cgf_tilted he a 1 (by simpa only [one_mul] using hea)).symm

/-- **Gibbs variational inequality, tilted form.**  The log normalizer grows at least by the
tilted average of the perturbation: `∫ a d(μ.tilted e) ≤ log ∫ exp (e + a) dμ - log ∫ exp e dμ`.
This is Jensen's `integral_le_log_integral_exp` under the tilted probability measure, i.e. the
case `Q = μ.tilted e` of `InformationTheory.integral_sub_integral_llr_le_log_integral_exp`, but
without its σ-finiteness and integrability of `e` under the tilt. -/
theorem integral_tilted_le_log_integral_exp_add_sub_log_integral_exp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [NeZero μ] {e a : α → ℝ}
    (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : Integrable (fun x => Real.exp (e x + a x)) μ) (ha : Integrable a (μ.tilted e)) :
    ∫ x, a x ∂(μ.tilted e) ≤
      Real.log (∫ x, Real.exp (e x + a x) ∂μ) - Real.log (∫ x, Real.exp (e x) ∂μ) := by
  rw [log_integral_exp_add_sub_log_integral_exp he hea]
  have : IsProbabilityMeasure (μ.tilted e) := isProbabilityMeasure_tilted he
  have hexp : Integrable (fun x => Real.exp (a x)) (μ.tilted e) := by
    rw [integrable_tilted_iff he]
    simpa only [smul_eq_mul, ← Real.exp_add] using hea
  exact integral_le_log_integral_exp ha hexp

/-- After adjoining an independent coordinate, a perturbation of an energy on the original
space changes its log normalizer by a log integral under the original tilt and the fresh law.
The two exponential integrability assumptions suffice, with no boundedness of either energy.
This uses the log-partition identity from TauCeti's MGF ratio in
`log_integral_exp_add_sub_log_integral_exp`. -/
theorem log_integral_exp_prod_add_sub_log_integral_exp {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [SFinite μ] [NeZero μ]
    {ν : Measure B} [IsProbabilityMeasure ν] {e : A → ℝ} {a : A × B → ℝ}
    (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : Integrable (fun x => Real.exp (e x.1 + a x)) (μ.prod ν)) :
    Real.log (∫ x, Real.exp (e x.1 + a x) ∂(μ.prod ν)) -
      Real.log (∫ x, Real.exp (e x) ∂μ) =
        Real.log (∫ y, ∫ x, Real.exp (a (x, y)) ∂(μ.tilted e) ∂ν) := by
  have hfirst : Integrable (fun p : A × B => Real.exp (e p.1)) (μ.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable he
  have ha : Integrable (fun p => Real.exp (a p)) ((μ.prod ν).tilted (e ∘ Prod.fst)) :=
    (integrable_tilted_iff hfirst _).2 (by simpa only [smul_eq_mul, ← Real.exp_add] using hea)
  have h := log_integral_exp_add_sub_log_integral_exp hfirst hea
  rw [integral_prod_fun_fst_of_isProbabilityMeasure μ ν (fun x => Real.exp (e x))] at h
  have hTilt := tilted_prod_comp_fst μ ν e
  change Integrable (fun p => Real.exp (a p)) ((μ.prod ν).tilted (fun p => e p.1)) at ha
  rw [hTilt] at ha
  rw [hTilt, integral_prod_symm _ ha] at h
  exact h

/-- On a probability space, the log partition function is Lipschitz for the `L¹` distance on
energies bounded almost everywhere by `B` in absolute value. The factor `exp (2 * B)` comes from
the exponential upper bound and the positive lower bound for the partition functions. -/
theorem abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {B : ℝ}
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ B) (hgb : ∀ᵐ x ∂μ, |g x| ≤ B) :
    |Real.log (∫ x, Real.exp (f x) ∂μ) - Real.log (∫ x, Real.exp (g x) ∂μ)| ≤
      Real.exp (2 * B) * ∫ x, |f x - g x| ∂μ := by
  have hexp {h : α → ℝ} (hm : AEMeasurable h μ) (hb : ∀ᵐ x ∂μ, |h x| ≤ B) :
      Integrable (fun x => Real.exp (h x)) μ :=
    integrable_exp_of_ae_le hm (hb.mono fun x hx => (le_abs_self (h x)).trans hx)
  have hlower {h : α → ℝ} (hm : AEMeasurable h μ) (hb : ∀ᵐ x ∂μ, |h x| ≤ B) :
      Real.exp (-B) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (-B) = ∫ _x : α, Real.exp (-B) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) (hexp hm hb)
        (hb.mono fun x hx => Real.exp_le_exp.mpr ((neg_le_neg hx).trans (neg_abs_le (h x))))
  have hlog := Real.mul_abs_log_sub_log_le (hlower hf hfb) (hlower hg hgb)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hlog
  refine hlog.trans ?_
  rw [← integral_sub (hexp hf hfb) (hexp hg hgb), two_mul, Real.exp_add, mul_assoc,
    ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hdiff : Integrable (fun x => |f x - g x|) μ :=
    (integrable_const (B + B)).mono' (hf.sub hg).aestronglyMeasurable.norm (by
      filter_upwards [hfb, hgb] with x hfx hgx
      simpa only [Real.norm_eq_abs, abs_abs] using (abs_sub (f x) (g x)).trans (add_le_add hfx hgx))
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun x => Real.exp (f x) - Real.exp (g x))
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans (integral_mono_ae ((hexp hf hfb).sub (hexp hg hgb)).abs
    (hdiff.const_mul _) ?_)
  filter_upwards [hfb, hgb] with x hfx hgx
  exact Real.abs_exp_sub_exp_le (le_of_abs_le hfx) (le_of_abs_le hgx)

/-- **Log partition function of a product against that of its second factor.** For probability
laws `μ` on `α` and `ν` on `β`, energies `F a b` and `G b` bounded by `B` and jointly measurable,
the logarithm of `∫_ν ∫_μ exp (F a b)` differs from that of `∫_ν exp (G b)` by at most
`exp (2 B) ∫_μ ∫_ν |F a b - G b|`. This is
`abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub` on `μ.prod ν` followed by Fubini. -/
theorem abs_log_integral_integral_exp_sub_log_integral_exp_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {F : α → β → ℝ} {G : β → ℝ} (hF : Measurable (Function.uncurry F))
    (hG : Measurable G) {B : ℝ} (hFb : ∀ a b, |F a b| ≤ B) (hGb : ∀ b, |G b| ≤ B) :
    |Real.log (∫ b, ∫ a, Real.exp (F a b) ∂μ ∂ν) - Real.log (∫ b, Real.exp (G b) ∂ν)| ≤
      Real.exp (2 * B) * ∫ a, ∫ b, |F a b - G b| ∂ν ∂μ := by
  have hFm : Measurable fun x : α × β => F x.1 x.2 := hF
  have hGm : Measurable fun x : α × β => G x.2 := hG.comp measurable_snd
  have hFi : Integrable (fun x : α × β => Real.exp (F x.1 x.2)) (μ.prod ν) :=
    integrable_exp_of_ae_le hFm.aemeasurable
      (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _))
  have hlhs : (∫ b, ∫ a, Real.exp (F a b) ∂μ ∂ν) =
      ∫ x : α × β, Real.exp (F x.1 x.2) ∂(μ.prod ν) := (integral_prod_symm _ hFi).symm
  have hrhs : (∫ b, Real.exp (G b) ∂ν) = ∫ x : α × β, Real.exp (G x.2) ∂(μ.prod ν) :=
    (integral_prod_fun_snd_of_isProbabilityMeasure μ ν (fun b => Real.exp (G b))).symm
  rw [hlhs, hrhs]
  refine (abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub hFm.aemeasurable hGm.aemeasurable
    (ae_of_all _ fun x => hFb _ _) (ae_of_all _ fun x => hGb _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le)
  have hi : Integrable (fun x : α × β => |F x.1 x.2 - G x.2|) (μ.prod ν) :=
    Integrable.of_bound (C := B + B) (hFm.sub hGm).norm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (add_le_add (hFb _ _) (hGb _)))
  exact integral_prod _ hi

end MeasureTheory
