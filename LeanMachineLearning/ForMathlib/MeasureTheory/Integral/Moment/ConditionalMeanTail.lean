/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.ConditionalMeanIdentification
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Tail integrals of a nondecreasing function and of its conditional mean

If `ρ` is a nondecreasing function on a linear order and `p` is another nondecreasing function that
is the conditional mean of `ρ` given `p`, then `p` averages `ρ` over the intervals on which `p` is
constant. This moves mass to the left, so the tail integrals of `p` are at most those of `ρ`.

* `MeasureTheory.setIntegral_inter_Ioi_le_of_forall_integral_comp_mul_eq`: the inequality.
-/

@[expose] public section

open Set
open scoped BoundedContinuousFunction

namespace MeasureTheory

/-- **The tail integrals of a nondecreasing function and of its conditional mean.** Let `p` and `ρ`
be nondecreasing on `I` and integrable, and let `p` be the conditional mean of `ρ` given `p`: the
integrals of `D(p) ρ` and `D(p) p` over `I` are equal for every bounded continuous `D`. Then the
integral of `p` over every upper tail of `I` is at most the integral of `ρ`.

The functions `p` and `ρ` have the same integral over `{p > p s}` and over the level set
`{p = p s}`. The tail `{u > s}` is the union of the first set and of the upper part of the level
set.
On the level set `ρ` is nondecreasing with the mean `p s`, so its mean over the upper part is at
least `p s`. -/
theorem setIntegral_inter_Ioi_le_of_forall_integral_comp_mul_eq {Ω : Type*} [LinearOrder Ω]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Set Ω} (hI : MeasurableSet I) (hs : ∀ s : Ω, MeasurableSet (Ioi s))
    {p ρ : Ω → ℝ} (hp : MonotoneOn p I) (hρ : MonotoneOn ρ I) (hpi : IntegrableOn p I μ)
    (hρi : IntegrableOn ρ I μ)
    (h : ∀ D : ℝ →ᵇ ℝ, ∫ u in I, D (p u) * ρ u ∂μ = ∫ u in I, D (p u) * p u ∂μ)
    {s : Ω} (hsI : s ∈ I) :
    ∫ u in I ∩ Ioi s, p u ∂μ ≤ ∫ u in I ∩ Ioi s, ρ u ∂μ := by
  have key {g : ℝ → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
      ∫ u in I, g (p u) * (ρ u - p u) ∂μ = 0 := by
    have hb {q : Ω → ℝ} (hq : IntegrableOn q I μ) : Integrable (fun u => g (p u) * q u)
        (μ.restrict I) :=
      hq.bdd_mul (hg.comp_aemeasurable hpi.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun u => hg1 _)
    simp_rw [mul_sub, integral_sub (hb hρi) (hb hpi), sub_eq_zero]
    exact ProbabilityTheory.integral_comp_mul_eq_of_forall_boundedContinuousFunction
      hpi.aemeasurable hρi hpi h hg hg1
  have hd : IntegrableOn (fun u => ρ u - p u) I μ := hρi.sub hpi
  rw [← sub_nonneg, ← integral_sub (hρi.mono_set inter_subset_left)
    (hpi.mono_set inter_subset_left), ← setIntegral_indicator (hs s)]
  -- subtract a function of `p`: the indicator of `{p > p s}` plus `b` times that of `{p = p s}`
  have hgen (b : ℝ) (hb1 : |b| ≤ 1) (hab : ∀ u ∈ I, 0 ≤
      ((Ioi s).indicator (fun _ => (1 : ℝ)) u -
        (if p s < p u then 1 else if p u = p s then b else 0)) * (ρ u - p u)) :
      0 ≤ ∫ u in I, (Ioi s).indicator (fun u => ρ u - p u) u ∂μ := by
    have hgm : Measurable fun x : ℝ => if p s < x then (1 : ℝ) else if x = p s then b else 0 :=
      .ite measurableSet_Ioi measurable_const (.ite (measurableSet_singleton _) measurable_const
        measurable_const)
    have h0 := key hgm fun x => by split_ifs <;> simp [hb1]
    have e := integral_sub (hd.indicator (hs s)) (hd.bdd_mul
      (hgm.comp_aemeasurable hpi.aemeasurable).aestronglyMeasurable (c := 1)
        (ae_of_all _ fun u => by
        simp only [Function.comp, Real.norm_eq_abs]; split_ifs <;> simp [hb1]))
    refine le_of_le_of_eq ?_ (e.trans ((congrArg _ h0).trans (sub_zero _)))
    refine setIntegral_nonneg hI fun u hu => (hab u hu).trans_eq ?_
    rw [sub_mul]
    by_cases hu : u ∈ Ioi s <;> simp [hu]
  rcases le_total (p s) (ρ s) with hc | hc
  · refine hgen 0 (by simp) fun u hu => ?_
    rcases lt_or_ge s u with hsu | hsu
    · have h1 := hp hsI hu hsu.le
      have h2 := hρ hsI hu hsu.le
      rcases h1.lt_or_eq with h3 | h3
      · simp [mem_Ioi.2 hsu, h3]
      · simp [mem_Ioi.2 hsu, ← h3]; linarith
    · have h1 := hp hu hsI hsu
      simp [hsu.not_gt, h1.not_gt]
  · refine hgen 1 (by simp) fun u hu => ?_
    rcases lt_or_ge s u with hsu | hsu
    · have h1 := hp hsI hu hsu.le
      rcases h1.lt_or_eq with h3 | h3
      · simp [mem_Ioi.2 hsu, h3]
      · simp [mem_Ioi.2 hsu, ← h3]
    · have h1 := hp hu hsI hsu
      have h2 := hρ hu hsI hsu
      rcases h1.lt_or_eq with h3 | h3
      · simp [hsu.not_gt, h3.not_gt, h3.ne]
      · simp [hsu.not_gt, h3]; linarith

end MeasureTheory
