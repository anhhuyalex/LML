/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedFreshCoordinate
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProdRight
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Defs

/-!
# A fresh field centered at its mean: second-order cavity estimates

Let `a ∼ κ ω` be a configuration whose law depends on an environment `ω ∼ P`, `ξ ∼ ν` a fresh
coordinate, and `F ω a ξ` a bounded field felt by the fresh coordinate. Let `G ξ` be its mean,
`∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P = G ξ`. Replacing `F` by `G` costs only the second moment of the
fluctuation `F - G`, not its first absolute moment, because the first-order term of the expansion
averages out exactly:

* `MeasureTheory.abs_integral_log_integral_integral_exp_sub_le`: the environment average of the
  log-partition function, `|𝔼_ω log 𝔼_ξ ⟨e^F⟩_ω - log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`;
* `MeasureTheory.abs_integral_integral_tilted_prod_sub_le`: the environment average of the joint
  Gibbs law of `(a, ξ)` restricted to an observable `f(ξ)` of the fresh coordinate,
  `|𝔼_ω ⟨f⟩_{ω, F} - ⟨f⟩_G| ≤ 3 e^{4B} ‖f‖_∞ S`,

where `|F| ≤ B` and `S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` for every `ξ`.
`MeasureTheory.abs_integral_integral_sub_integral_le` adds a quenched variable `z` on which every
quantity may depend.

These are the model-free cores of the `K/N` rate for the cavity steps (5.100) and the first moment
of the empirical field in Talagrand's Section 5.5 (Exercise 5.5.9); the first-order analogue is
`abs_integral_integral_log_sub_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {Ω α Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace Ξ]

variable {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel Ω α} [IsMarkovKernel κ]

/-- **Fubini for a kernel environment and a fresh coordinate.** For a bounded jointly measurable
`H`, averaging `H ω a ξ` over `(a, ξ) ∼ κ ω ⊗ ν'` and then over `ω` is averaging over `ω` and
`a ∼ κ ω` first and then over `ξ ∼ ν'`. -/
theorem integral_integral_kernel_prod_comm {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {H : Ω → α → Ξ → ℝ} (hH : Measurable fun p : (Ω × α) × Ξ => H p.1.1 p.1.2 p.2) {C : ℝ}
    (hHb : ∀ ω a ξ, |H ω a ξ| ≤ C) :
    ∫ ω, ∫ x, H ω x.1 x.2 ∂((κ ω).prod ν') ∂P = ∫ ξ, ∫ ω, ∫ a, H ω a ξ ∂κ ω ∂P ∂ν' := by
  have hprod (ω : Ω) :
      ∫ x, H ω x.1 x.2 ∂((κ ω).prod ν') = ∫ a, ∫ ξ, H ω a ξ ∂ν' ∂κ ω :=
    integral_prod _ (Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_fst
      |>.prodMk measurable_snd)).aestronglyMeasurable C (ae_of_all _ fun x => hHb _ _ _))
  simp_rw [hprod]
  exact integral_integral_integral_kernel_comm hH hHb

/-- Integrals against `κ ω ⊗ ν'` of a jointly measurable observable are measurable in `ω`. -/
theorem measurable_integral_kernel_prod {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {g : Ω → α × Ξ → ℝ} (hg : Measurable fun p : Ω × (α × Ξ) => g p.1 p.2) :
    Measurable fun ω => ∫ x, g ω x ∂((κ ω).prod ν') := by
  have := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ ×ₖ Kernel.const Ω ν')).measurable
  simpa only [Kernel.prod_apply, Kernel.const_apply] using this

/-- The averages against `κ ω ⊗ ν'` of a bounded jointly measurable observable are integrable in
`ω`. -/
theorem integrable_integral_kernel_prod {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {g : Ω → α × Ξ → ℝ} (hg : Measurable fun p : Ω × (α × Ξ) => g p.1 p.2) {C : ℝ}
    (hgb : ∀ ω x, |g ω x| ≤ C) :
    Integrable (fun ω => ∫ x, g ω x ∂((κ ω).prod ν')) P :=
  integrable_of_measurable_bound (measurable_integral_kernel_prod hg)
    fun ω => abs_integral_le_of_forall_abs_le _ (hgb ω)

/-- Integrals against `κ ω ⊗ ν'` of an observable with an extra parameter `z` are jointly
measurable in `(ω, z)`. -/
theorem measurable_integral_kernel_prod_param {β : Type*} [MeasurableSpace β] {ν' : Measure Ξ}
    [IsProbabilityMeasure ν'] {g : Ω × β → α × Ξ → ℝ}
    (hg : Measurable fun p : (Ω × β) × (α × Ξ) => g p.1 p.2) :
    Measurable fun p : Ω × β => ∫ x, g p x ∂((κ p.1).prod ν') := by
  have := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight β (κ ×ₖ Kernel.const Ω ν'))).measurable
  simpa only [Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.const_apply] using this

/-- Integrals against the tilts of `κ ω ⊗ ν'` by a potential depending on an extra parameter `z`
are jointly measurable in `(ω, z)`. -/
theorem measurable_integral_tilted_kernel_prod_param {β : Type*} [MeasurableSpace β]
    {ν' : Measure Ξ} [IsProbabilityMeasure ν'] {e Y : Ω × β → α × Ξ → ℝ}
    (he : Measurable fun p : (Ω × β) × (α × Ξ) => e p.1 p.2)
    (hY : Measurable fun p : (Ω × β) × (α × Ξ) => Y p.1 p.2) :
    Measurable fun p : Ω × β => ∫ x, Y p x ∂(((κ p.1).prod ν').tilted (e p)) := by
  have := (Kernel.stronglyMeasurable_integral_tilted
    (Kernel.prodMkRight β (κ ×ₖ Kernel.const Ω ν')) he hY.stronglyMeasurable).measurable
  simpa only [Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.const_apply] using this

/-- **Adding a quenched variable.** If for every value `z` of a quenched variable the
environment average `∫ ω, L ω z ∂P` is within `ε` of `L₀ z`, then so are their averages over
`z ∼ ρ`, for jointly measurable bounded `L` and measurable `L₀`. -/
theorem abs_integral_integral_sub_integral_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsProbabilityMeasure ρ] {L : Ω → Z → ℝ} (hL : Measurable (Function.uncurry L)) {C : ℝ}
    (hLb : ∀ ω z, |L ω z| ≤ C) {L₀ : Z → ℝ} (hL₀ : Measurable L₀) {ε : ℝ}
    (h : ∀ z, |∫ ω, L ω z ∂P - L₀ z| ≤ ε) :
    |∫ ω, ∫ z, L ω z ∂ρ ∂P - ∫ z, L₀ z ∂ρ| ≤ ε := by
  have hi : Integrable (Function.uncurry L) (P.prod ρ) :=
    Integrable.of_bound hL.aestronglyMeasurable C (ae_of_all _ fun p => hLb p.1 p.2)
  have hLz : Measurable fun z => ∫ ω, L ω z ∂P :=
    hL.stronglyMeasurable.integral_prod_left'.measurable
  have hb (z : Z) : |∫ ω, L ω z ∂P| ≤ C := abs_integral_le_of_forall_abs_le P fun ω => hLb ω z
  have hL₀b (z : Z) : |L₀ z| ≤ C + ε := by
    have := abs_sub_abs_le_abs_sub (L₀ z) (∫ ω, L ω z ∂P)
    rw [abs_sub_comm] at this
    linarith [h z, hb z]
  rw [integral_integral_swap hi, ← integral_sub (Integrable.of_bound hLz.aestronglyMeasurable C
    (ae_of_all _ hb)) (Integrable.of_bound hL₀.aestronglyMeasurable (C + ε) (ae_of_all _ hL₀b))]
  exact abs_integral_le_of_forall_abs_le ρ h

section Centered

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : Ω → α → Ξ → ℝ}
  (hF : Measurable fun p : (Ω × α) × Ξ => F p.1.1 p.1.2 p.2) {B : ℝ}
  (hFb : ∀ ω a ξ, |F ω a ξ| ≤ B) {G : Ξ → ℝ}
  (hG : ∀ ξ, ∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P = G ξ)

include hF hFb hG in
/-- The mean `G` of a bounded measurable field is measurable and bounded by the same constant. -/
theorem measurable_and_abs_le_of_integral_integral_eq : Measurable G ∧ ∀ ξ, |G ξ| ≤ B := by
  have hm : Measurable fun p : Ω × Ξ => ∫ a, F p.1 a p.2 ∂κ p.1 :=
    (StronglyMeasurable.integral_kernel_param (f := fun ω ξ a => F ω a ξ)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Ξ) × α =>
        ((p.1.1, p.2), p.1.2))).stronglyMeasurable).measurable
  refine ⟨?_, fun ξ => ?_⟩
  · rw [show G = fun ξ => ∫ ω, ∫ a, F ω a ξ ∂κ ω ∂P from funext fun ξ => (hG ξ).symm]
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  · rw [← hG ξ]
    exact abs_integral_le_of_forall_abs_le P fun ω =>
      abs_integral_le_of_forall_abs_le (κ ω) fun a => hFb ω a ξ

include hF hFb hG in
/-- The fluctuation `F - G` of a bounded measurable field about its mean is jointly measurable and
bounded by `2 B`. -/
theorem measurable_and_abs_sub_mean_le :
    (Measurable fun p : Ω × (α × Ξ) => F p.1 p.2.1 p.2.2 - G p.2.2) ∧
      ∀ ω (x : α × Ξ), |F ω x.1 x.2 - G x.2| ≤ 2 * B := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  exact ⟨(hF.comp (by fun_prop : Measurable fun p : Ω × (α × Ξ) => ((p.1, p.2.1), p.2.2))).sub
    (hGm.comp (by fun_prop)), fun ω x =>
      (abs_sub _ _).trans ((add_le_add (hFb _ _ _) (hGb _)).trans_eq (two_mul B).symm)⟩

include hF hFb hG in
/-- **The first-order term of a centered fresh field vanishes.** For any law `ν'` of the fresh
coordinate and a bounded measurable `h`, the environment average of `⟨h(ξ) (F - G)⟩` under
`κ ω ⊗ ν'` is zero. -/
theorem integral_integral_kernel_prod_mul_sub_eq_zero {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {h : Ξ → ℝ} (hh : Measurable h) {C : ℝ} (hhb : ∀ ξ, |h ξ| ≤ C) :
    ∫ ω, ∫ x, h x.2 * (F ω x.1 x.2 - G x.2) ∂((κ ω).prod ν') ∂P = 0 := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  have hC : 0 ≤ C := (abs_nonneg _).trans (hhb (ν'.nonempty_of_neZero.some))
  rw [integral_integral_kernel_prod_comm (H := fun ω a ξ => h ξ * (F ω a ξ - G ξ))
    ((hh.comp measurable_snd).mul (hF.sub (hGm.comp measurable_snd))) (C := C * (B + B))
    fun ω a ξ => by
      rw [abs_mul]
      exact mul_le_mul (hhb ξ) ((abs_sub _ _).trans (add_le_add (hFb _ _ _) (hGb ξ)))
        (abs_nonneg _) hC]
  refine (integral_congr_ae (ae_of_all _ fun ξ => ?_)).trans (integral_zero _ _)
  have hin (ω : Ω) : Integrable (fun a => F ω a ξ) (κ ω) :=
    Integrable.of_bound (hF.comp (measurable_const.prodMk measurable_id |>.prodMk
      measurable_const)).aestronglyMeasurable B (ae_of_all _ fun a => hFb _ _ _)
  have hout : Integrable (fun ω => ∫ a, F ω a ξ ∂κ ω) P :=
    Integrable.of_bound ((StronglyMeasurable.integral_kernel_param (f := fun ω ξ a => F ω a ξ)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Ξ) × α =>
        ((p.1.1, p.2), p.1.2))).stronglyMeasurable).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le (κ ω) fun a => hFb ω a ξ)
  have hinner (ω : Ω) : ∫ a, (F ω a ξ - G ξ) ∂κ ω = ∫ a, F ω a ξ ∂κ ω - G ξ := by
    rw [integral_sub_const_of_isProbabilityMeasure _ _ _ (hin ω)]
  simp_rw [integral_const_mul, hinner]
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _ hout, hG ξ,
    sub_self, mul_zero]

include hF hFb hG in
/-- The second moment of the fluctuation `F - G` under `κ ω ⊗ ν'`, averaged over `ω`, is bounded
by any bound `S` on its environment-averaged second moment at each `ξ`. -/
theorem integral_integral_kernel_prod_sq_sub_le {ν' : Measure Ξ} [IsProbabilityMeasure ν']
    {S : ℝ} (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) :
    ∫ ω, ∫ x, (F ω x.1 x.2 - G x.2) ^ 2 ∂((κ ω).prod ν') ∂P ≤ S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  rw [integral_integral_kernel_prod_comm (H := fun ω a ξ => (F ω a ξ - G ξ) ^ 2)
    ((hF.sub (hGm.comp measurable_snd)).pow_const 2) (C := (B + B) ^ 2) fun ω a ξ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hFb _ _ _) (hGb ξ))) 2]
  simpa using integral_mono_of_nonneg (μ := ν') (ae_of_all _ fun ξ =>
    integral_nonneg fun ω => integral_nonneg fun a => sq_nonneg _) (integrable_const S)
    (ae_of_all _ hS)

include hF hFb hG in
/-- **Second-order cavity estimate for a log-partition function.** If the fresh field `F` is
bounded by `B` and centered at `G` (`𝔼_ω ⟨F⟩_ω = G`), then
`|𝔼_ω log 𝔼_ξ ⟨e^F⟩_ω - log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`, where `S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` at
every `ξ`. Proof: `log 𝔼_ξ ⟨e^F⟩_ω = log 𝔼_ξ e^G + log ⟨e^{F-G}⟩_{κ ω ⊗ ν_G}` with `ν_G` the law
`ν` tilted by `G`; the second term is `⟨F - G⟩ + O(⟨(F-G)²⟩)` by
`abs_log_integral_exp_sub_integral_le`, and the first-order term averages out over `ω`. -/
theorem abs_integral_log_integral_integral_exp_sub_le {S : ℝ}
    (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) :
    |∫ ω, Real.log (∫ ξ, ∫ a, Real.exp (F ω a ξ) ∂κ ω ∂ν) ∂P -
      Real.log (∫ ξ, Real.exp (G ξ) ∂ν)| ≤ Real.exp (2 * B) / 2 * S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  obtain ⟨hAm, hAb⟩ := measurable_and_abs_sub_mean_le hF hFb hG
  have hGi : Integrable (fun ξ => Real.exp (G ξ)) ν :=
    integrable_exp_of_ae_le hGm.aemeasurable (ae_of_all _ fun ξ => (le_abs_self _).trans (hGb ξ))
  let ν' := ν.tilted G
  have : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted hGi
  -- the fluctuation
  let A (ω : Ω) (x : α × Ξ) : ℝ := F ω x.1 x.2 - G x.2
  have hAsec (ω : Ω) : Measurable (A ω) := hAm.comp measurable_prodMk_left
  -- the splitting of the log-partition function
  have hsplit (ω : Ω) : Real.log (∫ ξ, ∫ a, Real.exp (F ω a ξ) ∂κ ω ∂ν) -
      Real.log (∫ ξ, Real.exp (G ξ) ∂ν) = Real.log (∫ x, Real.exp (A ω x) ∂((κ ω).prod ν')) := by
    have hea : Integrable (fun x : Ξ × α => Real.exp (F ω x.2 x.1)) (ν.prod (κ ω)) :=
      integrable_exp_of_ae_le
        (hF.comp (by fun_prop : Measurable fun x : Ξ × α => ((ω, x.2), x.1))).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _))
    have h := log_integral_exp_prod_add_sub_log_integral_exp (μ := ν) (ν := κ ω) (e := G)
      (a := fun x : Ξ × α => F ω x.2 x.1 - G x.1) hGi (by simpa only [add_sub_cancel] using hea)
    simp only [add_sub_cancel] at h
    rw [← integral_prod _ hea, h, integral_prod _ (integrable_exp_of_ae_le (hAsec ω).aemeasurable
      (ae_of_all _ fun x => (le_abs_self _).trans (hAb ω x)))]
  have hlog : Integrable (fun ω => Real.log (∫ ξ, ∫ a, Real.exp (F ω a ξ) ∂κ ω ∂ν)) P := by
    simp only [fun ω => sub_eq_iff_eq_add.1 (hsplit ω)]
    exact (integrable_of_measurable_bound (measurable_integral_kernel_prod hAm.exp).log fun ω =>
      abs_log_integral_exp_le_of_ae_abs_le (hAsec ω).aemeasurable
        (ae_of_all _ (hAb ω))).add (integrable_const _)
  rw [← integral_sub_const_of_isProbabilityMeasure _ _ _ hlog]
  simp only [hsplit]
  refine (abs_integral_le_const_mul_integral_of_abs_sub_le P (integrable_integral_kernel_prod hAm
    hAb) ?_ (integrable_integral_kernel_prod (hAm.pow_const 2) (C := (2 * B) ^ 2) fun ω x => ?_)
    (ae_of_all _ fun ω => abs_log_integral_exp_sub_integral_le (hAsec ω).aemeasurable
      (ae_of_all _ (hAb ω)))).trans (mul_le_mul_of_nonneg_left
        (integral_integral_kernel_prod_sq_sub_le hF hFb hG hS) (by positivity))
  · simpa only [one_mul] using integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG
      (ν' := ν') (h := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ => by norm_num
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAb ω x) 2

include hF hFb hG in
/-- **Second-order cavity estimate for an observable of the fresh coordinate.** If the fresh
field `F` is bounded by `B` and centered at `G` (`𝔼_ω ⟨F⟩_ω = G`), then the environment average of
the joint Gibbs law of `(a, ξ)` (the law `κ ω ⊗ ν` tilted by `F`) gives an observable `f(ξ)` of
the fresh coordinate the average `⟨f⟩_G` under `ν` tilted by `G`, up to `3 e^{4B} ‖f‖_∞ S`, where
`S` bounds `𝔼_ω ⟨(F - G)²⟩_ω` at every `ξ`. Proof: the joint law is `κ ω ⊗ ν_G` tilted by
`F - G`; expand with `abs_integral_tilted_sub_sub_covariance_le`, and the covariance averages out
over `ω`. -/
theorem abs_integral_integral_tilted_prod_sub_le {S : ℝ}
    (hS : ∀ ξ, ∫ ω, ∫ a, (F ω a ξ - G ξ) ^ 2 ∂κ ω ∂P ≤ S) {f : Ξ → ℝ} (hf : Measurable f)
    {Bf : ℝ} (hfb : ∀ ξ, |f ξ| ≤ Bf) :
    |∫ ω, ∫ x, f x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 x.2) ∂P -
      ∫ ξ, f ξ ∂(ν.tilted G)| ≤ 3 * Real.exp (4 * B) * Bf * S := by
  obtain ⟨hGm, hGb⟩ := measurable_and_abs_le_of_integral_integral_eq hF hFb hG
  obtain ⟨hAm, hAb⟩ := measurable_and_abs_sub_mean_le hF hFb hG
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfb (ν.nonempty_of_neZero.some))
  have hGi : Integrable (fun ξ => Real.exp (G ξ)) ν :=
    integrable_exp_of_ae_le hGm.aemeasurable (ae_of_all _ fun ξ => (le_abs_self _).trans (hGb ξ))
  let ν' := ν.tilted G
  have : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted hGi
  let A (ω : Ω) (x : α × Ξ) : ℝ := F ω x.1 x.2 - G x.2
  have hAsec (ω : Ω) : Measurable (A ω) := hAm.comp measurable_prodMk_left
  have hfm : Measurable fun x : α × Ξ => f x.2 := hf.comp measurable_snd
  have hTi : Integrable (fun ω => ∫ x, f x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 x.2)) P := by
    have := (Kernel.stronglyMeasurable_integral_tilted (κ ×ₖ Kernel.const Ω ν)
      (e := fun ω x => F ω x.1 x.2) (Y := fun _ x => f x.2)
      (hF.comp (by fun_prop : Measurable fun p : Ω × (α × Ξ) => ((p.1, p.2.1), p.2.2)))
      (hfm.comp measurable_snd).stronglyMeasurable).measurable
    simp only [Kernel.prod_apply, Kernel.const_apply] at this
    exact integrable_of_measurable_bound this fun ω =>
      abs_integral_tilted_le_of_forall_abs_le hBf fun _ => hfb _
  -- the joint law is the tilt of `κ ω ⊗ ν_G` by the fluctuation
  have htilt (ω : Ω) : (((κ ω).prod ν).tilted fun x => F ω x.1 x.2) =
      ((κ ω).prod ν').tilted (A ω) := by
    rw [Measure.prod_tilted_right_tilted _ hGm hGi]
    simp only [A, add_sub_cancel]
  have hmf (ω : Ω) : ∫ x, f x.2 ∂((κ ω).prod ν') = ∫ ξ, f ξ ∂ν' := by
    rw [integral_fun_snd, probReal_univ, one_smul]
  have hfYi := integrable_integral_kernel_prod (κ := κ) (P := P) (ν' := ν')
    (g := fun ω x => f x.2 * A ω x) ((hfm.comp measurable_snd).mul hAm)
    fun ω x => abs_mul_le_mul_of_abs_le (hfb _) (hAb ω x)
  have hYi := integrable_integral_kernel_prod (κ := κ) (P := P) (ν' := ν') hAm hAb
  rw [← integral_sub_const_of_isProbabilityMeasure _ _ _ hTi]
  -- expand at each environment; the covariance of `f` with the fluctuation averages out
  refine (abs_integral_le_const_mul_integral_of_abs_sub_le P
    (hfYi.sub (hYi.const_mul (∫ ξ, f ξ ∂ν'))) ?_ (integrable_integral_kernel_prod
      (hAm.pow_const 2) (C := (2 * B) ^ 2) fun ω x => ?_)
    (ae_of_all _ fun ω => ?_)).trans (mul_le_mul_of_nonneg_left
        (integral_integral_kernel_prod_sq_sub_le (ν' := ν') hF hFb hG hS) (by positivity))
  · rw [integral_sub' hfYi (hYi.const_mul _), integral_const_mul]
    have hY := integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG
      (ν' := ν') (h := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ => by norm_num
    simp only [one_mul] at hY
    have hfY := integral_integral_kernel_prod_mul_sub_eq_zero hF hFb hG (ν' := ν') hf hfb
    rw [hfY, hY, mul_zero, sub_zero]
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAb ω x) 2
  · have h := abs_integral_tilted_sub_sub_covariance_le (μ := (κ ω).prod ν')
      hfm.aestronglyMeasurable (ae_of_all _ fun x => hfb x.2) (hAsec ω).aemeasurable
      (ae_of_all _ (hAb ω))
    rw [hmf, ← mul_assoc 2 2 B, show (2 * 2 : ℝ) = 4 by norm_num] at h
    simp only [htilt]
    exact h

end Centered

section Quenched

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {F : Ω → α → Z → Ξ → ℝ}
  (hF : Measurable fun p : ((Ω × α) × Z) × Ξ => F p.1.1.1 p.1.1.2 p.1.2 p.2) {B : ℝ}
  (hFb : ∀ ω a z ξ, |F ω a z ξ| ≤ B) {G : Z → Ξ → ℝ}
  (hG : ∀ z ξ, ∫ ω, ∫ a, F ω a z ξ ∂κ ω ∂P = G z ξ) {S : ℝ}
  (hS : ∀ z ξ, ∫ ω, ∫ a, (F ω a z ξ - G z ξ) ^ 2 ∂κ ω ∂P ≤ S)

include hF hFb hG in
/-- The mean field `G z ξ` of a quenched fresh field is jointly measurable and bounded. -/
theorem measurable_and_abs_le_of_integral_integral_eq_param :
    Measurable (Function.uncurry G) ∧ ∀ z ξ, |G z ξ| ≤ B := by
  obtain ⟨hm, hb⟩ := measurable_and_abs_le_of_integral_integral_eq (κ := κ) (P := P)
    (F := fun ω a (p : Z × Ξ) => F ω a p.1 p.2) (G := fun p => G p.1 p.2)
    (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × (Z × Ξ) =>
      (((p.1.1, p.1.2), p.2.1), p.2.2))) (fun ω a p => hFb ω a p.1 p.2) fun p => hG p.1 p.2
  exact ⟨hm, fun z ξ => hb (z, ξ)⟩

include hF hFb hG hS in
/-- **Second-order cavity estimate for a quenched log-partition function.** The version of
`abs_integral_log_integral_integral_exp_sub_le` with a quenched variable `z ∼ ρ` of the fresh
coordinate, on which the field, its mean `G` and the moment bound may depend:
`|𝔼_ω 𝔼_z log 𝔼_ξ ⟨e^F⟩_ω - 𝔼_z log 𝔼_ξ e^G| ≤ (e^{2B}/2) S`. This is the second-order
counterpart of `abs_integral_integral_log_sub_le`. -/
theorem abs_integral_integral_log_integral_integral_exp_sub_le :
    |∫ ω, ∫ z, Real.log (∫ ξ, ∫ a, Real.exp (F ω a z ξ) ∂κ ω ∂ν) ∂ρ ∂P -
      ∫ z, Real.log (∫ ξ, Real.exp (G z ξ) ∂ν) ∂ρ| ≤ Real.exp (2 * B) / 2 * S := by
  obtain ⟨hGm, -⟩ := measurable_and_abs_le_of_integral_integral_eq_param hF hFb hG
  have hin : Measurable fun p : Ω × (Z × Ξ) => ∫ a, Real.exp (F p.1 a p.2.1 p.2.2) ∂κ p.1 :=
    (StronglyMeasurable.integral_kernel_param
      (f := fun ω (q : Z × Ξ) a => Real.exp (F ω a q.1 q.2))
      (hF.comp (by fun_prop : Measurable fun p : (Ω × (Z × Ξ)) × α =>
        (((p.1.1, p.2), p.1.2.1), p.1.2.2))).exp.stronglyMeasurable).measurable
  refine abs_integral_integral_sub_integral_le (C := B) ?_ (fun ω z => ?_) ?_ fun z =>
    abs_integral_log_integral_integral_exp_sub_le (ν := ν)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × Ξ => (((p.1.1, p.1.2), z), p.2)))
      (fun ω a ξ => hFb ω a z ξ) (fun ξ => hG z ξ) fun ξ => hS z ξ
  · exact ((hin.comp (by fun_prop : Measurable fun p : (Ω × Z) × Ξ => (p.1.1, (p.1.2, p.2)))
      ).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log
  · have hFs : Measurable fun x : Ξ × α => F ω x.2 z x.1 :=
      hF.comp (by fun_prop : Measurable fun x : Ξ × α => (((ω, x.2), z), x.1))
    have hi : Integrable (fun x : Ξ × α => Real.exp (F ω x.2 z x.1)) (ν.prod (κ ω)) :=
      integrable_exp_of_ae_le hFs.aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    exact (congrArg (fun y => |Real.log y|) (integral_prod _ hi).symm).trans_le
      (abs_log_integral_exp_le_of_ae_abs_le hFs.aemeasurable (ae_of_all _ fun x => hFb _ _ _ _))
  · exact (hGm.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log

include hF hFb hG hS in
/-- **Second-order cavity estimate for a quenched observable of the fresh coordinate.** The
version of `abs_integral_integral_tilted_prod_sub_le` with a quenched variable `z ∼ ρ` of the
fresh coordinate, on which the field, its mean `G`, the observable `f` and the moment bound may
depend. -/
theorem abs_integral_integral_integral_tilted_prod_sub_le {f : Z → Ξ → ℝ}
    (hf : Measurable (Function.uncurry f)) {Bf : ℝ} (hfb : ∀ z ξ, |f z ξ| ≤ Bf) :
    |∫ ω, ∫ z, ∫ x, f z x.2 ∂(((κ ω).prod ν).tilted fun x => F ω x.1 z x.2) ∂ρ ∂P -
      ∫ z, ∫ ξ, f z ξ ∂(ν.tilted (G z)) ∂ρ| ≤ 3 * Real.exp (4 * B) * Bf * S := by
  obtain ⟨hGm, -⟩ := measurable_and_abs_le_of_integral_integral_eq_param hF hFb hG
  refine abs_integral_integral_sub_integral_le (C := Bf) ?_ (fun ω z => ?_) ?_ fun z =>
    abs_integral_integral_tilted_prod_sub_le (ν := ν)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × α) × Ξ => (((p.1.1, p.1.2), z), p.2)))
      (fun ω a ξ => hFb ω a z ξ) (fun ξ => hG z ξ) (fun ξ => hS z ξ)
      (hf.comp (measurable_const.prodMk measurable_id)) fun ξ => hfb z ξ
  · exact measurable_integral_tilted_kernel_prod_param (κ := κ) (ν' := ν)
      (e := fun p x => F p.1 x.1 p.2 x.2) (Y := fun p x => f p.2 x.2)
      (hF.comp (by fun_prop : Measurable fun p : (Ω × Z) × (α × Ξ) =>
        (((p.1.1, p.2.1), p.1.2), p.2.2)))
      (hf.comp (by fun_prop : Measurable fun p : (Ω × Z) × (α × Ξ) => (p.1.2, p.2.2)))
  · have : IsProbabilityMeasure (((κ ω).prod ν).tilted fun x => F ω x.1 z x.2) :=
      isProbabilityMeasure_tilted_of_ae_le
        (hF.comp (by fun_prop : Measurable fun x : α × Ξ => (((ω, x.1), z), x.2))).aemeasurable
        (ae_of_all _ fun x => (le_abs_self _).trans (hFb _ _ _ _))
    exact abs_integral_le_of_forall_abs_le _ fun x => hfb z x.2
  · exact (stronglyMeasurable_integral_tilted_dep (μ := ν) (e := G) (Y := f) hGm
      hf.stronglyMeasurable).measurable

end Quenched

end MeasureTheory
