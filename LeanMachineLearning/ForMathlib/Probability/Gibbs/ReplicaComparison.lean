/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Comparison of replica Gibbs averages for bounded energy perturbations

If two energies differ by at most `C` pointwise, the `ι`-replica Gibbs average of a nonnegative
observable under the second is at most `exp (2 |ι| C)` times that under the first. In Talagrand's
cavity in `M` (Section 2.3, Lemma 2.3.4) the perturbation is the new constraint's contribution,
bounded by `2 D` by (2.7), which gives (2.61).

* `MeasureTheory.integral_pi_tilted_le_exp_mul_of_abs_sub_le`.
* `MeasureTheory.abs_integral_pi_tilted_sub_le_exp_sub_one`: the averages of an observable with
  values in `[-A, A]` differ by at most `2 A (exp (2 |ι| C) - 1)`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- **Comparison of replica Gibbs averages.** If `|E₁ - E₀| ≤ C` pointwise then, for a nonnegative
`Y` integrable under the `E₀`-replica Gibbs law,
`∫ Y d(μ.tilted E₁)^{⊗ι} ≤ exp (2 |ι| C) ∫ Y d(μ.tilted E₀)^{⊗ι}`. -/
theorem integral_pi_tilted_le_exp_mul_of_abs_sub_le [NeZero μ] {E₀ E₁ : α → ℝ}
    (h0 : Integrable (fun a => Real.exp (E₀ a)) μ) (hm : Measurable fun a => E₁ a - E₀ a)
    {C : ℝ} (hC : ∀ a, |E₁ a - E₀ a| ≤ C) {Y : (ι → α) → ℝ} (hY0 : ∀ σ, 0 ≤ Y σ)
    (hY : Integrable Y (Measure.pi fun _ : ι => μ.tilted E₀)) :
    ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted E₁) ≤
      Real.exp (2 * Fintype.card ι * C) * ∫ σ, Y σ ∂(Measure.pi fun _ : ι => μ.tilted E₀) := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted h0
  have h1 : μ.tilted E₁ = (μ.tilted E₀).tilted fun a => E₁ a - E₀ a := by
    rw [tilted_tilted h0]
    congr 1
    funext a
    simp
  rw [h1, pi_tilted_eq_tilted_pi]
  set ν : Measure (ι → α) := Measure.pi fun _ : ι => μ.tilted E₀ with hν
  have hν1 : ν.real Set.univ = 1 := by simp [hν]
  have hem : Measurable fun σ : ι → α => ∑ i, (E₁ (σ i) - E₀ (σ i)) :=
    Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  have hbound : ∀ σ : ι → α, |∑ i, (E₁ (σ i) - E₀ (σ i))| ≤ Fintype.card ι * C := fun σ =>
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => hC _
  have := abs_integral_tilted_le_exp_mul_integral_abs (μ := ν)
    (e := fun σ : ι → α => ∑ i, (E₁ (σ i) - E₀ (σ i))) (Y := Y) hem.aemeasurable
    (ae_of_all _ hbound) hY
  rw [hν1, div_one] at this
  calc ∫ σ, Y σ ∂ν.tilted (fun σ : ι → α => ∑ i, (E₁ (σ i) - E₀ (σ i)))
      ≤ |∫ σ, Y σ ∂ν.tilted (fun σ : ι → α => ∑ i, (E₁ (σ i) - E₀ (σ i)))| := le_abs_self _
    _ ≤ Real.exp (2 * (Fintype.card ι * C)) * ∫ σ, |Y σ| ∂ν := this
    _ = Real.exp (2 * Fintype.card ι * C) * ∫ σ, Y σ ∂ν := by
        rw [← mul_assoc, integral_congr_ae (ae_of_all _ fun σ => abs_of_nonneg (hY0 σ))]

omit [IsFiniteMeasure μ] in
/-- **Averages of a bounded observable for two close energies.** If `|E₁ - E₀| ≤ C` pointwise, the
averages of a measurable observable `|F| ≤ A` of `n` replicas for the two energies differ by at most
`2 A (e^{2 n C} - 1)`. -/
theorem abs_integral_pi_tilted_sub_le_exp_sub_one [NeZero μ] {E₀ E₁ : α → ℝ}
    (h0 : Integrable (fun a => Real.exp (E₀ a)) μ) (h1 : Integrable (fun a => Real.exp (E₁ a)) μ)
    (hm : Measurable fun a => E₁ a - E₀ a) {C : ℝ} (hC : ∀ a, |E₁ a - E₀ a| ≤ C)
    {F : (ι → α) → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ σ, |F σ| ≤ A) :
    |∫ σ, F σ ∂(Measure.pi fun _ : ι => μ.tilted E₁) -
        ∫ σ, F σ ∂(Measure.pi fun _ : ι => μ.tilted E₀)| ≤
      2 * A * (Real.exp (2 * Fintype.card ι * C) - 1) := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted h0
  have : IsProbabilityMeasure (μ.tilted E₁) := isProbabilityMeasure_tilted h1
  have hi (ν : Measure (ι → α)) [IsProbabilityMeasure ν] : Integrable F ν :=
    .of_bound hF.aestronglyMeasurable A (ae_of_all _ hA)
  have hadd (ν : Measure (ι → α)) [IsProbabilityMeasure ν] :
      ∫ σ, (F σ + A) ∂ν = ∫ σ, F σ ∂ν + A := by
    simp [integral_add (hi ν) (integrable_const A)]
  have hle (ν : Measure (ι → α)) [IsProbabilityMeasure ν] : ∫ σ, F σ ∂ν ≤ A := by
    simpa using integral_mono (hi ν) (integrable_const A) fun σ => (abs_le.1 (hA σ)).2
  have hY0 (σ : ι → α) : 0 ≤ F σ + A := by linarith [(abs_le.1 (hA σ)).1]
  have k₁ := integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := ι) h0 hm hC hY0
    ((hi _).add (integrable_const A))
  have k₀ := integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := ι) h1 (E₁ := E₀)
    (by simpa only [Pi.neg_def, neg_sub] using hm.neg)
    (fun a => by rw [abs_sub_comm]; exact hC a) hY0
    ((hi _).add (integrable_const A))
  rw [hadd, hadd] at k₀ k₁
  obtain ⟨a⟩ := (μ.tilted E₀).nonempty_of_neZero
  have he : 0 ≤ Real.exp (2 * Fintype.card ι * C) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg (by positivity) ((abs_nonneg _).trans (hC a))))
  have l₀ := mul_le_mul_of_nonneg_right (hle (Measure.pi fun _ : ι => μ.tilted E₀)) he
  have l₁ := mul_le_mul_of_nonneg_right (hle (Measure.pi fun _ : ι => μ.tilted E₁)) he
  exact abs_le.2 ⟨by linarith, by linarith⟩

section Environment

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A uniformly bounded change of energy preserves section integrability and integrability of
the disorder-averaged absolute section moment. Apply this to a power of the observable to
transport a finite quenched power moment between two cavity parameters. -/
theorem integrable_pi_tilted_and_integrable_integral_abs_iff_of_abs_sub_le [NeZero μ]
    (P : Measure Ω) {E₀ E₁ : Ω → α → ℝ}
    (hE₀ : Measurable fun p : Ω × α => E₀ p.1 p.2)
    (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2)
    (hZ₀ : ∀ ω, Integrable (fun a => Real.exp (E₀ ω a)) μ)
    {C : ℝ} (hC : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ C)
    {F : Ω → (ι → α) → ℝ} (hF : Measurable fun p : Ω × (ι → α) => F p.1 p.2) :
    ((∀ᵐ ω ∂P, Integrable (F ω) (Measure.pi fun _ : ι => μ.tilted (E₀ ω))) ∧
        Integrable (fun ω => ∫ a, |F ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E₀ ω))) P) ↔
      (∀ᵐ ω ∂P, Integrable (F ω) (Measure.pi fun _ : ι => μ.tilted (E₁ ω))) ∧
        Integrable (fun ω => ∫ a, |F ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E₁ ω))) P := by
  have transfer {E E' : Ω → α → ℝ}
      (hE : Measurable fun p : Ω × α => E p.1 p.2)
      (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
      (hZ : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ)
      (hDiff : ∀ ω a, |E' ω a - E ω a| ≤ C)
      (h : (∀ᵐ ω ∂P, Integrable (F ω) (Measure.pi fun _ : ι => μ.tilted (E ω))) ∧
        Integrable (fun ω => ∫ a, |F ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) P) :
      (∀ᵐ ω ∂P, Integrable (F ω) (Measure.pi fun _ : ι => μ.tilted (E' ω))) ∧
        Integrable (fun ω => ∫ a, |F ω a| ∂(Measure.pi fun _ : ι => μ.tilted (E' ω))) P := by
    have hm (ω : Ω) : Measurable fun a => E' ω a - E ω a :=
      (hE'.sub hE).comp (measurable_const.prodMk measurable_id)
    have hsec : ∀ᵐ ω ∂P, Integrable (F ω) (Measure.pi fun _ : ι => μ.tilted (E' ω)) := by
      filter_upwards [h.1] with ω hω
      have : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hZ ω)
      have heq : μ.tilted (E' ω) = (μ.tilted (E ω)).tilted (fun a => E' ω a - E ω a) := by
        rw [tilted_tilted (hZ ω)]
        congr 1
        funext a
        simp
      rw [heq, pi_tilted_eq_tilted_pi]
      refine integrable_tilted_of_ae_le (C := (Fintype.card ι : ℝ) * C)
        (Finset.measurable_sum _ fun i _ => (hm ω).comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun σ => ?_) hω
      exact (Finset.sum_le_sum fun i _ => le_of_abs_le (hDiff ω (σ i))).trans_eq (by simp)
    have hmeas : Measurable fun ω => ∫ a, |F ω a|
        ∂(Measure.pi fun _ : ι => μ.tilted (E' ω)) :=
      measurable_integral_pi_tilted hE' (by simpa only [Real.norm_eq_abs] using hF.norm)
    refine ⟨hsec, (h.2.const_mul (Real.exp (2 * Fintype.card ι * C))).mono'
      hmeas.aestronglyMeasurable ?_⟩
    filter_upwards [h.1] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact integral_pi_tilted_le_exp_mul_of_abs_sub_le (hZ ω) (hm ω) (hDiff ω)
      (fun _ => abs_nonneg _) hω.abs
  have hZ₁ (ω : Ω) : Integrable (fun a => Real.exp (E₁ ω a)) μ := by
    have hm : Measurable fun a => Real.exp (E₁ ω a - E₀ ω a) :=
      Real.measurable_exp.comp ((hE₁.sub hE₀).comp (measurable_const.prodMk measurable_id))
    refine ((hZ₀ ω).bdd_mul (c := Real.exp C) hm.aestronglyMeasurable ?_).congr ?_
    · exact ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (le_of_abs_le (hC ω a))
    · exact ae_of_all _ fun a => by
        simp only [← Real.exp_add, sub_add_cancel]
  exact ⟨transfer hE₀ hE₁ hZ₀ hC, transfer hE₁ hE₀ hZ₁ fun ω a => by
    rw [abs_sub_comm]
    exact hC ω a⟩

/-- **Comparison of disorder-averaged replica Gibbs averages, integrable-partition form.** For
jointly measurable random energies `E₀, E₁` with `|E₁ - E₀| ≤ C`, such that `exp (E₀ ω)` is
`μ`-integrable for every environment `ω`, and a jointly measurable observable `0 ≤ G ≤ M` (which
may depend on the environment), the average over a finite measure `P` of the `ι`-replica Gibbs
average under `E₁` is at most `exp (2 |ι| C)` times that under `E₀`. No upper bound on `E₀` is
needed. When the base law of a cavity is itself a tilt, `(μ.tilted a).tilted b = μ.tilted (a + b)`
absorbs it into the energy and this form applies. -/
theorem integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le_of_integrable_exp [NeZero μ]
    {E₀ E₁ : Ω → α → ℝ}
    (hE₀ : Measurable fun p : Ω × α => E₀ p.1 p.2) (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2)
    (hZ₀ : ∀ ω, Integrable (fun a => Real.exp (E₀ ω a)) μ) {C : ℝ}
    (hC : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ C) {P : Measure Ω} [IsFiniteMeasure P]
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2)
    {M : ℝ} (hG0 : ∀ ω σ, 0 ≤ G ω σ) (hGb : ∀ ω σ, G ω σ ≤ M) :
    ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E₁ ω)) ∂P ≤
      Real.exp (2 * Fintype.card ι * C) *
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E₀ ω)) ∂P := by
  have hM : ∀ ω σ, |G ω σ| ≤ M := fun ω σ => by
    rw [abs_of_nonneg (hG0 ω σ)]; exact hGb ω σ
  have i₀ := integrable_integral_pi_tilted (μ := μ) (ι := ι) hE₀ (P := P) hG hM
  have i₁ := integrable_integral_pi_tilted (μ := μ) (ι := ι) hE₁ (P := P) hG hM
  rw [← integral_const_mul]
  refine integral_mono i₁ (i₀.const_mul _) fun ω => ?_
  have hm : Measurable fun a => E₁ ω a - E₀ ω a :=
    ((hE₁.comp (measurable_const.prodMk measurable_id)).sub
      (hE₀.comp (measurable_const.prodMk measurable_id)))
  have : IsProbabilityMeasure (μ.tilted (E₀ ω)) := isProbabilityMeasure_tilted (hZ₀ ω)
  exact integral_pi_tilted_le_exp_mul_of_abs_sub_le (hZ₀ ω) hm (hC ω) (hG0 ω)
    (Integrable.of_bound (C := M)
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun σ => by simpa using hM ω σ))

/-- **Comparison of disorder-averaged replica Gibbs averages.** For jointly measurable random
energies `E₀, E₁` on a probability space of environments, bounded above and with
`|E₁ - E₀| ≤ C`, and a jointly measurable observable `0 ≤ G ≤ M` (which may depend on the
environment), the disorder average of the `ι`-replica Gibbs average under `E₁` is at most
`exp (2 |ι| C)` times that under `E₀`. See
`integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le_of_integrable_exp`, which needs only
integrability of `exp (E₀ ω)`. -/
theorem integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le [NeZero μ] {E₀ E₁ : Ω → α → ℝ}
    (hE₀ : Measurable fun p : Ω × α => E₀ p.1 p.2) (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2)
    {B : Ω → ℝ} (hB₀ : ∀ ω a, E₀ ω a ≤ B ω) {C : ℝ}
    (hC : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ C) {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → (ι → α) → ℝ} (hG : Measurable fun p : Ω × (ι → α) => G p.1 p.2)
    {M : ℝ} (hG0 : ∀ ω σ, 0 ≤ G ω σ) (hGb : ∀ ω σ, G ω σ ≤ M) :
    ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E₁ ω)) ∂P ≤
      Real.exp (2 * Fintype.card ι * C) *
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E₀ ω)) ∂P :=
  integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le_of_integrable_exp hE₀ hE₁
    (fun ω => integrable_exp_of_ae_le (C := B ω)
      (hE₀.comp (measurable_const.prodMk measurable_id)).aemeasurable (ae_of_all _ (hB₀ ω)))
    hC hG hG0 hGb

end Environment

end MeasureTheory
