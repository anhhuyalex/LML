/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.ConditionalProbability
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Replicas of a Gibbs measure on a subset of the configurations

The Gibbs measure of an energy `H` on a finite set `S`, conditioned on a subset, is the Gibbs
measure of the restriction of `H` to this subset. So the averages of a bounded observable of
finitely many replicas change by at most a constant times the Gibbs weight of the other
configurations. In the application the configurations with an atypical overlap are removed.

## Main results

* `MeasureTheory.Measure.pi_cond_eq_cond_pi`: independent samples of a conditional law are the
  independent samples of the law, conditioned on the event that all of them are in the set.
* `MeasureTheory.norm_integral_pi_cond_sub_le`: for a function with `‖F‖ ≤ K`, conditioning each of
  `n` independent samples on `A` changes the integral by at most `2 n K μ(Aᶜ)`.
* `MeasureTheory.map_count_tilted_comp_eq_cond`: for an injective map `e`, the image of the Gibbs
  measure of `H ∘ e` is the Gibbs measure of `H`, conditioned on the range of `e`.
* `MeasureTheory.norm_integral_pi_count_tilted_comp_sub_le`: the bound for replicas of a Gibbs
  measure.
* `MeasureTheory.abs_integral_integral_pi_count_tilted_comp_sub_le`: its mean over a random energy.
-/

@[expose] public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {R α E : Type*} [Fintype R] [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Independent samples of a conditional law.** The product of the conditional laws `μ[|A]` is the
product of the laws `μ`, conditioned on the event that every coordinate is in `A`. -/
theorem Measure.pi_cond_eq_cond_pi (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    Measure.pi (fun _ : R => μ[|A]) = (Measure.pi fun _ : R => μ)[|Set.univ.pi fun _ => A] := by
  rcases isEmpty_or_nonempty R with hR | hR
  · have h : Set.univ.pi (fun _ : R => A) = Set.univ := Set.eq_univ_of_forall fun _ i => hR.elim i
    rw [h, Measure.pi_of_empty, Measure.pi_of_empty, cond_univ]
  rcases eq_or_ne (μ A) 0 with h | h
  · have h0 : Measure.pi (fun _ : R => (0 : Measure α)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.pi_univ, Measure.pi_pi]
      simp
    rw [cond_eq_zero_of_meas_eq_zero h, cond_eq_zero_of_meas_eq_zero, h0]
    simp [Measure.pi_pi, h]
  · conv_rhs => rw [ProbabilityTheory.cond]
    rw [Measure.restrict_pi_pi,
      Measure.pi_restrict_eq_pow_smul_pi_cond μ A (measure_ne_top μ A), smul_smul]
    simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.inv_mul_cancel (pow_ne_zero _ h) (ENNReal.pow_ne_top (measure_ne_top μ A)),
      one_smul]

/-- **Conditioning changes the integral of a bounded function by the weight of the complement.**
For a measurable function with `‖f‖ ≤ K`, the integrals for `μ[|A]` and for `μ` differ by at most
`2 K (1 - μ A)`. If `μ A = 0`, the conditional law is zero and the bound still holds. -/
theorem norm_integral_cond_sub_le (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) {f : α → E}
    (hfm : AEStronglyMeasurable f μ) {K : ℝ} (hf : ∀ x, ‖f x‖ ≤ K) :
    ‖∫ x, f x ∂μ[|A] - ∫ x, f x ∂μ‖ ≤ 2 * K * (1 - μ.real A) := by
  rcases eq_or_ne (μ A) 0 with h | h
  · have h1 : ‖∫ x, f x ∂μ‖ ≤ K := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hf)
    simp only [cond_eq_zero_of_meas_eq_zero h, integral_zero_measure, zero_sub, norm_neg,
      measureReal_def, h, ENNReal.toReal_zero, sub_zero, mul_one]
    linarith [(norm_nonneg _).trans h1]
  · refine (norm_integral_sub_integral_le_mul_tvDist (hfm.mono_ac cond_absolutelyContinuous)
      hfm (ae_of_all _ hf) (ae_of_all _ hf)).trans_eq ?_
    rw [Measure.tvDist_cond_self μ h]
    ring

/-- **Conditioning finitely many independent samples.** For a measurable function with `‖F‖ ≤ K`,
conditioning each of `n` independent samples on the measurable set `A` changes the integral by at
most `2 n K μ(Aᶜ)`. If `μ A = 0`, the conditional law is zero and the bound still holds. -/
theorem norm_integral_pi_cond_sub_le (μ : Measure α) [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {F : (R → α) → E}
    (hFm : AEStronglyMeasurable F (Measure.pi fun _ : R => μ)) {K : ℝ} (hF : ∀ x, ‖F x‖ ≤ K) :
    ‖∫ x, F x ∂(Measure.pi fun _ : R => μ[|A]) - ∫ x, F x ∂(Measure.pi fun _ : R => μ)‖ ≤
      2 * K * (Fintype.card R * μ.real Aᶜ) := by
  have hK : 0 ≤ K := by
    obtain ⟨x⟩ := (Measure.pi fun _ : R => μ).nonempty_of_neZero
    exact (norm_nonneg _).trans (hF x)
  rw [Measure.pi_cond_eq_cond_pi]
  refine (norm_integral_cond_sub_le _ _ hFm hF).trans ?_
  have h := one_add_mul_le_pow (a := μ.real A - 1)
    (by linarith [measureReal_nonneg (μ := μ) (s := A)]) (Fintype.card R)
  have hpow : (Measure.pi fun _ : R => μ).real (Set.univ.pi fun _ => A) =
      μ.real A ^ Fintype.card R := by
    simp only [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      ENNReal.toReal_pow]
  rw [hpow, probReal_compl_eq_one_sub hA]
  rw [add_sub_cancel] at h
  gcongr
  linarith

variable {S T : Type*} [Finite S] [Finite T] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- **The Gibbs measure on a subset is a conditional Gibbs measure.** For an injective map `e`, the
image of the Gibbs measure of `H ∘ e` is the Gibbs measure of `H`, conditioned on the range. -/
theorem map_count_tilted_comp_eq_cond (H : S → ℝ) {e : T → S} (he : Function.Injective e) :
    (Measure.count.tilted (H ∘ e)).map e = (Measure.count.tilted H)[|Set.range e] := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite T
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [Measure.eq_zero_of_isEmpty (Measure.count.tilted (H ∘ e)), Set.range_eq_empty,
      cond_empty]
  have : Nonempty S := hT.map e
  have hem : Measurable e := measurable_of_finite e
  have h1 : IsProbabilityMeasure (Measure.count.tilted (H ∘ e)) :=
    isProbabilityMeasure_tilted .of_finite
  have h2 : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  refine Measure.ext_of_singleton fun s => (measureReal_eq_measureReal_iff).1 ?_
  rw [map_measureReal_apply hem (measurableSet_singleton s)]
  by_cases hs : s ∈ Set.range e
  · rw [cond_real_of_subset (Set.singleton_subset_iff.2 hs)]
    obtain ⟨t, rfl⟩ := hs
    have hr : (Measure.count.tilted H).real (Set.range e) =
        (∑ t, Real.exp (H (e t))) / ∑ s, Real.exp (H s) := by
      have h := real_count_tilted_finset H (Finset.univ.map ⟨e, he⟩)
      simpa only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Finset.sum_map,
        Function.Embedding.coeFn_mk] using h
    have hZ : ∑ s, Real.exp (H s) ≠ 0 :=
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
    have ht : e ⁻¹' {e t} = {t} := by rw [← Set.image_singleton, he.preimage_image]
    simp only [ht, hr, real_count_tilted_singleton, div_div_div_cancel_right₀ hZ,
      Function.comp_apply]
  · rw [cond_real_apply (Set.toFinite _).measurableSet.nullMeasurableSet]
    simp only [Set.preimage_singleton_eq_empty.2 hs, Set.inter_singleton_eq_empty.2 hs,
      measureReal_empty, zero_div]

/-- **Replicas of a Gibbs measure on a subset of the configurations.** For an injective map `e` and
an observable `‖F‖ ≤ K` of `n` replicas, the average for the energy `H` and the average for the
energy `H ∘ e` differ by at most `2 n K` times the Gibbs weight of the configurations outside the
range of `e`. -/
theorem norm_integral_pi_count_tilted_comp_sub_le (H : S → ℝ) [Nonempty S] {e : T → S}
    (he : Function.Injective e) {F : (R → S) → E} {K : ℝ} (hF : ∀ σ, ‖F σ‖ ≤ K) :
    ‖∫ σ : R → T, F (e ∘ σ) ∂(Measure.pi fun _ => Measure.count.tilted (H ∘ e)) -
        ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted H)‖ ≤
      2 * K * (Fintype.card R * (Measure.count.tilted H).real (Set.range e)ᶜ) := by
  have h2 : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have hem : Measurable e := measurable_of_finite e
  have h := norm_integral_pi_cond_sub_le (Measure.count.tilted H)
    (Set.toFinite (Set.range e)).measurableSet
    (StronglyMeasurable.of_discrete (f := F)).aestronglyMeasurable hF
  rw [← map_count_tilted_comp_eq_cond H he, ← Measure.pi_map_pi fun _ => hem.aemeasurable,
    integral_map (measurable_of_finite _).aemeasurable
      (StronglyMeasurable.of_discrete (f := F)).aestronglyMeasurable] at h
  exact h

/-- The Gibbs weight of a set is integrable in the disorder. -/
theorem integrable_real_count_tilted [Nonempty S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H : Ω → S → ℝ} (hH : ∀ s, AEMeasurable (fun z => H z s) P) (A : Set S) :
    Integrable (fun z => (Measure.count.tilted (H z)).real A) P := by
  cases nonempty_fintype S
  simpa only [← real_count_tilted_finset, Set.Finite.coe_toFinset] using
    integrable_gibbs_mass H hH A.toFinite.toFinset

/-- **Replicas of a random Gibbs measure on a subset of the configurations.** This is the mean of
`norm_integral_pi_count_tilted_comp_sub_le` over the disorder: the error is `2 n K` times the mean
Gibbs weight of the configurations outside the range of `e`. -/
theorem abs_integral_integral_pi_count_tilted_comp_sub_le [Nonempty S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → S → ℝ}
    (hH : ∀ s, AEMeasurable (fun z => H z s) P) {e : T → S} (he : Function.Injective e)
    {F : (R → S) → ℝ} {K : ℝ} (hF : ∀ σ, |F σ| ≤ K) :
    |∫ z, ∫ σ : R → T, F (e ∘ σ) ∂(Measure.pi fun _ => Measure.count.tilted (H z ∘ e)) ∂P -
        ∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted (H z)) ∂P| ≤
      2 * K * (Fintype.card R *
        ∫ z, (Measure.count.tilted (H z)).real (Set.range e)ᶜ ∂P) := by
  refine (norm_integral_sub_integral_le_of_norm_sub_le
    (integrable_integral_pi_count_tilted_det (fun t => hH (e t)) fun σ => F (e ∘ σ))
    (integrable_integral_pi_count_tilted_det hH F)
    (((integrable_real_count_tilted hH _).const_mul _).const_mul _)
    (ae_of_all _ fun z => norm_integral_pi_count_tilted_comp_sub_le (H z) he hF)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul]

end MeasureTheory
