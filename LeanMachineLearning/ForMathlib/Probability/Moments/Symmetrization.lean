/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConvexIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
public import TauCeti.Statistics.Learning.Rademacher.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Symmetrization of the supremum of an empirical process

Let `z i`, `i : ι`, be finitely many independent samples with laws `μ i`, and let
`f t i : Z → ℝ`, `t : T`, be a countable family of measurable functions with `|f t i| ≤ F i` for
integrable envelopes `F i`; the functions may depend on the coordinate `i`. For convex increasing
`Φ`,

`𝔼 Φ(⨆ t, ∑ i, (f t i (z i) - 𝔼 f t i (z i))) ≤ 𝔼 Φ(2 ⨆ t, ∑ i, σ i f t i (z i))`,

where `σ` are independent uniform signs, independent of `z`. The normalized average is the case
`f t i / card ι`. The only further assumption is that the right-hand side is finite.

Tau Ceti's `ConvexOn.symmetrization_inequality` is the inequality for a single sum, without a
supremum.

## Main results

* `ProbabilityTheory.integrable_iSup_sum_labelSign_mul`: the supremum of the signed sums is
  integrable.
* `ProbabilityTheory.integrable_comp_iSup_sum_sub_integral`: the left-hand side is integrable.
* `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le`: symmetrization.
* `ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_two_mul`: symmetrization of the
  largest absolute deviation.
* `ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_two_mul_average`: the same with the
  average over the signs inside the integral.
* `ProbabilityTheory.lintegral_iSup_abs_sum_sub_integral_le_two_mul`: the same for lower
  integrals and a class of functions bounded by `1`.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Lemma 6.3.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.4 and the
  proof of Corollary 7.7.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] {f : T → ι → Z → ℝ} {F : ι → Z → ℝ}

/-- A convex function of a sum is at most the average of its values at twice the terms. -/
private lemma _root_.ConvexOn.map_add_le_map_two_mul_div_add {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) (a b : ℝ) : Φ (a + b) ≤ Φ (2 * a) / 2 + Φ (2 * b) / 2 := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := hΦ.2 (Set.mem_univ (2 * a)) (Set.mem_univ (2 * b)) h2 h2 (add_halves 1)
  simp only [smul_eq_mul] at h
  rw [show a + b = 1 / 2 * (2 * a) + 1 / 2 * (2 * b) by ring]
  exact h.trans_eq (by ring)

/-- The sum of the differences between two samples, bounded by the envelopes. -/
private lemma abs_sum_sub_le {z w : ι → Z} (hz : ∀ i t, |f t i (z i)| ≤ F i (z i))
    (hw : ∀ i t, |f t i (w i)| ≤ F i (w i)) (t : T) :
    |∑ i, (f t i (z i) - f t i (w i))| ≤ (∑ i, F i (z i)) + ∑ i, F i (w i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.univ.abs_sum_le_sum_of_abs_le fun i _ =>
    (abs_sub _ _).trans (add_le_add (hz i t) (hw i t))

/-- A sum with signs, bounded by the envelopes. -/
private lemma abs_sum_labelSign_mul_le {z : ι → Z} (hz : ∀ i t, |f t i (z i)| ≤ F i (z i))
    (σ : ι → Bool) (t : T) : |∑ i, labelSign (σ i) * f t i (z i)| ≤ ∑ i, F i (z i) :=
  Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => by
    rw [abs_mul, abs_labelSign, one_mul]; exact hz i t

/-- Changing the signs of all the `σ i` permutes the choices of signs. -/
private lemma sum_comp_not [DecidableEq ι] (F : (ι → Bool) → ℝ) :
    ∑ σ : ι → Bool, F (fun i => !σ i) = ∑ σ : ι → Bool, F σ :=
  Equiv.sum_comp
    (Equiv.piCongrRight fun _ : ι => Function.Involutive.toPerm _ Bool.involutive_not) F

/-- After exchanging the two samples where `σ` is `false`, the supremum of the differences is at
most the sum of the suprema of the signed sums for `σ` and for `-σ`. -/
private lemma iSup_swapCoords_sub_le [Nonempty T] {p : (ι → Z) × (ι → Z)}
    (h1 : ∀ i t, |f t i (p.1 i)| ≤ F i (p.1 i)) (h2 : ∀ i t, |f t i (p.2 i)| ≤ F i (p.2 i))
    (σ : ι → Bool) :
    (⨆ t, ∑ i, (f t i ((swapCoords σ p).1 i) - f t i ((swapCoords σ p).2 i))) ≤
      (⨆ t, ∑ i, labelSign (σ i) * f t i (p.1 i)) +
        ⨆ t, ∑ i, labelSign (!σ i) * f t i (p.2 i) := by
  refine ciSup_le fun t => ?_
  have h3 := le_ciSup (bddAbove_range_of_abs_le (abs_sum_labelSign_mul_le h1 σ)) t
  have h4 := le_ciSup (bddAbove_range_of_abs_le (abs_sum_labelSign_mul_le h2 fun i => !σ i)) t
  refine le_of_eq_of_le ?_ (add_le_add h3 h4)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (σ i) with h | h <;>
    simp [h, labelSign_true, labelSign_false] <;> ring

variable [MeasurableSpace Z] (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]

private lemma integrable_sum_envelope (hF : ∀ i, Integrable (F i) (μ i)) :
    Integrable (fun z : ι → Z => ∑ i, F i (z i)) (Measure.pi μ) :=
  integrable_finsetSum _ fun i _ => integrable_comp_eval (hF i)

variable [Countable T]

/-- The supremum of the signed sums of a class with integrable envelopes is integrable. -/
theorem integrable_iSup_sum_labelSign_mul (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (σ : ι → Bool) :
    Integrable (fun z : ι → Z => ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) (Measure.pi μ) :=
  integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop))
    (integrable_sum_envelope μ hF)
    ((Measure.ae_pi_of_ae hf).mono fun _ hz t => abs_sum_labelSign_mul_le hz σ t)

/-- The supremum of the differences between two independent samples is integrable. -/
private lemma integrable_iSup_ghost (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    Integrable (fun p : (ι → Z) × (ι → Z) => ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  have h := Measure.ae_pi_of_ae hf
  refine integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop))
    (((integrable_sum_envelope μ hF).comp_fst _).add ((integrable_sum_envelope μ hF).comp_snd _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p h1 h2 t
  exact abs_sum_sub_le h1 h2 t

variable [Nonempty T]

/-- **The ghost sample inequality after random signs.** For each choice of signs `σ` and each
convex increasing `Φ`, `Φ` of the supremum of the differences between two independent samples is
integrable, and its mean is at most the average of the means of `Φ` of twice the suprema of the
signed sums for `σ` and for `-σ`. -/
private lemma integral_comp_iSup_ghost_le (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : ∀ σ : ι → Bool, Integrable
      (fun z => Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i))) (Measure.pi μ))
    (σ : ι → Bool) :
    Integrable (fun p : (ι → Z) × (ι → Z) => Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i))))
        ((Measure.pi μ).prod (Measure.pi μ)) ∧
      ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i))) ∂(Measure.pi μ).prod (Measure.pi μ) ≤
        (∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ) / 2 +
          (∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (!σ i) * f t i (z i)) ∂Measure.pi μ) / 2 := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  set S : (ι → Bool) → (ι → Z) → ℝ :=
    fun τ z => ⨆ t, ∑ i, labelSign (τ i) * f t i (z i) with hS
  set g : (ι → Z) × (ι → Z) → ℝ :=
    fun p => ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) with hg
  have hswap := measurePreserving_swapCoordsEquiv μ σ
  have h1 := ((hΦi σ).div_const 2).comp_fst (Measure.pi μ)
  have h2 := ((hΦi fun i => !σ i).div_const 2).comp_snd (Measure.pi μ)
  have h := Measure.ae_pi_of_ae hf
  have hle : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ), Φ (g (swapCoordsEquiv σ p)) ≤
      Φ (2 * S σ p.1) / 2 + Φ (2 * S (fun i => !σ i) p.2) / 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2
    rw [coe_swapCoordsEquiv]
    exact (hΦm (iSup_swapCoords_sub_le hp1 hp2 σ)).trans (hΦc.map_add_le_map_two_mul_div_add _ _)
  have hswapint : Integrable (fun p => Φ (g (swapCoordsEquiv σ p)))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    hΦc.integrable_comp_of_le hΦ
      (hswap.integrable_comp_of_integrable (integrable_iSup_ghost μ hfm hF hf)) (h1.add h2) hle
  have hint : Integrable (fun p => Φ (g p)) ((Measure.pi μ).prod (Measure.pi μ)) :=
    (hswap.integrable_comp_emb (swapCoordsEquiv σ).measurableEmbedding).1 hswapint
  refine ⟨hint, ?_⟩
  calc ∫ p, Φ (g p) ∂(Measure.pi μ).prod (Measure.pi μ)
      = ∫ p, Φ (g (swapCoordsEquiv σ p)) ∂(Measure.pi μ).prod (Measure.pi μ) :=
        (hswap.integral_comp' fun p => Φ (g p)).symm
    _ ≤ ∫ p, (Φ (2 * S σ p.1) / 2 + Φ (2 * S (fun i => !σ i) p.2) / 2)
          ∂(Measure.pi μ).prod (Measure.pi μ) := integral_mono_ae hswapint (h1.add h2) hle
    _ = _ := by
        rw [integral_add h1 h2, integral_fun_fst fun z => Φ (2 * S σ z) / 2,
          integral_fun_snd fun z => Φ (2 * S (fun i => !σ i) z) / 2]
        simp [hS, integral_div]

/-- **The supremum of the centered sums is bounded by the expectation over a ghost sample.** -/
private lemma iSup_sum_sub_integral_le_integral_ghost (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {z : ι → Z} (hz : ∀ i t, |f t i (z i)| ≤ F i (z i)) :
    (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ≤
      ∫ w, (⨆ t, ∑ i, (f t i (z i) - f t i (w i))) ∂Measure.pi μ := by
  have h := Measure.ae_pi_of_ae hf
  have hint (t : T) (i : ι) : Integrable (fun w : ι → Z => f t i (w i)) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := f t i) <|
      (hF i).mono' (hfm t i).aestronglyMeasurable
      ((hf i).mono fun _ hx => (Real.norm_eq_abs _).le.trans (hx t))
  have hsup : Integrable (fun w : ι → Z => ⨆ t, ∑ i, (f t i (z i) - f t i (w i)))
      (Measure.pi μ) :=
    integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop))
      ((integrable_const _).add (integrable_sum_envelope μ hF))
      (h.mono fun _ hw t => abs_sum_sub_le hz hw t)
  refine ciSup_le fun t => ?_
  have hsub (i : ι) : Integrable (fun w : ι → Z => f t i (z i) - f t i (w i)) (Measure.pi μ) :=
    (integrable_const _).sub (hint t i)
  have heq : ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i) =
      ∫ w, ∑ i, (f t i (z i) - f t i (w i)) ∂Measure.pi μ := by
    rw [integral_finsetSum _ fun i _ => hsub i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_const _) (hint t i),
      integral_comp_eval (μ := μ) (hfm t i).aestronglyMeasurable]
    simp
  rw [heq]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => hsub i) hsup ?_
  filter_upwards [h] with w hw
  exact le_ciSup (bddAbove_range_of_abs_le (abs_sum_sub_le hz hw)) t

/-- `Φ` of the supremum of the centered sums is integrable, and its mean is at most the mean of
`Φ` of the supremum of the differences with an independent ghost sample. -/
private lemma integral_comp_iSup_sum_sub_integral_le_ghost (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hD : Integrable (fun p : (ι → Z) × (ι → Z) =>
      Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))) ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun z => Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i))) (Measure.pi μ) ∧
      ∫ z, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
        ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))
          ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  have h := Measure.ae_pi_of_ae hf
  have hX : Integrable (fun z : ι → Z => ⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i))
      (Measure.pi μ) := by
    refine integrable_iSup_of_abs_le
      (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop))
      ((integrable_sum_envelope μ hF).add (integrable_const (∑ i, ∫ x, F i x ∂μ i))) ?_
    filter_upwards [h] with z hz t
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => (abs_sub _ _).trans
      (add_le_add (hz i t) (norm_integral_le_of_norm_le (f := f t i) (hF i)
        ((hf i).mono fun _ hx => (Real.norm_eq_abs _).le.trans (hx t))))
  have hle : ∀ᵐ z ∂Measure.pi μ, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ≤
      ∫ w, Φ (⨆ t, ∑ i, (f t i (z i) - f t i (w i))) ∂Measure.pi μ := by
    filter_upwards [h, hD.prod_right_ae] with z hz hzD
    have hsup : Integrable (fun w : ι → Z => ⨆ t, ∑ i, (f t i (z i) - f t i (w i)))
        (Measure.pi μ) :=
      integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop))
        ((integrable_const _).add (integrable_sum_envelope μ hF))
        (h.mono fun _ hw t => abs_sum_sub_le hz hw t)
    exact (hΦm (iSup_sum_sub_integral_le_integral_ghost μ hfm hF hf hz)).trans
      (hΦc.map_integral_le hΦ.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
        hsup hzD)
  have hXΦ := hΦc.integrable_comp_of_le hΦ hX hD.integral_prod_left hle
  refine ⟨hXΦ, ?_⟩
  rw [integral_prod _ hD]
  exact integral_mono_ae hXΦ hD.integral_prod_left hle

/-- `Φ` of the supremum of the centered sums is integrable as soon as `Φ` of twice the suprema of
the signed sums is. -/
theorem integrable_comp_iSup_sum_sub_integral (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : ∀ σ : ι → Bool, Integrable
      (fun z => Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i))) (Measure.pi μ)) :
    Integrable (fun z => Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i))) (Measure.pi μ) := by
  exact (integral_comp_iSup_sum_sub_integral_le_ghost μ hfm hF hf hΦc hΦm
    (integral_comp_iSup_ghost_le μ hfm hF hf hΦc hΦm hΦi fun _ => true).1).1

/-- **Symmetrization** for a convex increasing function `Φ`: for a countable family with
integrable envelopes and independent samples, the mean of `Φ` of the supremum of the centered sums
is at most the mean of `Φ` of twice the supremum of the sums with independent uniform signs. -/
theorem integral_comp_iSup_sum_sub_integral_le [DecidableEq ι] (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : ∀ σ : ι → Bool, Integrable
      (fun z => Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i))) (Measure.pi μ)) :
    ∫ z, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ := by
  have hghost := integral_comp_iSup_ghost_le μ hfm hF hf hΦc hΦm hΦi
  have h1 := (integral_comp_iSup_sum_sub_integral_le_ghost μ hfm hF hf hΦc hΦm
    (hghost fun _ => true).1).2
  set A : (ι → Bool) → ℝ :=
    fun σ => ∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ with hA
  set D : ℝ := ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))
    ∂(Measure.pi μ).prod (Measure.pi μ) with hD
  have h2 : ∑ _σ : ι → Bool, D ≤ ∑ σ : ι → Bool, (A σ / 2 + A (fun i => !σ i) / 2) :=
    Finset.sum_le_sum fun σ _ => (hghost σ).2
  have hsum : ∑ σ : ι → Bool, (A σ / 2 + A (fun i => !σ i) / 2) = ∑ σ, A σ := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [sum_comp_not A, add_halves]
  have hconst : ∑ _σ : ι → Bool, D = 2 ^ Fintype.card ι * D := by simp
  rw [hsum, hconst] at h2
  rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

section AbsoluteValue

open Finset
open scoped ENNReal

/-- **Desymmetrization**: for a countable family of centered functions with integrable envelopes and
independent samples, the mean of the supremum of the sums with fixed signs `σ` is at most the mean
of the supremum of the sums plus the mean of the supremum of the negated sums. -/
theorem integral_iSup_sum_labelSign_mul_le (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) (σ : ι → Bool) :
    ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ ≤
      ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ + ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ := by
  have hgm (t : T) (i : ι) : Measurable fun x => labelSign (σ i) * f t i x :=
    (hfm t i).const_mul _
  have hg (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |labelSign (σ i) * f t i x| ≤ F i x :=
    (hf i).mono fun x hx t => by rw [abs_mul, abs_labelSign, one_mul]; exact hx t
  have h1 := integral_comp_iSup_ghost_le μ hgm hF hg (Φ := id) (convexOn_id convex_univ)
    monotone_id (fun τ => (integrable_iSup_sum_labelSign_mul μ hgm hF hg τ).const_mul 2) σ
  have h2 := integral_comp_iSup_sum_sub_integral_le_ghost μ hgm hF hg (convexOn_id convex_univ)
    monotone_id h1.1
  have hsq (b : Bool) (u : ℝ) : labelSign b * (labelSign b * u) = u := by
    cases b <;> simp
  have hneg (b : Bool) (u : ℝ) : labelSign (!b) * (labelSign b * u) = -u := by
    cases b <;> simp
  have h := h2.2.trans h1.2
  simp only [id_eq, integral_const_mul, h0, mul_zero, sub_zero, hsq, hneg] at h
  linarith

variable {X : Type*} {f : T → X → ℝ}

omit [Countable T] in
/-- The largest absolute value of a countable family is the supremum over both signs. -/
theorem iSup_labelSign_mul_eq_iSup_abs {S : T → ℝ}
    (hS : BddAbove (Set.range fun t => |S t|)) :
    ⨆ p : T × Bool, labelSign p.2 * S p.1 = ⨆ t, |S t| := by
  have hle (p : T × Bool) : labelSign p.2 * S p.1 ≤ |S p.1| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_labelSign, one_mul])
  have hbdd : BddAbove (Set.range fun p : T × Bool => labelSign p.2 * S p.1) := by
    obtain ⟨B, hB⟩ := hS
    exact ⟨B, Set.forall_mem_range.2 fun p => (hle p).trans (hB ⟨p.1, rfl⟩)⟩
  refine le_antisymm (ciSup_le fun p => (hle p).trans (le_ciSup hS p.1)) (ciSup_le fun t => ?_)
  rcases abs_cases (S t) with ⟨h, -⟩ | ⟨h, -⟩
  · exact le_trans (by simp [h, labelSign_true]) (le_ciSup hbdd (t, true))
  exact le_trans (by simp [h, labelSign_false]) (le_ciSup hbdd (t, false))

/-- Twice the average over the signs of the integrals, as a lower integral of the average. -/
private lemma ofReal_average_two_mul_integral [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {h : (ι → Bool) → Ω → ℝ} (hi : ∀ σ, Integrable (h σ) P)
    (h0 : ∀ σ ω, 0 ≤ h σ ω) :
    ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ, 2 * ∫ ω, h σ ω ∂P) =
      2 * ∫⁻ ω, ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ * ∑ σ, ENNReal.ofReal (h σ ω) ∂P := by
  have hsum : Integrable (fun ω => ∑ σ, h σ ω) P := integrable_finsetSum _ fun σ _ => hi σ
  have h2 : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ, 2 * ∫ ω, h σ ω ∂P =
      2 * ∫ ω, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ, h σ ω ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hi σ, ← mul_sum]
    ring
  rw [h2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal (hsum.const_mul _)
      (ae_of_all _ fun ω => mul_nonneg (by positivity) (sum_nonneg fun σ _ => h0 σ ω))]
  refine congrArg _ (lintegral_congr fun ω => ?_)
  have h2n : ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι)⁻¹ =
      ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_mul (by positivity), h2n,
    ENNReal.ofReal_sum_of_nonneg fun σ _ => h0 σ ω]

/-- **Symmetrization of the largest absolute deviation** of a countable family with integrable
envelopes: `𝔼 ⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i (z i))| ≤ 2 𝔼 ⨆ t, |∑ i, σ i f t i (z i)|`. -/
theorem integral_iSup_abs_sum_sub_integral_le_two_mul [DecidableEq ι] {f : T → ι → Z → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    ∫ z, ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| ∂Measure.pi μ ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        2 * ∫ z, ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)| ∂Measure.pi μ := by
  set g : T × Bool → ι → Z → ℝ := fun p i x => labelSign p.2 * f p.1 i x with hg
  have hgm (p : T × Bool) (i : ι) : Measurable (g p i) := measurable_const.mul (hfm p.1 i)
  have hgF (i : ι) : ∀ᵐ x ∂μ i, ∀ p, |g p i x| ≤ F i x :=
    (hf i).mono fun x hx p => by simpa [hg, abs_mul] using hx p.1
  have hsym := integral_comp_iSup_sum_sub_integral_le μ hgm hF hgF (Φ := fun x => x)
    (convexOn_id convex_univ) monotone_id fun σ =>
      (integrable_iSup_sum_labelSign_mul μ hgm hF hgF σ).const_mul 2
  have hall := Measure.ae_pi_of_ae hf
  have hmean (t : T) (i : ι) : |∫ x, f t i x ∂μ i| ≤ ∫ x, F i x ∂μ i :=
    (Real.norm_eq_abs _).symm.trans_le <| norm_integral_le_of_norm_le (hF i) <|
      (hf i).mono fun x hx => (Real.norm_eq_abs _).trans_le (hx t)
  have hL : ∀ᵐ z ∂Measure.pi μ, ⨆ p, ∑ i, (g p i (z i) - ∫ x, g p i x ∂μ i) =
      ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| := hall.mono fun z hz => by
    rw [← iSup_labelSign_mul_eq_iSup_abs ⟨∑ i, (F i (z i) + ∫ x, F i x ∂μ i),
      Set.forall_mem_range.2 fun t => abs_sum_le_sum_of_abs_le _ fun i _ =>
        (abs_sub _ _).trans (add_le_add (hz i t) (hmean t i))⟩]
    exact iSup_congr fun p => by simp only [hg, integral_const_mul, ← mul_sub, ← mul_sum]
  have hR (σ : ι → Bool) : ∀ᵐ z ∂Measure.pi μ, ⨆ p, ∑ i, labelSign (σ i) * g p i (z i) =
      ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)| := hall.mono fun z hz => by
    rw [← iSup_labelSign_mul_eq_iSup_abs ⟨∑ i, F i (z i), Set.forall_mem_range.2
      (abs_sum_labelSign_mul_le hz σ)⟩]
    exact iSup_congr fun p => by
      simp only [hg, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [integral_const_mul] at hsym
  rw [integral_congr_ae hL] at hsym
  simpa only [integral_congr_ae (hR _)] using hsym

omit [Nonempty T] in
/-- The largest absolute value of the signed sums of a class with integrable envelopes is
integrable.
-/
theorem integrable_iSup_abs_sum_labelSign_mul {f : T → ι → Z → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (σ : ι → Bool) :
    Integrable (fun z : ι → Z ↦ ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|) (Measure.pi μ) :=
  integrable_iSup_abs_sum (F := fun i z ↦ F i (z i))
    (fun t i _ ↦ (((hfm t i).comp (measurable_pi_apply i)).const_mul _).aemeasurable)
    (fun i _ ↦ integrable_comp_eval (hF i)) fun i _ ↦ (Measure.ae_pi_of_ae hf).mono fun z hz t ↦ by
      simpa only [abs_mul, abs_labelSign, one_mul] using hz i t

omit [Nonempty T] in
/-- The average of the largest absolute value of the signed sums is an integrable function of the
sample. -/
theorem integrable_average_iSup_abs_sum_labelSign_mul [DecidableEq ι] {f : T → ι → Z → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    Integrable (fun z : ι → Z ↦ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|) (Measure.pi μ) := by
  exact (integrable_finsetSum _ fun σ _ ↦
    integrable_iSup_abs_sum_labelSign_mul μ hfm hF hf σ).const_mul _

/-- **Symmetrization of the largest absolute deviation**, with the average over the signs inside the
integral: it is at most twice the mean of the average of `⨆ t, |∑ i, σ i f t i (z i)|`. -/
theorem integral_iSup_abs_sum_sub_integral_le_two_mul_average [DecidableEq ι] {f : T → ι → Z → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    ∫ z, ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| ∂Measure.pi μ ≤
      2 * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)| ∂Measure.pi μ := by
  refine (integral_iSup_abs_sum_sub_integral_le_two_mul μ hfm hF hf).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦
    integrable_iSup_abs_sum_labelSign_mul μ hfm hF hf σ, ← mul_sum]
  ring

/-- **Symmetrization of the largest absolute deviation** of a countable class of functions bounded
by `1`. -/
theorem lintegral_iSup_abs_sum_sub_integral_le_two_mul [DecidableEq ι]
    {mX : MeasurableSpace X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ t, Measurable (f t)) (hb : ∀ t x, |f t x| ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (⨆ t, |∑ i : ι, (f t (z i) - ∫ x, f t x ∂μ)|)
        ∂Measure.pi (fun _ : ι => μ) ≤
      2 * ∫⁻ z, ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * f t (z i)|)
          ∂Measure.pi (fun _ : ι => μ) := by
  have hsym := integral_iSup_abs_sum_sub_integral_le_two_mul (fun _ : ι => μ)
    (f := fun t _ => f t) (F := fun _ _ => 1) (fun t _ => hm t) (fun _ => integrable_const _)
    fun _ => ae_of_all _ fun x t => hb t x
  have hmean (t : T) : |∫ x, f t x ∂μ| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (C := 1) (μ := μ) (f := f t)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb t x))
  have hiL : Integrable (fun z : ι → X => ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)|)
      (Measure.pi fun _ : ι => μ) :=
    integrable_iSup_abs_sum (F := fun _ _ => 2)
      (fun t i _ => (((hm t).comp (measurable_pi_apply i)).sub_const _).aemeasurable)
      (fun _ _ => integrable_const _) fun i _ => ae_of_all _ fun z t => (abs_sub _ _).trans
        ((add_le_add (hb t _) (hmean t)).trans_eq one_add_one_eq_two)
  have hiR (σ : ι → Bool) : Integrable (fun z : ι → X =>
      ⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) (Measure.pi fun _ : ι => μ) :=
    integrable_iSup_abs_sum (F := fun _ _ => 1)
      (fun t i _ => (((hm t).comp (measurable_pi_apply i)).const_mul _).aemeasurable)
      (fun _ _ => integrable_const _) fun i _ => ae_of_all _ fun z t => by
        simpa [abs_mul] using hb t (z i)
  rw [← ofReal_integral_eq_lintegral_ofReal hiL
    (ae_of_all _ fun z => Real.iSup_nonneg fun t => abs_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal hsym).trans_eq
    (ofReal_average_two_mul_integral hiR fun σ z => Real.iSup_nonneg fun t => abs_nonneg _)

/-- **Symmetrization of the largest absolute deviation** for a convex increasing function `Φ`
(Boucheron, Lugosi and Massart, Exercise 11.5, second inequality): for independent samples, the mean
of `Φ (⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i (z i))|)` is at most the mean of
`Φ (2 * ⨆ t, |∑ i, σ i * f t i (z i)|)` with independent uniform signs `σ i`. -/
theorem integral_comp_iSup_abs_sum_sub_integral_le [DecidableEq ι] {f : T → ι → Z → ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : ∀ σ : ι → Bool, Integrable
      (fun z => Φ (2 * ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|)) (Measure.pi μ)) :
    ∫ z, Φ (⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)|) ∂Measure.pi μ ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, Φ (2 * ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)|) ∂Measure.pi μ := by
  let g (p : T × Bool) (i : ι) (x : Z) : ℝ := labelSign p.2 * f p.1 i x
  have hg : ∀ i, ∀ᵐ x ∂μ i, ∀ p, |g p i x| ≤ F i x := fun i => (hf i).mono fun x hx p => by
    simpa [g, abs_mul] using hx p.1
  have h1 : ∀ᵐ z ∂Measure.pi μ, ⨆ p, ∑ i, (g p i (z i) - ∫ x, g p i x ∂μ i) =
      ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| := by
    filter_upwards [Measure.ae_pi_of_ae hf] with z hz
    simp only [g, integral_const_mul, ← mul_sub, ← mul_sum]
    refine iSup_labelSign_mul_eq_iSup_abs (S := fun t => ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i))
      ⟨∑ i, (F i (z i) + ∫ x, F i x ∂μ i), Set.forall_mem_range.2 fun t =>
        abs_sum_le_sum_of_abs_le _ fun i _ => (abs_sub _ _).trans (add_le_add (hz i t)
          (norm_integral_le_of_norm_le (f := f t i) (hF i) ((hf i).mono fun _ hx => hx t)))⟩
  have h2 (σ : ι → Bool) : ∀ᵐ z ∂Measure.pi μ, ⨆ p, ∑ i, labelSign (σ i) * g p i (z i) =
      ⨆ t, |∑ i, labelSign (σ i) * f t i (z i)| := by
    filter_upwards [Measure.ae_pi_of_ae hf] with z hz
    simp only [g, mul_left_comm (labelSign (σ _)), ← mul_sum]
    refine iSup_labelSign_mul_eq_iSup_abs (S := fun t => ∑ i, labelSign (σ i) * f t i (z i))
      ⟨∑ i, F i (z i), Set.forall_mem_range.2 fun t => abs_sum_le_sum_of_abs_le _ fun i _ => by
        rw [abs_mul, abs_labelSign, one_mul]
        exact hz i t⟩
  have h3 (σ : ι → Bool) := (h2 σ).mono fun z hz => congrArg (fun a => Φ (2 * a)) hz
  have key := integral_comp_iSup_sum_sub_integral_le μ (f := g)
    (fun p i => (hfm p.1 i).const_mul _) hF hg hΦc hΦm fun σ =>
      (integrable_congr (h3 σ)).2 (hΦi σ)
  rw [integral_congr_ae (h1.mono fun z hz => congrArg Φ hz)] at key
  simpa only [fun σ => integral_congr_ae (h3 σ)] using key

end AbsoluteValue

end ProbabilityTheory
