/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
public import TauCeti.Statistics.Learning.Rademacher.Basic

/-!
# Symmetrization of the supremum of an empirical process

Let `z i`, `i : ι`, be finitely many independent samples with laws `μ i`, and let
`f t i : Z → ℝ`, `t : T`, be a countable uniformly bounded family of measurable functions; the
functions may depend on the coordinate `i`. For convex increasing `Φ`,

`𝔼 Φ(⨆ t, ∑ i, (f t i (z i) - 𝔼 f t i (z i))) ≤ 𝔼 Φ(2 ⨆ t, ∑ i, σ i f t i (z i))`,

where `σ` are independent uniform signs, independent of `z`. The normalized average is the case
`f t i / card ι`.

Tau Ceti's `ConvexOn.symmetrization_inequality` is the inequality for a single sum, without a
supremum.

## Main results

* `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le`

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Lemma 6.3.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.4 and the
  proof of Corollary 7.7.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] {f : T → ι → Z → ℝ} {C : ℝ}

/-- A convex function of a sum is at most the average of its values at twice the terms. -/
private lemma _root_.ConvexOn.map_add_le_map_two_mul_div_add {Φ : ℝ → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) (a b : ℝ) : Φ (a + b) ≤ Φ (2 * a) / 2 + Φ (2 * b) / 2 := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := hΦ.2 (Set.mem_univ (2 * a)) (Set.mem_univ (2 * b)) h2 h2 (add_halves 1)
  simp only [smul_eq_mul] at h
  rw [show a + b = 1 / 2 * (2 * a) + 1 / 2 * (2 * b) by ring]
  exact h.trans_eq (by ring)

/-- The sum of the differences between two samples of a class bounded by `C`. -/
private lemma abs_sum_sub_le (hf : ∀ t i z, |f t i z| ≤ C) (t : T) (z w : ι → Z) :
    |∑ i, (f t i (z i) - f t i (w i))| ≤ Fintype.card ι * (C + C) :=
  Finset.abs_sum_le_card_mul_of_abs_le _ fun i =>
    (abs_sub _ _).trans (add_le_add (hf t i _) (hf t i _))

/-- A sum with signs of a class bounded by `C`. -/
private lemma abs_sum_labelSign_mul_le (hf : ∀ t i z, |f t i z| ≤ C) (σ : ι → Bool) (t : T)
    (z : ι → Z) : |∑ i, labelSign (σ i) * f t i (z i)| ≤ Fintype.card ι * C :=
  Finset.abs_sum_le_card_mul_of_abs_le _ fun i => by
    rw [abs_mul, abs_labelSign, one_mul]; exact hf t i (z i)

/-- Changing the signs of all the `σ i` permutes the choices of signs. -/
private lemma sum_comp_not [DecidableEq ι] (F : (ι → Bool) → ℝ) :
    ∑ σ : ι → Bool, F (fun i => !σ i) = ∑ σ : ι → Bool, F σ :=
  Equiv.sum_comp
    (Equiv.piCongrRight fun _ : ι => Function.Involutive.toPerm _ Bool.involutive_not) F

/-- After exchanging the two samples where `σ` is `false`, the supremum of the differences is at
most the sum of the suprema of the signed sums for `σ` and for `-σ`. -/
private lemma iSup_swapCoords_sub_le [Nonempty T] (hf : ∀ t i z, |f t i z| ≤ C) (σ : ι → Bool)
    (p : (ι → Z) × (ι → Z)) :
    (⨆ t, ∑ i, (f t i ((swapCoords σ p).1 i) - f t i ((swapCoords σ p).2 i))) ≤
      (⨆ t, ∑ i, labelSign (σ i) * f t i (p.1 i)) +
        ⨆ t, ∑ i, labelSign (!σ i) * f t i (p.2 i) := by
  refine ciSup_le fun t => ?_
  have h1 := le_ciSup (bddAbove_range_of_abs_le fun t => abs_sum_labelSign_mul_le hf σ t p.1) t
  have h2 := le_ciSup (bddAbove_range_of_abs_le
    fun t => abs_sum_labelSign_mul_le hf (fun i => !σ i) t p.2) t
  refine le_of_eq_of_le ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (σ i) with h | h <;>
    simp [h, labelSign_true, labelSign_false] <;> ring

variable [MeasurableSpace Z] [Countable T] [Nonempty T] (μ : ι → Measure Z)
  [∀ i, IsProbabilityMeasure (μ i)]

private lemma integrable_comp_iSup_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {u : T → Ω → ℝ}
    (hu : ∀ t, Measurable (u t)) {B : ℝ} (h : ∀ t ω, |u t ω| ≤ B) :
    Integrable (fun ω => Φ (⨆ t, u t ω)) ρ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hΦ.continuousOn
  exact .of_bound (hΦ.measurable.comp (.iSup hu)).aestronglyMeasurable M
    (ae_of_all _ fun ω => hM _ (abs_le.1 (abs_iSup_le (h · ω))))

/-- **The ghost sample inequality after random signs.** For each choice of signs `σ` and each
convex increasing `Φ`, the mean of `Φ` of the supremum of the differences between two independent
samples is at most the average of the means of `Φ` of twice the suprema of the signed sums for `σ`
and for `-σ`. -/
private lemma integral_comp_iSup_ghost_le (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ t i z, |f t i z| ≤ C) {Φ : ℝ → ℝ} (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (σ : ι → Bool) :
    ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i))) ∂(Measure.pi μ).prod (Measure.pi μ) ≤
      (∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ) / 2 +
        (∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (!σ i) * f t i (z i)) ∂Measure.pi μ) / 2 := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  set S : (ι → Bool) → (ι → Z) → ℝ :=
    fun τ z => ⨆ t, ∑ i, labelSign (τ i) * f t i (z i) with hS
  set D : (ι → Z) × (ι → Z) → ℝ :=
    fun p => Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i))) with hD
  have hSint (τ : ι → Bool) : Integrable (fun z => Φ (2 * S τ z) / 2) (Measure.pi μ) :=
    (integrable_comp_iSup_of_abs_le (Φ := fun x => Φ (2 * x)) (by fun_prop)
      (u := fun t (z : ι → Z) => ∑ i, labelSign (τ i) * f t i (z i))
      (fun t => by have := hfm t; fun_prop) (abs_sum_labelSign_mul_le hf τ)).div_const 2
  have hDint : Integrable D ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_comp_iSup_of_abs_le hΦ (fun t => by have := hfm t; fun_prop) fun t p =>
      abs_sum_sub_le hf t p.1 p.2
  have hswap := measurePreserving_swapCoordsEquiv μ σ
  have h1 := (hSint σ).comp_fst (Measure.pi μ)
  have h2 := (hSint fun i => !σ i).comp_snd (Measure.pi μ)
  have hle (p : (ι → Z) × (ι → Z)) : D (swapCoordsEquiv σ p) ≤
      Φ (2 * S σ p.1) / 2 + Φ (2 * S (fun i => !σ i) p.2) / 2 := by
    rw [coe_swapCoordsEquiv]
    exact (hΦm (iSup_swapCoords_sub_le hf σ p)).trans (hΦc.map_add_le_map_two_mul_div_add _ _)
  calc ∫ p, D p ∂(Measure.pi μ).prod (Measure.pi μ)
      = ∫ p, D (swapCoordsEquiv σ p) ∂(Measure.pi μ).prod (Measure.pi μ) :=
        (hswap.integral_comp' D).symm
    _ ≤ ∫ p, (Φ (2 * S σ p.1) / 2 + Φ (2 * S (fun i => !σ i) p.2) / 2)
          ∂(Measure.pi μ).prod (Measure.pi μ) :=
        integral_mono (hswap.integrable_comp_of_integrable hDint) (h1.add h2) hle
    _ = _ := by
        rw [integral_add h1 h2, integral_fun_fst fun z => Φ (2 * S σ z) / 2,
          integral_fun_snd fun z => Φ (2 * S (fun i => !σ i) z) / 2]
        simp [hS, integral_div]

/-- **The supremum of the centered sums is bounded by the expectation over a ghost sample.** -/
private lemma iSup_sum_sub_integral_le_integral_ghost (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ t i z, |f t i z| ≤ C) (z : ι → Z) :
    (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ≤
      ∫ w, (⨆ t, ∑ i, (f t i (z i) - f t i (w i))) ∂Measure.pi μ := by
  have hbd (t : T) (w : ι → Z) := abs_sum_sub_le hf t z w
  refine ciSup_le fun t => ?_
  have hint (i : ι) : Integrable (fun w : ι → Z => f t i (w i)) (Measure.pi μ) :=
    Integrable.of_bound ((hfm t i).comp (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun w => hf t i (w i))
  have hsub (i : ι) : Integrable (fun w : ι → Z => f t i (z i) - f t i (w i)) (Measure.pi μ) :=
    (integrable_const _).sub (hint i)
  have heq : ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i) =
      ∫ w, ∑ i, (f t i (z i) - f t i (w i)) ∂Measure.pi μ := by
    rw [integral_finsetSum _ fun i _ => hsub i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_const _) (hint i),
      integral_comp_eval (μ := μ) (hfm t i).aestronglyMeasurable]
    simp
  have hm : Measurable fun w : ι → Z => ⨆ t, ∑ i, (f t i (z i) - f t i (w i)) :=
    Measurable.iSup fun s => by have := hfm s; fun_prop
  rw [heq]
  refine integral_mono (integrable_finsetSum _ fun i _ => hsub i)
    (Integrable.of_bound hm.aestronglyMeasurable (Fintype.card ι * (C + C))
      (ae_of_all _ fun w => abs_iSup_le (hbd · w))) fun w => ?_
  exact le_ciSup (bddAbove_range_of_abs_le fun t => hbd t w) t

/-- **Symmetrization** for a convex increasing function `Φ`: for a countable uniformly bounded
family and independent samples, the mean of `Φ` of the supremum of the centered sums is at most
the mean of `Φ` of twice the supremum of the sums with independent uniform signs. -/
theorem integral_comp_iSup_sum_sub_integral_le [DecidableEq ι]
    (hfm : ∀ t i, Measurable (f t i)) (hf : ∀ t i z, |f t i z| ≤ C) {Φ : ℝ → ℝ}
    (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ) :
    ∫ z, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  have hDint : Integrable (fun p : (ι → Z) × (ι → Z) =>
      Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))) ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_comp_iSup_of_abs_le hΦ (fun t => by have := hfm t; fun_prop) fun t p =>
      abs_sum_sub_le hf t p.1 p.2
  have h1 : ∫ z, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
      ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))
        ∂(Measure.pi μ).prod (Measure.pi μ) := by
    have hgap (t : T) (z : ι → Z) :
        |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| ≤ Fintype.card ι * (C + C) := by
      refine Finset.abs_sum_le_card_mul_of_abs_le _ fun i =>
        (abs_sub _ _).trans (add_le_add (hf t i _) ?_)
      simpa using norm_integral_le_of_norm_le_const (μ := μ i)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf t i x))
    rw [integral_prod _ hDint]
    refine integral_mono (integrable_comp_iSup_of_abs_le hΦ
      (fun t => by have := hfm t; fun_prop) hgap) hDint.integral_prod_left fun z => ?_
    have hbd (t : T) (w : ι → Z) := abs_sum_sub_le hf t z w
    refine (hΦm (iSup_sum_sub_integral_le_integral_ghost μ hfm hf z)).trans
      (hΦc.map_integral_le hΦ.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
        ?_ (integrable_comp_iSup_of_abs_le hΦ (fun t => by have := hfm t; fun_prop) hbd))
    exact integrable_comp_iSup_of_abs_le continuous_id (fun t => by have := hfm t; fun_prop) hbd
  set A : (ι → Bool) → ℝ :=
    fun σ => ∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ with hA
  set D : ℝ := ∫ p, Φ (⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)))
    ∂(Measure.pi μ).prod (Measure.pi μ) with hD
  have h2 : ∑ _σ : ι → Bool, D ≤ ∑ σ : ι → Bool, (A σ / 2 + A (fun i => !σ i) / 2) :=
    Finset.sum_le_sum fun σ _ => integral_comp_iSup_ghost_le μ hfm hf hΦc hΦm σ
  have hsum : ∑ σ : ι → Bool, (A σ / 2 + A (fun i => !σ i) / 2) = ∑ σ, A σ := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [sum_comp_not A, add_halves]
  have hconst : ∑ _σ : ι → Bool, D = 2 ^ Fintype.card ι * D := by simp
  rw [hsum, hconst] at h2
  rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

end ProbabilityTheory
