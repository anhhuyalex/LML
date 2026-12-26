/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDomination
public import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Tail bounds by symmetrization

Let `z i`, `i : ι`, be finitely many independent samples with laws `μ i`, let `f t i : Z → ℝ`,
`t : T`, be a countable uniformly bounded family of measurable functions, and let `σ` be
independent uniform signs. A Gaussian tail bound above a level `K` for
`2 ⨆ t, ∑ i, σ i f t i (z i)` gives, up to a factor `e`, the same bound for the empirical process
`⨆ t, ∑ i, (f t i (z i) - ∫ f t i ∂μ i)`.

## Main results

* `ProbabilityTheory.measure_iSup_sum_sub_integral_ge_le`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 7.7.
-/

public section

open MeasureTheory Real Set TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] {f : T → ι → Z → ℝ} {C : ℝ}

private lemma convexOn_and_monotone_posPart_sq_sub (K s : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ => max (max (x - K) 0 ^ 2 - s) 0) ∧
      Monotone fun x : ℝ => max (max (x - K) 0 ^ 2 - s) 0 := by
  refine ⟨?_, fun a b hab => by beta_reduce; gcongr⟩
  have h1 : ConvexOn ℝ univ fun x : ℝ => x + -K := (convexOn_id convex_univ).add_const (-K)
  have h2 := (h1.sup (convexOn_const (0 : ℝ) convex_univ)).pow (fun x _ => le_max_right _ _) 2
  exact (h2.add_const (-s)).sup (convexOn_const (0 : ℝ) convex_univ)

private lemma measurable_two_mul_iSup_labelSign [Countable T] (hfm : ∀ t i, Measurable (f t i)) :
    Measurable fun p : (ι → Bool) × (ι → Z) =>
      2 * ⨆ t, ∑ i, labelSign (p.1 i) * f t i (p.2 i) := by
  refine (Measurable.iSup fun t => Finset.measurable_sum _ fun i _ => ?_).const_mul 2
  have := hfm t i
  exact ((measurable_of_finite labelSign).comp
    ((measurable_pi_apply i).comp measurable_fst)).mul (by fun_prop)

/-- `((g - K)₊² - s)₊` of a bounded measurable function is integrable. -/
private lemma integrable_posPart_sq_sub {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {g : Ω → ℝ} (hg : Measurable g) {B K s : ℝ} (hs : 0 ≤ s)
    (h : ∀ ω, |g ω| ≤ B) : Integrable (fun ω => max (max (g ω - K) 0 ^ 2 - s) 0) ρ := by
  refine .of_bound (by fun_prop) ((B + |K|) ^ 2) (ae_of_all _ fun ω => ?_)
  have h1 : max (g ω - K) 0 ≤ B + |K| :=
    max_le (by linarith only [le_abs_self (g ω), neg_le_abs K, h ω])
      (add_nonneg ((abs_nonneg _).trans (h ω)) (abs_nonneg K))
  rw [norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hs).trans (pow_le_pow_left₀ (le_max_right _ _) h1 2))
    (sq_nonneg _)

/-- The domination of the stop-loss functions that Panchenko's lemma needs. -/
private lemma lintegral_posPart_iSup_sum_sub_integral_le [Countable T] [Nonempty T]
    (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ t i z, |f t i z| ≤ C) (K : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ z, ENNReal.ofReal
          (max ((⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) - K) 0 ^ 2 - s) ∂Measure.pi μ ≤
      ∫⁻ p, ENNReal.ofReal (max (2 * (⨆ t, ∑ i, labelSign (p.1 i) * f t i (p.2 i)) - K) 0 ^ 2 - s)
        ∂(uniformOn (univ : Set (ι → Bool))).prod (Measure.pi μ) := by
  classical
  have hpos (x : ℝ) : ENNReal.ofReal (x - s) = ENNReal.ofReal (max (x - s) 0) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  simp only [hpos]
  have hXi : Integrable (fun z : ι → Z =>
      max (max ((⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) - K) 0 ^ 2 - s) 0)
      (Measure.pi μ) := by
    refine integrable_posPart_sq_sub (B := Fintype.card ι * (C + C))
      (.iSup fun t => by have := hfm t; fun_prop) hs fun z => abs_iSup_le fun t =>
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (C + C) fun i _ =>
        (abs_sub _ _).trans (add_le_add (hf t i _) ?_))).trans_eq (nsmul_eq_mul _ _)
    simpa using norm_integral_le_of_norm_le_const (μ := μ i)
      (ae_of_all _ fun x => (norm_eq_abs _).le.trans (hf t i x))
  have hYi : Integrable (fun p : (ι → Bool) × (ι → Z) =>
      max (max (2 * (⨆ t, ∑ i, labelSign (p.1 i) * f t i (p.2 i)) - K) 0 ^ 2 - s) 0)
      ((uniformOn (univ : Set (ι → Bool))).prod (Measure.pi μ)) := by
    refine integrable_posPart_sq_sub (B := 2 * (Fintype.card ι * C))
      (measurable_two_mul_iSup_labelSign hfm) hs fun p => ?_
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left (abs_iSup_le fun t =>
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ C fun i _ => ?_)).trans_eq (nsmul_eq_mul _ _)) two_pos.le
    rw [abs_mul, abs_labelSign, one_mul]
    exact hf t i _
  rw [← ofReal_integral_eq_lintegral_ofReal hXi (ae_of_all _ fun _ => le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ fun _ => le_max_right _ _)]
  obtain ⟨hc, hm⟩ := convexOn_and_monotone_posPart_sq_sub K s
  refine ENNReal.ofReal_le_ofReal
    ((integral_comp_iSup_sum_sub_integral_le μ hfm hf hc hm).trans_eq ?_)
  rw [integral_prod _ hYi, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- **Symmetrization tail bound** ([van Handel], Corollary 7.7): if
`ℙ(2 ⨆ t, ∑ i, σ i f t i (z i) ≥ K + u) ≤ c₁ e^{-c₂ u²}` for all `u > 0`, with `σ` uniform signs
independent of the sample and `c₁ ≥ 1`, then
`ℙ(⨆ t, ∑ i, (f t i (z i) - ∫ f t i ∂μ i) ≥ K + u) ≤ c₁ e^{1 - c₂ u²}` for all `u ≥ 0`. -/
theorem measure_iSup_sum_sub_integral_ge_le [Countable T] [Nonempty T]
    (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ t i z, |f t i z| ≤ C)
    {K c₁ c₂ u : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (htail : ∀ v, 0 < v → ((uniformOn (univ : Set (ι → Bool))).prod (Measure.pi μ))
      {p | K + v ≤ 2 * ⨆ t, ∑ i, labelSign (p.1 i) * f t i (p.2 i)} ≤
        ENNReal.ofReal (c₁ * exp (-c₂ * v ^ 2)))
    (hu : 0 ≤ u) :
    Measure.pi μ {z | K + u ≤ ⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)} ≤
      ENNReal.ofReal (c₁ * exp (1 - c₂ * u ^ 2)) := by
  classical
  rcases hc₂.eq_or_lt with rfl | hc₂
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [zero_mul, sub_zero]
    exact one_le_mul_of_one_le_of_one_le hc₁ (one_le_exp zero_le_one)
  set ν := (uniformOn (univ : Set (ι → Bool))).prod (Measure.pi μ) with hν
  set X : (ι → Z) → ℝ := fun z => ⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i) with hX
  set Y : (ι → Bool) × (ι → Z) → ℝ :=
    fun p => 2 * ⨆ t, ∑ i, labelSign (p.1 i) * f t i (p.2 i) with hY
  have hXm : Measurable X := Measurable.iSup fun t => by have := hfm t; fun_prop
  have hΨ (s : ℝ) (hs : 0 ≤ s) : ∫⁻ z, ENNReal.ofReal (max (X z - K) 0 ^ (2 : ℝ) - s)
        ∂Measure.pi μ ≤ ∫⁻ p, ENNReal.ofReal (max (Y p - K) 0 ^ (2 : ℝ) - s) ∂ν := by
    simp only [rpow_two]
    exact lintegral_posPart_iSup_sum_sub_integral_le μ hfm hf K hs
  have h := measure_ge_le_of_lintegral_ofReal_rpow_sub_le (μ := Measure.pi μ) (ν := ν)
    (X := fun z => X z - K) (Y := fun p => Y p - K) (α := 2) (u := u)
    (hXm.sub_const K).aemeasurable two_pos hc₁ hc₂ hΨ (fun v hv => ?_) hu
  · rw [rpow_two] at h
    exact le_trans (measure_mono fun z (hz : K + u ≤ X z) => le_sub_iff_add_le'.2 hz) h
  · rw [rpow_two]
    refine (measure_mono ?_).trans (htail v hv)
    exact fun p (hp : v ≤ Y p - K) => le_sub_iff_add_le'.1 hp

end ProbabilityTheory
