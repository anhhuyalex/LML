/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ExchangeableAverage
public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CovarianceDecoupling
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.Chebyshev

/-!
# Averages of Lipschitz functions of random variables

Let `B ω = ∫ f (Y ω c) dQ(c)` be the average of a function over an independent variable `c`, with
`ω` fixed. This file collects the estimates that compare `f (U ω)`, or the average of `f (U ω j)`
over finitely many `j`, with such a conditional average, in mean square and in `L¹`. The main use is
Lemma 7.5.4 and Corollary 7.5.5 of Talagrand's *Mean Field Models for Spin Glasses* (Volume I), for
the rows and for the columns of a random matrix.

## Main statements

* `MeasureTheory.integrable_and_integral_integral_le`: a conditional mean of a nonnegative function
  is integrable, and its integral is bounded, when an integrable function bounds it.
* `MeasureTheory.integrable_prod_and_integral_le_of_integral_le`: the same for the integrability on
  the product.
* `LipschitzWith.integral_dist_comp_pow_le`: composition with a Lipschitz map, in `L^p`.
* `MeasureTheory.sq_integral_comp_sub_le_of_lipschitz`,
  `MeasureTheory.integral_sq_average_sub_average_le`: the averages of a Lipschitz function of two
  variables that are close in mean square are close in mean square.
* `MeasureTheory.abs_integral_mul_sub_average_le`: two centred functions of variables that are close
  in mean square to conditionally independent ones are almost uncorrelated.
* `MeasureTheory.integral_sq_average_comp_sub_eq`: the mean square of an average over exchangeable
  variables, minus the conditional average, as one diagonal and one off-diagonal term.
* `MeasureTheory.le_inv_add_of_average_eq`, `MeasureTheory.abs_offDiag_le_of_average_eq`: how to
  bound the mean square by the off-diagonal term, and conversely.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal

namespace MeasureTheory

/-- **Integrating a bound for a conditional mean.** Let `H` be jointly measurable with values in a
normed space, and let `G` be an integrable bound for the norm of the mean of `H ω` over the
independent variable `c`. Then this mean is an integrable function of `ω`, and the integral of its
norm is at most the integral of `G`. -/
theorem integrable_and_integral_norm_integral_le {Ω Λ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {Q : Measure Λ}
    [SFinite Q] {H : Ω → Λ → E} (hH : AEStronglyMeasurable (Function.uncurry H) (P.prod Q))
    {G : Ω → ℝ} (hG : Integrable G P) (hle : ∀ᵐ ω ∂P, ‖∫ c, H ω c ∂Q‖ ≤ G ω) :
    Integrable (fun ω => ∫ c, H ω c ∂Q) P ∧ ∫ ω, ‖∫ c, H ω c ∂Q‖ ∂P ≤ ∫ ω, G ω ∂P := by
  have h : Integrable (fun ω => ∫ c, H ω c ∂Q) P := hG.mono' hH.integral_prod_right' hle
  exact ⟨h, integral_mono_ae h.norm hG hle⟩

/-- The case of `integrable_and_integral_norm_integral_le` for a nonnegative real function. -/
theorem integrable_and_integral_integral_le {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ} [SFinite Q] {H : Ω → Λ → ℝ}
    (hH : AEStronglyMeasurable (Function.uncurry H) (P.prod Q)) (h0 : ∀ ω c, 0 ≤ H ω c)
    {G : Ω → ℝ} (hG : Integrable G P) (hle : ∀ᵐ ω ∂P, ∫ c, H ω c ∂Q ≤ G ω) :
    Integrable (fun ω => ∫ c, H ω c ∂Q) P ∧ ∫ ω, ∫ c, H ω c ∂Q ∂P ≤ ∫ ω, G ω ∂P := by
  have hn (ω : Ω) : ‖∫ c, H ω c ∂Q‖ = ∫ c, H ω c ∂Q :=
    Real.norm_of_nonneg (integral_nonneg (h0 ω))
  simpa only [hn] using
    integrable_and_integral_norm_integral_le hH hG (by simpa only [hn] using hle)

/-- **Integrability on a product from a bound for the section integrals.** A nonnegative function on
a product is integrable if its sections are integrable and their integrals have an integrable bound
`G`. Its integral is then at most the integral of `G`. -/
theorem integrable_prod_and_integral_le_of_integral_le {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] {P : Measure Ω} [SFinite P] {Q : Measure Λ} [SFinite Q] {H : Ω × Λ → ℝ}
    (hH : AEStronglyMeasurable H (P.prod Q)) (h0 : ∀ z, 0 ≤ H z)
    (hi : ∀ᵐ ω ∂P, Integrable (fun c => H (ω, c)) Q) {G : Ω → ℝ} (hG : Integrable G P)
    (hle : ∀ᵐ ω ∂P, ∫ c, H (ω, c) ∂Q ≤ G ω) :
    Integrable H (P.prod Q) ∧ ∫ z, H z ∂(P.prod Q) ≤ ∫ ω, G ω ∂P := by
  obtain ⟨h1, h2⟩ := integrable_and_integral_integral_le (H := fun ω c => H (ω, c)) hH
    (fun _ _ => h0 _) hG hle
  have h := (integrable_prod_iff hH).2 ⟨hi, by simpa only [Real.norm_of_nonneg (h0 _)] using h1⟩
  exact ⟨h, (integral_prod _ h).trans_le h2⟩

/-- If `0 ≤ G ω c ≤ C` almost surely, then the integral of `G ω` over an independent `c` is an
integrable function of `ω`. -/
theorem integrable_integral_of_ae_ae_le {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] {P : Measure Ω} [IsFiniteMeasure P] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Ω → Λ → ℝ} (hG : Measurable (Function.uncurry G)) (h0 : ∀ ω c, 0 ≤ G ω c) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ c ∂Q, G ω c ≤ C) : Integrable (fun ω => ∫ c, G ω c ∂Q) P :=
  (integrable_and_integral_integral_le hG.aestronglyMeasurable h0 (integrable_const C)
    (hC.mono fun ω hω => by simpa using
      integral_mono_of_nonneg (ae_of_all Q (h0 ω)) (integrable_const C) hω)).1

/-- The mean square of a difference is at most twice the sum of the mean squares of two steps. The
integrability of `(X - Z)²` is not needed, because the integral of a function which is not
integrable is `0`. -/
theorem integral_sq_sub_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hXY : Integrable (fun ω => (X ω - Y ω) ^ 2) P)
    (hYZ : Integrable (fun ω => (Y ω - Z ω) ^ 2) P) :
    ∫ ω, (X ω - Z ω) ^ 2 ∂P ≤ 2 * ∫ ω, (X ω - Y ω) ^ 2 ∂P + 2 * ∫ ω, (Y ω - Z ω) ^ 2 ∂P := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hXY.const_mul 2) (hYZ.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hXY.const_mul 2).add (hYZ.const_mul 2)) (ae_of_all _ fun ω => ?_)
  dsimp only
  nlinarith [sq_nonneg (X ω - Y ω - (Y ω - Z ω))]

/-- **Composition with a Lipschitz map.** If `f` is `K`-Lipschitz and `dist (X, Y) ^ p` is
integrable, then the integral of `dist (f X, f Y) ^ p` is at most `K ^ p` times that of
`dist (X, Y) ^ p`. No measurability of `f`, `X` or `Y` is needed. -/
theorem _root_.LipschitzWith.integral_dist_comp_pow_le {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω} {f : E → F} {K : NNReal}
    (hf : LipschitzWith K f) (p : ℕ) {X Y : Ω → E}
    (hint : Integrable (fun ω => dist (X ω) (Y ω) ^ p) P) :
    ∫ ω, dist (f (X ω)) (f (Y ω)) ^ p ∂P ≤ (K : ℝ) ^ p * ∫ ω, dist (X ω) (Y ω) ^ p ∂P := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => pow_nonneg dist_nonneg p)
    (hint.const_mul _) (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul _ _) p

/-- If `f` is `K`-Lipschitz with values in `[0, 1]` and `X, Y` are measurable on a probability space
`(Ω, Q)`, then `(∫ f (X ω) ∂Q - ∫ f (Y ω) ∂Q)² ≤ K² * ∫ (X ω - Y ω)² ∂Q` whenever `(X - Y)²` is
integrable. -/
theorem sq_integral_comp_sub_le_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hint : Integrable (fun ω => (X ω - Y ω) ^ 2) Q) :
    (∫ ω, f (X ω) ∂Q - ∫ ω, f (Y ω) ∂Q) ^ 2 ≤ (K : ℝ) ^ 2 * ∫ ω, (X ω - Y ω) ^ 2 ∂Q := by
  have h1 : Integrable (fun ω => f (X ω)) Q :=
    Integrable.of_bound (hfK.continuous.measurable.comp hXm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
  have h2 : Integrable (fun ω => f (Y ω)) Q :=
    Integrable.of_bound (hfK.continuous.measurable.comp hYm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 _).1]; exact (hf01 _).2)
  have hsq_int : Integrable (fun ω => (f (X ω) - f (Y ω)) ^ 2) Q :=
    Integrable.of_bound ((h1.sub h2).aestronglyMeasurable.pow 2) 1
      (Eventually.of_forall fun ω => by
        have hx := hf01 (X ω)
        have hy := hf01 (Y ω)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_iff.2
          ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩))
  calc (∫ ω, f (X ω) ∂Q - ∫ ω, f (Y ω) ∂Q) ^ 2
      = (∫ ω, (f (X ω) - f (Y ω)) ∂Q) ^ 2 := by rw [integral_sub h1 h2]
    _ ≤ ∫ ω, (f (X ω) - f (Y ω)) ^ 2 ∂Q :=
        (Even.convexOn_pow (by decide)).map_integral_le (continuous_pow 2).continuousOn
          isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) (h1.sub h2) hsq_int
    _ ≤ (K : ℝ) ^ 2 * ∫ ω, (X ω - Y ω) ^ 2 ∂Q := by
        simpa only [Real.dist_eq, sq_abs] using hfK.integral_dist_comp_pow_le 2
          (X := X) (Y := Y) (by simpa only [Real.dist_eq, sq_abs] using hint)

/-- **Two averages of a Lipschitz function, mean square.** Let `B ω` and `B₀ ω` be the averages of
`f (F (v ω) c)` and `f (F (v₀ ω) c)` over an independent `c`. If `f` is `K`-Lipschitz with values in
`[0, 1]`, then `E (B - B₀)² ≤ K² E ∫ (F (v ω) c - F (v₀ ω) c)² dQ(c)`. -/
theorem integral_sq_average_sub_average_le {Ω Λ V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} {Q : Measure Λ}
    [IsProbabilityMeasure Q] {F : V → Λ → ℝ} (hF : Measurable (Function.uncurry F)) (v v₀ : Ω → V)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hae : ∀ᵐ ω ∂P, Integrable (fun c => (F (v ω) c - F (v₀ ω) c) ^ 2) Q)
    (hint : Integrable (fun ω => ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q) P) {δ : ℝ}
    (hδ : ∫ ω, ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q ∂P ≤ δ) :
    ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * δ := by
  have hFv : ∀ u, Measurable (F u) := fun u => hF.comp (measurable_const.prodMk measurable_id)
  calc ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P
      ≤ ∫ ω, (K : ℝ) ^ 2 * ∫ c, (F (v ω) c - F (v₀ ω) c) ^ 2 ∂Q ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hint.const_mul _)
          (hae.mono fun ω h => sq_integral_comp_sub_le_of_lipschitz hfK hf01 (hFv _) (hFv _) h)
    _ ≤ (K : ℝ) ^ 2 * δ := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hδ (sq_nonneg _)

/-- The `L¹` norm of a variable on a probability space is at most the square root of a bound for its
second moment. -/
theorem integrable_and_integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hG : AEStronglyMeasurable G P)
    (hG2 : Integrable (fun ω => G ω ^ 2) P) {ε : ℝ} (hle : ∫ ω, G ω ^ 2 ∂P ≤ ε) :
    Integrable G P ∧ ∫ ω, |G ω| ∂P ≤ Real.sqrt ε := by
  exact ⟨((memLp_two_iff_integrable_sq hG).2 hG2).integrable one_le_two,
    Real.le_sqrt_of_sq_le ((sq_integral_abs_le_integral_sq hG2).trans hle)⟩

/-- Let `f` be `K`-Lipschitz. If `E (U - V)² ≤ δ` and `E (B - B')² ≤ K² δ`, then `f U - B` and
`f V - B'` differ by at most `2 K √δ` in `L¹`. -/
theorem integrable_and_integral_abs_comp_sub_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) {U V B B' : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hB : Measurable B) (hB' : Measurable B') {δ : ℝ}
    (hUV : Integrable (fun ω => (U ω - V ω) ^ 2) P) (hUVδ : ∫ ω, (U ω - V ω) ^ 2 ∂P ≤ δ)
    (hBB : Integrable (fun ω => (B ω - B' ω) ^ 2) P)
    (hBBδ : ∫ ω, (B ω - B' ω) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * δ) :
    Integrable (fun ω => f (U ω) - B ω - (f (V ω) - B' ω)) P ∧
      ∫ ω, |f (U ω) - B ω - (f (V ω) - B' ω)| ∂P ≤ 2 * K * Real.sqrt δ := by
  obtain ⟨hUi, hUle⟩ := integrable_and_integral_abs_le_sqrt (hU.sub hV).aestronglyMeasurable
    hUV hUVδ
  obtain ⟨hBi, hBle⟩ := integrable_and_integral_abs_le_sqrt (hB.sub hB').aestronglyMeasurable
    hBB hBBδ
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg K)] at hBle
  have hdom := (hUi.abs.const_mul (K : ℝ)).add hBi.abs
  have hpt : ∀ ω, |f (U ω) - B ω - (f (V ω) - B' ω)| ≤ K * |U ω - V ω| + |B ω - B' ω| := fun ω => by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    simpa [Real.dist_eq] using hf.dist_le_mul (U ω) (V ω)
  have hfm := hf.continuous.measurable
  have hint := hdom.mono' (((hfm.comp hU).sub hB).sub
    ((hfm.comp hV).sub hB')).aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  refine ⟨hint, (integral_mono hint.abs hdom hpt).trans ?_⟩
  refine (integral_add (hUi.abs.const_mul _) hBi.abs).trans_le ?_
  rw [integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hUle (NNReal.coe_nonneg K)]

/-- **Centred functions of two approximately conditionally independent variables.** The variables
`U₁`, `U₂` are close in mean square to `F (v₀ ω) (X₁ ω)` and `F (v₀ ω) (X₂ ω)`. The average `B ω` of
`f (F (v ω) c)` over an independent `c` is close to the average `B₀ ω` for `v₀`. If the centred
variables `f (F (v₀ ω) (X₁ ω)) - B₀ ω` and `f (F (v₀ ω) (X₂ ω)) - B₀ ω` have covariance zero, then
`|E (f U₁ - B) (f U₂ - B)| ≤ 4 K √δ`. This is the common step for columns and rows in Talagrand's
Lemma 7.5.4. -/
theorem abs_integral_mul_sub_average_le {Ω Λ V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Λ} [IsProbabilityMeasure Q] {F : V → Λ → ℝ} (hF : Measurable (Function.uncurry F))
    {v v₀ : Ω → V} (hv : Measurable v) (hv₀ : Measurable v₀) {X₁ X₂ : Ω → Λ} (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂) {U₁ U₂ : Ω → ℝ} (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    {f : ℝ → ℝ} {K : NNReal} (hfK : LipschitzWith K f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hzero : ∫ ω, (f (F (v₀ ω) (X₁ ω)) - ∫ c, f (F (v₀ ω) c) ∂Q) *
      (f (F (v₀ ω) (X₂ ω)) - ∫ c, f (F (v₀ ω) c) ∂Q) ∂P = 0) {δ : ℝ}
    (hint₁ : Integrable (fun ω => (U₁ ω - F (v₀ ω) (X₁ ω)) ^ 2) P)
    (hint₂ : Integrable (fun ω => (U₂ ω - F (v₀ ω) (X₂ ω)) ^ 2) P)
    (h₁ : ∫ ω, (U₁ ω - F (v₀ ω) (X₁ ω)) ^ 2 ∂P ≤ δ) (h₂ : ∫ ω, (U₂ ω - F (v₀ ω) (X₂ ω)) ^ 2 ∂P ≤ δ)
    (hB : ∫ ω, (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2 ∂P ≤ (K : ℝ) ^ 2 * δ) :
    |∫ ω, (f (U₁ ω) - ∫ c, f (F (v ω) c) ∂Q) * (f (U₂ ω) - ∫ c, f (F (v ω) c) ∂Q) ∂P| ≤
      (2 * K + 2 * K) * Real.sqrt δ := by
  have hfm : Measurable f := hfK.continuous.measurable
  have havg : ∀ {u : Ω → V}, Measurable u →
      Measurable fun ω => ∫ c, f (F (u ω) c) ∂Q := fun hu =>
    (hfm.comp (hF.comp ((hu.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hFX : ∀ {X : Ω → Λ}, Measurable X → Measurable fun ω => F (v₀ ω) (X ω) := fun hX =>
    hF.comp (hv₀.prodMk hX)
  have hB01 : ∀ (u : Ω → V) ω, ∫ c, f (F (u ω) c) ∂Q ∈ Set.Icc (0 : ℝ) 1 := fun u ω =>
    integral_mem_Icc_of_ae_mem_Icc
      (hfm.comp (hF.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => hf01 _)
  have hdiff : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |x - y| ≤ 1 :=
    fun hx hy => abs_sub_le_iff.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have hBi : Integrable (fun ω =>
      (∫ c, f (F (v ω) c) ∂Q - ∫ c, f (F (v₀ ω) c) ∂Q) ^ 2) P :=
    Integrable.of_bound (((havg hv).sub (havg hv₀)).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        exact hdiff (hB01 v ω) (hB01 v₀ ω))
  have hprod : ∀ {Y Z : Ω → ℝ}, Measurable Y → Measurable Z → (∀ ω, |Y ω| ≤ 1) →
      (∀ ω, |Z ω| ≤ 1) → Integrable (fun ω => Y ω * Z ω) P := fun hY hZ hY1 hZ1 =>
    Integrable.of_bound (hY.mul hZ).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hY1 ω) (hZ1 ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  obtain ⟨hi₁, hle₁⟩ := integrable_and_integral_abs_comp_sub_sub_le hfK hU₁ (hFX hX₁) (havg hv)
    (havg hv₀) hint₁ h₁ hBi hB
  obtain ⟨hi₂, hle₂⟩ := integrable_and_integral_abs_comp_sub_sub_le hfK hU₂ (hFX hX₂) (havg hv)
    (havg hv₀) hint₂ h₂ hBi hB
  refine (abs_integral_mul_le_of_integral_mul_eq_zero hzero
    (hprod ((hfm.comp hU₁).sub (havg hv)) ((hfm.comp hU₂).sub (havg hv))
      (fun ω => hdiff (hf01 _) (hB01 v ω)) fun ω => hdiff (hf01 _) (hB01 v ω))
    (hprod ((hfm.comp (hFX hX₁)).sub (havg hv₀)) ((hfm.comp (hFX hX₂)).sub (havg hv₀))
      (fun ω => hdiff (hf01 _) (hB01 v₀ ω)) fun ω => hdiff (hf01 _) (hB01 v₀ ω)) hi₁ hi₂
    (fun ω => hdiff (hf01 _) (hB01 v ω)) fun ω => hdiff (hf01 _) (hB01 v₀ ω)).trans ?_
  rw [one_mul, add_mul]
  exact add_le_add hle₁ hle₂

/-- **Mean square of an average of functions of exchangeable ratios.** Let `U j` be functions and
`W` a vector-valued function on a probability space, and let `B ω` be the mean of `f (Y (W ω) c)`
over an independent `c`. If every permutation of the indices in `T` is realized by a
measure-preserving map that permutes the `U j` and fixes `W`, the mean square of
`|T|⁻¹ ∑_{j ∈ T} f(U j) - B` is given by one diagonal and one off-diagonal
term. This applies to the columns and to the rows of a random matrix. -/
theorem integral_sq_average_comp_sub_eq {Ω Λ α V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Λ} [IsProbabilityMeasure Q] {T : Finset α} {j₁ j₂ : α} (hj₁ : j₁ ∈ T)
    (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂) {U : Ω → α → ℝ} {W : Ω → V} {Y : V → Λ → ℝ}
    (hU : ∀ j, Measurable fun ω => U ω j) (hW : Measurable W)
    (hY : Measurable (Function.uncurry Y)) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C)
    (hsymm : ∀ σ : Equiv.Perm α, T.map σ.toEmbedding = T → ∃ Φ : Ω → Ω, MeasurePreserving Φ P P ∧
      ∀ ω, W (Φ ω) = W ω ∧ ∀ j ∈ T, U (Φ ω) j = U ω (σ j)) :
    ∫ ω, ((#T : ℝ)⁻¹ * ∑ j ∈ T, f (U ω j) - ∫ c, f (Y (W ω) c) ∂Q) ^ 2 ∂P =
      (#T : ℝ)⁻¹ * ∫ ω, (f (U ω j₁) - ∫ c, f (Y (W ω) c) ∂Q) ^ 2 ∂P +
        ((#T : ℝ) - 1) / #T * ∫ ω, (f (U ω j₁) - ∫ c, f (Y (W ω) c) ∂Q) *
          (f (U ω j₂) - ∫ c, f (Y (W ω) c) ∂Q) ∂P := by
  have hBm : Measurable fun ω => ∫ c, f (Y (W ω) c) ∂Q :=
    (hf.comp (hY.comp ((hW.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hBC : ∀ ω, |∫ c, f (Y (W ω) c) ∂Q| ≤ C := fun ω => by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (f := fun c => f (Y (W ω) c)) (C := C)
      (Eventually.of_forall fun _ => hC _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hbd : ∀ j ω, |f (U ω j) - ∫ c, f (Y (W ω) c) ∂Q| ≤ C + C := fun j ω =>
    (abs_sub _ _).trans (add_le_add (hC _) (hBC ω))
  refine integral_sq_average_sub_eq_of_exchangeable hj₁ hj₂ hne (fun j _ j' _ =>
    Integrable.of_bound (((hf.comp (hU j)).sub hBm).mul
      ((hf.comp (hU j')).sub hBm)).aestronglyMeasurable ((C + C) * (C + C))
      (Eventually.of_forall fun ω => ?_)) fun σ hσ => ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd j ω) (hbd j' ω) (abs_nonneg _) ((abs_nonneg _).trans (hbd j ω))
  · obtain ⟨Φ, hΦ, h⟩ := hsymm σ hσ
    exact ⟨Φ, hΦ, fun ω => ⟨by rw [(h ω).1], fun j hj => by rw [(h ω).2 j hj]⟩⟩

/-- If the mean square `A` of an average of `K` values has the form `K⁻¹ D + (1 - K⁻¹) O` with
diagonal term `D ≤ 1` and off-diagonal term `|O| ≤ c`, then `A ≤ K⁻¹ + c`. -/
theorem le_inv_add_of_average_eq {K A D O c : ℝ} (hK : 1 ≤ K) (hD : D ≤ 1) (hO : |O| ≤ c)
    (h : A = K⁻¹ * D + (K - 1) / K * O) : A ≤ K⁻¹ + c := by
  have hK0 : 0 < K := by linarith
  have hc1 : (K - 1) / K ≤ 1 := (div_le_one hK0).2 (by linarith)
  rw [h]
  exact add_le_add (mul_le_of_le_one_right (inv_nonneg.2 hK0.le) hD)
    ((mul_le_mul_of_nonneg_left ((le_abs_self O).trans hO)
      (div_nonneg (by linarith) hK0.le)).trans
        (mul_le_of_le_one_left ((abs_nonneg O).trans hO) hc1))

/-- If the mean square `A` of an average of `K ≥ 2` terms has the diagonal term `D ≤ c` and the
off-diagonal term `O`, then `|O| ≤ 2 A + 2 c / K`. -/
theorem abs_offDiag_le_of_average_eq {K A D O c : ℝ} (hK : 2 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hDc : D ≤ c) (h : A = K⁻¹ * D + (K - 1) / K * O) : |O| ≤ 2 * A + 2 * c * K⁻¹ := by
  have hK0 : 0 < K := by linarith
  have h1 : (K - 1) * O = K * A - D := by rw [h]; field_simp; ring
  have h2 : (K - 1) * |O| ≤ K * A + c := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ K - 1), ← abs_mul, h1]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg hK0.le hA), abs_of_nonneg hD]; linarith)
  have h3 : K * |O| ≤ K * (2 * A + 2 * c * K⁻¹) := by
    have h4 : K * (2 * A + 2 * c * K⁻¹) = 2 * (K * A + c) := by field_simp
    nlinarith [abs_nonneg O]
  exact le_of_mul_le_mul_left h3 hK0

/-- For `f` with values in `[0, 1]`, the mean square of the difference between `f U` and an average
of `f` is at most `1`. -/
theorem integral_sq_sub_integral_le_one {Ω Λ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Λ] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ)
    [IsProbabilityMeasure Q] {f : ℝ → ℝ} (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (U : Ω → ℝ)
    (Y : Ω → Λ → ℝ) : ∫ ω, (f (U ω) - ∫ c, f (Y ω c) ∂Q) ^ 2 ∂P ≤ 1 := by
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
  have hB : ∀ ω, ∫ c, f (Y ω c) ∂Q ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
    ⟨integral_nonneg fun _ => (hf01 _).1, by
      simpa using (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := Q)
        (f := fun c => f (Y ω c)) (Eventually.of_forall fun _ => hf1 _))⟩
  simpa using (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => (f (U ω) - ∫ c, f (Y ω c) ∂Q) ^ 2) (C := 1) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_sub_le_iff]
      exact ⟨by linarith [(hf01 (U ω)).2, (hB ω).1], by linarith [(hf01 (U ω)).1, (hB ω).2]⟩))

end MeasureTheory
