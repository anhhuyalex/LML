/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGamma
public import LeanMachineLearning.ForMathlib.Probability.WeakTransportCost
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Concentration.EntropyMethod.Transportation
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.CumulantLegendreTransform
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedOscillation
import LeanMachineLearning.ForMathlib.Probability.AsymmetricTransport

/-!
# Talagrand's concentration inequality for one-sided Lipschitz functions

Let `f` be a function on a product space such that `f x - f y ≤ ∑ i, c i x * 1_{x i ≠ y i}`: the
weights depend on the first point only. Under a product probability measure `f` is sub-Gaussian,
with variance proxy the essential supremum of `∑ i, c i x ^ 2`. For the lower tail the mean of
`∑ i, c i x ^ 2` suffices.

The proof bounds the change of the mean of `f` by a weak transport cost, uses Marton's asymmetric
transportation inequality, and passes from relative entropy to exponential moments by duality. The
weights need not be measurable or nonnegative, and `f` need not be assumed integrable.

## Main results

* `ProbabilityTheory.sq_ofReal_integral_sub_le_mul_weakTransportCost`: a function whose decrease is
  controlled by a weak cost has means controlled by the weak transport cost.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi` and
  `ProbabilityTheory.hasSubgammaMGF_integral_sub_pi`: the exponential moments for the upper and the
  lower tail.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi`: Talagrand's inequality.
* `ProbabilityTheory.measureReal_integral_add_le_pi` and
  `ProbabilityTheory.measureReal_le_integral_sub_pi`: the two tail bounds.
* `ProbabilityTheory.measureReal_le_integral_sub_pi_of_sub_le`: a lower tail for two functions,
  which allows an additive error in the Lipschitz condition.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 4.20 and Remark 4.25.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 8.6 and Example 8.9.
* K. Marton, *A measure concentration inequality for contracting Markov chains*, Geom. Funct.
  Anal. 6 (1996).
-/

open InformationTheory MeasureTheory Set
open TauCeti (HasSubgammaMGF hasSubgammaMGF_zero_iff_forall_klDiv
  hasSubgaussianMGF_iff_hasSubgammaMGF)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

section Duality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {C : X → Measure Y → ℝ≥0∞} {f : X → ℝ} {g : Y → ℝ} {V : X → ℝ≥0∞}

/-- If the difference between `f x` and the mean of `g` under any law `ρ` is controlled by the cost
`C x ρ`, then the difference between the means of `f` and `g` is controlled by the weak transport
cost (van Handel, proof of Theorem 4.20, for a general cost). -/
theorem sq_ofReal_integral_sub_le_mul_weakTransportCost [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hf : Integrable f μ) (hg : Integrable g ν) (hV : AEMeasurable V μ)
    (hVtop : ∫⁻ x, V x ∂μ ≠ ∞)
    (hC : Measurable fun q : X × ProbabilityMeasure Y => C q.1 q.2.toMeasure)
    (h : ∀ᵐ x ∂μ, ∀ ρ : Measure Y, IsProbabilityMeasure ρ → Integrable g ρ →
      ENNReal.ofReal (f x - ∫ y, g y ∂ρ) ^ 2 ≤ V x * C x ρ) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, g y ∂ν) ^ 2 ≤
      (∫⁻ x, V x ∂μ) * weakTransportCost C μ ν := by
  have key (κ : Kernel X Y) (hκ : IsMarkovKernel κ) (hmarg : κ ∘ₘ μ = ν) :
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ y, g y ∂ν) ^ 2 ≤
        (∫⁻ x, V x ∂μ) * ∫⁻ x, C x (κ x) ∂μ := by
    subst hmarg
    have hmean : Integrable (fun x => ∫ y, g y ∂κ x) μ := by
      rw [Measure.comp_eq_comp_const_apply] at hg
      exact hg.integral_comp
    have hν : ∫ y, g y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, g y ∂κ x ∂μ := by
      rw [Measure.comp_eq_comp_const_apply] at hg ⊢
      exact Kernel.integral_comp hg
    rw [hν, ← integral_sub hf hmean]
    refine (pow_le_pow_left TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal 2).trans ?_
    refine sq_lintegral_le hV (measurable_cost_kernel hC measurable_id κ).aemeasurable ?_
    filter_upwards [h, Measure.ae_integrable_of_integrable_comp hg] with x hx hgx
    exact hx _ inferInstance hgx
  rcases eq_or_ne (∫⁻ x, V x ∂μ) 0 with h0 | h0
  · simpa [h0] using key (Kernel.const X ν) inferInstance (by simp)
  · rw [mul_comm, ← ENNReal.div_le_iff h0 hVtop, weakTransportCost_def]
    refine le_iInf₂ fun κ hκ => le_iInf fun hmarg => ?_
    rw [ENNReal.div_le_iff h0 hVtop, mul_comm]
    exact key κ hκ hmarg

end Duality

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {f : (∀ i, α i) → ℝ} {c : ι → (∀ i, α i) → ℝ}

/-- The one-sided Lipschitz property controls the difference to the mean of a second function under
any law. -/
private lemma sq_ofReal_sub_integral_le [∀ i, MeasurableSingletonClass (α i)] {x : ∀ i, α i}
    {a : ℝ} (hx : ∀ y, a - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i) {v : ℝ}
    (hv : ∑ i, c i x ^ 2 ≤ v) (ρ : Measure (∀ i, α i)) [IsProbabilityMeasure ρ]
    (hρ : Integrable f ρ) :
    ENNReal.ofReal (a - ∫ y, f y ∂ρ) ^ 2 ≤ ENNReal.ofReal v * ∑ i, ρ {y | y i ≠ x i} ^ 2 := by
  have hs (i : ι) : MeasurableSet {y : ∀ i, α i | y i ≠ x i} :=
    measurable_pi_apply i (measurableSet_singleton (x i)).compl
  have hmean : a - ∫ y, f y ∂ρ ≤ ∑ i, c i x * ρ.real {y | y i ≠ x i} := by
    have hint (i : ι) : Integrable ({y : ∀ i, α i | y i ≠ x i}.indicator fun _ => c i x) ρ :=
      (integrable_const _).indicator (hs i)
    calc a - ∫ y, f y ∂ρ = ∫ y, (a - f y) ∂ρ := by
          rw [integral_sub (integrable_const _) hρ, integral_const, probReal_univ, one_smul]
      _ ≤ ∫ y, ∑ i, {y : ∀ i, α i | y i ≠ x i}.indicator (fun _ => c i x) y ∂ρ := by
          refine integral_mono ((integrable_const _).sub hρ)
            (integrable_finsetSum _ fun i _ => hint i) fun y => (hx y).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : x i = y i <;> simp [h, eq_comm]
      _ = ∑ i, c i x * ρ.real {y | y i ≠ x i} := by
          rw [integral_finsetSum _ fun i _ => hint i]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_indicator_const _ (hs i), smul_eq_mul, mul_comm]
  have hsum : ∑ i, ρ {y | y i ≠ x i} ^ 2 = ENNReal.ofReal (∑ i, ρ.real {y | y i ≠ x i} ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hv
  rcases le_total (a - ∫ y, f y ∂ρ) 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  rw [hsum, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul hv0]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ h0 hmean 2).trans ?_)
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun i _ => sq_nonneg _))

variable [∀ i, StandardBorelSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

omit [∀ i, StandardBorelSpace (α i)] in
/-- A one-sided Lipschitz function with square integrable weights is integrable. -/
theorem integrable_pi_of_sub_le_sum_indicator {V : (∀ i, α i) → ℝ}
    (hf : AEMeasurable f (Measure.pi P)) (hV : Integrable V (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ V x) : Integrable f (Measure.pi P) := by
  refine integrable_of_ae_forall_sub_le hf (hV.add (integrable_const (Fintype.card ι : ℝ))) ?_
  filter_upwards [hfc, hc] with x hx hcx y
  refine (hx y).trans ?_
  calc ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i ≤ ∑ i, (c i x ^ 2 + 1) := by
        refine Finset.sum_le_sum fun i _ => indicator_apply_le' (fun _ => ?_) fun _ => ?_
        · nlinarith [sq_nonneg (c i x - 1)]
        · positivity
    _ ≤ V x + Fintype.card ι := by
        rw [Finset.sum_add_distrib]
        simpa using hcx

/-- The passage from a bound in `[0, ∞]` on the squared difference of means to the square root of
the relative entropy. -/
private lemma le_sqrt_of_sq_ofReal_le {a v : ℝ} (hv : 0 ≤ v) {D T : ℝ≥0∞} (hD : D ≠ ∞)
    (hT : T ≤ 2 * D) (h : ENNReal.ofReal a ^ 2 ≤ ENNReal.ofReal v * T) :
    a ≤ √(2 * v * D.toReal) := by
  rcases le_total a 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have h' := ENNReal.toReal_mono (by finiteness) (h.trans (mul_le_mul_right hT _))
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal hv, ENNReal.toReal_ofNat] at h'
  linarith

/-- **Talagrand's inequality, upper tail**: the exponential moments of a one-sided Lipschitz
function, with the essential supremum of the sum of the squared weights. -/
theorem hasSubgammaMGF_sub_integral_pi {v : ℝ≥0} (hf : AEMeasurable f (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ v) :
    HasSubgammaMGF (fun x => f x - ∫ y, f y ∂Measure.pi P) v 0 (Measure.pi P) := by
  have hint := integrable_pi_of_sub_le_sum_indicator hf (integrable_const (v : ℝ)) hfc hc
  refine (hasSubgammaMGF_zero_iff_forall_klDiv hint).2 fun ν _ hν hfν => ?_
  have hac := (klDiv_ne_top_iff.1 hν).1
  refine le_sqrt_of_sq_ofReal_le v.coe_nonneg hν (weakTransportCost_ne_sq_pi_le P ν) ?_
  have h := sq_ofReal_integral_sub_le_mul_weakTransportCost (V := fun _ => ENNReal.ofReal v)
    (C := fun x ρ => ∑ i, ρ {y | y i ≠ x i} ^ 2) hfν hint aemeasurable_const (by simp)
    (Finset.measurable_sum _ fun i _ =>
      (measurable_measure_apply_ne (measurable_pi_apply i)).pow_const 2)
    (by
      filter_upwards [hac.ae_le hfc, hac.ae_le hc] with x hx hcx ρ _ hρ
      exact sq_ofReal_sub_integral_le hx hcx ρ hρ)
  simpa using h

/-- **Talagrand's inequality, lower tail** (van Handel, Remark 4.25): the exponential moments of a
one-sided Lipschitz function, with the mean of the sum of the squared weights. -/
theorem hasSubgammaMGF_integral_sub_pi {V : (∀ i, α i) → ℝ} (hf : AEMeasurable f (Measure.pi P))
    (hV : Integrable V (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ V x) :
    HasSubgammaMGF (fun x => ∫ y, f y ∂Measure.pi P - f x) (∫ x, V x ∂Measure.pi P).toNNReal 0
      (Measure.pi P) := by
  have hint := integrable_pi_of_sub_le_sum_indicator hf hV hfc hc
  have hV0 : 0 ≤ᵐ[Measure.pi P] V :=
    hc.mono fun x hx => (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hx
  have h := (hasSubgammaMGF_zero_iff_forall_klDiv (v := (∫ x, V x ∂Measure.pi P).toNNReal)
    hint.neg).2 fun ν _ hν hfν => ?_
  · simpa only [Pi.neg_apply, integral_neg, sub_neg_eq_add, neg_add_eq_sub] using h
  simp only [Pi.neg_apply, integral_neg, neg_sub_neg]
  rw [Real.coe_toNNReal _ (integral_nonneg_of_ae hV0)]
  refine le_sqrt_of_sq_ofReal_le (integral_nonneg_of_ae hV0) hν
    (weakTransportCost_pi_ne_sq_le P ν) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hV hV0]
  refine sq_ofReal_integral_sub_le_mul_weakTransportCost hint (integrable_neg_iff.1 hfν)
    hV.aemeasurable.ennreal_ofReal hV.lintegral_lt_top.ne
    (Finset.measurable_sum _ fun i _ =>
      (measurable_measure_apply_ne (measurable_pi_apply i)).pow_const 2) ?_
  filter_upwards [hfc, hc] with x hx hcx ρ _ hρ
  exact sq_ofReal_sub_integral_le hx hcx ρ hρ

/-- **Talagrand's concentration inequality** (van Handel, Theorem 4.20): if
`f x - f y ≤ ∑ i, c i x * 1_{x i ≠ y i}` and `∑ i, c i x ^ 2 ≤ v`, then `f` is sub-Gaussian with
variance proxy `v` under every product probability measure. -/
theorem hasSubgaussianMGF_sub_integral_pi {v : ℝ≥0} (hf : AEMeasurable f (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ v) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi P) v (Measure.pi P) := by
  refine hasSubgaussianMGF_iff_hasSubgammaMGF.2 ⟨hasSubgammaMGF_sub_integral_pi hf hfc hc, ?_⟩
  have h := hasSubgammaMGF_integral_sub_pi hf (integrable_const (v : ℝ)) hfc hc
  simp only [integral_const, probReal_univ, one_smul, Real.toNNReal_coe] at h
  convert h using 1
  funext x
  simp

/-- The upper tail bound in Talagrand's inequality (van Handel, Remark 4.25). -/
theorem measureReal_integral_add_le_pi {v : ℝ≥0} (hf : AEMeasurable f (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤
      Real.exp (-t ^ 2 / (2 * v)) := by
  simpa [le_sub_iff_add_le', neg_div] using
    (hasSubgammaMGF_sub_integral_pi hf hfc hc).measureReal_ge_le ht

/-- The lower tail bound in Talagrand's inequality, with the mean of the squared weights
(van Handel, Remark 4.25). -/
theorem measureReal_le_integral_sub_pi {V : (∀ i, α i) → ℝ} (hf : AEMeasurable f (Measure.pi P))
    (hV : Integrable V (Measure.pi P))
    (hfc : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - f y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ V x) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ x, V x ∂Measure.pi P)) := by
  have hV0 : 0 ≤ ∫ x, V x ∂Measure.pi P := integral_nonneg_of_ae
    (hc.mono fun x hx => (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hx)
  have h := (hasSubgammaMGF_integral_sub_pi hf hV hfc hc).measureReal_ge_le ht
  simpa [Real.coe_toNNReal _ hV0, le_sub_comm, neg_div] using h

/-- **Lower tail for two functions**: if `f x - g y ≤ ∑ i, c i x * 1_{x i ≠ y i}` and the mean of
`V ≥ ∑ i, c i x ^ 2` is `v`, then `g` is below the mean of `f` by `t` with probability at most
`exp (-t ^ 2 / (2 v))`. With `f = g - b` this is a lower tail for a function that is one-sided
Lipschitz up to the additive error `b`. -/
theorem measureReal_le_integral_sub_pi_of_sub_le {g V : (∀ i, α i) → ℝ}
    (hf : Integrable f (Measure.pi P)) (hg : Integrable g (Measure.pi P))
    (hV : Integrable V (Measure.pi P))
    (hfg : ∀ᵐ x ∂Measure.pi P, ∀ y,
      f x - g y ≤ ∑ i, {i | x i ≠ y i}.indicator (fun i => c i x) i)
    (hc : ∀ᵐ x ∂Measure.pi P, ∑ i, c i x ^ 2 ≤ V x) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | g x ≤ ∫ y, f y ∂Measure.pi P - t} ≤
      Real.exp (-t ^ 2 / (2 * ∫ x, V x ∂Measure.pi P)) := by
  set A : Set (∀ i, α i) := {x | g x ≤ ∫ y, f y ∂Measure.pi P - t}
  have hA : NullMeasurableSet A (Measure.pi P) :=
    nullMeasurableSet_le hg.aemeasurable aemeasurable_const
  rcases eq_or_ne (Measure.pi P A) 0 with h0 | h0
  · simp [measureReal_def, h0, Real.exp_nonneg]
  have := cond_isProbabilityMeasure h0
  have hV0 : 0 ≤ᵐ[Measure.pi P] V :=
    hc.mono fun x hx => (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hx
  have hgν : Integrable g (Measure.pi P)[|A] := hg.restrict.smul_measure (by simpa using h0)
  have hmean : ∫ y, g y ∂(Measure.pi P)[|A] ≤ ∫ y, f y ∂Measure.pi P - t := by
    simpa using integral_mono_ae hgν (integrable_const _) (ae_cond_mem₀ hA)
  -- Conditioning on the event costs the relative entropy `L`, the negative logarithm of its
  -- probability.
  set L := -Real.log ((Measure.pi P).real A)
  have hL : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hent : klDiv (Measure.pi P)[|A] (Measure.pi P) = ENNReal.ofReal L := klDiv_cond_eq hA h0
  have key := le_sqrt_of_sq_ofReal_le (a := t) (D := ENNReal.ofReal L)
    (integral_nonneg_of_ae hV0) ENNReal.ofReal_ne_top
    ((weakTransportCost_pi_ne_sq_le P (Measure.pi P)[|A]).trans_eq (by rw [hent])) ?_
  · rw [ENNReal.toReal_ofReal hL] at key
    have hpos : 0 < (Measure.pi P).real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    rcases (integral_nonneg_of_ae hV0).eq_or_lt with h1 | h1
    · simp [← h1]
    · rw [← Real.log_le_iff_le_exp hpos, le_div_iff₀ (by positivity)]
      have h2 := pow_le_pow_left₀ ht key 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith
  rw [ofReal_integral_eq_lintegral_ofReal hV hV0]
  refine (pow_le_pow_left (ENNReal.ofReal_le_ofReal (le_sub_comm.1 hmean)) 2).trans ?_
  refine sq_ofReal_integral_sub_le_mul_weakTransportCost hf hgν hV.aemeasurable.ennreal_ofReal
    hV.lintegral_lt_top.ne (Finset.measurable_sum _ fun i _ =>
      (measurable_measure_apply_ne (measurable_pi_apply i)).pow_const 2) ?_
  filter_upwards [hfg, hc] with x hx hcx ρ _ hρ
  exact sq_ofReal_sub_integral_le hx hcx ρ hρ

end Pi

end ProbabilityTheory

end
