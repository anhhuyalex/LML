/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import LeanMachineLearning.ForMathlib.Probability.InfConvolutionInequality
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.WeightedPrekopaLeindler

/-!
# The quadratic transportation inequality for uniformly log-concave measures

Let `H` be `m`-strongly convex on a convex set `C` of a finite-dimensional normed space, `m > 0`,
and let `μ` be the probability measure with density proportional to `exp (-H)` on `C`. Then
`W₂(ν, μ)² ≤ (2 / m) D(ν ‖ μ)` for all probability measures `ν`, whatever the dimension and the
norm. For the standard Gaussian measure this is Talagrand's inequality.

The proof is that of Bobkov and Ledoux. The Prékopa--Leindler inequality at the weight `s`, for the
functions `(1 - s) Q f` and `-s f`, where `Q f` is the inf-convolution of `f` with the cost
`m d² / 2`, gives `∫ exp ((1 - s) Q f) dμ ≤ exp ((1 - s) ∫ f dμ)`. For `s → 0` this is the
inf-convolution inequality, which is equivalent to the transportation inequality.

## Main results

* `MeasureTheory.lintegral_exp_iInf_le_of_strongConvexOn`: the inf-convolution inequality.
* `MeasureTheory.sq_wassersteinEDist_two_le_of_strongConvexOn`: the transportation inequality.

## References

* R. van Handel, *Probability in High Dimension*, Section 4.4 and Problem 4.14.
* S. G. Bobkov, M. Ledoux, *From Brunn-Minkowski to Brascamp-Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000), 1028-1052.
-/

open InformationTheory MeasureTheory Real Set Filter TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Topology

public section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E}
  {H : E → ℝ} {m : ℝ≥0} {s : ℝ}

/-- Removing the power in the Prékopa--Leindler inequality. -/
private theorem le_ofReal_exp_of_rpow_mul_le_one {A : ℝ≥0∞} {c : ℝ} (hs0 : 0 < s)
    (h : A ^ s * ENNReal.ofReal (exp (-(s * c))) ≤ 1) : A ≤ ENNReal.ofReal (exp c) := by
  rw [← ENNReal.rpow_le_rpow_iff hs0, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  have h1 : ENNReal.ofReal (exp (-(s * c))) * ENNReal.ofReal (exp (c * s)) = 1 := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    simp [mul_comm c s]
  calc A ^ s = A ^ s * ENNReal.ofReal (exp (-(s * c))) * ENNReal.ofReal (exp (c * s)) := by
        rw [mul_assoc, h1, mul_one]
    _ ≤ _ := mul_le_of_le_one_left' h

/-- One step of the transportation inequality: the inf-convolution inequality for `(1 - s) Q f`. -/
private theorem lintegral_exp_mul_iInf_le_of_strongConvexOn (hH : StrongConvexOn C m H)
    (hm : m ≠ 0) (hμ : IsProbabilityMeasure ((μ₀.restrict C).tilted fun x ↦ -H x))
    (f : E →ᵇ ℝ) (hb : ∀ x, BddBelow (range fun y ↦ f y + dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0)))
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ x, ENNReal.ofReal (exp ((1 - s) * ⨅ y, (f y + dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0))))
        ∂(μ₀.restrict C).tilted (fun x ↦ -H x) ≤
      ENNReal.ofReal (exp ((1 - s) * ∫ x, f x ∂(μ₀.restrict C).tilted fun x ↦ -H x)) := by
  set μ := (μ₀.restrict C).tilted fun x ↦ -H x
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have key := lintegral_exp_rpow_mul_lintegral_exp_rpow_le_of_strongConvexOn (μ₀ := μ₀) hH hs0 hs1
    (a := fun x ↦ (1 - s) * ⨅ y, (f y + dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0))) (b := fun y ↦ -s * f y)
    (g := fun _ ↦ 0) measurable_const fun x y ↦ by
      have h1 := ciInf_le (hb x) y
      have h2 : dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0) = m / 2 * ‖x - y‖ ^ 2 := by
        rw [dist_eq_norm]
        push_cast
        field_simp
      simp only [h2] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hs0 h1s).le]
  simp only [exp_zero, ENNReal.ofReal_one, lintegral_one] at key
  rw [measure_univ] at key
  -- Jensen's inequality for the second factor.
  have hexp : Integrable (fun y ↦ exp (-s * f y)) μ :=
    .of_mem_Icc 0 (exp (s * ‖f‖)) (f.continuous.measurable.const_mul _).exp.aemeasurable
      (ae_of_all _ fun y ↦ ⟨(exp_pos _).le, exp_le_exp.2 (by nlinarith [f.neg_norm_le_apply y])⟩)
  have hJ : ENNReal.ofReal (exp (-s * ∫ y, f y ∂μ)) ≤
      ∫⁻ y, ENNReal.ofReal (exp (-s * f y)) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x ↦ (exp_pos _).le),
      ← integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
      (by simp) ((f.integrable μ).const_mul _) hexp)
  refine le_ofReal_exp_of_rpow_mul_le_one hs0 (le_trans (mul_le_mul_right ?_ _) key)
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hJ h1s.le)
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  congr 2
  ring

/-- Letting the weight `s` tend to `0` in the inequality for `(1 - s) Q`, by Fatou's lemma. -/
private theorem lintegral_exp_le_of_forall_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Ω → ℝ} (hQ : Measurable Q) {c : ℝ}
    (h : ∀ s : ℝ, 0 < s → s < 1 →
      ∫⁻ x, ENNReal.ofReal (exp ((1 - s) * Q x)) ∂μ ≤ ENNReal.ofReal (exp ((1 - s) * c))) :
    ∫⁻ x, ENNReal.ofReal (exp (Q x)) ∂μ ≤ ENNReal.ofReal (exp c) := by
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + 1)
  have hs1 (n : ℕ) : s n < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hs : Tendsto (fun n ↦ 1 - s n) atTop (𝓝 1) := by
    simpa [s] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_sub 1
  have hlim (c : ℝ) : Tendsto (fun n ↦ ENNReal.ofReal (exp ((1 - s n) * c))) atTop
      (𝓝 (ENNReal.ofReal (exp c))) := by
    simpa using ENNReal.tendsto_ofReal ((continuous_exp.tendsto _).comp (hs.mul_const c))
  calc _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (exp ((1 - s n) * Q x))) atTop ∂μ :=
        lintegral_congr fun x ↦ (hlim _).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le fun n ↦ (hQ.const_mul _).exp.ennreal_ofReal
    _ ≤ _ := liminf_le_liminf (.of_forall fun n ↦ h (s n) (by positivity) (hs1 n))
    _ = _ := (hlim _).liminf_eq

/-- **The inf-convolution inequality for uniformly log-concave measures**: if `H` is `m`-strongly
convex on `C` and `μ` has density proportional to `exp (-H)` on `C`, then
`∫ exp (⨅ y, f y + m d(x, y)² / 2) dμ(x) ≤ exp (∫ f dμ)` for all bounded continuous `f`. -/
theorem lintegral_exp_iInf_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    (hμ : IsProbabilityMeasure ((μ₀.restrict C).tilted fun x ↦ -H x)) (f : E →ᵇ ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (f y + dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0))))
        ∂(μ₀.restrict C).tilted (fun x ↦ -H x) ≤
      ENNReal.ofReal (exp (∫ x, f x ∂(μ₀.restrict C).tilted fun x ↦ -H x)) := by
  have hb (x : E) : BddBelow (range fun y ↦ f y + dist x y ^ 2 / (2 * m⁻¹ : ℝ≥0)) :=
    ⟨-‖f‖, forall_mem_range.2 fun y ↦
      (f.neg_norm_le_apply y).trans (le_add_of_nonneg_right (by positivity))⟩
  exact lintegral_exp_le_of_forall_one_sub
    (upperSemicontinuous_ciInf hb fun y ↦ Continuous.upperSemicontinuous (by fun_prop)).measurable
    fun s hs0 hs1 ↦ lintegral_exp_mul_iInf_le_of_strongConvexOn hH hm hμ f hb hs0 hs1

/-- **The quadratic transportation inequality for uniformly log-concave measures.** Let `H` be
`m`-strongly convex on the convex set `C`, `m > 0`, and let `μ` have density proportional to
`exp (-H)` on `C`. Then `W₂(ν, μ)² ≤ (2 / m) D(ν ‖ μ)` for every probability measure `ν`. The norm
is arbitrary. -/
theorem sq_wassersteinEDist_two_le_of_strongConvexOn (hH : StrongConvexOn C m H) (hm : m ≠ 0)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν ((μ₀.restrict C).tilted fun x ↦ -H x) ^ 2 ≤
      2 * ((m⁻¹ : ℝ≥0) : ℝ≥0∞) * klDiv ν ((μ₀.restrict C).tilted fun x ↦ -H x) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  rcases eq_or_ne (klDiv ν ((μ₀.restrict C).tilted fun x ↦ -H x)) ∞ with hν | hν
  · rw [hν, ENNReal.mul_top (by simp [hm])]
    exact le_top
  have hμ : IsProbabilityMeasure ((μ₀.restrict C).tilted fun x ↦ -H x) :=
    (eq_zero_or_isProbabilityMeasure _).resolve_left fun h ↦ IsProbabilityMeasure.ne_zero ν
      (Measure.absolutelyContinuous_zero_iff.1 (h ▸ (klDiv_ne_top_iff.1 hν).1))
  have hκ : (2 * m⁻¹ : ℝ≥0) ≠ 0 := by positivity
  have hc : Continuous fun z : E × E ↦ dist z.1 z.2 ^ 2 / (2 * m⁻¹ : ℝ≥0) := by fun_prop
  have hdual := (forall_transportCost_le_klDiv_iff_iInf (fun z ↦ by positivity) hc).2
    (lintegral_exp_iInf_le_of_strongConvexOn hH hm hμ) ν inferInstance hν
  simpa using (wassersteinEDist_rpow_le_mul_klDiv_iff (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    hκ ν).2 (by simpa using hdual)

end MeasureTheory

end
