/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.CheegerConstant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.BobkovTypeInequality
import LeanMachineLearning.ForMathlib.Probability.IsoperimetricBoundaryMeasure
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Quantile.Median

/-!
# The Cheeger constant of a product measure

Let `ν i` be finitely many absolutely continuous probability measures on the line whose Cheeger
constants are at least `κ`. Then the Cheeger constant of the product measure is at least
`κ / (2 √6)`. The bound does not depend on the number of factors.

## The proof

The Cheeger constant itself does not pass to products in an obvious way. An inequality of the type
of Bobkov's inequality does: with `α (p) = κ p (1 - p) / √6` we show
`α (∫ f ∂ν) ≤ ∫ √(α (f) ^ 2 + f' ^ 2) ∂ν` on the line, and `BobkovTypeInequality.lean` gives the
same inequality for the product. It implies that the boundary measure of `A` is at least
`α (μ (A))`, and `p (1 - p) ≥ min (p, 1 - p) / 2`.

For the inequality on the line let `m` be a median and `s = |f - f (m)|`. Then
`p (1 - p) ≤ ∫ f (1 - f) ∂ν + ∫ s ^ 2 ∂ν` for `p = ∫ f ∂ν`, and the inequality for functions on the
line gives `κ ∫ s ^ 2 ∂ν ≤ 2 ∫ s |f'| ∂ν`. The rest is an elementary inequality that holds at each
point.

## Main results

* `ProbabilityTheory.iInf_cheegerConstant_div_le_cheegerConstant_map_pi`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.3.
-/

public section

open MeasureTheory Filter Set Metric Measure
open scoped Interval NNReal ENNReal Topology

namespace ProbabilityTheory

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The elementary inequality behind the constant `√6`. -/
private lemma add_div_five_le_sqrt {a s y : ℝ} (ha : a ≤ 1 / 4) (hs0 : 0 ≤ s)
    (hs : s ≤ 1) : a + (12 * s * y - s ^ 2) / 5 ≤ √(a ^ 2 + 6 * y ^ 2) := by
  obtain ⟨L, hL⟩ : ∃ L, L = (12 * s * y - s ^ 2) / 5 := ⟨_, rfl⟩
  rw [← hL]
  rcases le_total L 0 with h | h
  · exact (add_le_of_nonpos_right h).trans
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs
  have hq : 0 ≤ (300 - 288 * s ^ 2) * (6 * y ^ 2 - L ^ 2 - L / 2) := by
    have h0 : (300 - 288 * s ^ 2) * (6 * y ^ 2 - L ^ 2 - L / 2) =
        (((300 - 288 * s ^ 2) * y - (30 * s - 24 * s ^ 3)) ^ 2 +
          600 * s ^ 2 * (1 - s ^ 2)) / 50 := by
      rw [hL]; ring
    rw [h0]
    have := mul_nonneg (sq_nonneg s) (sub_nonneg.2 hs2)
    positivity
  have hq' : 0 ≤ 6 * y ^ 2 - L ^ 2 - L / 2 :=
    nonneg_of_mul_nonneg_right hq (by linarith only [hs2])
  refine Real.le_sqrt_of_sq_le ?_
  linarith only [hq', mul_le_mul_of_nonneg_right ha h]

/-- The elementary inequality in the form in which it is integrated. -/
private lemma mul_add_sub_le_sqrt {κ c a s d : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c)
    (hc6 : c ^ 2 * 6 = κ ^ 2) (ha : a ≤ 1 / 4) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    c * (a + 6 / (5 * κ) * (2 * s * d) - 1 / 5 * s ^ 2) ≤ √((c * |a|) ^ 2 + d ^ 2) := by
  have h := mul_le_mul_of_nonneg_left (add_div_five_le_sqrt (y := d / κ) ha hs0 hs) hc
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · field
  · congr 1
    have h6 : c ^ 2 * (6 * (d / κ) ^ 2) = d ^ 2 := by
      rw [← mul_assoc, hc6]
      field
    rw [mul_add, h6, mul_pow, sq_abs]

/-- A bound for the variance function of the mean. -/
private lemma integral_mul_one_sub_le {f : ℝ → ℝ} (hf : Continuous f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (∫ x, f x ∂P) * (1 - ∫ x, f x ∂P) ≤ ∫ x, f x * (1 - f x) ∂P + ∫ x, (f x - b) ^ 2 ∂P := by
  have hi : Integrable f P := .of_mem_Icc 0 1 hf.aemeasurable (.of_forall h01)
  have hi2 : Integrable (fun x => f x ^ 2) P := .of_mem_Icc 0 1 (by fun_prop)
    (.of_forall fun x => ⟨sq_nonneg _, pow_le_one₀ (h01 x).1 (h01 x).2⟩)
  have h1 : ∫ x, f x * (1 - f x) ∂P = ∫ x, f x ∂P - ∫ x, f x ^ 2 ∂P := by
    rw [← integral_sub hi hi2]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have hLp : MemLp f 2 P := .of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (h01 x).1).trans_le (h01 x).2)
  have h2 := variance_le_integral_sub_const_sq (μ := P) hf.aestronglyMeasurable b
  rw [variance_eq_sub hLp] at h2
  simp only [Pi.pow_apply] at h2
  rw [h1]
  linarith only [h2]

/-- The inequality for the square of the distance to the value at the median. -/
private lemma mul_integral_sq_sub_le {κ : ℝ≥0} (hκ : κ ≤ cheegerConstant P) {m : ℝ}
    (hm : P.IsMedian m) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {K : ℝ}
    (hK : ∀ x, |deriv f x| ≤ K) :
    κ * ∫ x, (f x - f m) ^ 2 ∂P ≤ ∫ x, 2 * |f x - f m| * |deriv f x| ∂P := by
  have hfc := hf.continuous
  have hdc := hf.continuous_deriv le_rfl
  have hs (x : ℝ) : |f x - f m| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [(h01 x).1, (h01 m).2], by linarith only [(h01 x).2, (h01 m).1]⟩
  have hd (x : ℝ) : HasDerivAt (fun x => (f x - f m) ^ 2) (2 * (f x - f m) * deriv f x) x := by
    simpa using ((hf.differentiable one_ne_zero x).hasDerivAt.sub_const (f m)).fun_pow 2
  have h := mul_lintegral_eNorm_sub_median_le (f := fun x => (f x - f m) ^ 2)
    (G := fun x => ‖2 * (f x - f m) * deriv f x‖ₑ) hm
    ((withDensity_mono (le_cheegerConstant_iff_ae_le_rnDeriv.1 hκ)).trans
      (withDensity_rnDeriv_le P volume)) (by fun_prop) fun x => by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
          (Continuous.intervalIntegrable (by fun_prop) _ _), ← eNorm_norm,
          intervalIntegral.norm_intervalIntegral_eq, eNorm_norm]
        exact eNorm_integral_le_lintegral_eNorm _
  have hi1 : Integrable (fun x => (f x - f m) ^ 2) P := .of_mem_Icc 0 1 (by fun_prop)
    (.of_forall fun x => ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (hs x)⟩)
  have hi2 : Integrable (fun x => 2 * |f x - f m| * |deriv f x|) P :=
    .of_mem_Icc 0 (2 * 1 * K) (by fun_prop) (.of_forall fun x => ⟨by positivity,
      mul_le_mul (mul_le_mul_of_nonneg_left (hs x) two_pos.le) (hK x) (abs_nonneg _) (by simp)⟩)
  have e1 (x : ℝ) : ‖(f x - f m) ^ 2 - (f m - f m) ^ 2‖ₑ = ENNReal.ofReal ((f x - f m) ^ 2) := by
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.eNorm_of_nonneg (sq_nonneg _)]
  have e2 (x : ℝ) : ‖2 * (f x - f m) * deriv f x‖ₑ =
      ENNReal.ofReal (2 * |f x - f m| * |deriv f x|) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_two]
  simp only [e1, e2] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (.of_forall fun x => by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul κ.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => by positivity)).1 h

/-- `𝔼 f (1 - 𝔼 f) ≥ 0` for a function with values in `[0, 1]`. -/
private lemma integral_mul_one_sub_integral_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) : 0 ≤ (∫ x, f x ∂P) * (1 - ∫ x, f x ∂P) := by
  have h := (convex_Icc (0 : ℝ) 1).integral_mem isClosed_Icc (.of_forall h01)
    (Integrable.of_mem_Icc 0 1 hf.aemeasurable (.of_forall h01) : Integrable f P)
  exact mul_nonneg h.1 (sub_nonneg.2 h.2)

/-- The inequality on the line. -/
private lemma mul_one_sub_integral_le_of_le_cheegerConstant {κ : ℝ≥0} (hκ0 : 0 < κ)
    (hκ : κ ≤ cheegerConstant P) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hK : ∃ K, ∀ x, |deriv f x| ≤ K) :
    κ / √6 * |(∫ x, f x ∂P) * (1 - ∫ x, f x ∂P)| ≤
      ∫ x, √((κ / √6 * |f x * (1 - f x)|) ^ 2 + deriv f x ^ 2) ∂P := by
  obtain ⟨K, hK⟩ := hK
  have hκ' : (0 : ℝ) < κ := hκ0
  have hfc := hf.continuous
  have hdc := hf.continuous_deriv le_rfl
  obtain ⟨m, hm⟩ : ∃ m, P.IsMedian m := ⟨_, isMedian_quantile_half P⟩
  have h1 := mul_integral_sq_sub_le hκ hm hf h01 hK
  have h2 := integral_mul_one_sub_le (P := P) hfc h01 (f m)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ / √6 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have hc6 : c ^ 2 * 6 = κ ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt (by norm_num)]
    field
  have h01' (x : ℝ) : f x * (1 - f x) ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨mul_nonneg (h01 x).1 (sub_nonneg.2 (h01 x).2), by linarith only [sq_nonneg (f x - 1 / 2)]⟩
  have hs (x : ℝ) : |f x - f m| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [(h01 x).1, (h01 m).2], by linarith only [(h01 x).2, (h01 m).1]⟩
  have hp (x : ℝ) : c * (f x * (1 - f x) + 6 / (5 * κ) * (2 * |f x - f m| * |deriv f x|) -
      1 / 5 * (f x - f m) ^ 2) ≤ √((c * |f x * (1 - f x)|) ^ 2 + deriv f x ^ 2) := by
    simpa only [sq_abs] using mul_add_sub_le_sqrt hκ' hc0.le hc6 (d := |deriv f x|) (h01' x).2
      (abs_nonneg _) (hs x)
  have hi0 : Integrable (fun x => f x * (1 - f x)) P :=
    .of_mem_Icc 0 (1 / 4) (by fun_prop) (.of_forall h01')
  have hi1 : Integrable (fun x => (f x - f m) ^ 2) P := .of_mem_Icc 0 1 (by fun_prop)
    (.of_forall fun x => ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (hs x)⟩)
  have hi2 : Integrable (fun x => 2 * |f x - f m| * |deriv f x|) P :=
    .of_mem_Icc 0 (2 * 1 * K) (by fun_prop) (.of_forall fun x => ⟨by positivity,
      mul_le_mul (mul_le_mul_of_nonneg_left (hs x) two_pos.le) (hK x) (abs_nonneg _) (by simp)⟩)
  have hi3 : Integrable (fun x => √((c * |f x * (1 - f x)|) ^ 2 + deriv f x ^ 2)) P := by
    refine .of_mem_Icc 0 √((c * (1 / 4)) ^ 2 + K ^ 2) (by fun_prop) (.of_forall fun x =>
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (add_le_add ?_ (sq_le_sq.2 ((hK x).trans
        (le_abs_self K))))⟩)
    rw [abs_of_nonneg (h01' x).1]
    exact pow_le_pow_left₀ (mul_nonneg hc0.le (h01' x).1)
      (mul_le_mul_of_nonneg_left (h01' x).2 hc0.le) 2
  have hint := integral_mono (((hi0.add (hi2.const_mul (6 / (5 * κ)))).sub
    (hi1.const_mul (1 / 5))).const_mul c) hi3 hp
  rw [integral_const_mul, integral_sub' (hi0.add (hi2.const_mul _)) (hi1.const_mul _),
    integral_add' hi0 (hi2.const_mul _)] at hint
  simp only [integral_const_mul] at hint
  rw [← hc, abs_of_nonneg (integral_mul_one_sub_integral_nonneg hfc h01)]
  refine (mul_le_mul_of_nonneg_left (h2.trans ?_) hc0.le).trans hint
  have h3 := (le_div_iff₀' hκ').2 h1
  have h4 : 6 / (5 * κ) * ∫ x, 2 * |f x - f m| * |deriv f x| ∂P =
      6 / 5 * ((∫ x, 2 * |f x - f m| * |deriv f x| ∂P) / κ) := by field
  rw [h4]
  linarith only [h3]

/-- **The Cheeger constant of a product measure** (Boucheron, Lugosi and Massart, Exercise 10.3) is
at least `1 / (2 √6)` times the infimum of the Cheeger constants of the factors. The factors can be
different from each other. The product measure is taken along any orthonormal basis of a real inner
product space, and it is assumed that the factors are absolutely continuous. -/
theorem iInf_cheegerConstant_div_le_cheegerConstant_map_pi {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ν i ≪ volume) :
    (⨅ i, cheegerConstant (ν i)) / (2 * NNReal.sqrt 6) ≤
      cheegerConstant ((Measure.pi ν).map fun x => ∑ i, x i • b i) := by
  have hfin : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  have hT : Continuous fun x : ι → ℝ => ∑ i, x i • b i := by fun_prop
  have : IsProbabilityMeasure ((Measure.pi ν).map fun x => ∑ i, x i • b i) :=
    (isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hac : (Measure.pi ν).map (fun x => ∑ i, x i • b i) ≪ volume := by
    have h : (fun x : ι → ℝ => ∑ i, x i • b i) = b.repr.symm ∘ WithLp.toLp 2 := by
      ext x
      exact b.sum_repr_symm (WithLp.toLp 2 x)
    rw [← (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp ι)).map_eq, ← h]
    exact (AbsolutelyContinuous.pi hν).map hT.measurable
  have h6 : (2 * NNReal.sqrt 6 : ℝ≥0) ≠ 0 := by positivity
  refine ENNReal.div_le_of_le_mul (ENNReal.le_of_forall_nnreal_lt fun κ hκ => ?_)
  rcases eq_zero_or_pos κ with rfl | hκ0
  · simp
  have hα : Continuous fun x : ℝ => κ / √6 * |x * (1 - x)| := by fun_prop
  have hαn (x : ℝ) : 0 ≤ κ / √6 * |x * (1 - x)| := by positivity
  have h := ofReal_le_cheegerConstant_of_apply_le (μ := (Measure.pi ν).map fun x => ∑ i, x i • b i)
    (α := fun x => κ / √6 * |x * (1 - x)|) (c := (κ / (2 * NNReal.sqrt 6) : ℝ≥0)) (fun p hp => ?_)
    fun A _ => ofReal_apply_le_liminf_measure_thickening_sdiff hα hαn (by simp) (by simp)
      (fun f ⟨K, hf⟩ h01 => apply_integral_le_of_lipschitzWith hac hα hαn
        (fun g hg hg01 hgK => apply_integral_map_pi_orthonormalBasis_le b hα hαn ν
          (fun i g hg hg01 hgK => mul_one_sub_integral_le_of_le_cheegerConstant hκ0
            (hκ.le.trans (iInf_le _ i)) hg hg01 hgK) hg hg01 hgK) hf h01) A
  · rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_div h6, ENNReal.div_le_iff (by simp)
      (by finiteness)] at h
    simpa using h
  · have hq : min p (1 - p) ≤ 2 * (p * (1 - p)) := by
      rcases le_total p (1 - p) with h | h
      · rw [min_eq_left h]
        nlinarith only [hp.1, h]
      · rw [min_eq_right h]
        nlinarith only [hp.2, h]
    refine (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      two_pos.le)) (NNReal.coe_nonneg _)).trans_eq ?_
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt]
    field

end ProbabilityTheory
