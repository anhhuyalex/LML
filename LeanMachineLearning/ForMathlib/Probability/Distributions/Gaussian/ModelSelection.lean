/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpTailMean
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.BorellTIS

/-!
# Model selection by penalized least squares with Gaussian noise

Let `W` be a centered Gaussian process on `T`, let `D ≥ 0` be a loss on `T` with
`Var (W t - W u) ≤ (D t + D u)²`, and let `S m`, `m : M`, be countably many subsets of `T`, the
models. An estimator which almost minimizes `D² - 2 ε W + pen` has a mean quadratic loss of at most
a constant times the best value of `D² + pen`, plus `ε²`, provided that the penalty `pen m`
dominates `ε 𝔼 sup_{S m} W` and `ε²` times the weight of the model.

The proof compares the increments `W t - W t₀` over one model with `((D t₀ + D t)² + y²) / 2`. The
supremum of the quotient is concentrated around its mean by the Borell-TIS inequality.

## Main results

* `ProbabilityTheory.IsGaussianProcess.lintegral_sq_loss_le_of_penalized`: the bound for a general
  loss.
* `ProbabilityTheory.IsGaussianProcess.integral_norm_sub_sq_le_of_penalized`: the bound for
  penalized least squares in an inner product space.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 5.7.
-/

public section

open MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean of the positive part of a centered variable is at most half its standard deviation. -/
private theorem integral_max_zero_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h0 : P[X] = 0) {σ : ℝ} (hσ : 0 ≤ σ) (hV : Var[X; P] ≤ σ ^ 2) :
    ∫ ω, max (X ω) 0 ∂P ≤ σ / 2 := by
  have hi : Integrable X P := hX.integrable one_le_two
  have h1 : ∫ ω, max (X ω) 0 ∂P = (∫ ω, |X ω| ∂P) / 2 := by
    have h2 (ω) : max (X ω) 0 = (X ω + |X ω|) / 2 := by
      rcases le_total (X ω) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
    simp only [h2]
    rw [integral_div, integral_add hi hi.abs, h0, zero_add]
  have h3 := sq_integral_abs_le_integral_sq hX.integrable_sq
  rw [variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable h0] at hV
  rw [h1]
  linarith [le_of_abs_le (abs_le_of_sq_le_sq (h3.trans hV) hσ)]

variable {W : T → Ω → ℝ} {D : T → ℝ}

/-- The weight which normalizes the increments of the process. -/
private theorem inv_weight_le {a d t y : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hd : 0 ≤ d) (hdt : d ≤ t) :
    (((a + t) ^ 2 + y ^ 2) / 2)⁻¹ ≤ (((a + d) ^ 2 + y ^ 2) / 2)⁻¹ := by
  gcongr

section OneModel

variable [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

/-- The mean of the normalized supremum. -/
private theorem integral_iSup_weighted_le [Nonempty T] (hW : IsGaussianProcess W P)
    {X₀ : Ω → ℝ} {a y : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hD : ∀ t, 0 ≤ D t)
    (h0 : ∀ t, P[W t] = 0) (hX0 : P[X₀] = 0) (hX₀ : MemLp X₀ 2 P)
    (hV : ∀ t, Var[W t - X₀; P] ≤ (a + D t) ^ 2)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t ↦ W t ω))
    (hi : Integrable (fun ω ↦ ⨆ t, (((a + D t) ^ 2 + y ^ 2) / 2)⁻¹ * (W t ω - X₀ ω)) P) :
    ∫ ω, ⨆ t, (((a + D t) ^ 2 + y ^ 2) / 2)⁻¹ * (W t ω - X₀ ω) ∂P ≤
      2 * (∫ ω, ⨆ t, W t ω ∂P) / y ^ 2 + 1 / (2 * y) := by
  have := hW.isProbabilityMeasure
  have hM : Integrable (fun ω ↦ ⨆ t, W t ω) P :=
    hW.integrable_iSup_of_continuous hcont hbdd (hW.bddAbove_range_variance h0 hbdd)
  have hWi (t) : MemLp (W t) 2 P := (hW.hasGaussianLaw_eval t).memLp_two
  set Δ := ∫ ω, ⨆ t, W t ω ∂P
  have hDb : BddBelow (range D) := ⟨0, forall_mem_range.2 hD⟩
  set d := ⨅ t, D t
  have hd : 0 ≤ d := le_ciInf hD
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨u, hu⟩ : ∃ u, D u < d + y ^ 2 * η :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right d (by positivity))
  have hWu := (hWi u).integrable one_le_two
  set c := (((a + d) ^ 2 + y ^ 2) / 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcy : c ≤ 2 / y ^ 2 := by
    rw [hc, inv_div]
    gcongr
    linarith [sq_nonneg (a + d)]
  have hcad : c * (a + d) ≤ 1 / y := by
    rw [hc, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hy]
    linarith [sq_nonneg (a + d - y)]
  have hpt : ∀ᵐ ω ∂P, ⨆ t, (((a + D t) ^ 2 + y ^ 2) / 2)⁻¹ * (W t ω - X₀ ω) ≤
      c * ((⨆ t, W t ω) - W u ω + max (W u ω - X₀ ω) 0) := by
    filter_upwards [hbdd] with ω hω
    refine ciSup_le fun t ↦ ?_
    have h1 : W t ω - X₀ ω ≤ (⨆ t, W t ω) - W u ω + max (W u ω - X₀ ω) 0 := by
      linarith [le_ciSup hω t, le_max_left (W u ω - X₀ ω) 0]
    have h2 : 0 ≤ (⨆ t, W t ω) - W u ω + max (W u ω - X₀ ω) 0 :=
      add_nonneg (sub_nonneg.2 (le_ciSup hω u)) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (inv_weight_le hy ha hd (ciInf_le hDb t)) h2)
  have hmax : ∫ ω, max (W u ω - X₀ ω) 0 ∂P ≤ (a + D u) / 2 := by
    refine integral_max_zero_le ((hWi u).sub hX₀) ?_ (add_nonneg ha (hD u)) (hV u)
    simp only [Pi.sub_apply]
    rw [integral_sub hWu (hX₀.integrable one_le_two), h0, hX0, sub_zero]
  have hmi := (hWu.sub (hX₀.integrable one_le_two)).pos_part
  have hΔ : 0 ≤ Δ := by
    rw [← h0 u]
    exact integral_mono_ae hWu hM (hbdd.mono fun ω hω ↦ le_ciSup hω u)
  calc _ ≤ ∫ ω, c * ((⨆ t, W t ω) - W u ω + max (W u ω - X₀ ω) 0) ∂P :=
        integral_mono_ae hi (((hM.sub hWu).add hmi).const_mul c) hpt
    _ = c * (Δ + ∫ ω, max (W u ω - X₀ ω) 0 ∂P) := by
        rw [integral_const_mul, integral_add (f := fun ω ↦ (⨆ t, W t ω) - W u ω)
          (g := fun ω ↦ max (W u ω - X₀ ω) 0) (hM.sub hWu) hmi, integral_sub hM hWu]
        simp only [h0, sub_zero, Δ]
    _ ≤ c * (Δ + (a + d + y ^ 2 * η) / 2) := by gcongr; linarith
    _ = c * Δ + c * (a + d) / 2 + c * (y ^ 2 * η) / 2 := by ring
    _ ≤ 2 / y ^ 2 * Δ + 1 / y / 2 + 2 / y ^ 2 * (y ^ 2 * η) / 2 := by gcongr
    _ = _ := by field_simp

/-- **The normalized increments over one model.** -/
private theorem measureReal_exists_lt_weighted_le (hW : IsGaussianProcess W P)
    {X₀ : Ω → ℝ} {a y x : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hx : 0 ≤ x) (hD : ∀ t, 0 ≤ D t)
    (hDc : Continuous D) (h0 : ∀ t, P[W t] = 0) (hX0 : P[X₀] = 0) (hX₀ : MemLp X₀ 2 P)
    (hG : IsGaussianProcess (fun t ω ↦ W t ω - X₀ ω) P)
    (hV : ∀ t, Var[W t - X₀; P] ≤ (a + D t) ^ 2)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t ↦ W t ω)) :
    P.real {ω | ∃ t, ((a + D t) ^ 2 + y ^ 2) / 2 *
      (2 * (∫ ω, ⨆ t, W t ω ∂P) / y ^ 2 + (1 / 2 + √(2 * x)) / y) < W t ω - X₀ ω} ≤ exp (-x) := by
  have := hW.isProbabilityMeasure
  cases isEmpty_or_nonempty T
  · simp [exp_nonneg]
  set f : T → Ω → ℝ := fun t ω ↦ (((a + D t) ^ 2 + y ^ 2) / 2)⁻¹ * (W t ω - X₀ ω) with hf
  have hfG : IsGaussianProcess f P := hG.smul fun t ↦ (((a + D t) ^ 2 + y ^ 2) / 2)⁻¹
  have hfV (t) : Var[f t; P] ≤ ((y ^ 2)⁻¹).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity), hf, variance_const_mul]
    have hq : 0 < ((a + D t) ^ 2 + y ^ 2) / 2 := by positivity
    have h1 : (a + D t) * y ≤ ((a + D t) ^ 2 + y ^ 2) / 2 := by
      linarith [sq_nonneg (a + D t - y)]
    have h2 : ((a + D t) * y) ^ 2 ≤ (((a + D t) ^ 2 + y ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (add_nonneg ha (hD t)) hy.le) h1 2
    refine (mul_le_mul_of_nonneg_left (hV t) (by positivity)).trans ?_
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_pow _ _ 2).symm.trans_le h2
  have hfc : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω := hcont.mono fun ω hω ↦ by
    refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t ↦ ?_) (hω.sub continuous_const)
    positivity
  have hfb : ∀ᵐ ω ∂P, BddAbove (range fun t ↦ f t ω) := hbdd.mono fun ω hω ↦ by
    obtain ⟨B, hB⟩ := hω
    refine ⟨((0 ^ 2 + y ^ 2) / 2)⁻¹ * max (B - X₀ ω) 0, forall_mem_range.2 fun t ↦ ?_⟩
    have h1 : W t ω - X₀ ω ≤ max (B - X₀ ω) 0 :=
      (sub_le_sub_right (hB (mem_range_self t)) _).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
    have := add_nonneg ha (hD t)
    gcongr
  have hfv : BddAbove (range fun t ↦ Var[f t; P]) := ⟨_, forall_mem_range.2 hfV⟩
  have hsub := (hfG.hasSubgaussianMGF_iSup_sub_integral_of_continuous hfc hfb hfv).mono
    (Real.toNNReal_le_iff_le_coe.2 (ciSup_le hfV))
  have hE := integral_iSup_weighted_le hW hy ha hD h0 hX0 hX₀ hV hcont hbdd
    (hfG.integrable_iSup_of_continuous hfc hfb hfv)
  have htail := hsub.measure_ge_le (ε := √(2 * x) / y) (by positivity)
  have hexp : -(√(2 * x) / y) ^ 2 / (2 * (((y ^ 2)⁻¹).toNNReal : ℝ)) = -x := by
    rw [Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hexp] at htail
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans htail
  filter_upwards [hfb] with ω hω ⟨t, ht⟩
  have hq : 0 < ((a + D t) ^ 2 + y ^ 2) / 2 := by positivity
  have h1 : 2 * (∫ ω, ⨆ t, W t ω ∂P) / y ^ 2 + (1 / 2 + √(2 * x)) / y < f t ω := by
    rw [hf]
    exact (lt_inv_mul_iff₀ hq).2 ht
  have h2 : (1 / 2 + √(2 * x)) / y = 1 / (2 * y) + √(2 * x) / y := by field_simp
  have h3 := le_ciSup hω t
  change √(2 * x) / y ≤ (⨆ t, f t ω) - ∫ ω', ⨆ t, f t ω' ∂P
  linarith

end OneModel

/-- The bound for the penalty, with `X = ε √(2 x)`, `Q = ε p` and `E = √(2 ε Δ)`. -/
private theorem penalty_algebra {q X Q E : ℝ} (hq : 1 < q) (hX : 0 ≤ X) (hE : 0 ≤ E) :
    q ^ 2 * (X + Q) ^ 2 + E ^ 2 + (X + Q) * (q * E) ≤
      q ^ 4 * (E ^ 2 + X ^ 2 + E * X) + 9 / 4 * (q ^ 4) ^ 2 / (q ^ 4 - 1) * Q ^ 2 := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hq4 : 1 < q ^ 4 := one_lt_pow₀ hq four_ne_zero
  have hq14 : q ≤ q ^ 4 := le_self_pow₀ hq.le four_ne_zero
  have h1 : q ^ 2 * (X + Q) ^ 2 ≤ q ^ 4 * X ^ 2 + q ^ 4 / (q ^ 2 - 1) * Q ^ 2 := by
    have h : q ^ 4 * X ^ 2 + q ^ 4 / (q ^ 2 - 1) * Q ^ 2 - q ^ 2 * (X + Q) ^ 2 =
        q ^ 2 / (q ^ 2 - 1) * ((q ^ 2 - 1) * X - Q) ^ 2 := by
      field_simp [(sub_pos.2 hq2).ne']
      ring
    have : 0 ≤ q ^ 2 / (q ^ 2 - 1) * ((q ^ 2 - 1) * X - Q) ^ 2 :=
      mul_nonneg (div_nonneg (by positivity) (sub_pos.2 hq2).le) (sq_nonneg _)
    linarith
  have h2 : X * (q * E) ≤ q ^ 4 * (E * X) := by
    have := mul_le_mul_of_nonneg_right hq14 (mul_nonneg hE hX)
    linarith
  have h3 : Q * (q * E) ≤ (q ^ 4 - 1) * E ^ 2 + q ^ 2 / (4 * (q ^ 4 - 1)) * Q ^ 2 := by
    have h : (q ^ 4 - 1) * E ^ 2 + q ^ 2 / (4 * (q ^ 4 - 1)) * Q ^ 2 - Q * (q * E) =
        ((q ^ 4 - 1) * E - q * Q / 2) ^ 2 / (q ^ 4 - 1) := by
      field_simp [(sub_pos.2 hq4).ne']
      ring
    have := div_nonneg (sq_nonneg ((q ^ 4 - 1) * E - q * Q / 2)) (sub_pos.2 hq4).le
    linarith
  have h4 : q ^ 4 / (q ^ 2 - 1) + q ^ 2 / (4 * (q ^ 4 - 1)) ≤
      9 / 4 * (q ^ 4) ^ 2 / (q ^ 4 - 1) := by
    have h5 : q ^ 4 / (q ^ 2 - 1) = q ^ 4 * (q ^ 2 + 1) / (q ^ 4 - 1) := by
      rw [div_eq_div_iff (sub_pos.2 hq2).ne' (sub_pos.2 hq4).ne']
      ring
    have h6 : q ^ 2 / (4 * (q ^ 4 - 1)) = q ^ 2 / 4 / (q ^ 4 - 1) := by rw [div_div]
    rw [h5, h6, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hq4).le
    have h7 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq.le (by norm_num)
    have h8 : q ^ 4 * (q ^ 2 + 1) ≤ q ^ 4 * (2 * q ^ 4) := by gcongr; linarith
    have h9 : q ^ 4 ≤ (q ^ 4) ^ 2 := le_self_pow₀ hq4.le two_ne_zero
    linarith
  have h10 := mul_le_mul_of_nonneg_right h4 (sq_nonneg Q)
  linarith

/-- The scale `y` at which the normalized increments are at most `1 / (ε q²)`, and the comparison
of `y² / q²` with the penalty. -/
private theorem exists_scale {q ε x p Δ : ℝ} (hq : 1 < q) (hε : 0 < ε) (hx : 0 ≤ x) (hp : 0 < p)
    (hΔ : 0 ≤ Δ) :
    ∃ y, 0 < y ∧ ε * (2 * Δ / y ^ 2 + (√(2 * x) + p) / y) ≤ 1 / q ^ 2 ∧
      y ^ 2 / q ^ 2 ≤ 2 * q ^ 4 * ε * (Δ + ε * x + √(Δ * (ε * x))) +
        9 / 4 * (q ^ 4) ^ 2 / (q ^ 4 - 1) * (ε * p) ^ 2 := by
  have hq0 : 0 < q := one_pos.trans hq
  set X := ε * √(2 * x) with hX
  set E := √(2 * ε * Δ) with hE
  have hX2 : X ^ 2 = 2 * ε * (ε * x) := by
    rw [hX, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hE2 : E ^ 2 = 2 * ε * Δ := Real.sq_sqrt (by positivity)
  have hEX : E * X = 2 * ε * √(Δ * (ε * x)) := by
    have h : (E * X) ^ 2 = (2 * ε * √(Δ * (ε * x))) ^ 2 := by
      simp only [mul_pow, hE2, hX2, Real.sq_sqrt (show 0 ≤ Δ * (ε * x) by positivity)]
      ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h
  set b := q ^ 2 * (X + ε * p) with hb
  have hb0 : 0 < b := by positivity
  set c := q * E with hc
  have hc0 : 0 ≤ c := by positivity
  have hy2 : 0 < b ^ 2 + c ^ 2 + b * c := by positivity
  refine ⟨√(b ^ 2 + c ^ 2 + b * c), Real.sqrt_pos.2 hy2, ?_, ?_⟩
  · set y := √(b ^ 2 + c ^ 2 + b * c)
    have hy : 0 < y := Real.sqrt_pos.2 hy2
    have hys : y ^ 2 = b ^ 2 + c ^ 2 + b * c := Real.sq_sqrt hy2.le
    have hyb : y ≤ b + c := Real.sqrt_le_iff.2 ⟨by positivity, by linarith [mul_nonneg hb0.le hc0]⟩
    have h1 : c ^ 2 + b * y ≤ y ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hyb hb0.le]
    have h2 : ε * (2 * Δ / y ^ 2 + (√(2 * x) + p) / y) = (c ^ 2 + b * y) / y ^ 2 / q ^ 2 := by
      simp only [hc, mul_pow, hE2, hb, hX]
      field_simp
    rw [h2]
    gcongr
    exact (div_le_one (by positivity)).2 h1
  · rw [Real.sq_sqrt hy2.le]
    have h := penalty_algebra (Q := ε * p) hq (by positivity : 0 ≤ X)
      (by positivity : 0 ≤ E)
    have h1 : (b ^ 2 + c ^ 2 + b * c) / q ^ 2 =
        q ^ 2 * (X + ε * p) ^ 2 + E ^ 2 + (X + ε * p) * (q * E) := by
      rw [hb, hc]
      field_simp
    rw [h1]
    refine h.trans (le_of_eq ?_)
    rw [hE2, hX2, hEX]
    ring

/-- The conclusion for the loss `t` of the estimator, on the event with the bound for the
increments. -/
private theorem sq_le_of_basic_inequality {q a t R H : ℝ} (hq : 1 < q) (hR : 0 ≤ R)
    (h : t ^ 2 ≤ a ^ 2 + (a + t) ^ 2 / q ^ 2 + R + H) (hH : 0 ≤ H) :
    t ^ 2 ≤ 16 * (q ^ 4) ^ 2 / (q ^ 4 - 1) ^ 2 * a ^ 2 + 4 * q ^ 4 / (q ^ 4 - 1) * (R + H) := by
  have hq0 : 0 < q := one_pos.trans hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq4 : 0 < q ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ hq four_ne_zero)
  have h1 : (a + t) ^ 2 / q ^ 2 ≤ t ^ 2 / q + a ^ 2 / (q * (q - 1)) := by
    have h2 : t ^ 2 / q + a ^ 2 / (q * (q - 1)) - (a + t) ^ 2 / q ^ 2 =
        ((q - 1) * t - a) ^ 2 / (q ^ 2 * (q - 1)) := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg ((q - 1) * t - a)) (mul_pos (sq_pos_of_pos hq0) hq1).le
    linarith
  have hG : q / (q - 1) ≤ 4 * q ^ 4 / (q ^ 4 - 1) := by
    rw [div_le_div_iff₀ hq1 hq4]
    have h3 : q ^ 4 - 1 = (q - 1) * (q ^ 3 + q ^ 2 + q + 1) := by ring
    have h4 : q ^ 3 + q ^ 2 + q + 1 ≤ 4 * q ^ 3 := by
      linarith [pow_le_pow_right₀ hq.le (show 2 ≤ 3 by norm_num),
        le_self_pow₀ hq.le three_ne_zero, one_le_pow₀ (n := 3) hq.le]
    rw [h3]
    calc q * ((q - 1) * (q ^ 3 + q ^ 2 + q + 1)) ≤ q * ((q - 1) * (4 * q ^ 3)) := by gcongr
      _ = _ := by ring
  have h5 : t ^ 2 ≤ (q / (q - 1)) ^ 2 * a ^ 2 + q / (q - 1) * (R + H) := by
    have h6 : (1 - 1 / q) * t ^ 2 ≤ a ^ 2 * (1 + 1 / (q * (q - 1))) + (R + H) := by
      have : t ^ 2 / q = 1 / q * t ^ 2 := by ring
      have : a ^ 2 / (q * (q - 1)) = a ^ 2 * (1 / (q * (q - 1))) := by ring
      linarith
    have h7 : 1 + 1 / (q * (q - 1)) ≤ q / (q - 1) := by
      rw [← sub_nonneg]
      have : q / (q - 1) - (1 + 1 / (q * (q - 1))) = 1 / q := by
        field_simp
        ring
      rw [this]
      positivity
    have h8 : q / (q - 1) * ((1 - 1 / q) * t ^ 2) = t ^ 2 := by field_simp
    calc t ^ 2 = q / (q - 1) * ((1 - 1 / q) * t ^ 2) := h8.symm
      _ ≤ q / (q - 1) * (a ^ 2 * (q / (q - 1)) + (R + H)) := by
        gcongr
        exact h6.trans (by gcongr)
      _ = _ := by ring
  calc t ^ 2 ≤ (4 * q ^ 4 / (q ^ 4 - 1)) ^ 2 * a ^ 2 + 4 * q ^ 4 / (q ^ 4 - 1) * (R + H) := by
        refine h5.trans ?_
        gcongr
    _ = _ := by rw [div_pow]; ring

/-- The comparison of the loss of the estimator with the loss at `t₀`, on the event with the bound
for the increments. -/
private theorem sq_le_of_increment_le {K ε x z Δ a t w R pen y q : ℝ} (hq : 1 < q)
    (hK : q ^ 4 = K) (hε : 0 < ε) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (hy1 : ε * (2 * Δ / y ^ 2 + (√(2 * x) + (1 / 2 + √(2 * z))) / y) ≤ 1 / q ^ 2)
    (hy2 : y ^ 2 / q ^ 2 ≤ 2 * q ^ 4 * ε * (Δ + ε * x + √(Δ * (ε * x))) +
      9 / 4 * (q ^ 4) ^ 2 / (q ^ 4 - 1) * (ε * (1 / 2 + √(2 * z))) ^ 2)
    (hpen : 2 * K * ε * (Δ + ε * x + √(Δ * (ε * x))) ≤ pen)
    (hw : w ≤ ((a + t) ^ 2 + y ^ 2) / 2 *
      (2 * Δ / y ^ 2 + (√(2 * x) + (1 / 2 + √(2 * z))) / y))
    (h : t ^ 2 + pen ≤ a ^ 2 + 2 * ε * w + R) :
    t ^ 2 ≤ 36 * K ^ 3 / (K - 1) ^ 2 * (a ^ 2 + R + ε ^ 2 / 8) +
      36 * K ^ 3 / (K - 1) ^ 2 * ε ^ 2 * z := by
  have hK1 : 1 < K := hK ▸ one_lt_pow₀ hq four_ne_zero
  have hK0 : 0 < K - 1 := sub_pos.2 hK1
  rw [hK] at hy2
  set H := 9 / 4 * K ^ 2 / (K - 1) * (ε * (1 / 2 + √(2 * z))) ^ 2 with hH
  have hH0 : 0 ≤ H := by positivity
  have h1 : 2 * ε * w ≤ ((a + t) ^ 2 + y ^ 2) / q ^ 2 := by
    calc 2 * ε * w ≤ 2 * ε * (((a + t) ^ 2 + y ^ 2) / 2 *
          (2 * Δ / y ^ 2 + (√(2 * x) + (1 / 2 + √(2 * z))) / y)) := by gcongr
      _ = ((a + t) ^ 2 + y ^ 2) *
          (ε * (2 * Δ / y ^ 2 + (√(2 * x) + (1 / 2 + √(2 * z))) / y)) := by ring
      _ ≤ ((a + t) ^ 2 + y ^ 2) * (1 / q ^ 2) := by gcongr
      _ = _ := mul_one_div _ _
  rw [add_div] at h1
  have h2 := sq_le_of_basic_inequality (a := a) (t := t) hq hR (by linarith) hH0
  rw [hK] at h2
  have h3 : H ≤ 9 * K ^ 2 / (K - 1) * (ε ^ 2 * (1 / 8 + z)) := by
    have h4 : (1 / 2 + √(2 * z)) ^ 2 ≤ 1 / 2 + 4 * z := by
      have := Real.sq_sqrt (show 0 ≤ 2 * z by positivity)
      linarith [sq_nonneg (1 / 2 - √(2 * z))]
    calc H = 9 / 4 * K ^ 2 / (K - 1) * (ε ^ 2 * (1 / 2 + √(2 * z)) ^ 2) := by rw [hH, mul_pow]
      _ ≤ 9 / 4 * K ^ 2 / (K - 1) * (ε ^ 2 * (1 / 2 + 4 * z)) := by gcongr
      _ = _ := by ring
  have h5 : 16 * K ^ 2 / (K - 1) ^ 2 ≤ 36 * K ^ 3 / (K - 1) ^ 2 := by
    gcongr <;> norm_num
    exact hK1.le
  have h6 : 4 * K / (K - 1) ≤ 36 * K ^ 3 / (K - 1) ^ 2 := by
    have h7 : 4 * K / (K - 1) = 4 * K * (K - 1) / (K - 1) ^ 2 := by field_simp
    have h8 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1.le (by norm_num)
    rw [h7]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith [sq_nonneg K]
  calc t ^ 2 ≤ 16 * K ^ 2 / (K - 1) ^ 2 * a ^ 2 + 4 * K / (K - 1) * R +
        4 * K / (K - 1) * H := by linarith
    _ ≤ 36 * K ^ 3 / (K - 1) ^ 2 * a ^ 2 + 36 * K ^ 3 / (K - 1) ^ 2 * R +
        4 * K / (K - 1) * (9 * K ^ 2 / (K - 1) * (ε ^ 2 * (1 / 8 + z))) := by gcongr
    _ = _ := by
      field_simp
      ring

variable [TopologicalSpace T] {M : Type*} [Countable M] {S : M → Set T}
  [∀ m, TopologicalSpace.SeparableSpace (S m)]

/-- The mean of the supremum of a centered process is nonnegative. -/
private theorem integral_iSup_nonneg {A : Set T} [TopologicalSpace.SeparableSpace A]
    (hW : IsGaussianProcess W P) (h0 : ∀ t, P[W t] = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ W t ω) A)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (range fun t : A ↦ W t ω)) :
    0 ≤ ∫ ω, ⨆ t : A, W t ω ∂P := by
  have hA := hW.restrict A
  rcases isEmpty_or_nonempty A with h | ⟨⟨u⟩⟩
  · simp
  · rw [← h0 u]
    exact integral_mono_ae (hW.hasGaussianLaw_eval u).integrable
      (hA.integrable_iSup_of_continuous (hcont.mono fun ω hω ↦ hω.domRestrict) hbdd
        (hA.bddAbove_range_variance (fun t ↦ h0 t) hbdd)) (hbdd.mono fun ω hω ↦ le_ciSup hω u)

/-- A number above one is the fourth power of a number above one. -/
private theorem exists_one_lt_pow_four_eq {K : ℝ} (hK : 1 < K) : ∃ q : ℝ, 1 < q ∧ q ^ 4 = K := by
  refine ⟨√√K, ?_, ?_⟩
  · rw [Real.lt_sqrt zero_le_one, one_pow, Real.lt_sqrt zero_le_one, one_pow]
    exact hK
  · rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- **The risk of a penalized estimator with Gaussian noise** (Boucheron, Lugosi and Massart,
Theorem 5.14, there for the loss `D t = ‖t - s‖` in a Hilbert space and convex compact models). Let
`W` be a centered Gaussian process, and let `D ≥ 0` be a loss with
`Var (W t - W u) ≤ (D t + D u)²`. Let `S m` be countably many models with weights `x m ≥ 0`, and
let the penalties be at least `2 K ε (Δ m + ε x m + √(Δ m ε x m))` with `Δ m = 𝔼 sup_{S m} W` and
`K > 1`. Let `τ` be a random point of the random model `m`, and let the penalized criterion
`D² - 2 ε W + pen` at `τ` be at most `D(t₀)² - 2 ε W t₀ + R`. Then
`𝔼 D(τ)² ≤ 36 K³ / (K - 1)² (D(t₀)² + R + ε² (1 + ∑ exp (-x m)))`. The random point and the random
model need not be measurable. -/
theorem IsGaussianProcess.lintegral_sq_loss_le_of_penalized (hW : IsGaussianProcess W P)
    (h0 : ∀ t, P[W t] = 0) (hD : ∀ t, 0 ≤ D t) (hDc : ∀ m, ContinuousOn D (S m))
    (hV : ∀ t u, Var[W t - W u; P] ≤ (D t + D u) ^ 2)
    (hcont : ∀ m, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ W t ω) (S m))
    (hbdd : ∀ m, ∀ᵐ ω ∂P, BddAbove (range fun t : S m ↦ W t ω))
    {x : M → ℝ} (hx : ∀ m, 0 ≤ x m) (hxs : Summable fun m ↦ exp (-x m)) {K ε : ℝ} (hK : 1 < K)
    (hε : 0 < ε) {pen : M → ℝ}
    (hpen : ∀ m, 2 * K * ε * ((∫ ω, ⨆ t : S m, W t ω ∂P) + ε * x m +
      √((∫ ω, ⨆ t : S m, W t ω ∂P) * (ε * x m))) ≤ pen m)
    {t₀ : T} {R : ℝ} (hR : 0 ≤ R) {τ : Ω → T} {m : Ω → M} (hτ : ∀ᵐ ω ∂P, τ ω ∈ S (m ω))
    (h : ∀ᵐ ω ∂P, D (τ ω) ^ 2 - 2 * ε * W (τ ω) ω + pen (m ω) ≤
      D t₀ ^ 2 - 2 * ε * W t₀ ω + R) :
    ∫⁻ ω, ENNReal.ofReal (D (τ ω) ^ 2) ∂P ≤ ENNReal.ofReal
      (36 * K ^ 3 / (K - 1) ^ 2 * (D t₀ ^ 2 + R + ε ^ 2 * (1 + ∑' m, exp (-x m)))) := by
  have := hW.isProbabilityMeasure
  have hK0 : 0 < K - 1 := sub_pos.2 hK
  set Δ : M → ℝ := fun m ↦ ∫ ω, ⨆ t : S m, W t ω ∂P
  have hΔ (m) : 0 ≤ Δ m := integral_iSup_nonneg hW h0 (hcont m) (hbdd m)
  obtain ⟨q, hq, hqK⟩ := exists_one_lt_pow_four_eq hK
  have htail (z : ℝ) (hz : 0 ≤ z) :
      P {ω | 36 * K ^ 3 / (K - 1) ^ 2 * (D t₀ ^ 2 + R + ε ^ 2 / 8) +
        36 * K ^ 3 / (K - 1) ^ 2 * ε ^ 2 * z < D (τ ω) ^ 2} ≤
      ENNReal.ofReal ((∑' m, exp (-x m)) * exp (-z)) := by
    choose y hy hy1 hy2 using fun m ↦
      exists_scale (p := 1 / 2 + √(2 * z)) hq hε (hx m) (by positivity) (hΔ m)
    set E : M → Set Ω := fun m ↦ {ω | ∃ t : S m, ((D t₀ + D t) ^ 2 + y m ^ 2) / 2 *
      (2 * Δ m / y m ^ 2 + (1 / 2 + √(2 * (x m + z))) / y m) < W t ω - W t₀ ω}
    have hE (m) : P (E m) ≤ ENNReal.ofReal (exp (-x m) * exp (-z)) := by
      rw [← exp_add, ← neg_add]
      refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (exp_nonneg _)).2 ?_
      exact measureReal_exists_lt_weighted_le (hW.restrict (S m)) (X₀ := W t₀) (hy m) (hD t₀)
        (add_nonneg (hx m) hz) (fun t ↦ hD t) (hDc m).domRestrict (fun t ↦ h0 t) (h0 t₀)
        (hW.hasGaussianLaw_eval t₀).memLp_two
        (hW.sub_comp (Subtype.val : S m → T) fun _ ↦ t₀)
        (fun t ↦ (hV t t₀).trans_eq (by rw [add_comm]))
        ((hcont m).mono fun ω hω ↦ hω.domRestrict) (hbdd m)
    have hsub : {ω | 36 * K ^ 3 / (K - 1) ^ 2 * (D t₀ ^ 2 + R + ε ^ 2 / 8) +
        36 * K ^ 3 / (K - 1) ^ 2 * ε ^ 2 * z < D (τ ω) ^ 2} ≤ᵐ[P] ⋃ m, E m := by
      filter_upwards [hτ, h] with ω h1 h2 h3
      by_contra hω
      have h4 : ¬ ω ∈ E (m ω) := fun h ↦ hω (mem_iUnion.2 ⟨m ω, h⟩)
      have h5 := not_lt.1 (not_exists.1 h4 ⟨τ ω, h1⟩)
      refine (h3 : _ < _).not_ge (sq_le_of_increment_le (w := W (τ ω) ω - W t₀ ω) hq hqK hε hz hR
        (hy1 (m ω)) (hy2 (m ω)) (hpen (m ω)) (h5.trans ?_) (by linarith))
      have h6 : √(2 * (x (m ω) + z)) ≤ √(2 * x (m ω)) + √(2 * z) := by
        rw [mul_add]
        exact Real.sqrt_add_le_add_sqrt _ _
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right (by linarith only [h6]) (hy (m ω)).le)) (by positivity)
    calc _ ≤ P (⋃ m, E m) := measure_mono_ae hsub
      _ ≤ ∑' m, P (E m) := measure_iUnion_le E
      _ ≤ ∑' m, ENNReal.ofReal (exp (-x m) * exp (-z)) := tsum_le_tsum hE
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (hxs.mul_right _),
          tsum_mul_right]
  have hS : 0 ≤ ∑' m, exp (-x m) := tsum_nonneg fun m ↦ exp_nonneg _
  refine (lintegral_ofReal_le_of_measure_lt_le_exp (by positivity) (by positivity) hS
    htail).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ 36 * K ^ 3 / (K - 1) ^ 2 * ε ^ 2 := by positivity
  linarith

/-- **Penalized least squares in the Gaussian linear model** (Boucheron, Lugosi and Massart,
Theorem 5.14, with an explicit constant). The unknown point `s` of an inner product space is
observed through `⟪s, φ t⟫ + ε W t`, where `W` is a centered Gaussian process whose increments
satisfy `Var (W t - W u) ≤ ‖φ t - φ u‖²`. Let `τ` minimize, up to `ρ m`, the criterion
`‖φ t‖² - 2 (⟪s, φ t⟫ + ε W t) + pen m` over all models `m` and all `t ∈ S m`. Then its mean
quadratic risk is at most
`36 K³ / (K - 1)² (‖φ t - s‖² + pen m + ρ m + ε² (1 + ∑ exp (-x m)))` for every `m` and `t ∈ S m`.
The book has `φ = id` and convex compact models; neither convexity nor compactness is needed. -/
theorem IsGaussianProcess.integral_norm_sub_sq_le_of_penalized {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : T → H} (hW : IsGaussianProcess W P)
    (h0 : ∀ t, P[W t] = 0) (hφ : ∀ m, ContinuousOn φ (S m))
    (hV : ∀ t u, Var[W t - W u; P] ≤ ‖φ t - φ u‖ ^ 2)
    (hcont : ∀ m, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ W t ω) (S m))
    (hbdd : ∀ m, ∀ᵐ ω ∂P, BddAbove (range fun t : S m ↦ W t ω))
    {x : M → ℝ} (hx : ∀ m, 0 ≤ x m) (hxs : Summable fun m ↦ exp (-x m)) {K ε : ℝ} (hK : 1 < K)
    (hε : 0 < ε) {pen ρ : M → ℝ} (hρ : ∀ m, 0 ≤ ρ m)
    (hpen : ∀ m, 2 * K * ε * ((∫ ω, ⨆ t : S m, W t ω ∂P) + ε * x m +
      √((∫ ω, ⨆ t : S m, W t ω ∂P) * (ε * x m))) ≤ pen m)
    (s : H) {τ : Ω → T} {m' : Ω → M} (hτ : ∀ᵐ ω ∂P, τ ω ∈ S (m' ω))
    (h : ∀ᵐ ω ∂P, ∀ m, ∀ t ∈ S m,
      ‖φ (τ ω)‖ ^ 2 - 2 * (⟪s, φ (τ ω)⟫ + ε * W (τ ω) ω) + pen (m' ω) ≤
        ‖φ t‖ ^ 2 - 2 * (⟪s, φ t⟫ + ε * W t ω) + pen m + ρ m) {m : M} {t : T} (ht : t ∈ S m) :
    ∫ ω, ‖φ (τ ω) - s‖ ^ 2 ∂P ≤ 36 * K ^ 3 / (K - 1) ^ 2 *
      (‖φ t - s‖ ^ 2 + (pen m + ρ m) + ε ^ 2 * (1 + ∑' m, exp (-x m))) := by
  have hK0 : 0 < K - 1 := sub_pos.2 hK
  have hpen0 : 0 ≤ pen m := by
    refine le_trans ?_ (hpen m)
    have := integral_iSup_nonneg hW h0 (hcont m) (hbdd m)
    have := hx m
    positivity
  have hS : 0 ≤ ∑' m, exp (-x m) := tsum_nonneg fun m ↦ exp_nonneg _
  have hR : 0 ≤ pen m + ρ m := add_nonneg hpen0 (hρ m)
  have key := hW.lintegral_sq_loss_le_of_penalized (D := fun t ↦ ‖φ t - s‖) (t₀ := t) h0
    (fun _ ↦ norm_nonneg _) (fun m ↦ ((hφ m).sub continuousOn_const).norm)
    (fun t u ↦ (hV t u).trans (by
      gcongr
      simpa using norm_sub_le (φ t - s) (φ u - s)))
    hcont hbdd hx hxs hK hε hpen hR hτ (h.mono fun ω hω ↦ by
      have h1 := hω m t ht
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm s, real_inner_comm s]
      linarith)
  by_cases hm : AEStronglyMeasurable (fun ω ↦ ‖φ (τ ω) - s‖ ^ 2) P
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ by positivity) hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) key
  · rw [integral_non_aestronglyMeasurable hm]
    positivity

end ProbabilityTheory
