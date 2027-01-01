/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AntitonePrimitiveTangent
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherContraction
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherSampleEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The entropy integral of an empirical process, localized at its variance

Let `z i` be `n` independent points with laws `μ i`, and let `f t i` be a countable class of
functions with an envelope, `|f t i| ≤ g i ≤ b`. Let the averages over `i` of `𝔼 f t i ²` be at most
`σ ²`, and the average of `𝔼 g i ²` at most `γ ²`. Suppose that for every sample and every
`ε ∈ (0, 1)` at most `exp (H ε)` functions of the class form a net of radius `ε` times the norm of
the envelope, in `L²` of the empirical measure. This is a bound for the uniform entropy of the
class. Put `J x = ∫₀ˣ √(log 3 + H ε) dε`. If `36 b γ J (σ / γ) ≤ √n σ ²`, then

`𝔼 ⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i (z i))| ≤ 36 √n γ J (σ / γ)`.

So the entropy integral stops at the standard deviation `σ`, in units of the norm of the envelope.

For a fixed sample the entropy integral stops at the radius `r` of the class under the empirical
measure. The norm `u` of the envelope and the radius `r` are random, and `u J (r / u)` lies below a
linear function of `u` and `r`, because `J` is concave. The mean of `r ²` is at most `σ ²` plus
`4 b / n` times the mean of the Rademacher sums, by contraction. This gives an inequality for the
mean of the Rademacher sums, which can be solved under the condition on `σ`. The condition cannot be
omitted; compare
`ProbabilityTheory.integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq`, where the class
consists of indicators.

## Main results

* `ProbabilityTheory.integral_average_iSup_abs_sum_labelSign_mul_le_of_entropy`: the bound for the
  Rademacher sums.
* `ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_of_entropy`: the bound for the largest
  deviation.
* `ProbabilityTheory.exists_forall_integral_iSup_abs_sum_sub_integral_le_of_isRegularlyVarying`: the
  bound `K √n σ √(log 3 + H (σ / γ))` if `H` is regularly varying at `0`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.5 and Exercises 13.15–13.17.
* E. Giné and V. Koltchinskii, *Concentration inequalities and asymptotic results for ratio type
  empirical processes*, Ann. Probab. 34 (2006), Theorem 3.1.
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped ENNReal

namespace ProbabilityTheory

section Sample

variable {T ι : Type*} [Fintype ι] {H : ℝ → ℝ}

/-- The integrand of the entropy integral is antitone. -/
private lemma antitoneOn_sqrt_log_three_add (hH : AntitoneOn H (Set.Ioi 0)) :
    AntitoneOn (fun ε => √(log 3 + H ε)) (Set.Ioi 0) :=
  fun _ hx _ hy hxy => sqrt_le_sqrt (add_le_add_right (hH hx hy hxy) _)

/-- The entropy integral at the scale `u`. -/
private lemma setLIntegral_sqrt_log_three_add_div (hH : AntitoneOn H (Set.Ioi 0)) {x u r : ℝ}
    (hx : 0 < x) (hi : IntervalIntegrable (fun ε => √(log 3 + H ε)) volume 0 x) (hu : 0 < u)
    (hr : 0 ≤ r) :
    ∫⁻ ε in Set.Ioo 0 r, ENNReal.ofReal √(log 3 + H (ε / u)) =
      ENNReal.ofReal (u * ∫ ε in 0..r / u, √(log 3 + H ε)) := by
  have h1 := (antitoneOn_sqrt_log_three_add hH).intervalIntegrable_of_le hx hi
    (div_nonneg hr hu.le)
  have h2 : IntervalIntegrable (fun ε => √(log 3 + H (ε / u))) volume 0 r := by
    have h := h1.comp_mul_right (c := u⁻¹)
    simpa [div_eq_mul_inv, hu.ne'] using h
  rw [setLIntegral_Ioo_ofReal_eq_ofReal_intervalIntegral hr h2 fun _ _ =>
    sqrt_nonneg _, intervalIntegral.integral_comp_div (fun ε => √(log 3 + H ε)) hu.ne', zero_div,
    smul_eq_mul]

/-- The average over the signs, as an extended nonnegative number. -/
private lemma inv_two_pow_mul_sum_ofReal_iSup_abs [DecidableEq ι] (v : T → ι → ℝ) :
    ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, ENNReal.ofReal (⨆ t, |∑ i, labelSign (σ i) * v t i|) =
        ENNReal.ofReal (((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * v t i|) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun σ _ => Real.iSup_nonneg fun t => abs_nonneg _]
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- **The Rademacher sums on a fixed sample**, for vectors `v t` with the envelope `w`. The bound is
linear in the norm of the envelope and the radius of the class. -/
private lemma average_iSup_abs_sum_labelSign_mul_le_add [DecidableEq ι] [Nonempty ι] [Countable T]
    [Nonempty T] {v : T → ι → ℝ} {w : ι → ℝ} (hvw : ∀ t i, |v t i| ≤ w i)
    (hnet : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ t, ∃ s ∈ G, ∑ i, (v t i - v s i) ^ 2 ≤ ε ^ 2 * ∑ i, w i ^ 2)
    (hH : AntitoneOn H (Set.Ioi 0)) {x : ℝ} (hx : 0 < x)
    (hi : IntervalIntegrable (fun ε => √(log 3 + H ε)) volume 0 x) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * v t i| ≤
      9 * √(Fintype.card ι) * (√((∑ i, w i ^ 2) / Fintype.card ι) *
        ((∫ ε in 0..x, √(log 3 + H ε)) - √(log 3 + H x) * x) +
          √(log 3 + H x) * √((⨆ t, ∑ i, v t i ^ 2) / Fintype.card ι)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set u := √((∑ i, w i ^ 2) / Fintype.card ι) with hu
  set r := √((⨆ t, ∑ i, v t i ^ 2) / Fintype.card ι) with hr
  have hsq (t : T) : ∑ i, v t i ^ 2 ≤ ∑ i, w i ^ 2 := sum_le_sum fun i _ =>
    sq_le_sq' (abs_le.1 (hvw t i)).1 (abs_le.1 (hvw t i)).2
  have hru : r ≤ u := sqrt_le_sqrt (div_le_div_of_nonneg_right (ciSup_le hsq) hn.le)
  have hr2 (t : T) : (∑ i, v t i ^ 2) / Fintype.card ι ≤ r ^ 2 := by
    rw [hr, sq_sqrt (div_nonneg (Real.iSup_nonneg fun t => sum_nonneg fun i _ => sq_nonneg _)
      hn.le)]
    exact div_le_div_of_nonneg_right (le_ciSup (f := fun t => ∑ i, v t i ^ 2)
      ⟨_, Set.forall_mem_range.2 hsq⟩ t) hn.le
  have hu2 : ∑ i, w i ^ 2 = Fintype.card ι * u ^ 2 := by
    rw [hu, sq_sqrt (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) hn.le),
      mul_div_cancel₀ _ hn.ne']
  have hlin : ∫⁻ ε in Set.Ioo 0 r, ENNReal.ofReal √(log 3 + H (ε / u)) ≤
      ENNReal.ofReal (u * ((∫ ε in 0..x, √(log 3 + H ε)) - √(log 3 + H x) * x) +
        √(log 3 + H x) * r) := by
    rcases (sqrt_nonneg _ : 0 ≤ u).eq_or_lt with hu0 | hu0
    · have hr0 : r ≤ 0 := hru.trans hu0.ge
      simp [Set.Ioo_eq_empty hr0.not_gt]
    rw [setLIntegral_sqrt_log_three_add_div hH hx hi hu0 (sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((antitoneOn_sqrt_log_three_add hH).integral_le_add_mul_sub hx hi
        (div_nonneg (sqrt_nonneg _) hu0.le)) hu0.le).trans_eq ?_)
    field_simp
    ring
  have key := average_iSup_abs_sum_labelSign_mul_le_lintegral (v := v) (r := r) (sqrt_nonneg _) hr2
    (H := fun ε => H (ε / u)) fun ε hε => by
      have hu0 : 0 < u := hε.1.trans (hε.2.trans_le hru)
      obtain ⟨G, hG, hcov⟩ := hnet (ε / u)
        ⟨div_pos hε.1 hu0, (div_lt_one hu0).2 (hε.2.trans_le hru)⟩
      refine ⟨G, hG, fun t => (hcov t).imp fun s hs => ⟨hs.1, ?_⟩⟩
      rw [div_le_iff₀' hn]
      refine hs.2.trans_eq ?_
      rw [hu2]
      field_simp
  have hA := (antitoneOn_sqrt_log_three_add hH).integral_le_add_mul_sub hx hi le_rfl
  rw [intervalIntegral.integral_same] at hA
  have hnn : 0 ≤ u * ((∫ ε in 0..x, √(log 3 + H ε)) - √(log 3 + H x) * x) +
      √(log 3 + H x) * r :=
    add_nonneg (mul_nonneg (sqrt_nonneg _) (by linarith)) (by positivity)
  rw [inv_two_pow_mul_sum_ofReal_iSup_abs] at key
  replace key := key.trans (mul_le_mul_right (mul_le_mul_right hlin 9) _)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  exact key.trans_eq (by ring)

variable {Z : Type*} [MeasurableSpace Z] (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
  {f : T → ι → Z → ℝ} {g : ι → Z → ℝ} {b σ γ : ℝ}

/-- The mean of the radius of the class under the empirical measure, if the mean of its square is at
most `σ ² + K p / n`. -/
private lemma integral_sqrt_iSup_sum_sq_div_le [Nonempty ι] [Countable T] [Nonempty T]
    (hfm : ∀ t i, Measurable (f t i)) (hfb : ∀ t i x, |f t i x| ≤ b) (hσ : 0 < σ) {K p : ℝ}
    (hK : 0 ≤ K * p)
    (hsq : ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤ Fintype.card ι * σ ^ 2 + K * p) :
    Integrable (fun z : ι → Z => √((⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι))
        (Measure.pi μ) ∧
      ∫ z, √((⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι) ∂Measure.pi μ ≤
        σ + K * p / (2 * Fintype.card ι * σ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 (z : ι → Z) : 0 ≤ (⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι :=
    div_nonneg (Real.iSup_nonneg fun t => sum_nonneg fun i _ => sq_nonneg _) hn.le
  have h1 (z : ι → Z) : (⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι ≤ b ^ 2 := by
    rw [div_le_iff₀' hn]
    refine ciSup_le fun t => (sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (hfb t i (z i))).1
      (abs_le.1 (hfb t i (z i))).2).trans_eq (by simp)
  have hm : Measurable fun z : ι → Z => (⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι :=
    (Measurable.iSup fun t => by have := hfm t; fun_prop).div_const _
  have hint : Integrable (fun z : ι → Z => (⨆ t, ∑ i, f t i (z i) ^ 2) / Fintype.card ι)
      (Measure.pi μ) := .of_bound hm.aestronglyMeasurable (b ^ 2) (.of_forall fun z => by
    rw [norm_eq_abs, abs_of_nonneg (h0 z)]
    exact h1 z)
  refine ⟨(memLp_two_sqrt_of_integrable hint (.of_forall h0)).integrable one_le_two, ?_⟩
  refine (integral_sqrt_le_sqrt_integral_of_integrable hint (.of_forall h0)).trans
    (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [integral_div, div_le_iff₀' hn]
  refine hsq.trans ?_
  have h2 : Fintype.card ι * (σ + K * p / (2 * Fintype.card ι * σ)) ^ 2 =
      Fintype.card ι * σ ^ 2 + K * p +
        Fintype.card ι * (K * p / (2 * Fintype.card ι * σ)) ^ 2 := by
    field_simp
    ring
  rw [h2]
  exact le_add_of_nonneg_right (by positivity)

/-- The mean of the largest sum of squares, in terms of the mean of the Rademacher sums. -/
private lemma integral_iSup_sum_sq_le_add [DecidableEq ι] [Countable T] [Nonempty T]
    (hfm : ∀ t i, Measurable (f t i)) (hb : 0 ≤ b) (hfb : ∀ t i x, |f t i x| ≤ b)
    (hfσ : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ Fintype.card ι * σ ^ 2) :
    ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤ Fintype.card ι * σ ^ 2 +
      4 * b * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ τ : ι → Bool,
        ⨆ t, |∑ i, labelSign (τ i) * f t i (z i)| ∂Measure.pi μ := by
  have hae (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ b := .of_forall fun x t => hfb t i x
  have habs (τ : ι → Bool) := integrable_iSup_abs_sum_labelSign_mul μ hfm
    (fun _ => integrable_const b) hae τ
  have hsq := integral_iSup_sum_indicator_sq_le_add μ (S := fun _ => Set.univ)
    (v := Fintype.card ι * σ ^ 2) (fun _ => MeasurableSet.univ) hfm
    (fun _ => integrable_const b) hae
    (fun i => (hae i).mono fun _ hx _ => hx) hb (by simpa only [Set.indicator_univ] using hfσ)
  simp only [Set.indicator_univ] at hsq
  rw [add_comm]
  refine hsq.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  rw [integral_const_mul, integral_finsetSum _ fun τ _ => habs τ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => integral_mono
    (integrable_iSup_sum_labelSign_mul μ hfm (fun _ => integrable_const b) hae τ) (habs τ)
      fun z => ?_) (by positivity)
  have hbdd : BddAbove (Set.range fun t => |∑ i, labelSign (τ i) * f t i (z i)|) :=
    ⟨∑ _i : ι, b, Set.forall_mem_range.2 fun t => Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => by
      simpa only [abs_mul, abs_labelSign, one_mul] using hfb t i (z i)⟩
  exact ciSup_le fun t => (le_abs_self _).trans (le_ciSup hbdd t)

/-- The inequality for the mean `p` of the Rademacher sums is solved. Here `c` is the integrand at
`σ / γ` and `J` the entropy integral. -/
private lemma le_of_le_add_div {n p c J K : ℝ} (hn : 0 < n) (hσ : 0 < σ) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hp : 0 ≤ p) (hcJ : c * (σ / γ) ≤ J) (hJ : 9 * K * (γ * J) ≤ √n * σ ^ 2)
    (h : p ≤ 9 * √n * (γ * (J - c * (σ / γ)) + c * (σ + K * p / (2 * n * σ)))) :
    p ≤ 18 * √n * (γ * J) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ n = s ^ 2 := ⟨√n, sqrt_pos.2 hn, (sq_sqrt hn.le).symm⟩
  rw [sqrt_sq hs.le] at hJ h ⊢
  have h1 : c * σ ≤ γ * J := by
    have := mul_le_mul_of_nonneg_left hcJ hγ.le
    rwa [show γ * (c * (σ / γ)) = c * σ by field_simp] at this
  have h2 : 9 * s * (γ * (J - c * (σ / γ)) + c * (σ + K * p / (2 * s ^ 2 * σ))) =
      9 * s * (γ * J) + 9 * K * (c * σ) * p / (2 * (s * σ ^ 2)) := by
    field_simp
    ring
  have h3 : 9 * K * (c * σ) * p / (2 * (s * σ ^ 2)) ≤ p / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9 * K)
    have h5 := mul_le_mul_of_nonneg_right (h4.trans hJ) hp
    linarith
  rw [h2] at h
  linarith

/-- **The Rademacher sums of a class with an envelope and a uniform entropy bound.** The constant
`K` enters the assumption on the mean of the largest sum of squares: it is at most `n σ ²` plus `K`
times the mean of the Rademacher sums. For every class bounded by `b` this holds with `K = 4 b`, see
`ProbabilityTheory.integral_iSup_abs_sum_sub_integral_le_of_entropy`, and for a class of indicators
with `K = 2`. -/
theorem integral_average_iSup_abs_sum_labelSign_mul_le_of_entropy [DecidableEq ι] [Countable T]
    (hfm : ∀ t i, Measurable (f t i)) (hgm : ∀ i, Measurable (g i))
    (hfg : ∀ t i x, |f t i x| ≤ g i x) (hgb : ∀ i x, g i x ≤ b) (hσ : 0 < σ) (hγ : 0 < γ)
    {K : ℝ} (hK : 0 ≤ K)
    (hsq : ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤ Fintype.card ι * σ ^ 2 +
      K * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ τ : ι → Bool,
        ⨆ t, |∑ i, labelSign (τ i) * f t i (z i)| ∂Measure.pi μ)
    (hgγ : ∑ i, ∫ x, g i x ^ 2 ∂μ i ≤ Fintype.card ι * γ ^ 2)
    (hnet : ∀ z : ι → Z, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ t, ∃ s ∈ G, ∑ i, (f t i (z i) - f s i (z i)) ^ 2 ≤ ε ^ 2 * ∑ i, g i (z i) ^ 2)
    (hH : AntitoneOn H (Set.Ioi 0))
    (hi : IntervalIntegrable (fun ε => √(log 3 + H ε)) volume 0 (σ / γ))
    (hn : 9 * K * (γ * ∫ ε in 0..σ / γ, √(log 3 + H ε)) ≤ √(Fintype.card ι) * σ ^ 2) :
    ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ τ : ι → Bool,
        ⨆ t, |∑ i, labelSign (τ i) * f t i (z i)| ∂Measure.pi μ ≤
      18 * √(Fintype.card ι) * (γ * ∫ ε in 0..σ / γ, √(log 3 + H ε)) := by
  have hJ0 : 0 ≤ ∫ ε in 0..σ / γ, √(log 3 + H ε) :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sqrt_nonneg _
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rcases isEmpty_or_nonempty T with hT | hT
  · simpa using by positivity
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hx : 0 < σ / γ := div_pos hσ hγ
  have hg0 (i : ι) (x : Z) : 0 ≤ g i x := (abs_nonneg _).trans (hfg (Classical.arbitrary T) i x)
  have hfb (t i x) : |f t i x| ≤ b := (hfg t i x).trans (hgb i x)
  set p := ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ τ : ι → Bool,
    ⨆ t, |∑ i, labelSign (τ i) * f t i (z i)| ∂Measure.pi μ
  have hp0 : 0 ≤ p := integral_nonneg fun z => mul_nonneg (by positivity)
    (sum_nonneg fun τ _ => Real.iSup_nonneg fun t => abs_nonneg _)
  obtain ⟨hri, hr⟩ := integral_sqrt_iSup_sum_sq_div_le μ hfm hfb hσ (mul_nonneg hK hp0) hsq
  have hA := (antitoneOn_sqrt_log_three_add hH).integral_le_add_mul_sub hx hi le_rfl
  rw [intervalIntegral.integral_same] at hA
  -- the norm of the envelope
  have hgi (i : ι) : Integrable (fun x => g i x ^ 2) (μ i) :=
    .of_bound ((hgm i).pow_const 2).aestronglyMeasurable (b ^ 2) (.of_forall fun x => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg0 i x) (hgb i x) 2)
  have hgi' (i : ι) : Integrable (fun z : ι → Z => g i (z i) ^ 2) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := fun x => g i x ^ 2) (hgi i)
  have hgs : Integrable (fun z : ι → Z => (∑ i, g i (z i) ^ 2) / Fintype.card ι) (Measure.pi μ) :=
    (integrable_finsetSum _ fun i _ => hgi' i).div_const _
  have hg1 (z : ι → Z) : 0 ≤ (∑ i, g i (z i) ^ 2) / Fintype.card ι :=
    div_nonneg (sum_nonneg fun i _ => sq_nonneg _) hn0.le
  have hu : ∫ z, √((∑ i, g i (z i) ^ 2) / Fintype.card ι) ∂Measure.pi μ ≤ γ := by
    refine (integral_sqrt_le_sqrt_integral_of_integrable hgs (.of_forall hg1)).trans
      (sqrt_le_iff.2 ⟨hγ.le, ?_⟩)
    rw [integral_div, div_le_iff₀' hn0, integral_finsetSum _ fun i _ => hgi' i]
    exact (sum_congr rfl fun i _ => integral_comp_eval (μ := μ) (i := i) (f := fun x => g i x ^ 2)
      (hgi i).aestronglyMeasurable).trans_le hgγ
  have hui := (memLp_two_sqrt_of_integrable hgs (.of_forall hg1)).integrable one_le_two
  have hcJ : √(log 3 + H (σ / γ)) * (σ / γ) ≤ ∫ ε in 0..σ / γ, √(log 3 + H ε) := by linarith
  refine le_of_le_add_div hn0 hσ hγ hK hp0 hcJ hn ?_
  refine (integral_mono (integrable_average_iSup_abs_sum_labelSign_mul μ hfm
    (fun _ => integrable_const b) fun i => .of_forall fun x t => hfb t i x)
      (((hui.mul_const _).add (hri.const_mul _)).const_mul _) fun z =>
        average_iSup_abs_sum_labelSign_mul_le_add (v := fun t i => f t i (z i))
          (w := fun i => g i (z i)) (fun t i => hfg t i (z i)) (hnet z) hH hx hi).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hui.mul_const _) (hri.const_mul _), integral_mul_const,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu (by linarith))
    (mul_le_mul_of_nonneg_left hr (sqrt_nonneg _))) (by positivity)

/-- **The entropy integral localized at the variance** (Boucheron, Lugosi and Massart, Theorem 13.5
and Exercises 13.15–13.17; Giné and Koltchinskii, Theorem 3.1). Let `f t i` be a countable class
with the envelope `g i ≤ b`, let `σ ²` and `γ ²` bound the averages over `i` of `𝔼 f t i ²` and
`𝔼 g i ²`, and let `H` be an antitone bound for the uniform entropy of the class relative to the
envelope. With `J = ∫ √(log 3 + H ε)` over `(0, σ / γ)`, if `36 b γ J ≤ √n σ ²`, then the expected
largest deviation of the sums over `n` independent points is at most `36 √n γ J`. -/
theorem integral_iSup_abs_sum_sub_integral_le_of_entropy [Countable T]
    (hfm : ∀ t i, Measurable (f t i)) (hgm : ∀ i, Measurable (g i))
    (hfg : ∀ t i x, |f t i x| ≤ g i x) (hgb : ∀ i x, g i x ≤ b) (hσ : 0 < σ) (hγ : 0 < γ)
    (hfσ : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ Fintype.card ι * σ ^ 2)
    (hgγ : ∑ i, ∫ x, g i x ^ 2 ∂μ i ≤ Fintype.card ι * γ ^ 2)
    (hnet : ∀ z : ι → Z, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
      ∀ t, ∃ s ∈ G, ∑ i, (f t i (z i) - f s i (z i)) ^ 2 ≤ ε ^ 2 * ∑ i, g i (z i) ^ 2)
    (hH : AntitoneOn H (Set.Ioi 0))
    (hi : IntervalIntegrable (fun ε => √(log 3 + H ε)) volume 0 (σ / γ))
    (hn : 36 * b * (γ * ∫ ε in 0..σ / γ, √(log 3 + H ε)) ≤ √(Fintype.card ι) * σ ^ 2) :
    ∫ z, ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| ∂Measure.pi μ ≤
      36 * √(Fintype.card ι) * (γ * ∫ ε in 0..σ / γ, √(log 3 + H ε)) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · have hJ0 : 0 ≤ ∫ ε in 0..σ / γ, √(log 3 + H ε) :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sqrt_nonneg _
    simpa using by positivity
  have h1 := integral_iSup_abs_sum_sub_integral_le_two_mul_average μ hfm
    (fun _ => integrable_const b) fun i => .of_forall fun x t => (hfg t i x).trans (hgb i x)
  have hfb (t i x) : |f t i x| ≤ b := (hfg t i x).trans (hgb i x)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hb : 0 ≤ b := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (μ (Classical.arbitrary ι))
    exact (abs_nonneg _).trans (hfb (Classical.arbitrary T) (Classical.arbitrary ι) x)
  have h2 := integral_average_iSup_abs_sum_labelSign_mul_le_of_entropy μ hfm hgm hfg hgb hσ hγ
    (by positivity) (integral_iSup_sum_sq_le_add μ hfm hb hfb hfσ) hgγ hnet hH hi
      (le_of_eq_of_le (by ring) hn)
  linarith

end Sample

/-- **The localized bound in terms of the entropy at `σ / γ`** (Boucheron, Lugosi and Massart,
Exercises 13.15–13.17). Let `H ≥ 0` be antitone on `(0, 1]`, and let `H x⁻¹` be regularly varying at
`∞` with an index below `2`. Then there is a constant `K`, which depends only on `H`, such that
every countable class with an envelope `g i ≤ b` and a uniform entropy of at most `H` satisfies
`𝔼 ⨆ t, |∑ i, (f t i (z i) - 𝔼 f t i (z i))| ≤ K √n σ √(log 3 + H (σ / γ))`
if `K b √(log 3 + H (σ / γ)) ≤ √n σ`. Here `σ ² ≤ γ ²` are bounds for the averages over `i` of
`𝔼 f t i ²` and of `𝔼 g i ²`. -/
theorem exists_forall_integral_iSup_abs_sum_sub_integral_le_of_isRegularlyVarying
    {H : ℝ → ℝ} {ρ : ℝ} (hH : AntitoneOn H (Set.Ioc 0 1)) (hH0 : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ H ε)
    (hreg : IsRegularlyVarying ρ fun x => H x⁻¹) (hρ : ρ < 2) :
    ∃ K > 0, ∀ {ι : Type*} [Fintype ι] {T : Type*} [Countable T] {Z : Type*} [MeasurableSpace Z]
      (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)] {f : T → ι → Z → ℝ} {g : ι → Z → ℝ}
      {b σ γ : ℝ}, (∀ t i, Measurable (f t i)) → (∀ i, Measurable (g i)) →
      (∀ t i x, |f t i x| ≤ g i x) → (∀ i x, g i x ≤ b) → 0 < σ → σ ≤ γ →
      (∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ Fintype.card ι * σ ^ 2) →
      (∑ i, ∫ x, g i x ^ 2 ∂μ i ≤ Fintype.card ι * γ ^ 2) →
      (∀ z : ι → Z, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ G : Finset T, log #G ≤ H ε ∧
        ∀ t, ∃ s ∈ G, ∑ i, (f t i (z i) - f s i (z i)) ^ 2 ≤ ε ^ 2 * ∑ i, g i (z i) ^ 2) →
      K * b * √(log 3 + H (σ / γ)) ≤ √(Fintype.card ι) * σ →
      ∫ z, ⨆ t, |∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)| ∂Measure.pi μ ≤
        K * √(Fintype.card ι) * (σ * √(log 3 + H (σ / γ))) := by
  have hlog : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := hreg.exists_eventually_half_le hρ two_pos
  have hanti : AntitoneOn (fun ε => √(log 3 + H ε)) (Set.Ioc 0 1) := fun _ hx _ hy hxy =>
    sqrt_le_sqrt (add_le_add_right (hH hx hy hxy) _)
  obtain ⟨K, hK, hJ⟩ := hanti.exists_forall_integral_le_mul (q := √Q) one_pos
    (sqrt_pos.2 (by linarith [hH0 1 ⟨one_pos, le_rfl⟩]))
    ((sqrt_lt' two_pos).2 (by exact_mod_cast hQ2)) (hQ.mono fun t ht => by
      rw [← sqrt_mul (by linarith)]
      exact sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hQ1 hlog.le]))
  refine ⟨36 * K, by positivity, ?_⟩
  intro ι _ T _ Z _ μ _ f g b σ γ hfm hgm hfg hgb hσ hσγ hfσ hgγ hnet hn
  have hγ := hσ.trans_le hσγ
  have hx : σ / γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hσ hγ, (div_le_one hγ).2 hσγ⟩
  obtain ⟨hi, hJx⟩ := hJ _ hx
  have hJγ := mul_le_mul_of_nonneg_left hJx hγ.le
  rw [show γ * (K * (σ / γ * √(log 3 + H (σ / γ)))) = K * (σ * √(log 3 + H (σ / γ))) by
    field_simp] at hJγ
  -- the bound is extended to all radii by a constant
  have hmin {ε : ℝ} (hε : ε ≤ 1) : H (min ε 1) = H ε := by rw [min_eq_left hε]
  have hcongr : Set.EqOn (fun ε => √(log 3 + H ε)) (fun ε => √(log 3 + H (min ε 1)))
      (Set.uIcc 0 (σ / γ)) := fun ε hε => by
    rw [Set.uIcc_of_le hx.1.le] at hε
    simp only [hmin (hε.2.trans hx.2)]
  rw [intervalIntegral.integral_congr hcongr] at hJγ
  have hb : 0 ≤ b ∨ IsEmpty ι ∨ IsEmpty T := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact .inr (.inl hι)
    rcases isEmpty_or_nonempty T with hT | ⟨⟨t⟩⟩
    · exact .inr (.inr hT)
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (μ i)
    exact .inl ((abs_nonneg _).trans ((hfg t i x).trans (hgb i x)))
  rcases hb with hb | hι | hT
  · refine (integral_iSup_abs_sum_sub_integral_le_of_entropy μ (H := fun ε => H (min ε 1)) hfm hgm
      hfg hgb hσ hγ hfσ hgγ (fun z ε hε => by simpa only [hmin hε.2.le] using hnet z ε hε)
      (fun x hx y hy hxy => hH ⟨lt_min hx one_pos, min_le_right _ _⟩
        ⟨lt_min hy one_pos, min_le_right _ _⟩ (min_le_min_right 1 hxy))
      (hi.congr_uIoo (hcongr.mono Set.uIoo_subset_uIcc_self)) ?_).trans ?_
    · have h1 := mul_le_mul_of_nonneg_left hJγ (by positivity : 0 ≤ 36 * b)
      have h2 := mul_le_mul_of_nonneg_right hn hσ.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hJγ (by positivity : 0 ≤ 36 * √(Fintype.card ι : ℝ))
      linarith
  · simp
  · simpa using by positivity

end ProbabilityTheory
