/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncation of the energy in a log-partition function

Let `μ` be a probability measure and `f` an energy. This file bounds the change of
`log ∫ exp f dμ` if `f` is replaced by a truncated energy.

## Main results

* `MeasureTheory.log_integral_exp_max_sub_mem_Icc`: the lower truncation `max f (-J)` increases
  `log ∫ exp f` by at most `∫ (-J - f)⁺`. The bound does not depend on upper bounds of `f`.
* `MeasureTheory.log_integral_exp_sub_mem_Icc_of_le`: if `-J ≤ g ≤ f`, then
  `log ∫ exp f - log ∫ exp g` is between `0` and `exp J * ∫ (exp f - exp g)`.
* `MeasureTheory.abs_log_integral_exp_truncation_sub_le`: the error of a truncation at two levels.
* `MeasureTheory.integrable_and_integral_truncation_error_le`: a bound for this error by the means
  of `exp (p f)` and `|f| ^ r`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, (8.8) and (8.9).
-/

@[expose] public section

open ProbabilityTheory Filter Topology

/-- The truncation of an element at the levels `-a` and `b` is bounded by `max |a| |b|`. -/
theorem abs_min_max_neg_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (x a b : α) : |min (max x (-a)) b| ≤ max |a| |b| :=
  abs_le.2 ⟨le_min ((neg_le_neg ((le_abs_self a).trans (le_max_left _ _))).trans
    (le_max_right _ _)) ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le b)),
    (min_le_right _ _).trans ((le_abs_self b).trans (le_max_right _ _))⟩

/-- The difference `a - min a b` is at most `|a - b|`. -/
theorem _root_.sub_min_le_abs_sub {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (a b : α) : a - min a b ≤ |a - b| := by
  rcases min_choice a b with h | h <;> rw [h]
  · simp
  · exact le_abs_self _

/-- If `a ≤ b`, `|b| ≤ B` and `b - a ≤ c`, then `exp B * (exp b - exp a) ≤ exp (2 B) * c`. -/
theorem _root_.Real.exp_mul_exp_sub_exp_le {a b c B : ℝ} (hab : a ≤ b) (hb : |b| ≤ B)
    (hc : b - a ≤ c) :
    Real.exp B * (Real.exp b - Real.exp a) ≤ Real.exp (2 * B) * c := by
  rw [two_mul, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.exp_sub_exp_le_exp_mul_sub b a).trans
    (mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le hb)) hc (sub_nonneg.2 hab) (Real.exp_pos _).le))
      (Real.exp_pos _).le

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A lower truncation of `f` keeps the integrability of `f` and of `exp f`. -/
theorem integrable_max_and_integrable_exp_max [IsFiniteMeasure μ] (hi : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) μ) (c : ℝ) :
    Integrable (fun x => max (f x) c) μ ∧ Integrable (fun x => Real.exp (max (f x) c)) μ :=
  ⟨hi.sup (integrable_const c), (he.add (integrable_const (Real.exp c))).mono'
    (hi.aemeasurable.max aemeasurable_const).exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
      rcases max_choice (f x) c with h | h <;> rw [h] <;>
        linarith [Real.exp_pos (f x), Real.exp_pos c])⟩

omit [IsProbabilityMeasure μ] in
/-- An upper truncation of `f` keeps the integrability of `exp f`, for every measure. -/
theorem integrable_exp_min (hf : AEMeasurable f μ) (he : Integrable (fun x => Real.exp (f x)) μ)
    (c : ℝ) : Integrable (fun x => Real.exp (min (f x) c)) μ :=
  he.mono' (hf.min aemeasurable_const).exp.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (min_le_left _ _))

/-- The increase `max a (-J) - a` is `0` where the truncated number is larger than `-J`. So it may
be multiplied by any factor that is `1` at `-J`. -/
theorem max_neg_sub_self_le_exp_mul (a J : ℝ) :
    max a (-J) - a ≤ Real.exp (-J - max a (-J)) * max (-J - a) 0 := by
  rcases le_total a (-J) with h | h
  · rw [max_eq_right h, sub_self, Real.exp_zero, one_mul]
    exact le_max_left _ _
  · rw [max_eq_left h, sub_self]
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- **A lower truncation of the energy.** The lower truncation `max f (-J)` increases
`log ∫ exp f` by at most the mean of `(-J - f)⁺`. -/
theorem log_integral_exp_max_sub_mem_Icc (hf : AEMeasurable f μ) {J : ℝ}
    (he : Integrable (fun x => Real.exp (f x)) μ)
    (hi : Integrable (fun x => max (-J - f x) 0) μ) :
    Real.log (∫ x, Real.exp (max (f x) (-J)) ∂μ) - Real.log (∫ x, Real.exp (f x) ∂μ) ∈
      Set.Icc 0 (∫ x, max (-J - f x) 0 ∂μ) := by
  have hbound (x : α) : Real.exp (max (f x) (-J)) ≤ Real.exp (f x) + Real.exp (-J) := by
    rcases max_choice (f x) (-J) with h | h <;> rw [h] <;>
      linarith [Real.exp_pos (f x), Real.exp_pos (-J)]
  have hge : Integrable (fun x => Real.exp (max (f x) (-J))) μ :=
    (he.add (integrable_const _)).mono' (hf.max aemeasurable_const).exp.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hbound x)
  refine ⟨sub_nonneg.2 (Real.log_le_log (integral_exp_pos he) (integral_mono he hge fun x =>
    Real.exp_le_exp.2 (le_max_left _ _))), ?_⟩
  have h := logMeanExp_sub_le_exp_mul_integral (t := 1) (b := -J) zero_le_one (by simp)
    (by simpa using hge) (by simp) (by simpa using he) hi (ae_of_all _ fun x => by
      simpa only [one_mul] using max_neg_sub_self_le_exp_mul (f x) J)
  have hJ : Real.exp (-J) ≤ ∫ x, Real.exp (max (f x) (-J)) ∂μ := by
    simpa using integral_mono (μ := μ) (integrable_const (Real.exp (-J))) hge fun x =>
      Real.exp_le_exp.2 (le_max_right (f x) (-J))
  simp only [logMeanExp_one, one_mul] at h
  refine h.trans (mul_le_of_le_one_left (integral_nonneg fun _ => le_max_right _ _) ?_)
  exact Real.exp_le_one_iff.2 (sub_nonpos.2
    ((Real.le_log_iff_exp_le (integral_exp_pos hge)).2 hJ))

/-- **An upper truncation of the energy.** If `-J ≤ g ≤ f`, then `log ∫ exp f` and `log ∫ exp g`
differ by at most `exp J * ∫ (exp f - exp g)`. -/
theorem log_integral_exp_sub_mem_Icc_of_le (hg : AEMeasurable g μ) {J : ℝ}
    (he : Integrable (fun x => Real.exp (f x)) μ) (hgJ : ∀ x, -J ≤ g x) (hgf : ∀ x, g x ≤ f x) :
    Real.log (∫ x, Real.exp (f x) ∂μ) - Real.log (∫ x, Real.exp (g x) ∂μ) ∈
      Set.Icc 0 (Real.exp J * ∫ x, (Real.exp (f x) - Real.exp (g x)) ∂μ) := by
  have hge : Integrable (fun x => Real.exp (g x)) μ :=
    he.mono' hg.exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hgf x))
  have hf0 := integral_exp_pos he
  have hg0 := integral_exp_pos hge
  have hle : ∫ x, Real.exp (g x) ∂μ ≤ ∫ x, Real.exp (f x) ∂μ :=
    integral_mono hge he fun x => Real.exp_le_exp.2 (hgf x)
  refine ⟨sub_nonneg.2 (Real.log_le_log hg0 hle), ?_⟩
  have hJ : Real.exp (-J) ≤ ∫ x, Real.exp (g x) ∂μ := by
    simpa using integral_mono (μ := μ) (integrable_const (Real.exp (-J))) hge fun x =>
      Real.exp_le_exp.2 (hgJ x)
  rw [integral_sub he hge, ← Real.log_div hf0.ne' hg0.ne']
  calc Real.log ((∫ x, Real.exp (f x) ∂μ) / ∫ x, Real.exp (g x) ∂μ)
      ≤ (∫ x, Real.exp (f x) ∂μ) / (∫ x, Real.exp (g x) ∂μ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
    _ = (∫ x, Real.exp (g x) ∂μ)⁻¹ * ((∫ x, Real.exp (f x) ∂μ) - ∫ x, Real.exp (g x) ∂μ) := by
        field_simp
    _ ≤ Real.exp J * ((∫ x, Real.exp (f x) ∂μ) - ∫ x, Real.exp (g x) ∂μ) := by
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hle)
        rw [inv_le_comm₀ hg0 (Real.exp_pos _), ← Real.exp_neg]
        exact hJ

/-- **A truncation of the energy at two levels.** Let `p > 1` and `J ≥ 0`. The truncation of `f` at
the levels `-J` and `2 J / (p - 1)` changes `log ∫ exp f` by at most the mean of
`(-J - f)⁺ + exp (-J) exp (p f)`. The first term is the error of the lower truncation, and the
second term is the error of the upper truncation. The same truncation works for every probability
measure. -/
theorem abs_log_integral_exp_truncation_sub_le (hf : AEMeasurable f μ) {p J : ℝ}
    (hp : 1 < p) (hJ : 0 ≤ J) (hi : Integrable (fun x => max (-J - f x) 0) μ)
    (he : Integrable (fun x => Real.exp (p * f x)) μ) :
    |Real.log (∫ x, Real.exp (min (max (f x) (-J)) (2 * J / (p - 1))) ∂μ) -
      Real.log (∫ x, Real.exp (f x) ∂μ)| ≤
        ∫ x, (max (-J - f x) 0 + Real.exp (-J) * Real.exp (p * f x)) ∂μ := by
  have hp0 : 0 < p - 1 := sub_pos.2 hp
  have hK : 0 ≤ 2 * J / (p - 1) := by positivity
  have hfe : Integrable (fun x => Real.exp (f x)) μ :=
    ((integrable_const 1).add he).mono' hf.exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
      rcases le_total (f x) 0 with h | h
      · linarith [Real.exp_le_one_iff.2 h, Real.exp_pos (p * f x)]
      · linarith [Real.exp_le_exp.2 (le_mul_of_one_le_left h hp.le)])
  have hum : AEMeasurable (fun x => max (f x) (-J)) μ := hf.max aemeasurable_const
  have hue : Integrable (fun x => Real.exp (max (f x) (-J))) μ :=
    (hfe.add (integrable_const (Real.exp (-J)))).mono' hum.exp.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
        rcases max_choice (f x) (-J) with h | h <;> rw [h] <;>
          linarith [Real.exp_pos (f x), Real.exp_pos (-J)])
  have h1 := log_integral_exp_max_sub_mem_Icc hf (J := J) hfe hi
  have h2 := log_integral_exp_sub_mem_Icc_of_le (hum.min aemeasurable_const) hue
    (g := fun x => min (max (f x) (-J)) (2 * J / (p - 1)))
    (fun x => le_min (le_max_right _ _) (by linarith)) fun _ => min_le_left _ _
  have h4 : Real.exp J * ∫ x, (Real.exp (max (f x) (-J)) -
      Real.exp (min (max (f x) (-J)) (2 * J / (p - 1)))) ∂μ ≤
        ∫ x, Real.exp (-J) * Real.exp (p * f x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono ((hue.sub (integrable_exp_min hum hue _)).const_mul _)
      (he.const_mul _) fun x => ?_
    dsimp only
    rcases le_or_gt (max (f x) (-J)) (2 * J / (p - 1)) with h | h
    · rw [min_eq_left h, sub_self, mul_zero]
      positivity
    · have hx : max (f x) (-J) = f x := max_eq_left (le_of_not_gt fun h' => by
        rw [max_eq_right h'.le] at h
        linarith)
      rw [hx] at h ⊢
      rw [div_lt_iff₀ hp0] at h
      calc Real.exp J * (Real.exp (f x) - Real.exp (min (f x) (2 * J / (p - 1))))
          ≤ Real.exp J * Real.exp (f x) := by
            gcongr
            linarith [Real.exp_pos (min (f x) (2 * J / (p - 1)))]
        _ ≤ Real.exp (-J) * Real.exp (p * f x) := by
            rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
            linarith
  have h5 := integral_add hi (he.const_mul (Real.exp (-J)))
  rw [h5, abs_le]
  have h6 : 0 ≤ ∫ x, max (-J - f x) 0 ∂μ := integral_nonneg fun _ => le_max_right _ _
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **A truncation of the energy at two levels, for an integrable `exp (p |f|)`.** Let `p > 1` and
`J ≥ 0`. The truncation of `f` at the levels `-J` and `2 J / (p - 1)` changes `log ∫ exp f` by at
most `2 exp (-J) ∫ exp (p |f|)`. -/
theorem abs_log_integral_exp_truncation_sub_le_of_abs (hf : AEMeasurable f μ) {p J : ℝ}
    (hp : 1 < p) (hJ : 0 ≤ J) (he : Integrable (fun x => Real.exp (p * |f x|)) μ) :
    |Real.log (∫ x, Real.exp (min (max (f x) (-J)) (2 * J / (p - 1))) ∂μ) -
      Real.log (∫ x, Real.exp (f x) ∂μ)| ≤
        ∫ x, 2 * Real.exp (-J) * Real.exp (p * |f x|) ∂μ := by
  have h1 (x : α) : max (-J - f x) 0 ≤ Real.exp (-J) * Real.exp (p * |f x|) := by
    refine max_le ?_ (by positivity)
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-J + p * |f x|), neg_abs_le (f x),
      le_mul_of_one_le_left (abs_nonneg (f x)) hp.le]
  have h2 (x : α) : Real.exp (p * f x) ≤ Real.exp (p * |f x|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) (one_pos.trans hp).le)
  have hi : Integrable (fun x => max (-J - f x) 0) μ := (he.const_mul (Real.exp (-J))).mono'
    ((aemeasurable_const.sub hf).max aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (le_max_right _ _)]; exact h1 x)
  have he' : Integrable (fun x => Real.exp (p * f x)) μ :=
    he.mono' (hf.const_mul p).exp.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h2 x)
  refine (abs_log_integral_exp_truncation_sub_le hf hp hJ hi he').trans
    (integral_mono (hi.add (he'.const_mul _)) (he.const_mul _) fun x => ?_)
  linarith [h1 x, mul_le_mul_of_nonneg_left (h2 x) (Real.exp_pos (-J)).le]

/-- For `J > 0` and `r ≥ 1` the number `(-J - a)⁺` is at most `J ^ (1 - r) |a| ^ r`. -/
theorem _root_.max_neg_sub_le_rpow_mul (a : ℝ) {J r : ℝ} (hJ : 0 < J) (hr : 1 ≤ r) :
    max (-J - a) 0 ≤ J ^ (1 - r) * |a| ^ r := by
  refine max_le ?_ (by positivity)
  rcases le_total |a| J with h | h
  · have : 0 ≤ J ^ (1 - r) * |a| ^ r := by positivity
    linarith [neg_abs_le a]
  · have h0 : 0 < |a| := hJ.trans_le h
    calc -J - a ≤ |a| := by linarith [neg_abs_le a]
      _ = |a| ^ (1 - r) * |a| ^ r := by rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
      _ ≤ J ^ (1 - r) * |a| ^ r := by
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hJ h (sub_nonpos.2 hr))
          (by positivity)

omit [IsProbabilityMeasure μ] in
/-- **The error of the truncation at two levels tends to `0`.** If the means of `exp (p f)` and of
`|f| ^ r` are at most `C`, where `r ≥ 1` and `J > 0`, then the mean of
`(-J - f)⁺ + exp (-J) exp (p f)` is at most `(J ^ (1 - r) + exp (-J)) C`. For `r > 1` this is small
for large `J`. -/
theorem integrable_and_integral_truncation_error_le (hf : AEMeasurable f μ)
    {p r J C : ℝ} (hJ : 0 < J) (hr : 1 ≤ r)
    (he : Integrable (fun x => Real.exp (p * f x)) μ) (heC : ∫ x, Real.exp (p * f x) ∂μ ≤ C)
    (hi : Integrable (fun x => |f x| ^ r) μ) (hiC : ∫ x, |f x| ^ r ∂μ ≤ C) :
    Integrable (fun x => max (-J - f x) 0 + Real.exp (-J) * Real.exp (p * f x)) μ ∧
      ∫ x, (max (-J - f x) 0 + Real.exp (-J) * Real.exp (p * f x)) ∂μ ≤
        (J ^ (1 - r) + Real.exp (-J)) * C := by
  have h1 : Integrable (fun x => max (-J - f x) 0) μ := (hi.const_mul (J ^ (1 - r))).mono'
    (AEMeasurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_neg_sub_le_rpow_mul _ hJ hr)
  refine ⟨h1.add (he.const_mul _), ?_⟩
  rw [integral_add h1 (he.const_mul _), integral_const_mul, add_mul]
  refine add_le_add ((integral_mono h1 (hi.const_mul _) fun x =>
    max_neg_sub_le_rpow_mul _ hJ hr).trans ?_) (by gcongr)
  rw [integral_const_mul]
  gcongr

omit [IsProbabilityMeasure μ] in
/-- The mean of `(-J - f)⁺` tends to `0` for `J → ∞`, for an integrable function `f`. -/
theorem tendsto_integral_max_neg_sub_atTop (hf : Integrable f μ) :
    Tendsto (fun J : ℝ => ∫ x, max (-J - f x) 0 ∂μ) atTop (𝓝 0) := by
  suffices h : Tendsto (fun J : ℝ => ∫ x, max (-J - f x) 0 ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) by rwa [integral_zero] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
    (.of_forall fun J => (aestronglyMeasurable_const.sub hf.1).sup aestronglyMeasurable_const)
    ((eventually_ge_atTop 0).mono fun J hJ => ae_of_all _ fun x => ?_) hf.abs
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le (f x)]) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (-f x)).mono fun J hJ => ?_)
    exact (max_eq_right (by linarith)).symm

omit [IsProbabilityMeasure μ] in
/-- The mean of `exp f - exp (min f K)` tends to `0` for `K → ∞`, if `exp f` is integrable. -/
theorem tendsto_integral_exp_sub_exp_min_atTop (hf : AEMeasurable f μ)
    (he : Integrable (fun x => Real.exp (f x)) μ) :
    Tendsto (fun K : ℝ => ∫ x, (Real.exp (f x) - Real.exp (min (f x) K)) ∂μ) atTop (𝓝 0) := by
  suffices h : Tendsto (fun K : ℝ => ∫ x, (Real.exp (f x) - Real.exp (min (f x) K)) ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) by rwa [integral_zero] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (f x))
    (.of_forall fun K => (hf.exp.sub (hf.min aemeasurable_const).exp).aestronglyMeasurable)
    (.of_forall fun K => ae_of_all _ fun x => ?_) he (ae_of_all _ fun x => ?_)
  · have h := Real.exp_le_exp.2 (min_le_left (f x) K)
    rw [Real.norm_of_nonneg (sub_nonneg.2 h)]
    linarith [Real.exp_pos (min (f x) K)]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (f x)).mono fun K hK => ?_)
    dsimp only
    rw [min_eq_left hK, sub_self]

end MeasureTheory
