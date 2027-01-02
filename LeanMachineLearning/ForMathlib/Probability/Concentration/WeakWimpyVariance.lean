/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Probability.Independence.LargeValues
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherContraction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The weak and the wimpy variance of an unbounded empirical process

Let `x i` be independent, let `f t i` be a countable family of centered functions with square
integrable envelopes `F i`, and let `K = 𝔼 max_i F i (x i) ^ 2`. This file bounds the weak variance
`Σ² = 𝔼 ⨆ t, ∑ i, f t i (x i) ^ 2` by the wimpy variance `σ² = ⨆ t, ∑ i, 𝔼 f t i (x i) ^ 2`:

`Σ² ≤ σ² + 8 √K (𝔼 ⨆ t, ∑ i, f t i (x i) + 𝔼 ⨆ t, ∑ i, -f t i (x i)) + 4 / 3 K`.

The terms with `F i (x i) ^ 2 ≤ s` form a bounded process, to which symmetrization and contraction
apply. The remaining terms are rare if `s > K`, and by independence the sum of their means is at
most `s K / (s - K)`. The choice `s = 4 K` gives the constants above.

## Main results

* `ProbabilityTheory.integral_iSup_sum_sq_le_add_div`: the bound for every level `s > K`.
* `ProbabilityTheory.integral_iSup_sum_sq_le_of_memLp`: the bound with the level `s = 4 K`.
* `ProbabilityTheory.integral_iSup_sum_neg_eq_of_measurePreserving`: the two means on the right
  agree for symmetric processes.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 11.16 and Theorem 11.17, there for symmetric variables, with larger constants and
  with a proof by the Hoffmann-Jørgensen inequality.
-/

open MeasureTheory Set

public section

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] {μ : ι → Measure Z}
  [∀ i, IsProbabilityMeasure (μ i)] {f : T → ι → Z → ℝ} {F : ι → Z → ℝ}

/-- The large values of the squared envelopes, by `iIndepFun.sub_mul_sum_setIntegral_le`. -/
private theorem sum_integral_indicator_le (hFm : ∀ i, Measurable (F i))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) {s : ℝ}
    (hs : ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ < s) :
    ∫ z, ∑ i, {x | s < F i x ^ 2}.indicator (fun x ↦ F i x ^ 2) (z i) ∂Measure.pi μ ≤
      s * (∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) /
        (s - ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) := by
  have hK0 : 0 ≤ ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ :=
    integral_nonneg fun z ↦ Real.iSup_nonneg fun i ↦ sq_nonneg _
  have hm (i : ι) : MeasurableSet {x | s < F i x ^ 2} :=
    measurableSet_lt measurable_const ((hFm i).pow_const 2)
  have hi (i : ι) : Integrable (fun z : ι → Z ↦ F i (z i) ^ 2) (Measure.pi μ) :=
    ((hF i).comp_measurePreserving (measurePreserving_eval μ i)).integrable_sq
  have h := (iIndepFun_pi (μ := μ) (X := fun i x ↦ F i x ^ 2) fun i ↦
    ((hFm i).pow_const 2).aemeasurable).sub_mul_sum_setIntegral_le
      hi (fun _ _ ↦ sq_nonneg _)
      (hK0.trans hs.le)
  rw [le_div_iff₀' (sub_pos.2 hs)]
  refine le_trans (le_of_eq ?_) h
  have hii (i : ι) : Integrable (fun z : ι → Z ↦
      {x | s < F i x ^ 2}.indicator (fun x ↦ F i x ^ 2) (z i)) (Measure.pi μ) :=
    (hi i).indicator (measurable_pi_apply i (hm i))
  rw [integral_finsetSum _ fun i _ ↦ hii i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact integral_indicator (f := fun z : ι → Z ↦ F i (z i) ^ 2) (measurable_pi_apply i (hm i))

variable [Countable T] [Nonempty T]

/-- The bound for every level, for measurable envelopes. -/
private theorem integral_iSup_sum_sq_le_add_div_of_measurable (hfm : ∀ t i, Measurable (f t i))
    (hFm : ∀ i, Measurable (F i)) (hF : ∀ i, MemLp (F i) 2 (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) {v s : ℝ}
    (hv : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ v)
    (hs : ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ < s) :
    ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤
      4 * √s * (∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
        ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ) + v +
          s * (∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) /
            (s - ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) := by
  set S : ι → Set Z := fun i ↦ {x | F i x ^ 2 ≤ s}
  have hS (i : ι) : MeasurableSet (S i) :=
    measurableSet_le ((hFm i).pow_const 2) measurable_const
  have hSc (i : ι) : {x | s < F i x ^ 2} = (S i)ᶜ := by ext x; simp [S]
  have hsq (i : ι) : Integrable (fun z : ι → Z ↦ F i (z i) ^ 2) (Measure.pi μ) :=
    ((hF i).comp_measurePreserving (measurePreserving_eval μ i)).integrable_sq
  have hfF : ∀ᵐ z ∂Measure.pi μ, ∀ i t, f t i (z i) ^ 2 ≤ F i (z i) ^ 2 :=
    (Measure.ae_pi_of_ae hf).mono fun z hz i t ↦ sq_le_sq.2 ((hz i t).trans (le_abs_self _))
  have hsmall := integral_iSup_sum_indicator_sq_le μ (v := v) hS hfm
    (fun i ↦ (hF i).integrable one_le_two) hf (fun i ↦ (hf i).mono fun x hx hxS t ↦
      (hx t).trans ((le_abs_self _).trans (Real.abs_le_sqrt hxS))) (Real.sqrt_nonneg s) h0
    fun t ↦ (Finset.sum_le_sum fun i _ ↦ integral_mono_of_nonneg
      (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
      ((hF i).mono' (hfm t i).aestronglyMeasurable ((hf i).mono fun x hx ↦ hx t)).integrable_sq
      (ae_of_all _ fun x ↦ indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)).trans (hv t)
  refine le_trans ?_ (add_le_add hsmall (sum_integral_indicator_le hFm hF hs))
  -- The two integrands on the right are integrable.
  have hi1 : Integrable (fun z : ι → Z ↦ ⨆ t, ∑ i, (S i).indicator (fun x ↦ f t i x ^ 2) (z i))
      (Measure.pi μ) := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hsq i).mono' (Measurable.iSup fun t ↦
      Finset.measurable_fun_sum _ fun i _ ↦ (((hfm t i).pow_const 2).indicator (hS i)).comp
        (measurable_pi_apply i)).aestronglyMeasurable (hfF.mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun t ↦ Finset.sum_nonneg fun i _ ↦
      indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact ciSup_le fun t ↦ Finset.sum_le_sum fun i _ ↦
      (indicator_le_self' (fun _ _ ↦ sq_nonneg _) _).trans (hz i t)
  have hi2 : Integrable (fun z : ι → Z ↦
      ∑ i, {x | s < F i x ^ 2}.indicator (fun x ↦ F i x ^ 2) (z i)) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ ↦ ((hsq i).indicator (measurable_pi_apply i
      ((hSc i).symm ▸ (hS i).compl))).congr (ae_of_all _ fun z ↦ rfl)
  rw [← integral_add hi1 hi2]
  refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ Real.iSup_nonneg fun t ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (hi1.add hi2) (hfF.mono fun z hz ↦ ciSup_le fun t ↦ ?_)
  have hb : BddAbove (range fun t ↦ ∑ i, (S i).indicator (fun x ↦ f t i x ^ 2) (z i)) :=
    ⟨∑ i, F i (z i) ^ 2, forall_mem_range.2 fun t ↦ Finset.sum_le_sum fun i _ ↦
      (indicator_le_self' (fun _ _ ↦ sq_nonneg _) _).trans (hz i t)⟩
  refine le_trans ?_ (add_le_add_left (le_ciSup hb t) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hSc]
  by_cases h : z i ∈ S i
  · simp [h]
  · simpa [h] using hz i t

/-- **The weak and the wimpy variance of an unbounded process.** Let `x i` be independent, let the
countable family `f t i` be centered with square integrable envelopes `F i`, let
`∑ i, 𝔼 f t i (x i) ^ 2 ≤ v` for all `t`, and let `K = 𝔼 max_i F i (x i) ^ 2`. For every `s > K`,
the mean of `⨆ t, ∑ i, f t i (x i) ^ 2` is at most
`4 √s (𝔼 ⨆ t, ∑ i, f t i (x i) + 𝔼 ⨆ t, ∑ i, -f t i (x i)) + v + s K / (s - K)`. -/
theorem integral_iSup_sum_sq_le_add_div (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) {v s : ℝ} (hv : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ v)
    (hs : ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ < s) :
    ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤
      4 * √s * (∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
        ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ) + v +
          s * (∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) /
            (s - ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) := by
  have hae (i : ι) := (hF i).aestronglyMeasurable.ae_eq_mk
  have hK : ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ =
      ∫ z, ⨆ i, (hF i).aestronglyMeasurable.mk (F i) (z i) ^ 2 ∂Measure.pi μ :=
    integral_congr_ae ((Measure.ae_pi_of_ae hae).mono fun z hz ↦
      iSup_congr fun i ↦ congrArg (· ^ 2) (hz i))
  rw [hK] at hs ⊢
  exact integral_iSup_sum_sq_le_add_div_of_measurable hfm
    (fun i ↦ (hF i).aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    (fun i ↦ (hF i).ae_eq (hae i)) (fun i ↦ by
      filter_upwards [hf i, hae i] with x hx hx' t
      exact hx' ▸ hx t) h0 hv hs

/-- **The weak and the wimpy variance of an unbounded process**, for the level `s = 4 K`: with
`K = 𝔼 max_i F i (x i) ^ 2`, the mean of `⨆ t, ∑ i, f t i (x i) ^ 2` is at most
`8 √K (𝔼 ⨆ t, ∑ i, f t i (x i) + 𝔼 ⨆ t, ∑ i, -f t i (x i)) + v + 4 / 3 K`. -/
theorem integral_iSup_sum_sq_le_of_memLp (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, MemLp (F i) 2 (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0) {v : ℝ}
    (hv : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ v) :
    ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤
      8 * √(∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ) *
        (∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
          ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ) + v +
            4 / 3 * ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ := by
  have h (s : ℝ) := integral_iSup_sum_sq_le_add_div (s := s) hfm hF hf h0 hv
  have hK0 : 0 ≤ ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ :=
    integral_nonneg fun z ↦ Real.iSup_nonneg fun i ↦ sq_nonneg _
  set K := ∫ z, ⨆ i, F i (z i) ^ 2 ∂Measure.pi μ
  set A := ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
    ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ
  rcases hK0.eq_or_lt with hK | hK
  · -- If `K = 0`, let the level tend to `0`.
    rw [← hK] at h ⊢
    have hlim : Filter.Tendsto (fun s : ℝ ↦ 4 * √s * A + v) (nhdsWithin 0 (Ioi 0))
        (nhds (4 * √0 * A + v)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ 4 * √s * A + v).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine (ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)).trans
      (by simp)
    simpa using h s hs
  · refine (h (4 * K) (by linarith)).trans_eq ?_
    have h4 : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos two_pos).2 (by norm_num)
    rw [Real.sqrt_mul zero_le_four, h4]
    field_simp
    ring

omit [Countable T] [Nonempty T] in
/-- **Symmetric processes**: if measure-preserving maps `τ i` change the signs of all `f t i`, then
`⨆ t, ∑ i, -f t i (x i)` and `⨆ t, ∑ i, f t i (x i)` have the same mean. -/
theorem integral_iSup_sum_neg_eq_of_measurePreserving {τ : ι → Z ≃ᵐ Z}
    (hτ : ∀ i, MeasurePreserving (τ i) (μ i) (μ i)) (hfτ : ∀ t i x, f t i (τ i x) = -f t i x) :
    ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ = ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ := by
  have h := (measurePreserving_pi μ μ hτ).integral_comp
    (MeasurableEquiv.piCongrRight τ).measurableEmbedding fun z ↦ ⨆ t, ∑ i, f t i (z i)
  simpa only [hfτ] using h

end ProbabilityTheory
