/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Ward
public import TauCeti.Probability.Distributions.Semicircle.Pastur

/-!
# Stability of the Pastur equation

The Pastur equation `m = m_ν(z + t m)`, with `m_ν` the resolvent transform of `ν`, has one
solution `p` in the upper half-plane for `Im z > 0` (Tau Ceti). Here an approximate solution is
close to it: if `Im s ≥ 0` and `‖s‖ ≤ ν(ℝ) / Im z`, then `‖s - p‖ ≤ C ‖s - m_ν(z + t s)‖`, where
`C` depends on `t ν(ℝ)` and `Im z` only. As a consequence `p` is weakly continuous in `ν`.

The argument is the standard one for this equation: the difference of the two resolvent transforms
is `t (s - p)` times the integral of a product of resolvents, which the Cauchy–Schwarz inequality
bounds by two factors, one of them less than `1` at the solution. No source states the bound in this
form.

## Main results

* `TauCeti.Probability.IsPasturSolution.mul_integral_sq_norm_resolvent_le`.
* `TauCeti.Probability.IsPasturSolution.norm_sub_le`.
* `TauCeti.Probability.IsPasturSolution.tendsto_of_tendsto`.
-/

public section

open MeasureTheory Complex Filter
open scoped NNReal Topology

namespace TauCeti.Probability.IsPasturSolution

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {t : ℝ≥0} {z p s : ℂ}

/-- The squared norm of the resolvent is integrable away from the real axis. -/
private theorem memLp_resolvent {w : ℂ} (hw : 0 < w.im) :
    MemLp (fun x : ℝ => resolvent w x) 2 ν := by
  simp_rw [Complex.resolvent_real_eq_inv]
  refine MemLp.of_bound (by fun_prop) w.im⁻¹ (.of_forall fun x => ?_)
  rw [norm_inv]
  refine inv_anti₀ hw (le_trans ?_ (abs_im_le_norm _))
  rw [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hw]

/-- **Cauchy–Schwarz for the difference of two resolvent transforms.** -/
private theorem norm_resolventTransform_sub_le {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) :
    ‖resolventTransform ν v - resolventTransform ν w‖ ≤
      ‖v - w‖ * (√(∫ x, ‖resolvent v x‖ ^ 2 ∂ν) * √(∫ x, ‖resolvent w x‖ ^ 2 ∂ν)) := by
  rw [resolventTransform_sub_resolventTransform hv.ne' hw.ne', norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  simp_rw [norm_mul]
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := fun x : ℝ => resolvent v x)
    (g := fun x : ℝ => resolvent w x) Real.HolderConjugate.two_two
    (by simpa using memLp_resolvent hv) (by simpa using memLp_resolvent hw)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

omit [IsFiniteMeasure ν] in
/-- The imaginary part of `z + t m`. -/
private theorem im_add_ofReal_mul (z m : ℂ) (t : ℝ≥0) : (z + t * m).im = z.im + t * m.im := by
  simp

/-- The factor of the Cauchy–Schwarz bound at an approximate solution `s` is at most
`1 + t e / Im z`, where `e` is the defect of `s`. -/
private theorem sq_factor_le (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν ≤
      1 + t * ‖s - resolventTransform ν (z + t * s)‖ / z.im := by
  set e := ‖s - resolventTransform ν (z + t * s)‖ with he
  have hws : 0 < (z + t * s).im := by rw [im_add_ofReal_mul]; positivity
  set a : ℝ := t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν with ha
  have hw := im_resolventTransform_eq_mul_integral_sq_norm_resolvent ν (z + t * s)
  have hF : (resolventTransform ν (z + t * s)).im ≤ s.im + e := by
    have h1 := (le_abs_self _).trans (abs_im_le_norm (resolventTransform ν (z + t * s) - s))
    rw [sub_im, norm_sub_rev] at h1
    linarith
  have h2 : a * (z.im + t * s.im) ≤ z.im + t * s.im + t * e := by
    have h3 := mul_le_mul_of_nonneg_left hF t.coe_nonneg
    rw [hw, im_add_ofReal_mul] at h3
    rw [ha]
    nlinarith
  have h4 : t * e ≤ t * e / z.im * (z.im + t * s.im) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine le_of_mul_le_mul_right (h2.trans ?_) (im_add_ofReal_mul z s t ▸ hws)
  rw [add_mul, one_mul]
  linarith

/-- **The factor at the solution is bounded away from `1`, uniformly in `ν`**: by the imaginary part
of the equation it is `t Im p / (Im z + t Im p)`, and `Im p ≤ ν(ℝ) / Im z`. -/
theorem mul_integral_sq_norm_resolvent_le (h : IsPasturSolution ν t z p) (hz : 0 < z.im) :
    t * ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν ≤
      t * ν.real Set.univ / (z.im ^ 2 + t * ν.real Set.univ) := by
  set J := ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν
  set M := ν.real Set.univ
  have hp : p.im = (z.im + t * p.im) * J := h.im_eq
  have hpM : p.im * z.im ≤ M := (le_div_iff₀ hz).1
    (((le_abs_self _).trans (abs_im_le_norm p)).trans (h.norm_le hz))
  have hw : 0 < z.im + t * p.im := by have := h.im_pos; positivity
  have hM : 0 ≤ M := measureReal_nonneg
  have key : t * J * (z.im + t * p.im) = t * p.im := by linear_combination -(t : ℝ) * hp
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hw
  have h1 := mul_le_mul_of_nonneg_left hpM (mul_nonneg t.coe_nonneg hz.le)
  calc t * J * (z.im ^ 2 + t * M) * (z.im + t * p.im)
      = t * J * (z.im + t * p.im) * (z.im ^ 2 + t * M) := by ring
    _ = t * p.im * (z.im ^ 2 + t * M) := by rw [key]
    _ ≤ t * M * (z.im + t * p.im) := by nlinarith

/-- **Stability of the Pastur equation.** Let `p` be the solution and `s` a point of the closed
upper half-plane with `‖s‖ ≤ ν(ℝ) / Im z`. Then `‖s - p‖` is at most a constant times the defect
`‖s - m_ν(z + t s)‖`. The constant depends on `t ν(ℝ)` and `Im z` only. -/
theorem norm_sub_le (h : IsPasturSolution ν t z p) (hz : 0 < z.im) (hs : 0 ≤ s.im)
    (hsn : ‖s‖ ≤ ν.real Set.univ / z.im) :
    ‖s - p‖ ≤ (1 + √(t * ν.real Set.univ / (z.im ^ 2 + t * ν.real Set.univ)) *
          (t * ν.real Set.univ / z.im ^ 2)) /
        (1 - √(t * ν.real Set.univ / (z.im ^ 2 + t * ν.real Set.univ))) *
      ‖s - resolventTransform ν (z + t * s)‖ := by
  set e := ‖s - resolventTransform ν (z + t * s)‖ with he
  set M := ν.real Set.univ with hM
  set c : ℝ := t * M / (z.im ^ 2 + t * M) with hc
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hcp : t * ∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν ≤ c :=
    h.mul_integral_sq_norm_resolvent_le hz
  have hws : 0 < (z + t * s).im := by rw [im_add_ofReal_mul]; positivity
  have hwp : 0 < (z + t * p).im := by
    rw [im_add_ofReal_mul]; have := h.im_pos; positivity
  have hc1 : √c < 1 := (Real.sqrt_lt' one_pos).2 (by
    rw [one_pow, hc, div_lt_one (by positivity)]
    exact lt_add_of_pos_left _ (by positivity))
  set a : ℝ := t * ∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν with ha
  have ha1 : a ≤ 1 + t * e / z.im := sq_factor_le hz hs
  have hsa : √a ≤ 1 + t * e / z.im / 2 := by
    refine (Real.sqrt_le_sqrt ha1).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [sq_nonneg (t * e / z.im / 2)]
  have hdiff : ‖s - p‖ ≤ e + √a * √c * ‖s - p‖ := by
    have h1 := norm_resolventTransform_sub_le (ν := ν) hws hwp
    rw [← h.eq_resolventTransform, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_of_nonneg t.coe_nonneg] at h1
    have h2 : t * (√(∫ x, ‖resolvent (z + t * s) x‖ ^ 2 ∂ν) *
        √(∫ x, ‖resolvent (z + t * p) x‖ ^ 2 ∂ν)) ≤ √a * √c := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcp)
        (Real.sqrt_nonneg a))
      rw [ha, Real.sqrt_mul t.coe_nonneg, Real.sqrt_mul t.coe_nonneg,
        mul_mul_mul_comm, Real.mul_self_sqrt t.coe_nonneg]
    refine (norm_sub_le_norm_sub_add_norm_sub s (resolventTransform ν (z + t * s)) p).trans
      (add_le_add le_rfl (h1.trans (le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))))
    ring
  have hB : ‖s - p‖ ≤ 2 * (M / z.im) :=
    (_root_.norm_sub_le _ _).trans (by linarith [h.norm_le hz])
  have key : (1 - √c) * ‖s - p‖ ≤ (1 + √c * (t * M / z.im ^ 2)) * e := by
    have h1 : √a * √c * ‖s - p‖ ≤ √c * ‖s - p‖ + t * e / z.im / 2 * √c * (2 * (M / z.im)) := by
      have h2 := mul_le_mul_of_nonneg_right hsa (mul_nonneg (Real.sqrt_nonneg c)
        (norm_nonneg (s - p)))
      have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ t * e / z.im / 2 * √c by positivity)
      linear_combination h2 + h3
    have h4 : t * e / z.im / 2 * √c * (2 * (M / z.im)) = √c * (t * M / z.im ^ 2) * e := by
      field_simp
    linear_combination hdiff + h1 + h4.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hc1), mul_comm]
  exact key

omit [IsFiniteMeasure ν] in
/-- Where `Im w ≥ η > 0`, the squared norm of the resolvent integrates to at most `ν(ℝ) / η²`. -/
private theorem integral_sq_norm_resolvent_le [IsFiniteMeasure ν] {w : ℂ} {η : ℝ} (hη : 0 < η)
    (hw : η ≤ w.im) : ∫ x, ‖resolvent w x‖ ^ 2 ∂ν ≤ ν.real Set.univ * η⁻¹ ^ 2 := by
  have hb (x : ℝ) : ‖resolvent w x‖ ≤ η⁻¹ := by
    rw [Complex.resolvent_real_eq_inv, norm_inv]
    refine inv_anti₀ hη (hw.trans (le_trans ?_ (abs_im_le_norm _)))
    rw [sub_im, ofReal_im, zero_sub, abs_neg]
    exact le_abs_self _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (η⁻¹ ^ 2))
    (.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)).trans_eq ?_
  rw [integral_const, smul_eq_mul]

/-- The resolvent transforms at converging points of the upper half-plane, of weakly converging
measures, converge. -/
private theorem tendsto_resolventTransform {K : Type*} {l : Filter K} {μ : K → FiniteMeasure ℝ}
    {μ₀ : FiniteMeasure ℝ} (hμ : Tendsto μ l (𝓝 μ₀)) {w : K → ℂ} {w₀ : ℂ}
    (hw : Tendsto w l (𝓝 w₀)) {η : ℝ} (hη : 0 < η) (hwk : ∀ k, η ≤ (w k).im) (hw₀ : η ≤ w₀.im) :
    Tendsto (fun k => resolventTransform (μ k : Measure ℝ) (w k)) l
      (𝓝 (resolventTransform (μ₀ : Measure ℝ) w₀)) := by
  have h0 : 0 < w₀.im := hη.trans_le hw₀
  have hcont : Continuous fun x : ℝ => resolvent w₀ x := by
    simp_rw [Complex.resolvent_real_eq_inv]
    refine (continuous_ofReal.sub continuous_const).inv₀ fun x hx => ?_
    exact h0.ne' (by simpa using congrArg Complex.im hx)
  set f : BoundedContinuousFunction ℝ ℂ := .ofNormedAddCommGroup _ hcont w₀.im⁻¹ fun x => by
    rw [Complex.resolvent_real_eq_inv, norm_inv]
    refine inv_anti₀ h0 (le_trans ?_ (abs_im_le_norm _))
    rw [sub_im, ofReal_im, zero_sub, abs_neg]
    exact le_abs_self _
  have h1 : Tendsto (fun k => resolventTransform (μ k : Measure ℝ) w₀) l
      (𝓝 (resolventTransform (μ₀ : Measure ℝ) w₀)) := by
    simp only [resolventTransform_apply]
    exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hμ f
  have h2 : Tendsto (fun k => resolventTransform (μ k : Measure ℝ) (w k) -
      resolventTransform (μ k : Measure ℝ) w₀) l (𝓝 0) := by
    have hm : Tendsto (fun k => (μ k : Measure ℝ).real Set.univ) l
        (𝓝 ((μ₀ : Measure ℝ).real Set.univ)) := NNReal.tendsto_coe.2 hμ.mass
    refine squeeze_zero_norm (a := fun k => ‖w k - w₀‖ *
      ((μ k : Measure ℝ).real Set.univ * η⁻¹ ^ 2)) (fun k => ?_) ?_
    · refine (norm_resolventTransform_sub_le (hη.trans_le (hwk k)) h0).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (mul_le_mul (Real.sqrt_le_sqrt (integral_sq_norm_resolvent_le hη (hwk k)))
        (Real.sqrt_le_sqrt (integral_sq_norm_resolvent_le hη hw₀)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
    · have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 hw).mul (hm.mul_const (η⁻¹ ^ 2))
      rwa [zero_mul] at h3
  simpa using h2.add h1

/-- **The solution of the Pastur equation is weakly continuous in the measure.** -/
theorem tendsto_of_tendsto {K : Type*} {l : Filter K} {μ : K → FiniteMeasure ℝ}
    {μ₀ : FiniteMeasure ℝ} (hμ : Tendsto μ l (𝓝 μ₀)) (hz : 0 < z.im) {q : K → ℂ}
    (hq : ∀ k, IsPasturSolution (μ k : Measure ℝ) t z (q k))
    (hp : IsPasturSolution (μ₀ : Measure ℝ) t z p) : Tendsto q l (𝓝 p) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  have hμu : Tendsto μ u (𝓝 μ₀) := hμ.mono_left hu
  set R := ((μ₀.mass : ℝ) + 1) / z.im
  have hR : ∀ᶠ k in u, q k ∈ Metric.closedBall (0 : ℂ) R := by
    filter_upwards [(NNReal.tendsto_coe.2 hμu.mass).eventually_le_const
      (lt_add_one (μ₀.mass : ℝ))] with k hk
    rw [mem_closedBall_zero_iff]
    exact ((hq k).norm_le hz).trans (div_le_div_of_nonneg_right hk hz.le)
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' (u.map q) hR
  replace ha : Tendsto q u (𝓝 a) := ha
  have ha0 : 0 ≤ a.im := ge_of_tendsto' ((continuous_im.tendsto a).comp ha)
    fun k => (hq k).im_pos.le
  have him (m : ℂ) (hm : 0 ≤ m.im) : z.im ≤ (z + t * m).im := by
    rw [im_add_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg t.coe_nonneg hm)
  have hlim : Tendsto q u (𝓝 (resolventTransform (μ₀ : Measure ℝ) (z + t * a))) := by
    refine (tendsto_resolventTransform hμu (w := fun k => z + t * q k)
      (tendsto_const_nhds.add (ha.const_mul _)) hz (fun k => him _ (hq k).im_pos.le)
      (him a ha0)).congr fun k => ?_
    exact ((hq k).eq_resolventTransform).symm
  have heq := tendsto_nhds_unique ha hlim
  have hμ0 : (μ₀ : Measure ℝ) ≠ 0 := fun h0 => by
    have h1 := hp.im_pos
    rw [hp.eq_resolventTransform, h0, resolventTransform_apply, integral_zero_measure,
      zero_im] at h1
    exact lt_irrefl _ h1
  have hsol : IsPasturSolution (μ₀ : Measure ℝ) t z a :=
    ⟨heq ▸ im_resolventTransform_pos hμ0 (hz.trans_le (him a ha0)), heq⟩
  exact hsol.unique hp hz ▸ ha

end TauCeti.Probability.IsPasturSolution

end
