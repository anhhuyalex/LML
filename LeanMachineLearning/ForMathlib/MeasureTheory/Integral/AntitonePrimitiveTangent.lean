/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The primitive of an antitone function with a singularity at the left end

Let `h` be antitone on `(a, ∞)` and integrable on `(a, x)` for some `x > a`; it may be unbounded at
`a`. Then the primitive `y ↦ ∫ t in a..y, h t` is concave, and here it is shown to lie below the
line of slope `h x` through its value at `x`. Tau Ceti's
`AntitoneOn.mul_sub_le_intervalIntegral_sub` is the case of a function that is antitone up to the
end point `a`.

If `h` grows at the left end at most by a factor `q < 2` when the distance to `a = 0` is halved,
then the primitive is at most a multiple of `x * h x`. This holds for regularly varying functions of
an index above `-1`, and it does not need Karamata's theorem.

## Main results

* `AntitoneOn.intervalIntegrable_of_le`: integrability on longer intervals.
* `AntitoneOn.integral_le_add_mul_sub`: the supporting line.
* `AntitoneOn.integral_le_mul_of_forall_half_le`: the bound under a doubling condition.
* `AntitoneOn.exists_forall_integral_le_mul`: the bound on the whole interval, with another
  constant, if the doubling condition holds near the left end.
* `TauCeti.IsRegularlyVarying.exists_eventually_half_le`: regular variation implies the doubling
  condition.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.15 and 13.17.
-/

public section

open MeasureTheory Set

variable {h : ℝ → ℝ} {a x y : ℝ}

/-- An antitone function on `(a, ∞)` that is integrable near `a` is integrable on `(a, y)`. -/
theorem AntitoneOn.intervalIntegrable_of_le (hh : AntitoneOn h (Ioi a)) (hx : a < x)
    (hi : IntervalIntegrable h volume a x) (hy : a ≤ y) : IntervalIntegrable h volume a y := by
  rcases le_total y x with hyx | hxy
  · exact hi.mono_set (by rw [uIcc_of_le hy, uIcc_of_le hx.le]; exact Icc_subset_Icc_right hyx)
  refine hi.trans (hh.mono ?_).intervalIntegrable
  rw [uIcc_of_le hxy]
  exact fun t ht ↦ hx.trans_le ht.1

/-- **A supporting line for the primitive of an antitone function** that may be unbounded at the
left end `a` of its domain. -/
theorem AntitoneOn.integral_le_add_mul_sub (hh : AntitoneOn h (Ioi a)) (hx : a < x)
    (hi : IntervalIntegrable h volume a x) (hy : a ≤ y) :
    ∫ t in a..y, h t ≤ (∫ t in a..x, h t) + h x * (y - x) := by
  have hiy := hh.intervalIntegrable_of_le hx hi hy
  have hxy := intervalIntegral.integral_interval_sub_left hi hiy
  rcases le_total y x with h1 | h1
  · have h2 := intervalIntegral.integral_mono_on_of_le_Ioo h1 intervalIntegrable_const
      (hiy.symm.trans hi) fun t ht ↦ hh (hy.trans_lt ht.1) hx ht.2.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  · have h2 := intervalIntegral.integral_mono_on_of_le_Ioo h1 (hi.symm.trans hiy)
      intervalIntegrable_const fun t ht ↦ hh hx (hx.trans ht.1) ht.1.le
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm] at h2
    linarith

/-- The bound under the doubling condition, for the integral from a point `δ > 0`. -/
private lemma integral_le_of_forall_half_le {q δ : ℝ} (hh : AntitoneOn h (Ioc 0 x))
    (h0 : ∀ t ∈ Ioc 0 x, 0 ≤ h t) (hq : 0 ≤ q) (hq2 : q < 2)
    (hhalf : ∀ t ∈ Ioc 0 x, h (t / 2) ≤ q * h t) (hδ : 0 < δ) (hδx : δ ≤ x) :
    ∫ t in δ..x, h t ≤ q / (2 - q) * (x * h x) := by
  have hx := hδ.trans_le hδx
  have hint {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hcx : c ≤ x) (hdx : d ≤ x) :
      IntervalIntegrable h volume c d :=
    AntitoneOn.intervalIntegrable (hh.mono fun t (ht : t ∈ Icc (min c d) (max c d)) ↦
      ⟨(lt_min hc hd).trans_le ht.1, ht.2.trans (max_le hcx hdx)⟩)
  have hx2 : x / 2 ≤ x := by linarith
  have hxh : 0 ≤ x * h x := mul_nonneg hx.le (h0 x ⟨hx, le_rfl⟩)
  -- the part above `x / 2`
  have h1 {c : ℝ} (hc : x / 2 ≤ c) (hcx : c ≤ x) : ∫ t in c..x, h t ≤ q / 2 * (x * h x) := by
    have hc0 : 0 < c := (half_pos hx).trans_le hc
    have h2 := intervalIntegral.integral_mono_on hcx (hint hc0 hx hcx le_rfl)
      (intervalIntegrable_const (c := q * h x)) fun t ht ↦
        (hh ⟨half_pos hx, hx2⟩ ⟨hc0.trans_le ht.1, ht.2⟩ (hc.trans ht.1)).trans
          (hhalf x ⟨hx, le_rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    refine h2.trans ?_
    have h3 : (x - c) * (q * h x) ≤ x / 2 * (q * h x) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hq (h0 x ⟨hx, le_rfl⟩))
    linarith
  have hq' : q / 2 ≤ q / (2 - q) := div_le_div_of_nonneg_left hq (by linarith) (by linarith)
  rcases le_total (x / 2) δ with hcase | hcase
  · exact (h1 hcase hδx).trans (mul_le_mul_of_nonneg_right hq' hxh)
  have h2δ : 2 * δ ≤ x := by linarith
  -- the part below `x / 2`, rescaled
  have h2 : ∫ t in δ..x / 2, h t ≤ q / 2 * ∫ t in δ..x, h t := by
    have h3 : ∫ t in δ..x / 2, h t = 2⁻¹ * ∫ t in 2 * δ..x, h (t / 2) := by
      rw [intervalIntegral.integral_comp_div _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
        smul_eq_mul, inv_mul_cancel_left₀ two_ne_zero]
    have h4 : ∫ t in 2 * δ..x, h (t / 2) ≤ ∫ t in 2 * δ..x, q * h t := by
      refine intervalIntegral.integral_mono_on h2δ ?_
        ((hint (by linarith) hx h2δ le_rfl).const_mul q) fun t ht ↦
          hhalf t ⟨(by linarith : 0 < 2 * δ).trans_le ht.1, ht.2⟩
      refine AntitoneOn.intervalIntegrable fun s hs t ht hst ↦ ?_
      rw [uIcc_of_le h2δ] at hs ht
      exact hh ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (by linarith)
    have h5 : ∫ t in 2 * δ..x, h t ≤ ∫ t in δ..x, h t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint hδ (by linarith) hδx h2δ) (hint (by linarith) hx h2δ le_rfl)]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        h0 t ⟨hδ.trans_le ht.1, ht.2.trans h2δ⟩)
    rw [intervalIntegral.integral_const_mul] at h4
    rw [h3]
    have h6 := mul_le_mul_of_nonneg_left h5 hq
    linarith
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hint hδ (half_pos hx) hδx hx2) (hint (half_pos hx) hx hx2 le_rfl)
  have h4 := h1 le_rfl hx2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- **The primitive of an antitone function under a doubling condition**: let `h ≥ 0` be antitone on
`(0, x]`, and let `h (t / 2) ≤ q h t` there with `q < 2`. Then `h` is integrable near `0`, and
`∫₀ˣ h ≤ q / (2 - q) x h x`. -/
theorem AntitoneOn.integral_le_mul_of_forall_half_le {q : ℝ} (hh : AntitoneOn h (Ioc 0 x))
    (h0 : ∀ t ∈ Ioc 0 x, 0 ≤ h t) (hx : 0 < x) (hq : 0 ≤ q) (hq2 : q < 2)
    (hhalf : ∀ t ∈ Ioc 0 x, h (t / 2) ≤ q * h t) :
    IntervalIntegrable h volume 0 x ∧ ∫ t in 0..x, h t ≤ q / (2 - q) * (x * h x) := by
  have hint (δ : ℝ) (hδ : δ ∈ Ioc 0 x) : IntegrableOn h (Ioc δ x) := by
    have h1 := (hh.mono fun t ht ↦ ⟨(lt_min hδ.1 hx).trans_le ht.1,
      ht.2.trans (max_le hδ.2 le_rfl)⟩ : AntitoneOn h (uIcc δ x)).intervalIntegrable (μ := volume)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.2).1 h1
  have hlim : Filter.Tendsto (fun n : ℕ ↦ x / (n + 1)) Filter.atTop (nhds 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat x).comp (Filter.tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp
  have hmem (n : ℕ) : x / (n + 1) ∈ Ioc 0 x :=
    ⟨by positivity, div_le_self hx.le (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hi : IntegrableOn h (Ioc 0 x) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := q / (2 - q) * (x * h x))
      (fun n ↦ hint _ (hmem n)) hlim (.of_forall fun n ↦ ?_)
    refine le_of_eq_of_le ?_
      (integral_le_of_forall_half_le hh h0 hq hq2 hhalf (hmem n).1 (hmem n).2)
    rw [intervalIntegral.integral_of_le (hmem n).2]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      Real.norm_of_nonneg (h0 t ⟨(hmem n).1.trans ht.1, ht.2⟩)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hi
  refine ⟨hi', le_of_tendsto (f := fun n : ℕ ↦ ∫ t in x / (n + 1)..x, h t) (x := Filter.atTop) ?_
    (.of_forall fun n ↦ integral_le_of_forall_half_le hh h0 hq hq2 hhalf (hmem n).1 (hmem n).2)⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hi' right_mem_uIcc
  have h1 := (hc 0 left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall
    fun n ↦ by rw [uIcc_of_le hx.le]; exact ⟨(hmem n).1.le, (hmem n).2⟩⟩)
  simpa only [Function.comp_def, ← intervalIntegral.integral_symm] using h1.neg

/-- **The primitive of an antitone function under a doubling condition near the left end**: if `h`
is antitone and positive on `(0, x₀]`, and `h (t / 2) ≤ q h t` for small `t`, with `q < 2`, then
`∫₀ˣ h` is at most a fixed multiple of `x h x`, for all `x` in `(0, x₀]`. -/
theorem AntitoneOn.exists_forall_integral_le_mul {q x₀ : ℝ} (hh : AntitoneOn h (Ioc 0 x₀))
    (hx₀ : 0 < x₀) (h0 : 0 < h x₀) (hq2 : q < 2)
    (hhalf : ∀ᶠ t in nhdsWithin 0 (Ioi 0), h (t / 2) ≤ q * h t) :
    ∃ K > 0, ∀ x ∈ Ioc 0 x₀,
      IntervalIntegrable h volume 0 x ∧ ∫ t in 0..x, h t ≤ K * (x * h x) := by
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 x₀) : h x₀ ≤ h t := hh ht ⟨hx₀, le_rfl⟩ ht.2
  obtain ⟨δ', hδ', hδh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hhalf
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ' ∧ δ ≤ x₀ :=
    ⟨min δ' x₀, lt_min hδ' hx₀, min_le_left _ _, min_le_right _ _⟩
  have hsub : Ioc 0 δ ⊆ Ioc 0 x₀ := Ioc_subset_Ioc_right hδ2
  have hδm : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
  have hhδ : 0 < h δ := h0.trans_le (hpos δ (hsub hδm))
  have hq : 0 < q := by
    have h1 : h (δ / 2) ≤ q * h δ := hδh ⟨hδ, hδ1⟩
    have h2 := hpos (δ / 2) ⟨half_pos hδ, by linarith⟩
    exact pos_of_mul_pos_left (h0.trans_le (h2.trans h1)) hhδ.le
  have hsmall (x : ℝ) (hx : x ∈ Ioc 0 δ) := (hh.mono
    (Ioc_subset_Ioc_right (hx.2.trans hδ2))).integral_le_mul_of_forall_half_le
      (fun t ht ↦ h0.le.trans (hpos t ⟨ht.1, ht.2.trans (hx.2.trans hδ2)⟩)) hx.1 hq.le hq2
        fun t ht ↦ hδh ⟨ht.1, ht.2.trans (hx.2.trans hδ1)⟩
  obtain ⟨hiδ, -⟩ := hsmall δ hδm
  have hJ0 : 0 ≤ ∫ t in 0..δ, h t := intervalIntegral.integral_nonneg_of_ae_restrict hδ.le <|
    (ae_restrict_iff' measurableSet_Icc).2 <| (Measure.ae_ne volume 0).mono fun t ht0 ht ↦
      h0.le.trans (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2.trans hδ2⟩)
  set A := (∫ t in 0..δ, h t) + h δ * x₀
  have hA : 0 ≤ A := add_nonneg hJ0 (mul_nonneg hhδ.le hx₀.le)
  have hq2' : 0 < q / (2 - q) := div_pos hq (by linarith)
  refine ⟨q / (2 - q) + A / (δ * h x₀), by positivity, fun x hx ↦ ?_⟩
  have hxh : 0 ≤ x * h x := mul_nonneg hx.1.le (h0.le.trans (hpos x hx))
  rcases le_total x δ with hxδ | hxδ
  · refine (hsmall x ⟨hx.1, hxδ⟩).imp_right fun h1 ↦ h1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hxh
  have hiδx : IntervalIntegrable h volume δ x := by
    refine (hh.mono ?_).intervalIntegrable
    rw [uIcc_of_le hxδ]
    exact fun t ht ↦ ⟨hδ.trans_le ht.1, ht.2.trans hx.2⟩
  refine ⟨hiδ.trans hiδx, ?_⟩
  have h2 : ∫ t in δ..x, h t ≤ h δ * x₀ := by
    have h3 := intervalIntegral.integral_mono_on hxδ hiδx (intervalIntegrable_const (c := h δ))
      fun t ht ↦ hh (hsub hδm) ⟨hδ.trans_le ht.1, ht.2.trans hx.2⟩ ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hhδ.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hiδ hiδx]
  calc (∫ t in 0..δ, h t) + ∫ t in δ..x, h t ≤ A := add_le_add_right h2 _
    _ = A / (δ * h x₀) * (δ * h x₀) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ A / (δ * h x₀) * (x * h x) := mul_le_mul_of_nonneg_left
        (mul_le_mul hxδ (hpos x hx) h0.le hx.1.le) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hq2'.le) hxh

/-- If `t ↦ h t⁻¹` is regularly varying at `∞` with index `ρ < r`, then `h (t / 2) ≤ Q h t` for
small `t > 0`, with a factor `1 ≤ Q < 2 ^ r`. -/
theorem TauCeti.IsRegularlyVarying.exists_eventually_half_le {ρ r : ℝ}
    (hreg : IsRegularlyVarying ρ fun t ↦ h t⁻¹) (hρ : ρ < r) (hr : 0 < r) :
    ∃ Q, 1 ≤ Q ∧ Q < 2 ^ r ∧ ∀ᶠ t in nhdsWithin 0 (Ioi 0), h (t / 2) ≤ Q * h t := by
  have h1 : max 1 ((2 : ℝ) ^ ρ) < 2 ^ r :=
    max_lt (Real.one_lt_rpow one_lt_two hr) (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hρ)
  obtain ⟨Q, hQ1, hQ2⟩ := exists_between h1
  refine ⟨Q, (le_max_left _ _).trans hQ1.le, hQ2, ?_⟩
  have h2 := (hreg.tendsto_div 2 two_pos).eventually_le_const ((le_max_right _ _).trans_lt hQ1)
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (h2.and hreg.eventually_pos)] with t ht
  have h3 := (div_le_iff₀ ht.2).1 ht.1
  rwa [inv_inv, mul_inv, inv_inv, ← div_eq_mul_inv] at h3
