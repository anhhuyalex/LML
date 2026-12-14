/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Negative moments from a polynomial Laplace bound

Talagrand, *Mean Field Models for Spin Glasses*, Lemma 7.4.8 and its proof (7.55)–(7.58), in a
model-free form. Let `Y ≥ 0` be a random variable whose Laplace transform decays polynomially,
`E e^{-t Y} ≤ t^{-c}` for every `t ≥ 1`. Then

* `P (Y ≤ x) ≤ (e x / c)^c` for `0 < x ≤ c` (the Chernoff bound (A.8) at the optimal `t = c / x`),
* `Y > 0` almost surely, and
* `E Y^{-k} ≤ (e / c)^k · c / (c - k)` for every real `0 < k < c` (layer cake (A.33)).

The second step is a separate statement about polynomial lower tails,
`integrable_rpow_neg_of_measureReal_le_le`: if `P (Y ≤ x) ≤ (x / x₀)^c` for `0 < x ≤ x₀`, then
`E Y^{-k} ≤ x₀^{-k} c / (c - k)`.

## Main statements

* `ProbabilityTheory.integrable_rpow_neg_of_measureReal_le_le`
* `ProbabilityTheory.measureReal_le_le_of_mgf_neg_le`
* `ProbabilityTheory.ae_pos_of_mgf_neg_le`
* `ProbabilityTheory.integrable_rpow_neg_of_mgf_neg_le`
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}

/-- **Negative moments from a polynomial lower tail.** On a probability space, if `Y ≥ 0` a.s. and
`P (Y ≤ x) ≤ (x / x₀)^c` for every `0 < x ≤ x₀`, then for every real `0 < k < c` the negative
moment `Y^{-k}` is integrable and `E Y^{-k} ≤ x₀^{-k} · c / (c - k)`. -/
theorem integrable_rpow_neg_of_measureReal_le_le [IsProbabilityMeasure P]
    (hYm : AEMeasurable Y P) (hY0 : 0 ≤ᵐ[P] Y) {x₀ c k : ℝ} (hx₀ : 0 < x₀) (hk : 0 < k)
    (hkc : k < c) (htail : ∀ x, 0 < x → x ≤ x₀ → P.real {ω | Y ω ≤ x} ≤ (x / x₀) ^ c) :
    Integrable (fun ω => Y ω ^ (-k)) P ∧ ∫ ω, Y ω ^ (-k) ∂P ≤ x₀ ^ (-k) * (c / (c - k)) := by
  set T : ℝ := x₀ ^ (-k) with hT
  have hT0 : 0 < T := rpow_pos_of_pos hx₀ _
  have hc0 : 0 < c := hk.trans hkc
  set p : ℝ := c / k with hp
  have hp1 : 1 < p := by rw [hp, one_lt_div hk]; exact hkc
  have hf0 : 0 ≤ᵐ[P] fun ω => Y ω ^ (-k) := by
    filter_upwards [hY0] with ω h using rpow_nonneg h _
  have hfm : AEMeasurable (fun ω => Y ω ^ (-k)) P := hYm.pow_const _
  -- the tail of `Y ^ (-k)` above level `t ≥ T`
  have htailf : ∀ t, T ≤ t → P {ω | t < Y ω ^ (-k)} ≤ ENNReal.ofReal ((t / T) ^ (-p)) := by
    intro t ht
    have ht0 : 0 < t := hT0.trans_le ht
    set x : ℝ := t ^ (-k⁻¹) with hx
    have hxpos : 0 < x := rpow_pos_of_pos ht0 _
    have hxx₀ : x ≤ x₀ := by
      have : x₀ = T ^ (-k⁻¹) := by
        rw [hT, ← rpow_mul hx₀.le, neg_mul_neg, mul_inv_cancel₀ hk.ne', rpow_one]
      rw [this, hx]
      exact rpow_le_rpow_of_nonpos hT0 ht (by simpa using hk.le)
    have hsub : {ω | t < Y ω ^ (-k)} ≤ᵐ[P] {ω | Y ω ≤ x} := by
      filter_upwards [hY0] with ω hω hmem
      change t < Y ω ^ (-k) at hmem
      rcases hω.eq_or_lt with h | h
      · rw [← h, Pi.zero_apply, zero_rpow (by simpa using hk.ne')] at hmem; linarith
      · have h1 : (Y ω ^ (-k)) ^ (-k⁻¹) ≤ x := by
          rw [hx]; exact rpow_le_rpow_of_nonpos ht0 hmem.le (by simpa using hk.le)
        rwa [← rpow_mul h.le, neg_mul_neg, mul_inv_cancel₀ hk.ne', rpow_one] at h1
    calc P {ω | t < Y ω ^ (-k)} ≤ P {ω | Y ω ≤ x} := measure_mono_ae hsub
      _ = ENNReal.ofReal (P.real {ω | Y ω ≤ x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((x / x₀) ^ c) := ENNReal.ofReal_le_ofReal (htail x hxpos hxx₀)
      _ = ENNReal.ofReal ((t / T) ^ (-p)) := by
        congr 1
        rw [hx, hT, hp, div_rpow ht0.le (rpow_pos_of_pos hx₀ _).le,
          div_rpow (rpow_pos_of_pos ht0 _).le hx₀.le, ← rpow_mul ht0.le, ← rpow_mul hx₀.le,
          show -k⁻¹ * c = -(c / k) by ring, show -k * -(c / k) = c by field_simp]
  -- the layer cake integral
  have h1 : ∀ t ∈ Ioi T, (t / T) ^ (-p) = T ^ p * t ^ (-p) := fun t (ht : T < t) => by
    rw [div_rpow (hT0.trans ht).le hT0.le, rpow_neg hT0.le, div_inv_eq_mul, mul_comm]
  have hint : IntegrableOn (fun t : ℝ => (t / T) ^ (-p)) (Ioi T) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hT0).const_mul (T ^ p))
      (fun t ht => (h1 t ht).symm) measurableSet_Ioi
  have hval : ∫ t in Ioi T, (t / T) ^ (-p) = T / (p - 1) := by
    have hTT : T ^ p * T ^ (-p + 1) = T := by rw [← rpow_add hT0]; ring_nf; exact rpow_one T
    rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hT0, mul_div_assoc', mul_neg, hTT,
      show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]
  have hlin : ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P ≤ ENNReal.ofReal (T * (c / (c - k))) := by
    rw [lintegral_eq_lintegral_meas_lt P hf0 hfm, ← Ioc_union_Ioi_eq_Ioi hT0.le,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h1 : ∫⁻ t in Ioc 0 T, P {ω | t < Y ω ^ (-k)} ≤ ENNReal.ofReal T := by
      calc ∫⁻ t in Ioc 0 T, P {ω | t < Y ω ^ (-k)} ≤ ∫⁻ _ in Ioc 0 T, 1 :=
            lintegral_mono fun _ => prob_le_one
        _ = ENNReal.ofReal T := by simp
    have h2 : ∫⁻ t in Ioi T, P {ω | t < Y ω ^ (-k)} ≤ ENNReal.ofReal (T / (p - 1)) := by
      calc ∫⁻ t in Ioi T, P {ω | t < Y ω ^ (-k)}
          ≤ ∫⁻ t in Ioi T, ENNReal.ofReal ((t / T) ^ (-p)) :=
            setLIntegral_mono' measurableSet_Ioi fun t (ht : T < t) => htailf t ht.le
        _ = ENNReal.ofReal (T / (p - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
              (ae_of_all _ fun t (ht : T < t) =>
                rpow_nonneg (div_nonneg (hT0.trans ht).le hT0.le) _)), hval]
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add hT0.le (div_nonneg hT0.le (by linarith))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hp]
    field_simp
    ring
  have hfin : HasFiniteIntegral (fun ω => Y ω ^ (-k)) P := by
    rw [hasFiniteIntegral_iff_ofReal hf0]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hfm.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- The Laplace transform `t ↦ E e^{-t Y}` of a nonnegative random variable is finite. -/
theorem integrable_exp_neg_mul_of_ae_nonneg [IsFiniteMeasure P] (hYm : AEMeasurable Y P)
    (hY0 : 0 ≤ᵐ[P] Y) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun ω => exp (-t * Y ω)) P :=
  (integrable_const (1 : ℝ)).mono' (hYm.const_mul _).exp.aestronglyMeasurable (by
    filter_upwards [hY0] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) h)

/-- **Polynomial lower tail from a polynomial Laplace bound** (Talagrand (7.55)–(7.57)). If
`Y ≥ 0` a.s. and `E e^{-t Y} ≤ t^{-c}` for every `t ≥ 1`, then `P (Y ≤ x) ≤ (e x / c)^c` for
`0 < x ≤ c`: the Chernoff bound (A.8) at `t = c / x`. -/
theorem measureReal_le_le_of_mgf_neg_le [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    (hY0 : 0 ≤ᵐ[P] Y) {c : ℝ} (hL : ∀ t, 1 ≤ t → mgf Y P (-t) ≤ t ^ (-c)) {x : ℝ} (hx : 0 < x)
    (hxc : x ≤ c) : P.real {ω | Y ω ≤ x} ≤ (exp 1 * x / c) ^ c := by
  have hc : 0 < c := hx.trans_le hxc
  set t : ℝ := c / x with ht
  have ht1 : 1 ≤ t := (one_le_div hx).2 hxc
  calc P.real {ω | Y ω ≤ x} ≤ exp (-(-t) * x) * mgf Y P (-t) :=
        measure_le_le_exp_mul_mgf x (by linarith) (by
          simpa using integrable_exp_neg_mul_of_ae_nonneg hYm hY0 (by linarith : 0 ≤ t))
    _ ≤ exp (t * x) * t ^ (-c) := by
        rw [neg_neg]; exact mul_le_mul_of_nonneg_left (hL t ht1) (exp_pos _).le
    _ = (exp 1 * x / c) ^ c := by
        rw [ht, div_mul_cancel₀ c hx.ne', ← exp_one_rpow, rpow_neg (by positivity),
          ← inv_rpow (by positivity), inv_div, ← mul_rpow (exp_pos 1).le (by positivity),
          mul_div_assoc]

/-- **Almost sure positivity from a polynomial Laplace bound.** If `Y ≥ 0` a.s. and
`E e^{-t Y} ≤ t^{-c}` for every `t ≥ 1`, with `c > 0`, then `Y > 0` a.s. -/
theorem ae_pos_of_mgf_neg_le [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    (hY0 : 0 ≤ᵐ[P] Y) {c : ℝ} (hc : 0 < c) (hL : ∀ t, 1 ≤ t → mgf Y P (-t) ≤ t ^ (-c)) :
    ∀ᵐ ω ∂P, 0 < Y ω := by
  have hle : ∀ t, 1 ≤ t → P.real {ω | Y ω ≤ 0} ≤ t ^ (-c) := fun t ht => by
    calc P.real {ω | Y ω ≤ 0} ≤ exp (-(-t) * 0) * mgf Y P (-t) :=
          measure_le_le_exp_mul_mgf 0 (by linarith) (by
            simpa using integrable_exp_neg_mul_of_ae_nonneg hYm hY0 (by linarith : 0 ≤ t))
      _ ≤ t ^ (-c) := by simpa using hL t ht
  have h0 : P.real {ω | Y ω ≤ 0} ≤ 0 :=
    ge_of_tendsto (tendsto_rpow_neg_atTop hc) ((eventually_ge_atTop 1).mono hle)
  rw [ae_iff]
  simp_rw [not_lt]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- **Negative moments from a polynomial Laplace bound** (Talagrand, Lemma 7.4.8, model-free).
If `Y ≥ 0` a.s. and `E e^{-t Y} ≤ t^{-c}` for every `t ≥ 1`, then for every real `0 < k < c`,
`Y^{-k}` is integrable and `E Y^{-k} ≤ (e / c)^k · c / (c - k)`. -/
theorem integrable_rpow_neg_of_mgf_neg_le [IsProbabilityMeasure P] (hYm : AEMeasurable Y P)
    (hY0 : 0 ≤ᵐ[P] Y) {c : ℝ} (hL : ∀ t, 1 ≤ t → mgf Y P (-t) ≤ t ^ (-c)) {k : ℝ} (hk : 0 < k)
    (hkc : k < c) :
    Integrable (fun ω => Y ω ^ (-k)) P ∧
      ∫ ω, Y ω ^ (-k) ∂P ≤ (exp 1 / c) ^ k * (c / (c - k)) := by
  have hc : 0 < c := hk.trans hkc
  have he : 1 ≤ exp 1 := one_le_exp zero_le_one
  have h := integrable_rpow_neg_of_measureReal_le_le hYm hY0 (x₀ := c / exp 1) (by positivity)
    hk hkc fun x hx hxx₀ => by
      have hxc : x ≤ c := hxx₀.trans (div_le_self hc.le he)
      refine (measureReal_le_le_of_mgf_neg_le hYm hY0 hL hx hxc).trans (le_of_eq ?_)
      congr 1
      field_simp
  rwa [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div] at h

end ProbabilityTheory
