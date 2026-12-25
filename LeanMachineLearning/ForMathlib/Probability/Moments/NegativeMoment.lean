/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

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
`E Y^{-k} ≤ x₀^{-k} c / (c - k)`. The same lower tail makes `Y` positive almost surely and, if `Y`
is integrable, `log Y` integrable (`ae_pos_and_integrable_log_of_measureReal_le_le`).

## Main statements

* `ProbabilityTheory.integrable_rpow_neg_of_measureReal_le_le`
* `ProbabilityTheory.ae_pos_and_integrable_log_of_measureReal_le_le`
* `ProbabilityTheory.measureReal_le_le_of_mgf_neg_le`
* `ProbabilityTheory.ae_pos_of_mgf_neg_le`
* `ProbabilityTheory.integrable_rpow_neg_of_mgf_neg_le`
* `ProbabilityTheory.lintegral_rpow_neg_eq_lintegral_laplace`
* `ProbabilityTheory.integral_rpow_neg_eq_integral_laplace`
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}

/-- The integral of a normalized power over the half-line where its base is at least one. -/
private theorem integrableOn_and_integral_Ioi_div_rpow_neg {T p : ℝ} (hT0 : 0 < T) (hp1 : 1 < p) :
    IntegrableOn (fun t : ℝ => (t / T) ^ (-p)) (Ioi T) ∧
      ∫ t in Ioi T, (t / T) ^ (-p) = T / (p - 1) := by
  have h1 : ∀ t ∈ Ioi T, (t / T) ^ (-p) = T ^ p * t ^ (-p) := fun t (ht : T < t) => by
    rw [div_rpow (hT0.trans ht).le hT0.le, rpow_neg hT0.le, div_inv_eq_mul, mul_comm]
  have hTT : T ^ p * T ^ (-p + 1) = T := by rw [← rpow_add hT0]; ring_nf; exact rpow_one T
  refine ⟨IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1)
    hT0).const_mul (T ^ p)) (fun t ht => (h1 t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hT0, mul_div_assoc', mul_neg, hTT,
    show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]

/-- A polynomial lower tail of `Y` is a polynomial upper tail of the negative power `Y ^ (-k)`. -/
private theorem measure_lt_rpow_neg_le [IsFiniteMeasure P] (hY0 : 0 ≤ᵐ[P] Y) {x₀ c k t : ℝ}
    (hx₀ : 0 < x₀) (hk : 0 < k)
    (htail : ∀ x, 0 < x → x ≤ x₀ → P.real {ω | Y ω ≤ x} ≤ (x / x₀) ^ c) (ht : x₀ ^ (-k) ≤ t) :
    P {ω | t < Y ω ^ (-k)} ≤ ENNReal.ofReal ((t / x₀ ^ (-k)) ^ (-(c / k))) := by
  have hT0 : 0 < x₀ ^ (-k) := rpow_pos_of_pos hx₀ _
  have ht0 : 0 < t := hT0.trans_le ht
  have hinv {y : ℝ} (hy : 0 < y) : (y ^ (-k)) ^ (-k⁻¹) = y := by
    rw [← rpow_mul hy.le, neg_mul_neg, mul_inv_cancel₀ hk.ne', rpow_one]
  have hanti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : v ^ (-k⁻¹) ≤ u ^ (-k⁻¹) :=
    rpow_le_rpow_of_nonpos hu huv (by simpa using hk.le)
  have hxpos : 0 < t ^ (-k⁻¹) := rpow_pos_of_pos ht0 _
  have hsub : {ω | t < Y ω ^ (-k)} ≤ᵐ[P] {ω | Y ω ≤ t ^ (-k⁻¹)} := by
    filter_upwards [hY0] with ω hω hmem
    change t < Y ω ^ (-k) at hmem
    rcases hω.eq_or_lt with h | h
    · rw [← h, Pi.zero_apply, zero_rpow (by simpa using hk.ne')] at hmem; linarith
    · exact (hinv h).symm.trans_le (hanti ht0 hmem.le)
  calc P {ω | t < Y ω ^ (-k)} ≤ P {ω | Y ω ≤ t ^ (-k⁻¹)} := measure_mono_ae hsub
    _ = ENNReal.ofReal (P.real {ω | Y ω ≤ t ^ (-k⁻¹)}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((t ^ (-k⁻¹) / x₀) ^ c) :=
        ENNReal.ofReal_le_ofReal (htail _ hxpos ((hanti hT0 ht).trans_eq (hinv hx₀)))
    _ = ENNReal.ofReal ((t / x₀ ^ (-k)) ^ (-(c / k))) := by
      congr 1
      have h₁ : (t ^ (-k⁻¹)) ^ c = t ^ (-(c / k)) := by
        rw [← rpow_mul ht0.le, show -k⁻¹ * c = -(c / k) by ring]
      have h₂ : (x₀ ^ (-k)) ^ (-(c / k)) = x₀ ^ c := by
        rw [← rpow_mul hx₀.le, show -k * -(c / k) = c by field_simp]
      rw [div_rpow ht0.le hT0.le, div_rpow hxpos.le hx₀.le, h₁, h₂]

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
  have htailf : ∀ t, T ≤ t → P {ω | t < Y ω ^ (-k)} ≤ ENNReal.ofReal ((t / T) ^ (-p)) :=
    fun _ => measure_lt_rpow_neg_le hY0 hx₀ hk htail
  -- the layer cake integral
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ioi_div_rpow_neg hT0 hp1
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

/-- **Positivity and log-integrability from a polynomial lower tail.** On a probability space, if
`Y ≥ 0` is integrable and `P (Y ≤ x) ≤ (x / x₀)^c` for every `0 < x ≤ x₀`, with `c > 0`, then
`Y > 0` almost surely and `log Y` is integrable. -/
theorem ae_pos_and_integrable_log_of_measureReal_le_le [IsProbabilityMeasure P]
    (hY : Integrable Y P) (hY0 : 0 ≤ᵐ[P] Y) {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c)
    (htail : ∀ x, 0 < x → x ≤ x₀ → P.real {ω | Y ω ≤ x} ≤ (x / x₀) ^ c) :
    (∀ᵐ ω ∂P, 0 < Y ω) ∧ Integrable (fun ω => log (Y ω)) P := by
  have hpos : ∀ᵐ ω ∂P, 0 < Y ω := by
    have hlim : Tendsto (fun x : ℝ => (x / x₀) ^ c) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun x : ℝ => (x / x₀) ^ c) 0 :=
        (continuousAt_id.div_const x₀).rpow_const (Or.inr hc.le)
      simpa [ContinuousAt, zero_rpow hc.ne'] using h.mono_left nhdsWithin_le_nhds
    have h0 : P.real {ω | Y ω ≤ 0} ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hx₀] with x hx
      exact (measureReal_mono (s₁ := {ω | Y ω ≤ 0}) (s₂ := {ω | Y ω ≤ x})
        fun ω (hω : Y ω ≤ 0) => hω.trans hx.1.le).trans (htail x hx.1 hx.2)
    rw [ae_iff]
    simp_rw [not_lt]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)
  refine ⟨hpos, ?_⟩
  -- `|log Y| ≤ Y + (c / 2)⁻¹ Y ^ (-(c / 2))`
  have hneg := (integrable_rpow_neg_of_measureReal_le_le hY.aemeasurable hY0 hx₀ (half_pos hc)
    (half_lt_self hc) htail).1
  refine (hY.add (hneg.const_mul (c / 2)⁻¹)).mono'
    (measurable_log.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hpos] with ω hω
  have h1 := log_le_rpow_div (inv_pos.2 hω).le (half_pos hc)
  rw [log_inv, inv_rpow hω.le, ← rpow_neg hω.le, div_eq_inv_mul] at h1
  have h2 : 0 ≤ (c / 2)⁻¹ * Y ω ^ (-(c / 2)) := by positivity
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith, by linarith [log_le_sub_one_of_pos hω]⟩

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

/-- **Gamma-Laplace identity for negative moments, `ℝ≥0∞` form** (Talagrand, Exercise 7.4.10).
For any s-finite measure `P`, a.e. positive measurable `Y`, and real `k > 0`,
`∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P =
  (ENNReal.ofReal (Gamma k))⁻¹ * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (k - 1)) *
    ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P`. -/
theorem lintegral_rpow_neg_eq_lintegral_laplace [SFinite P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {k : ℝ} (hk : 0 < k) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P =
      (ENNReal.ofReal (Real.Gamma k))⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) *
          ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P := by
  have hΓ : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  -- Pointwise Gamma identity: `Γ(k) * y ^ (-k) = ∫ t in Ioi 0, t ^ (k - 1) * exp (-(t * y))`
  have hpt : ∀ ω, 0 < Y ω →
      ENNReal.ofReal (Real.Gamma k) * ENNReal.ofReal (Y ω ^ (-k)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (exp (-(t * Y ω))) := by
    intro ω hω
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hω
    have hint : IntegrableOn (fun t : ℝ => t ^ (k - 1) * exp (-(Y ω * t))) (Ioi 0) :=
      .of_integral_ne_zero (hval.trans_ne (by positivity))
    have hlin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1) * exp (-(Y ω * t))) =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t ^ (k - 1) * exp (-(Y ω * t))) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) =>
          mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le))).symm
    have heq : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (exp (-(t * Y ω))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1) * exp (-(Y ω * t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      rw [← ENNReal.ofReal_mul (rpow_nonneg ht.le _), mul_comm t (Y ω)]
    rw [heq, hlin, hval, ← ENNReal.ofReal_mul hΓ.le]
    congr 1
    rw [one_div, inv_rpow hω.le, rpow_neg hω.le, mul_comm]
  -- Tonelli's theorem on `P × (volume.restrict (Ioi 0))`
  let f : Ω → ℝ → ℝ≥0∞ := fun ω t =>
    ENNReal.ofReal (t ^ (k - 1)) * ENNReal.ofReal (exp (-(t * Y ω)))
  have hf : AEMeasurable (Function.uncurry f) (P.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((measurable_snd.pow_const _).ennreal_ofReal.aemeasurable).mul
      (((measurable_snd.aemeasurable.mul
        (hYm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).neg).exp
        |>.ennreal_ofReal)
  have hton := lintegral_lintegral_swap hf
  have hlhs : ∫⁻ ω, ENNReal.ofReal (Real.Gamma k) * ENNReal.ofReal (Y ω ^ (-k)) ∂P =
      ENNReal.ofReal (Real.Gamma k) * ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hinner : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, f ω t ∂P =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) *
        ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcomb : ENNReal.ofReal (Real.Gamma k) * ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1)) *
        ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P := by
    rw [← hlhs, lintegral_congr_ae (hY0.mono hpt), hton, hinner]
  rw [← hcomb, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hΓ).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **Gamma-Laplace identity for negative moments, Bochner integral form** (Talagrand,
Exercise 7.4.10). For a finite measure `P`, a.e. positive measurable `Y`, and real `k > 0`,
if `Y ^ (-k)` is integrable, then
`E Y^{-k} = (Γ k)⁻¹ * ∫ t in Ioi 0, t ^ (k - 1) * E exp (-t Y)`. -/
theorem integral_rpow_neg_eq_integral_laplace [IsFiniteMeasure P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {k : ℝ} (hk : 0 < k)
    (hint : Integrable (fun ω => Y ω ^ (-k)) P) :
    ∫ ω, Y ω ^ (-k) ∂P =
      (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P := by
  have hΓ : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hYnn : 0 ≤ᵐ[P] Y := hY0.mono fun _ h => h.le
  have hlin := lintegral_rpow_neg_eq_lintegral_laplace hYm hY0 hk
  have hlhs_eq : ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-k)) ∂P = ENNReal.ofReal (∫ ω, Y ω ^ (-k) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (hYnn.mono fun _ h => rpow_nonneg h _)).symm
  have hinner_eq : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (k - 1)) * ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P =
        ENNReal.ofReal (t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P) := by
    intro t (ht : 0 < t)
    have hint_t : Integrable (fun ω => exp (-(t * Y ω))) P := by
      simpa only [neg_mul] using integrable_exp_neg_mul_of_ae_nonneg hYm hYnn ht.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (exp_pos _).le),
      ← ENNReal.ofReal_mul (rpow_nonneg ht.le _)]
  rw [hlhs_eq, setLIntegral_congr_fun measurableSet_Ioi hinner_eq] at hlin
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at hlin
    exact ENNReal.ofReal_ne_top hlin
  have hmeas_g : AEMeasurable (fun t : ℝ => t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : AEMeasurable (fun t : ℝ => ∫⁻ ω, ENNReal.ofReal (exp (-(t * Y ω))) ∂P)
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine AEMeasurable.lintegral_prod_left' (μ := P)
        (f := fun p : Ω × ℝ => ENNReal.ofReal (exp (-(p.2 * Y p.1)))) ?_
      exact (((measurable_snd.aemeasurable.mul
        (hYm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).neg).exp
        |>.ennreal_ofReal)
    have h2 : AEMeasurable (fun t : ℝ => ∫ ω, exp (-(t * Y ω)) ∂P)
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (h1.ennreal_toReal).congr ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun t (ht : 0 < t) => ?_))
      dsimp only
      have hint_t : Integrable (fun ω => exp (-(t * Y ω))) P := by
        simpa only [neg_mul] using integrable_exp_neg_mul_of_ae_nonneg hYm hYnn ht.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => (exp_pos _).le)]
    exact (measurable_id.pow_const _).aemeasurable.mul h2
  have hnn_g : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ => t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) =>
      mul_nonneg (rpow_nonneg ht.le _) (integral_nonneg fun _ => (exp_pos _).le))
  have hint_g : IntegrableOn (fun t : ℝ => t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P) (Ioi 0) :=
    ⟨hmeas_g.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn_g).2 (lt_top_iff_ne_top.2 hfin)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn_g, ← ENNReal.ofReal_inv_of_pos hΓ,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae (hYnn.mono fun _ h => rpow_nonneg h _))
    (mul_nonneg (inv_nonneg.2 hΓ.le) (integral_nonneg_of_ae hnn_g))).1 hlin

end ProbabilityTheory
