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
public import Mathlib.Analysis.MellinTransform
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz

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
* `ProbabilityTheory.mellin_integral_exp_neg_mul_eq_Gamma_mul`: the Gamma--Laplace identity at
  a complex exponent
* `ProbabilityTheory.integral_rpow_neg_eq_integral_laplace`
* `ProbabilityTheory.integral_abs_div_pow_le_sqrt_add`: a ratio whose denominator has negative
  moments only after truncation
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

/-- The joint integrability behind the Mellin transform of a Laplace transform. -/
private lemma integrable_cpow_mul_cexp_neg_mul [SFinite P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {s : ℂ} (hs : 0 < s.re)
    (hint : Integrable (fun ω => Y ω ^ (-s.re)) P) :
    Integrable (Function.uncurry fun (t : ℝ) ω => (t : ℂ) ^ (s - 1)
        * ((exp (-(t * Y ω)) : ℝ) : ℂ)) ((volume.restrict (Ioi 0)).prod P) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) ω => (t : ℂ) ^ (s - 1)
      * ((exp (-(t * Y ω)) : ℝ) : ℂ)) ((volume.restrict (Ioi 0)).prod P) := by
    have hY' := hYm.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))))
    refine AEMeasurable.aestronglyMeasurable ?_
    refine (Measurable.aemeasurable (by fun_prop)).mul ?_
    exact Complex.measurable_ofReal.comp_aemeasurable
      (measurable_exp.comp_aemeasurable (measurable_fst.aemeasurable.mul hY').neg)
  have hnorm : ∀ ω, ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * ((exp (-(t * Y ω)) : ℝ) : ℂ)‖
      = t ^ (s.re - 1) * exp (-(Y ω * t)) := by
    intro ω t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, Complex.sub_re, Complex.one_re, mul_comm t]
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [hY0] with ω hω
    have h : IntegrableOn (fun t => t ^ (s.re - 1) * exp (-(Y ω * t))) (Ioi 0) :=
      .of_integral_ne_zero ((Real.integral_rpow_mul_exp_neg_mul_Ioi hs hω).trans_ne
        (mul_pos (rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hs)).ne')
    refine h.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · change Measurable fun t : ℝ => (t : ℂ) ^ (s - 1) * ((exp (-(t * Y ω)) : ℝ) : ℂ)
      fun_prop
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hnorm ω t ht).le
  · refine (hint.const_mul (Real.Gamma s.re)).congr ?_
    filter_upwards [hY0] with ω hω
    simp only [Function.uncurry]
    rw [setIntegral_congr_fun measurableSet_Ioi (hnorm ω),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs hω, one_div, inv_rpow hω.le,
      ← rpow_neg hω.le, mul_comm]

/-- The Mellin transform of the Laplace transform of a positive variable converges on the strip
where the negative moment is finite. -/
theorem mellinConvergent_integral_exp_neg_mul [SFinite P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {s : ℂ} (hs : 0 < s.re)
    (hint : Integrable (fun ω => Y ω ^ (-s.re)) P) :
    MellinConvergent (fun t => ((∫ ω, exp (-(t * Y ω)) ∂P : ℝ) : ℂ)) s := by
  refine (integrable_cpow_mul_cexp_neg_mul hYm hY0 hs hint).integral_prod_left.congr
    (.of_forall fun t => ?_)
  simp only [Function.uncurry, smul_eq_mul]
  rw [integral_const_mul, integral_complex_ofReal]

/-- **Gamma-Laplace identity at a complex exponent**: the Mellin transform of the Laplace transform
`t ↦ E e^{-t Y}` of a positive variable is `Γ(s) E Y^{-s}`. -/
theorem mellin_integral_exp_neg_mul_eq_Gamma_mul [SFinite P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {s : ℂ} (hs : 0 < s.re)
    (hint : Integrable (fun ω => Y ω ^ (-s.re)) P) :
    mellin (fun t => ((∫ ω, exp (-(t * Y ω)) ∂P : ℝ) : ℂ)) s
      = Complex.Gamma s * ∫ ω, (Y ω : ℂ) ^ (-s) ∂P := by
  unfold mellin
  simp_rw [smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_integral_swap (integrable_cpow_mul_cexp_neg_mul hYm hY0 hs hint)]
  refine integral_congr_ae (hY0.mono fun ω hω => ?_)
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hω
  have harg : (Y ω : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hω.le]
    exact Real.pi_ne_zero.symm
  dsimp only
  rw [one_div, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, mul_comm] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  ring_nf

/-- **Gamma-Laplace identity for negative moments, Bochner integral form** (Talagrand,
Exercise 7.4.10). For an s-finite measure `P`, a.e. positive measurable `Y`, and real `k > 0`,
if `Y ^ (-k)` is integrable, then
`E Y^{-k} = (Γ k)⁻¹ * ∫ t in Ioi 0, t ^ (k - 1) * E exp (-t Y)`. -/
theorem integral_rpow_neg_eq_integral_laplace [SFinite P] (hYm : AEMeasurable Y P)
    (hY0 : ∀ᵐ ω ∂P, 0 < Y ω) {k : ℝ} (hk : 0 < k)
    (hint : Integrable (fun ω => Y ω ^ (-k)) P) :
    ∫ ω, Y ω ^ (-k) ∂P =
      (Real.Gamma k)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P := by
  have h := mellin_integral_exp_neg_mul_eq_Gamma_mul hYm hY0 (s := k) (by simpa using hk)
    (by simpa using hint)
  have hmellin : mellin (fun t => ((∫ ω, exp (-(t * Y ω)) ∂P : ℝ) : ℂ)) k
      = ((∫ t in Ioi (0 : ℝ), t ^ (k - 1) * ∫ ω, exp (-(t * Y ω)) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht.le]
    norm_num
  have hmoment : ∫ ω, (Y ω : ℂ) ^ (-(k : ℂ)) ∂P = ((∫ ω, Y ω ^ (-k) ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (hY0.mono fun ω hω => ?_)
    dsimp only
    rw [Complex.ofReal_cpow hω.le, Complex.ofReal_neg]
  rw [hmellin, hmoment, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [h, inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hk).ne']

/-- **A ratio whose denominator is rarely small** (the step (9.82)–(9.83) of Talagrand, *Mean
Field Models for Spin Glasses*, Volume II). Let `|X| ≤ C Z^k` with `Z > 0`, and let the negative
moment of order `2 k` of `max b Z` be at most `K`. Then the mean of `|X / Z^k|` is at most
`√(K E X²)`, up to `C K b^(2k)` from the event `Z ≤ b`. -/
theorem integral_abs_div_pow_le_sqrt_add [IsFiniteMeasure P] {X Z : Ω → ℝ} {b C K : ℝ} {k : ℕ}
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hZ : ∀ ω, 0 < Z ω) (hb : 0 < b) (hC : 0 ≤ C)
    (hXZ : ∀ ω, |X ω| ≤ C * Z ω ^ k)
    (hK : ∫ ω, (max b (Z ω))⁻¹ ^ (2 * k) ∂P ≤ K) :
    ∫ ω, |X ω / Z ω ^ k| ∂P ≤ √(K * ∫ ω, X ω ^ 2 ∂P) + C * (K * b ^ (2 * k)) := by
  set m : Ω → ℝ := fun ω => (max b (Z ω))⁻¹ with hm
  have hm0 (ω) : 0 ≤ m ω := inv_nonneg.2 (hb.le.trans (le_max_left _ _))
  have hmm : Measurable m := (measurable_const.max hZm).inv
  have hmb (ω) : m ω ≤ b⁻¹ := inv_anti₀ hb (le_max_left _ _)
  have hmk : MemLp (fun ω => m ω ^ k) 2 P :=
    .of_bound (hmm.pow_const k).aestronglyMeasurable (b⁻¹ ^ k) (ae_of_all _ fun ω => by
      rw [norm_pow, Real.norm_of_nonneg (hm0 ω)]
      exact pow_le_pow_left₀ (hm0 ω) (hmb ω) k)
  have hmk2 : (fun ω => (m ω ^ k) ^ 2) = fun ω => m ω ^ (2 * k) :=
    funext fun ω => by rw [← pow_mul, mul_comm]
  have hm2 : Integrable (fun ω => m ω ^ (2 * k)) P := hmk2 ▸ hmk.integrable_sq
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => pow_nonneg (hm0 ω) _).trans hK
  set E : Set Ω := {ω | Z ω ≤ b} with hE
  have hEm : MeasurableSet E := measurableSet_le hZm measurable_const
  have hEK : P.real E ≤ K * b ^ (2 * k) := by
    have h : ∫ ω, E.indicator (fun _ => b⁻¹ ^ (2 * k)) ω ∂P ≤ ∫ ω, m ω ^ (2 * k) ∂P :=
      integral_mono ((integrable_const _).indicator hEm) hm2
        (Set.indicator_le' (g := fun ω => m ω ^ (2 * k)) (fun ω (hω : Z ω ≤ b) => by
          simp only [hm, max_eq_left hω, le_refl]) fun ω _ => pow_nonneg (hm0 ω) _)
    rw [integral_indicator_const _ hEm, smul_eq_mul, inv_pow] at h
    exact (mul_inv_le_iff₀ (pow_pos hb _)).1 (h.trans hK)
  have hpt (ω) : |X ω / Z ω ^ k| ≤ |X ω| * m ω ^ k + E.indicator (fun _ => C) ω := by
    rw [abs_div, abs_of_pos (pow_pos (hZ ω) k)]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      exact le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (pow_nonneg (hm0 ω) k))
        ((div_le_iff₀ (pow_pos (hZ ω) k)).2 (hXZ ω))
    · have hbZ : b ≤ Z ω := le_of_lt (lt_of_not_ge hω)
      rw [indicator_of_notMem hω, add_zero, hm, inv_pow, max_eq_right hbZ, div_eq_mul_inv]
  have hprod : Integrable (fun ω => |X ω| * m ω ^ k) P := hX.abs.integrable_mul hmk
  have hind : Integrable (E.indicator fun _ => C) P := (integrable_const C).indicator hEm
  have hcs : ∫ ω, |X ω| * m ω ^ k ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) * √K := by
    refine (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hX.abs hmk
      (sqrt_nonneg _) (sqrt_nonneg _) ?_ ?_)
    · rw [sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
      exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => sq_abs (X ω)))
    · rw [sq_sqrt hK0, hmk2]
      exact hK
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hprod.add hind)
    (ae_of_all _ hpt)).trans ?_
  rw [integral_add' hprod hind, integral_indicator_const _ hEm, smul_eq_mul, mul_comm (P.real E),
    sqrt_mul hK0, mul_comm (√K)]
  exact add_le_add hcs (mul_le_mul_of_nonneg_left hEK hC)

end ProbabilityTheory
