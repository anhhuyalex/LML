/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Basic

/-!
# Retrieval from a noisy cue by information density

Given a prior probability law `Q` on patterns `X`, a channel density `K : Y → X → ℝ` with
marginal `P y = ∫ x, K y x ∂Q > 0`, and a cue `y` drawn from the channel applied to a distinguished
pattern `x₀`, the **information density** is `i(x, y) = log (K y x / P y)`.

Given `M - 1` independent fresh patterns `ξ μ ~ Q` (`μ ≠ ν₀`) alongside `(x₀, y)`, the posterior
weight of `x₀` at inverse-temperature ratio `r > 0` is

`w = K y x₀ ^ r / (K y x₀ ^ r + ∑ μ, K y (ξ μ) ^ r)`.

Suppose `M = exp (a N + o(N))` and `i(x₀, y) / N → I` in probability as `N → ∞`:

* **Positive half** (`InformationTheory.tendsto_measureReal_one_sub_posteriorWeight_le`): if
  `a < I` and `r ≥ 1`, then `1 - w ≤ exp (-c N)` for some `c > 0`, with probability tending to `1`.
  Only independence of the other patterns from `(x₀, y)` is needed.
* **Negative half** (`InformationTheory.tendsto_measureReal_posteriorWeight_le`): if `a > I` and
  `r > 0`, then `w ≤ exp (-c N)` for some `c > 0`, with probability tending to `1`. This uses
  Bayes' rule for `(x₀, y)` and Chebyshev's inequality on the number of fresh patterns in the
  typical set `{x | |i(x, y) - I N| ≤ ε N}`.

## Main results

* `InformationTheory.sum_rpow_le_rpow_sum`: for `r ≥ 1` and nonnegative terms, `∑ t_i^r ≤ (∑ t_i)^r`.
* `InformationTheory.tendsto_measureReal_one_sub_posteriorWeight_le`: positive half (`a < I`, `r ≥ 1`).
* `InformationTheory.tendsto_measureReal_posteriorWeight_le`: negative half (`a > I`, `r > 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace InformationTheory

/-- For `r ≥ 1` and nonnegative real numbers `t i`, `∑ i ∈ s, t i ^ r ≤ (∑ i ∈ s, t i) ^ r`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ i ∈ s, 0 ≤ t i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, t i ^ r ≤ (∑ i ∈ s, t i) ^ r := by
  set S := ∑ i ∈ s, t i
  have hS0 : 0 ≤ S := sum_nonneg ht
  calc ∑ i ∈ s, t i ^ r
      ≤ ∑ i ∈ s, t i * S ^ (r - 1) := by
        refine sum_le_sum fun i hi => ?_
        have hti : 0 ≤ t i := ht i hi
        have hle : t i ≤ S := single_le_sum ht hi
        rcases hti.eq_or_lt with h0 | hpos
        · rw [← h0, zero_rpow (by linarith), zero_mul]
        · calc t i ^ r = t i ^ (1 + (r - 1)) := by ring_nf
            _ = t i * t i ^ (r - 1) := by rw [rpow_add hpos, rpow_one]
            _ ≤ t i * S ^ (r - 1) := mul_le_mul_of_nonneg_left
                (rpow_le_rpow hti hle (by linarith)) hti
    _ = S * S ^ (r - 1) := by rw [← sum_mul]
    _ = S ^ r := by
        rcases hS0.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_rpow (by linarith)]
        · rw [← rpow_one_add' hS0 (by linarith)]; ring_nf

/-- The posterior weight of the distinguished pattern `x₀` among `x₀` and the fresh patterns `ξ`
at cue `y` and exponent `r`. -/
noncomputable def posteriorWeight {κ X Y : Type*} [Fintype κ] (K : Y → X → ℝ) (r : ℝ)
    (y : Y) (x₀ : X) (ξ : κ → X) : ℝ :=
  K y x₀ ^ r / (K y x₀ ^ r + ∑ μ : κ, K y (ξ μ) ^ r)

theorem posteriorWeight_def {κ X Y : Type*} [Fintype κ] (K : Y → X → ℝ) (r : ℝ)
    (y : Y) (x₀ : X) (ξ : κ → X) :
    posteriorWeight K r y x₀ ξ = K y x₀ ^ r / (K y x₀ ^ r + ∑ μ : κ, K y (ξ μ) ^ r) := rfl

section Thresholds

/-- **Positive half of noisy-cue retrieval.** Let `ξ` consist of `|κ n|` independent draws from
`Q n`, independent of `(x₀, y) ~ π n`, with `K n y x ≥ 0` and `P n y = ∫ x, K n y x ∂(Q n)`.
If `|κ n| ≤ exp (a * N n)` eventually with `a < I`, `r ≥ 1`, and the normalized information density
`log (K n y x₀ / P n y) / N n` converges to `I` in probability (specifically its lower tail
vanishes), then there exists `c > 0` such that `1 - posteriorWeight ≤ exp (-c * N n)` with
probability tending to `1`. -/
theorem tendsto_measureReal_one_sub_posteriorWeight_le {β : Type*} {l : Filter β}
    {κ X Y : β → Type*} [∀ n, Fintype (κ n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)]
    {Q : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (Q n)]
    {ν : ∀ n, Measure (X n × Y n)} [∀ n, IsProbabilityMeasure (ν n)]
    {K : ∀ n, Y n → X n → ℝ} {N : β → ℝ} (hN : Tendsto N l atTop)
    (hKm : ∀ n, Measurable fun p : Y n × X n => K n p.1 p.2)
    (hK0 : ∀ n y x, 0 ≤ K n y x)
    (hKi : ∀ n y, Integrable (K n y) (Q n))
    {a I r : ℝ} (haI : a < I) (hr : 1 ≤ r)
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * N n))
    (hpos : ∀ n, ∀ᵐ p ∂(ν n), 0 < K n p.2 p.1 ∧ 0 < ∫ x, K n p.2 x ∂(Q n))
    (hinfo : ∀ ε > 0, Tendsto (fun n => (ν n).real
      {p | log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) < (I - ε) * N n}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n =>
      ((Measure.pi fun _ : κ n => Q n).prod (ν n)).real
        {q | exp (-(c * N n)) < 1 - posteriorWeight (K n) r q.2.2 q.2.1 q.1}) l (𝓝 0) := by
  set ε := (I - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε, ?_⟩
  have htail_lim : Tendsto (fun n =>
      (ν n).real {p | log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) < (I - ε) * N n} +
        exp (-(ε * N n))) l (𝓝 0) := by
    have h1 := tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg (neg_neg_of_pos hε))
    have h2 : Tendsto (fun n => exp (-(ε * N n))) l (𝓝 0) :=
      h1.congr fun n => by simp only [Function.comp_def]; congr 1; ring
    simpa only [add_zero] using (hinfo ε hε).add h2
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ htail_lim
  filter_upwards [hκ, hN.eventually (eventually_ge_atTop 0)] with n hκn hNn
  set μ_rest := Measure.pi fun _ : κ n => Q n
  set bad_p := {p : X n × Y n | log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) < (I - ε) * N n}
  set bad_q := {q : (κ n → X n) × (X n × Y n) |
    exp (-(ε * N n)) < 1 - posteriorWeight (K n) r q.2.2 q.2.1 q.1}
  have hbad_pm : MeasurableSet bad_p := by
    have hP_meas : Measurable fun y : Y n => ∫ x, K n y x ∂(Q n) :=
      ((hKm n).stronglyMeasurable.integral_prod_right).measurable
    have hratio : Measurable fun p : X n × Y n => K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n) :=
      ((hKm n).comp (f := fun p : X n × Y n => (p.2, p.1)) (by fun_prop)).div
        (hP_meas.comp measurable_snd)
    exact measurableSet_lt (hratio.log) measurable_const
  have hbad_qm : MeasurableSet bad_q := by
    have hnum : Measurable fun q : (κ n → X n) × (X n × Y n) => K n q.2.2 q.2.1 ^ r :=
      (((hKm n).comp (f := fun q : (κ n → X n) × (X n × Y n) => (q.2.2, q.2.1))
        (by fun_prop)).pow_const r)
    have hsum : Measurable fun q : (κ n → X n) × (X n × Y n) =>
        ∑ μ : κ n, K n q.2.2 (q.1 μ) ^ r :=
      Finset.measurable_sum univ fun μ _ =>
        ((hKm n).comp (f := fun q : (κ n → X n) × (X n × Y n) => (q.2.2, q.1 μ))
          (by fun_prop)).pow_const r
    have hw : Measurable fun q : (κ n → X n) × (X n × Y n) =>
        posteriorWeight (K n) r q.2.2 q.2.1 q.1 := by
      simp only [posteriorWeight_def]; exact hnum.div (hnum.add hsum)
    exact measurableSet_lt measurable_const (measurable_const.sub hw)
  have hdisint : (μ_rest.prod (ν n)).real bad_q =
      ∫ p : X n × Y n, μ_rest.real {ξ | (ξ, p) ∈ bad_q} ∂(ν n) := by
    rw [measureReal_def, Measure.prod_apply_symm hbad_qm]
    have hm : Measurable fun p : X n × Y n => μ_rest.real {ξ | (ξ, p) ∈ bad_q} :=
      (measurable_measure_prodMk_right hbad_qm).ennreal_toReal
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hm.aestronglyMeasurable 1
        (.of_forall fun _ => by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
        (.of_forall fun _ => measureReal_nonneg)]
    congr 1
    exact lintegral_congr fun p => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hdisint]
  have hpt : ∀ᵐ p ∂(ν n), μ_rest.real {ξ | (ξ, p) ∈ bad_q} ≤
      bad_p.indicator (fun _ => (1 : ℝ)) p + exp (-(ε * N n)) := by
    filter_upwards [hpos n] with p ⟨hKp, hPp⟩
    by_cases hp : p ∈ bad_p
    · rw [Set.indicator_of_mem hp]
      linarith [measureReal_le_one (μ := μ_rest) (s := {ξ | (ξ, p) ∈ bad_q}),
        exp_pos (-(ε * N n))]
    · rw [Set.indicator_of_notMem hp, zero_add]
      have hlog : (I - ε) * N n ≤ log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) := not_lt.1 hp
      have hratio_le : (∫ x, K n p.2 x ∂(Q n)) / K n p.2 p.1 ≤ exp (-((I - ε) * N n)) := by
        have := exp_le_exp.2 hlog
        rw [exp_log (div_pos hKp hPp)] at this
        have hinv := inv_anti₀ (exp_pos _) this
        rwa [inv_div, ← exp_neg] at hinv
      have hsub : {ξ : κ n → X n | (ξ, p) ∈ bad_q} ⊆
          {ξ | exp (-(ε * N n)) ≤ ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1} := by
        intro ξ hξ
        simp only [bad_q, Set.mem_ofPred_eq, posteriorWeight_def] at hξ
        set S := ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1
        have hS0 : 0 ≤ S := sum_nonneg fun μ _ => div_nonneg (hK0 n p.2 _) hKp.le
        have hrpow_sum : ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r ≤ S ^ r :=
          sum_rpow_le_rpow_sum univ (fun μ _ => div_nonneg (hK0 n p.2 _) hKp.le) hr
        by_contra hlt
        have hlt' : S < exp (-(ε * N n)) := lt_of_not_ge hlt
        have hSle1 : S ≤ 1 := hlt'.le.trans (exp_le_one_iff.2 (by nlinarith))
        have hSr : S ^ r ≤ S := by
          calc S ^ r ≤ S ^ (1 : ℝ) := by
                rcases hS0.eq_or_lt with h0 | hposS
                · rw [← h0, zero_rpow (by linarith), zero_rpow one_ne_zero]
                · exact rpow_le_rpow_of_exponent_ge hposS hSle1 hr
            _ = S := rpow_one S
        have hnum_pos : 0 < K n p.2 p.1 ^ r := rpow_pos_of_pos hKp r
        have hdiv_eq : K n p.2 p.1 ^ r / (K n p.2 p.1 ^ r + ∑ μ : κ n, K n p.2 (ξ μ) ^ r) =
            1 / (1 + ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) := by
          have hs : (∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) * K n p.2 p.1 ^ r =
              ∑ μ : κ n, K n p.2 (ξ μ) ^ r := by
            rw [sum_mul]
            refine sum_congr rfl fun μ _ => ?_
            rw [div_rpow (hK0 n p.2 _) hKp.le, div_mul_cancel₀ _ hnum_pos.ne']
          rw [← hs]; field_simp [hnum_pos.ne']
        rw [hdiv_eq] at hξ
        have hT0 : 0 ≤ ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r :=
          sum_nonneg fun μ _ => rpow_nonneg (div_nonneg (hK0 n p.2 _) hKp.le) r
        have h1m : 1 - 1 / (1 + ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) ≤
            ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r := by
          have hTpos : 0 < 1 + ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r := by linarith
          rw [show 1 - 1 / (1 + ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) =
              (∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) /
                (1 + ∑ μ : κ n, (K n p.2 (ξ μ) / K n p.2 p.1) ^ r) by
            field_simp [hTpos.ne']; ring]
          exact div_le_self hT0 (by linarith)
        linarith [h1m.trans (hrpow_sum.trans hSr)]
      have hsum_int : Integrable (fun ξ : κ n → X n =>
          ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1) μ_rest :=
        integrable_finsetSum univ fun μ _ =>
          ((measurePreserving_eval (fun _ : κ n => Q n) μ).integrable_comp_of_integrable
            (hKi n p.2)).div_const _
      have hsum_mean : ∫ ξ, (∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1) ∂μ_rest =
          (Fintype.card (κ n) : ℝ) * ((∫ x, K n p.2 x ∂(Q n)) / K n p.2 p.1) := by
        rw [integral_finsetSum (f := fun μ ξ => K n p.2 (ξ μ) / K n p.2 p.1) univ fun μ _ =>
          ((measurePreserving_eval (fun _ : κ n => Q n) μ).integrable_comp_of_integrable
            (hKi n p.2)).div_const _]
        have h1 (μ : κ n) : ∫ ξ, K n p.2 (ξ μ) / K n p.2 p.1 ∂μ_rest =
            (∫ x, K n p.2 x ∂(Q n)) / K n p.2 p.1 := by
          have hm_k : Measurable (K n p.2) :=
            (hKm n).comp (f := fun x : X n => (p.2, x)) (by fun_prop)
          have h := integral_map (measurePreserving_eval (fun _ : κ n => Q n) μ).measurable.aemeasurable
            (f := K n p.2) hm_k.aestronglyMeasurable
          rw [(measurePreserving_eval (fun _ : κ n => Q n) μ).map_eq] at h
          rw [integral_div, ← h]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]
      have hmarkov : exp (-(ε * N n)) * μ_rest.real
          {ξ | exp (-(ε * N n)) ≤ ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1} ≤
          ∫ ξ, (∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1) ∂μ_rest := by
        have hS_meas : MeasurableSet {ξ : κ n → X n |
            exp (-(ε * N n)) ≤ ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1} :=
          measurableSet_le measurable_const (Finset.measurable_sum univ fun μ _ =>
            (((hKm n).comp (f := fun x : X n => (p.2, x)) (by fun_prop)).comp
              (measurable_pi_apply μ)).div_const _)
        calc exp (-(ε * N n)) * μ_rest.real _
            = ∫ _ξ in _, exp (-(ε * N n)) ∂μ_rest := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ξ in _, (∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1) ∂μ_rest :=
              setIntegral_mono_on (integrable_const _) hsum_int.integrableOn hS_meas fun ξ hξ => hξ
          _ ≤ _ := setIntegral_le_integral hsum_int (.of_forall fun ξ =>
              sum_nonneg fun μ _ => div_nonneg (hK0 n p.2 _) hKp.le)
      calc μ_rest.real {ξ | (ξ, p) ∈ bad_q}
          ≤ μ_rest.real {ξ | exp (-(ε * N n)) ≤ ∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1} :=
            measureReal_mono hsub
        _ ≤ (∫ ξ, (∑ μ : κ n, K n p.2 (ξ μ) / K n p.2 p.1) ∂μ_rest) / exp (-(ε * N n)) :=
            (le_div_iff₀' (exp_pos _)).2 hmarkov
        _ ≤ (exp (a * N n) * exp (-((I - ε) * N n))) / exp (-(ε * N n)) := by
            rw [hsum_mean]; gcongr
        _ = exp (-(ε * N n)) := by
            rw [← exp_add, ← exp_sub]; congr 1; dsimp [ε]; ring
  have hm_int : Measurable fun p : X n × Y n => μ_rest.real {ξ | (ξ, p) ∈ bad_q} :=
    (measurable_measure_prodMk_right hbad_qm).ennreal_toReal
  refine (integral_mono_ae
    (Integrable.of_bound hm_int.aestronglyMeasurable 1 (.of_forall fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
    (((integrable_const (1 : ℝ)).indicator hbad_pm).add (integrable_const _)) hpt).trans_eq ?_
  have hsum_int_rhs := integral_add ((integrable_const (1 : ℝ)).indicator hbad_pm)
    (integrable_const (exp (-(ε * N n))))
  rw [hsum_int_rhs, integral_indicator_one hbad_pm, integral_const, probReal_univ, one_smul]

/-- **Negative half of noisy-cue retrieval.** Under Bayes' rule for `(x₀, y) ~ ν n` (for every
nonnegative measurable test function `f`, `∫ (x, y), f (x, y) ∂ν = ∫ y, ∫ x, (K y x / P y) f (x, y)
∂Q ∂ν.snd`), if `|κ n| ≥ exp (a * N n)` eventually with `a > I`, `r > 0`, and the normalized
information density `log (K n y x₀ / P n y) / N n` converges to `I` in probability, then there
exists `c > 0` such that `posteriorWeight ≤ exp (-c * N n)` with probability tending to `1`. -/
theorem tendsto_measureReal_posteriorWeight_le {β : Type*} {l : Filter β}
    {κ X Y : β → Type*} [∀ n, Fintype (κ n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)]
    {Q : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (Q n)]
    {ν : ∀ n, Measure (X n × Y n)} [∀ n, IsProbabilityMeasure (ν n)]
    {K : ∀ n, Y n → X n → ℝ} {N : β → ℝ} (hN : Tendsto N l atTop)
    (hKm : ∀ n, Measurable fun p : Y n × X n => K n p.1 p.2)
    (hK0 : ∀ n y x, 0 ≤ K n y x)
    (hKi : ∀ n y, Integrable (K n y) (Q n))
    {a I r : ℝ} (hIa : I < a) (hr : 0 < r)
    (hκ : ∀ᶠ n in l, exp (a * N n) ≤ (Fintype.card (κ n) : ℝ))
    (hpos : ∀ n, ∀ᵐ p ∂(ν n), 0 < K n p.2 p.1 ∧ 0 < ∫ x, K n p.2 x ∂(Q n))
    (hbayes : ∀ n (s : Set (X n × Y n)), MeasurableSet s →
      (ν n).real s = ∫ y, (∫ x in {x | (x, y) ∈ s},
        K n y x / ∫ x', K n y x' ∂(Q n) ∂(Q n)) ∂((ν n).map Prod.snd))
    (hinfo : ∀ ε > 0, Tendsto (fun n => (ν n).real
      {p | ε * N n < |log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) - I * N n|}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n =>
      ((Measure.pi fun _ : κ n => Q n).prod (ν n)).real
        {q | exp (-(c * N n)) < posteriorWeight (K n) r q.2.2 q.2.1 q.1}) l (𝓝 0) := by
  set ε := (a - I) / (4 + 4 * r)
  have hε : 0 < ε := div_pos (sub_pos.2 hIa) (by linarith)
  have hgap : (a - I) / 2 ≤ a - I - ε - 2 * r * ε := by
    have : ε + 2 * r * ε = (a - I) * ((1 + 2 * r) / (4 + 4 * r)) := by dsimp [ε]; ring
    have hfrac : (1 + 2 * r) / (4 + 4 * r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    have : ε + 2 * r * ε ≤ (a - I) / 2 := by nlinarith
    linarith
  set c := (a - I) / 4
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c, hc, ?_⟩
  have hrate : Tendsto (fun n =>
      3 * (ν n).real {p | ε * N n < |log (K n p.2 p.1 / ∫ x, K n p.2 x ∂(Q n)) - I * N n|} +
        8 * exp (-((a - I - ε) * N n))) l (𝓝 0) := by
    have hα : 0 < a - I - ε := by nlinarith
    have h1 := tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg (neg_neg_of_pos hα))
    have h2 : Tendsto (fun n => exp (-((a - I - ε) * N n))) l (𝓝 0) :=
      h1.congr fun n => by simp only [Function.comp_def]; congr 1; ring
    simpa only [mul_zero, add_zero] using ((hinfo ε hε).const_mul 3).add (h2.const_mul 8)
  have hNbig : ∀ᶠ n in l, 8 ≤ exp (((a - I) / 4) * N n) :=
    (tendsto_exp_atTop.comp (hN.const_mul_atTop (by linarith : 0 < (a - I) / 4))).eventually
      (eventually_ge_atTop 8)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hrate
  filter_upwards [hκ, hNbig, hN.eventually (eventually_ge_atTop 0)] with n hκn h8n hNn
  set μ_rest := Measure.pi fun _ : κ n => Q n
  set νY := (ν n).map Prod.snd
  set P_y : Y n → ℝ := fun y => ∫ x, K n y x ∂(Q n)
  set A : Set (X n × Y n) := {p | 0 < K n p.2 p.1 ∧
    |log (K n p.2 p.1 / P_y p.2) - I * N n| ≤ ε * N n}
  have hP_meas : Measurable P_y := ((hKm n).stronglyMeasurable.integral_prod_right).measurable
  have hratio_m : Measurable fun p : X n × Y n => K n p.2 p.1 / P_y p.2 :=
    ((hKm n).comp (f := fun p : X n × Y n => (p.2, p.1)) (by fun_prop)).div
      (hP_meas.comp measurable_snd)
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const
      ((hKm n).comp (f := fun p : X n × Y n => (p.2, p.1)) (by fun_prop))).inter
      (measurableSet_le (continuous_abs.measurable.comp (hratio_m.log.sub measurable_const))
        measurable_const)
  set q_y : Y n → ℝ := fun y => ∫ x in {x | (x, y) ∈ A}, K n y x / P_y y ∂(Q n)
  have hq_nonneg (y : Y n) : 0 ≤ q_y y :=
    setIntegral_nonneg (hAm.preimage measurable_prodMk_right) fun x _ =>
      div_nonneg (hK0 n y x) (integral_nonneg fun x' => hK0 n y x')
  have hq_le_one (y : Y n) : q_y y ≤ 1 := by
    by_cases hPy : P_y y = 0
    · simp only [q_y, hPy, div_zero, integral_zero, zero_le_one]
    · have hPy_pos : 0 < P_y y := lt_of_le_of_ne (integral_nonneg fun x => hK0 n y x) (Ne.symm hPy)
      calc q_y y ≤ ∫ x, K n y x / P_y y ∂(Q n) :=
            setIntegral_le_integral ((hKi n y).div_const _)
              (.of_forall fun x => div_nonneg (hK0 n y x) hPy_pos.le)
        _ = P_y y / P_y y := integral_div _ _
        _ = 1 := div_self hPy_pos.ne'
  have hq_meas : Measurable q_y := by
    have hfm : Measurable fun p : X n × Y n =>
        A.indicator (fun p => K n p.2 p.1 / P_y p.2) p := hratio_m.indicator hAm
    have hq_eq : q_y = fun y => ∫ x, A.indicator (fun p => K n p.2 p.1 / P_y p.2) (x, y) ∂(Q n) := by
      ext y
      dsimp only [q_y]
      rw [← integral_indicator (hAm.preimage measurable_prodMk_right)]
      exact integral_congr_ae (.of_forall fun x => by simp [Set.indicator])
    rw [hq_eq]
    exact (hfm.stronglyMeasurable.integral_prod_left).measurable
  -- Markov on `1 - q_y`: `νY {q_y < 1 / 2} ≤ 2 * ν(Aᶜ)`.
  have hqy_bad : νY.real {y | q_y y < 1 / 2} ≤ 2 * (ν n).real Aᶜ := by
    have hmarkov : (1 / 2 : ℝ) * νY.real {y | q_y y < 1 / 2} ≤ ∫ y, (1 - q_y y) ∂νY := by
      have hS : MeasurableSet {y : Y n | q_y y < 1 / 2} :=
        measurableSet_lt hq_meas measurable_const
      calc (1 / 2 : ℝ) * νY.real {y | q_y y < 1 / 2}
          = ∫ _y in {y | q_y y < 1 / 2}, (1 / 2 : ℝ) ∂νY := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in {y | q_y y < 1 / 2}, (1 - q_y y) ∂νY :=
            setIntegral_mono_on (integrable_const _)
              (Integrable.of_bound (measurable_const.sub hq_meas).aestronglyMeasurable 1
                (.of_forall fun y => by
                  rw [Real.norm_of_nonneg (sub_nonneg.2 (hq_le_one y))]
                  linarith [hq_nonneg y])).integrableOn hS fun y hy => by
              linarith [show q_y y < 1 / 2 from hy]
        _ ≤ ∫ y, (1 - q_y y) ∂νY :=
            setIntegral_le_integral
              (Integrable.of_bound (measurable_const.sub hq_meas).aestronglyMeasurable 1
                (.of_forall fun y => by
                  rw [Real.norm_of_nonneg (sub_nonneg.2 (hq_le_one y))]
                  linarith [hq_nonneg y]))
              (.of_forall fun y => sub_nonneg.2 (hq_le_one y))
    have hmean_q : ∫ y, (1 - q_y y) ∂νY = (ν n).real Aᶜ := by
      rw [integral_sub (integrable_const _)
        (Integrable.of_bound hq_meas.aestronglyMeasurable 1 (.of_forall fun y => by
          rw [Real.norm_of_nonneg (hq_nonneg y)]; exact hq_le_one y)),
        integral_const, probReal_univ, one_smul, ← hbayes n A hAm, probReal_compl_eq_one_sub hAm]
    linarith [hmarkov, hmean_q]
  set bad_q := {q : (κ n → X n) × (X n × Y n) |
    exp (-(c * N n)) < posteriorWeight (K n) r q.2.2 q.2.1 q.1}
  have hbad_qm : MeasurableSet bad_q := by
    have hnum : Measurable fun q : (κ n → X n) × (X n × Y n) => K n q.2.2 q.2.1 ^ r :=
      (((hKm n).comp (f := fun q : (κ n → X n) × (X n × Y n) => (q.2.2, q.2.1))
        (by fun_prop)).pow_const r)
    have hsum : Measurable fun q : (κ n → X n) × (X n × Y n) =>
        ∑ μ : κ n, K n q.2.2 (q.1 μ) ^ r :=
      Finset.measurable_sum univ fun μ _ =>
        ((hKm n).comp (f := fun q : (κ n → X n) × (X n × Y n) => (q.2.2, q.1 μ))
          (by fun_prop)).pow_const r
    have hw : Measurable fun q : (κ n → X n) × (X n × Y n) =>
        posteriorWeight (K n) r q.2.2 q.2.1 q.1 := by
      simp only [posteriorWeight_def]; exact hnum.div (hnum.add hsum)
    exact measurableSet_lt measurable_const hw
  have hdisint : (μ_rest.prod (ν n)).real bad_q =
      ∫ p : X n × Y n, μ_rest.real {ξ | (ξ, p) ∈ bad_q} ∂(ν n) := by
    rw [measureReal_def, Measure.prod_apply_symm hbad_qm]
    have hm : Measurable fun p : X n × Y n => μ_rest.real {ξ | (ξ, p) ∈ bad_q} :=
      (measurable_measure_prodMk_right hbad_qm).ennreal_toReal
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hm.aestronglyMeasurable 1
        (.of_forall fun _ => by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
        (.of_forall fun _ => measureReal_nonneg)]
    congr 1
    exact lintegral_congr fun p => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hdisint]
  set G_bad : Set (X n × Y n) := Aᶜ ∪ {p | q_y p.2 < 1 / 2}
  have hGm : MeasurableSet G_bad := hAm.compl.union
    ((measurableSet_lt hq_meas measurable_const).preimage measurable_snd)
  have hpt : ∀ᵐ p ∂(ν n), μ_rest.real {ξ | (ξ, p) ∈ bad_q} ≤
      G_bad.indicator (fun _ => (1 : ℝ)) p + 8 * exp (-((a - I - ε) * N n)) := by
    filter_upwards [hpos n] with p ⟨hKp, hPp⟩
    by_cases hp : p ∈ G_bad
    · rw [Set.indicator_of_mem hp]
      linarith [measureReal_le_one (μ := μ_rest) (s := {ξ | (ξ, p) ∈ bad_q}),
        exp_pos (-((a - I - ε) * N n))]
    · rw [Set.indicator_of_notMem hp, zero_add]
      have hpA : p ∈ A := by
        by_contra h; exact hp (Or.inl h)
      have hqp : (1 / 2 : ℝ) ≤ q_y p.2 :=
        not_lt.1 fun h => hp (Or.inr h)
      -- Lower bound `Q(A_y) ≥ (1 / 2) * exp (-(I + ε) * N n)`.
      set Ay : Set (X n) := {x | (x, p.2) ∈ A}
      have hAym : MeasurableSet Ay := hAm.preimage measurable_prodMk_right
      have hQAy : (1 / 2 : ℝ) * exp (-((I + ε) * N n)) ≤ (Q n).real Ay := by
        have hup : q_y p.2 ≤ exp ((I + ε) * N n) * (Q n).real Ay :=
          calc q_y p.2 = ∫ x in Ay, K n p.2 x / P_y p.2 ∂(Q n) := rfl
            _ ≤ ∫ _x in Ay, exp ((I + ε) * N n) ∂(Q n) := by
                refine setIntegral_mono_on ((hKi n p.2).div_const _).integrableOn
                  (integrable_const _) hAym fun x hx => ?_
                by_cases hK0x : K n p.2 x = 0
                · rw [hK0x, zero_div]; exact (exp_pos _).le
                · have hKpx : 0 < K n p.2 x := hx.1
                  have hle : log (K n p.2 x / P_y p.2) ≤ (I + ε) * N n := by
                    linarith [(abs_le.1 hx.2).2]
                  have := exp_le_exp.2 hle
                  rwa [exp_log (div_pos hKpx hPp)] at this
            _ = exp ((I + ε) * N n) * (Q n).real Ay := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        have := mul_le_mul_of_nonneg_left (hqp.trans hup) (exp_pos (-((I + ε) * N n))).le
        rw [← mul_assoc, mul_comm (exp (-((I + ε) * N n))) (exp ((I + ε) * N n)),
          ← exp_add, show (I + ε) * N n + -((I + ε) * N n) = 0 by ring, exp_zero, one_mul] at this
        linarith
      -- Count fresh patterns in `Ay` and apply Chebyshev.
      set ind : X n → ℝ := fun x => Ay.indicator (fun _ => (1 : ℝ)) x
      set Z : (κ n → X n) → ℝ := fun ξ => ∑ μ : κ n, ind (ξ μ)
      have hind_mem (μ : κ n) : MemLp (fun ξ : κ n → X n => ind (ξ μ)) 2 μ_rest :=
        ((memLp_const (1 : ℝ)).indicator hAym.nullMeasurableSet).comp_measurePreserving
          (measurePreserving_eval (fun _ : κ n => Q n) μ)
      have hZ_mem : MemLp Z 2 μ_rest := memLp_finsetSum univ fun μ _ => hind_mem μ
      have hZ_mean : ∫ ξ, Z ξ ∂μ_rest = (Fintype.card (κ n) : ℝ) * (Q n).real Ay := by
        rw [integral_finsetSum univ fun μ _ => (hind_mem μ).integrable one_le_two]
        have h1 (μ : κ n) : ∫ ξ, ind (ξ μ) ∂μ_rest = (Q n).real Ay := by
          have h := integral_map (measurePreserving_eval (fun _ : κ n => Q n) μ).measurable.aemeasurable
            (f := ind) (measurable_const.indicator hAym).aestronglyMeasurable
          rw [(measurePreserving_eval (fun _ : κ n => Q n) μ).map_eq] at h
          rw [← h, integral_indicator_one hAym]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]
      have hZ_var : Var[Z; μ_rest] ≤ (Fintype.card (κ n) : ℝ) * (Q n).real Ay := by
        have hind : iIndepFun (fun μ (ξ : κ n → X n) => ind (ξ μ)) μ_rest :=
          iIndepFun_pi (X := fun _ => ind) fun _ => (measurable_const.indicator hAym).aemeasurable
        have hvs := IndepFun.variance_sum (s := univ) (μ := μ_rest)
          (fun μ _ => hind_mem μ) (fun i _ j _ hij => hind.indepFun hij)
        have hsum_eq : (∑ μ : κ n, fun ξ : κ n → X n => ind (ξ μ)) = Z := by
          ext ξ; exact Finset.sum_apply ξ univ _
        rw [hsum_eq] at hvs; rw [hvs]
        have h1 (μ : κ n) : Var[fun ξ : κ n → X n => ind (ξ μ); μ_rest] ≤ (Q n).real Ay := by
          rw [variance_eq_sub (hind_mem μ)]
          have hsq : ∫ ξ, ((fun ξ : κ n → X n => ind (ξ μ)) ^ 2) ξ ∂μ_rest = (Q n).real Ay := by
            have heq : (fun ξ : κ n → X n => ((fun ξ : κ n → X n => ind (ξ μ)) ^ 2) ξ) =
                fun ξ => ind (ξ μ) := by
              ext ξ; simp only [Pi.pow_apply, ind]; by_cases h : ξ μ ∈ Ay <;> simp [h]
            rw [heq]
            have h := integral_map
              (measurePreserving_eval (fun _ : κ n => Q n) μ).measurable.aemeasurable
              (f := ind) (measurable_const.indicator hAym).aestronglyMeasurable
            rw [(measurePreserving_eval (fun _ : κ n => Q n) μ).map_eq] at h
            rw [← h, integral_indicator_one hAym]
          have hnn : 0 ≤ (∫ ξ, ind (ξ μ) ∂μ_rest) ^ 2 := sq_nonneg _
          linarith [hsq, hnn]
        exact (sum_le_sum fun μ _ => h1 μ).trans_eq (by simp [sum_const, nsmul_eq_mul])
      set μZ := (Fintype.card (κ n) : ℝ) * (Q n).real Ay
      have hμZ_low : (1 / 2 : ℝ) * exp ((a - I - ε) * N n) ≤ μZ := by
        calc (1 / 2 : ℝ) * exp ((a - I - ε) * N n)
            = exp (a * N n) * ((1 / 2 : ℝ) * exp (-((I + ε) * N n))) := by
              rw [show (a - I - ε) * N n = a * N n + -((I + ε) * N n) by ring, exp_add]; ring
          _ ≤ (Fintype.card (κ n) : ℝ) * (Q n).real Ay := by gcongr
      have hμZ_pos : 0 < μZ := lt_of_lt_of_le (by positivity) hμZ_low
      have hsub : {ξ : κ n → X n | (ξ, p) ∈ bad_q} ⊆ {ξ | μZ / 2 ≤ |Z ξ - μZ|} := by
        intro ξ hξ
        by_contra hlt
        have hZ_ge : μZ / 2 ≤ Z ξ := by
          have h1 := (abs_lt.1 (lt_of_not_ge hlt)).1; linarith
        have hsum_low : Z ξ * (exp (-(2 * r * ε * N n)) * K n p.2 p.1 ^ r) ≤
            ∑ μ : κ n, K n p.2 (ξ μ) ^ r := by
          dsimp only [Z]
          rw [sum_mul]
          refine sum_le_sum fun μ _ => ?_
          by_cases hμ : ξ μ ∈ Ay
          · rw [show ind (ξ μ) = 1 from Set.indicator_of_mem hμ _, one_mul]
            have hKμ_pos : 0 < K n p.2 (ξ μ) := hμ.1
            have hlo_μ : (I - ε) * N n ≤ log (K n p.2 (ξ μ) / P_y p.2) := by
              linarith [(abs_le.1 hμ.2).1]
            have hhi_p : log (K n p.2 p.1 / P_y p.2) ≤ (I + ε) * N n := by
              linarith [(abs_le.1 hpA.2).2]
            have hratio : exp (-(2 * ε * N n)) * K n p.2 p.1 ≤ K n p.2 (ξ μ) := by
              have h1 : -(2 * ε * N n) ≤ log (K n p.2 (ξ μ) / P_y p.2) -
                  log (K n p.2 p.1 / P_y p.2) := by linarith
              have := exp_le_exp.2 h1
              rw [exp_sub, exp_log (div_pos hKμ_pos hPp), exp_log (div_pos hKp hPp)] at this
              have h2 := mul_le_mul_of_nonneg_right this (div_pos hKp hPp).le
              rw [div_mul_cancel₀ _ (div_pos hKp hPp).ne'] at h2
              have h3 : exp (-(2 * ε * N n)) * (K n p.2 p.1 / P_y p.2) * P_y p.2 =
                  exp (-(2 * ε * N n)) * K n p.2 p.1 := by field_simp [hPp.ne']
              have h4 : K n p.2 (ξ μ) / P_y p.2 * P_y p.2 = K n p.2 (ξ μ) :=
                div_mul_cancel₀ _ hPp.ne'
              have h5 := mul_le_mul_of_nonneg_right h2 hPp.le
              linarith
            have hrpow := rpow_le_rpow (by positivity) hratio hr.le
            rw [mul_rpow (exp_pos _).le hKp.le, ← exp_mul] at hrpow
            simpa only [show -(2 * ε * N n) * r = -(2 * r * ε * N n) by ring] using hrpow
          · rw [show ind (ξ μ) = 0 from Set.indicator_of_notMem hμ _, zero_mul]
            exact rpow_nonneg (hK0 n p.2 _) r
        have hw_le : posteriorWeight (K n) r p.2 p.1 ξ ≤ exp (-(c * N n)) := by
          simp only [posteriorWeight_def]
          have hnum_pos : 0 < K n p.2 p.1 ^ r := rpow_pos_of_pos hKp r
          have hden_ge : Z ξ * exp (-(2 * r * ε * N n)) * K n p.2 p.1 ^ r ≤
              K n p.2 p.1 ^ r + ∑ μ : κ n, K n p.2 (ξ μ) ^ r := by linarith [hsum_low, hnum_pos]
          have hZ_pos : 0 < Z ξ := lt_of_lt_of_le (by positivity) hZ_ge
          calc K n p.2 p.1 ^ r / (K n p.2 p.1 ^ r + ∑ μ : κ n, K n p.2 (ξ μ) ^ r)
              ≤ K n p.2 p.1 ^ r / (Z ξ * exp (-(2 * r * ε * N n)) * K n p.2 p.1 ^ r) :=
                div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden_ge
            _ = (Z ξ * exp (-(2 * r * ε * N n)))⁻¹ := by field_simp [hnum_pos.ne']
            _ ≤ ((1 / 4 : ℝ) * exp ((a - I - ε - 2 * r * ε) * N n))⁻¹ := by
                refine inv_anti₀ (by positivity) ?_
                calc (1 / 4 : ℝ) * exp ((a - I - ε - 2 * r * ε) * N n)
                    = ((1 / 2 : ℝ) * exp ((a - I - ε) * N n)) / 2 * exp (-(2 * r * ε * N n)) := by
                      rw [show (a - I - ε - 2 * r * ε) * N n =
                        (a - I - ε) * N n + -(2 * r * ε * N n) by ring, exp_add]; ring
                  _ ≤ Z ξ * exp (-(2 * r * ε * N n)) := by gcongr; linarith [hμZ_low]
            _ = 4 * exp (-((a - I - ε - 2 * r * ε) * N n)) := by
                rw [mul_inv, inv_div, ← exp_neg]; norm_num
            _ ≤ exp (-(c * N n)) := by
                have hexp : exp (-((a - I - ε - 2 * r * ε) * N n)) ≤
                    exp (-((a - I) / 2 * N n)) := exp_le_exp.2 (by nlinarith)
                have h4 : (4 : ℝ) * exp (-((a - I) / 2 * N n)) ≤ exp (-(c * N n)) := by
                  calc (4 : ℝ) * exp (-((a - I) / 2 * N n))
                      ≤ 8 * exp (-((a - I) / 2 * N n)) := by linarith [exp_pos (-((a - I) / 2 * N n))]
                    _ ≤ exp (((a - I) / 4) * N n) * exp (-((a - I) / 2 * N n)) := by gcongr
                    _ = exp (-(c * N n)) := by rw [← exp_add]; congr 1; dsimp [c]; ring
                linarith
        exact (show exp (-(c * N n)) < posteriorWeight (K n) r p.2 p.1 ξ from hξ).not_ge hw_le
      have hcheb := meas_ge_le_variance_div_sq hZ_mem (c := μZ / 2) (by positivity)
      rw [hZ_mean] at hcheb
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_ofReal (by positivity)] at hto
      calc μ_rest.real {ξ | (ξ, p) ∈ bad_q}
          ≤ μ_rest.real {ξ | μZ / 2 ≤ |Z ξ - μZ|} := measureReal_mono hsub
        _ ≤ Var[Z; μ_rest] / (μZ / 2) ^ 2 := hto
        _ ≤ μZ / (μZ / 2) ^ 2 := by gcongr
        _ = 4 / μZ := by field_simp [hμZ_pos.ne']; ring
        _ ≤ 4 / ((1 / 2 : ℝ) * exp ((a - I - ε) * N n)) := by gcongr
        _ = 8 * exp (-((a - I - ε) * N n)) := by rw [exp_neg]; field_simp; ring
  have hm_int : Measurable fun p : X n × Y n => μ_rest.real {ξ | (ξ, p) ∈ bad_q} :=
    (measurable_measure_prodMk_right hbad_qm).ennreal_toReal
  have hG_bound : (ν n).real G_bad ≤ 3 * (ν n).real Aᶜ := by
    calc (ν n).real G_bad
        ≤ (ν n).real Aᶜ + (ν n).real {p | q_y p.2 < 1 / 2} := measureReal_union_le _ _
      _ = (ν n).real Aᶜ + νY.real {y | q_y y < 1 / 2} := by
          congr 1
          rw [measureReal_def, measureReal_def,
            Measure.map_apply measurable_snd (measurableSet_lt hq_meas measurable_const)]
          rfl
      _ ≤ 3 * (ν n).real Aᶜ := by linarith [hqy_bad]
  have hsum_int_rhs := integral_add ((integrable_const (1 : ℝ)).indicator hGm)
    (integrable_const (8 * exp (-((a - I - ε) * N n))))
  calc ∫ p : X n × Y n, μ_rest.real {ξ | (ξ, p) ∈ bad_q} ∂(ν n)
      ≤ ∫ p, (G_bad.indicator (fun _ => (1 : ℝ)) p + 8 * exp (-((a - I - ε) * N n))) ∂(ν n) :=
        integral_mono_ae
          (Integrable.of_bound hm_int.aestronglyMeasurable 1 (.of_forall fun _ => by
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
          (((integrable_const (1 : ℝ)).indicator hGm).add (integrable_const _)) hpt
    _ = (ν n).real G_bad + 8 * exp (-((a - I - ε) * N n)) := by
        rw [hsum_int_rhs, integral_indicator_one hGm, integral_const, probReal_univ, one_smul]
    _ ≤ 3 * (ν n).real Aᶜ + 8 * exp (-((a - I - ε) * N n)) := by linarith [hG_bound]
    _ = 3 * (ν n).real {p | ε * N n < |log (K n p.2 p.1 / P_y p.2) - I * N n|} +
          8 * exp (-((a - I - ε) * N n)) := by
        congr 2
        refine measureReal_congr ?_
        filter_upwards [hpos n] with p ⟨hKp, _⟩
        simp [A, hKp]

end Thresholds

end InformationTheory
