/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.LowerTailBoundedSum
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
public import LeanMachineLearning.ForMathlib.Probability.PiHitting

/-!
# Exponential sums and maxima of many independent Gaussians

Let `g i`, `i ∈ ι`, be independent standard Gaussians and `L = log |ι|`. Then
`log (∑ i, exp (t * √(2 L) * g i)) / L` tends to `p t`, where `p t = 1 + t²` for `t ≤ 1` and
`2 t` for `t ≥ 1`, in mean and in probability, as `|ι| → ∞`. This is the free entropy of
Derrida's random energy model (Krzakala–Zdeborová, (15.11)–(15.12)), with its condensation
transition at `t = 1`; the number of configurations need not be a power of two.
The same count of the Gaussians above a level gives `max g / √(2 L) → 1` (Exercise 15.3).

## Main results

* `ProbabilityTheory.measureReal_pi_log_sum_exp_lt_le`: the finite lower bound, for i.i.d.
  samples of any law on `ℝ`.
* `ProbabilityTheory.tendsto_integral_log_sum_exp_gaussian_div_log_card`: the limit in mean.
* `ProbabilityTheory.tendsto_measureReal_log_sum_exp_gaussian`: the limit in probability.
* `ProbabilityTheory.ae_tendsto_log_sum_exp_gaussian_div_log_card`: the almost sure limit, for
  any coupling of the disorders.
* `ProbabilityTheory.tendsto_measureReal_forall_lt_gaussian`,
  `ProbabilityTheory.tendsto_measureReal_exists_ge_gaussian`: the maximum is `√(2 L)`.
* `ProbabilityTheory.tendsto_measureReal_forall_lt_spike_gaussian`,
  `ProbabilityTheory.tendsto_measureReal_forall_lt_spike_gaussian_zero`: a spike of height
  `t √(2 L)` is recovered by the maximum if `t > 1` and not if `t < 1`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set Real
open scoped Topology NNReal

namespace ProbabilityTheory

private theorem exists_notMem_of_measureReal_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (h : P.real s < 1) : ∃ x, x ∉ s := by
  by_contra hs
  push Not at hs
  rw [eq_univ_of_forall hs, probReal_univ] at h
  exact lt_irrefl _ h

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **The lower bound on an exponential sum of i.i.d. variables**: with `p = μ [v, ∞)`, the sum
`∑ i, exp (a x i)` is at least `(|ι| p / 4) exp (a v)` up to probability `exp (-|ι| p / 4)`. -/
theorem measureReal_pi_log_sum_exp_lt_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {a v : ℝ}
    (ha : 0 ≤ a) (hp : μ.real (Ici v) ≠ 0) :
    (Measure.pi fun _ : ι => μ).real
        {x | log (∑ i, exp (a * x i)) < log (Fintype.card ι * μ.real (Ici v) / 4) + a * v} ≤
      exp (-(Fintype.card ι * μ.real (Ici v) / 4)) := by
  set m := (Fintype.card ι : ℝ) * μ.real (Ici v) with hm
  have hm0 : 0 < m / 4 := div_pos (mul_pos (Nat.cast_pos.2 Fintype.card_pos)
    (measureReal_nonneg.lt_of_ne' hp)) four_pos
  set X : ι → (ι → ℝ) → ℝ := fun i x => (Ici v).indicator 1 (x i)
  have hind : iIndepFun X (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (μ := fun _ => μ) (X := fun _ => (Ici v).indicator (1 : ℝ → ℝ))
      fun _ => (measurable_one.indicator measurableSet_Ici).aemeasurable
  have hint (i : ι) : ∫ x, X i x ∂(Measure.pi fun _ : ι => μ) = μ.real (Ici v) := by
    rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i) (f := (Ici v).indicator (1 : ℝ → ℝ))
      (measurable_one.indicator measurableSet_Ici).aestronglyMeasurable,
      integral_indicator_one measurableSet_Ici]
  have htail := measureReal_sum_le_le_exp hind
    (fun i => ((measurable_one.indicator measurableSet_Ici).comp
      (measurable_pi_apply i)).aemeasurable)
    (fun i => ae_of_all _ fun x => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun i => ae_of_all _ fun x => indicator_le_self' (fun _ _ => zero_le_one) _) (m / 4)
  simp only [hint, sum_const, card_univ, nsmul_eq_mul, ← hm] at htail
  refine le_trans (measureReal_mono fun x hx => ?_)
    (htail.trans_eq (congrArg exp (by ring)))
  by_contra h
  replace h : m / 4 < ∑ i, X i x := not_le.1 h
  have hle : (∑ i, X i x) * exp (a * v) ≤ ∑ i, exp (a * x i) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : x i ∈ Ici v
    · simpa [X, hi] using mul_le_mul_of_nonneg_left (mem_Ici.1 hi) ha
    · simp [X, hi, (exp_pos _).le]
  have := log_le_log (mul_pos hm0 (exp_pos _))
    ((mul_le_mul_of_nonneg_right h.le (exp_pos _).le).trans hle)
  rw [log_mul hm0.ne' (exp_pos _).ne', log_exp] at this
  exact not_lt.2 this hx

/-- The expected number of Gaussians above `s √(2 log |ι|)`, `0 < s < 1`, grows without bound,
and its logarithm is `(1 - s²) log |ι|` up to a term of order `log log |ι|`. -/
private theorem eventually_log_card_mul_tail {α : Type*} {l : Filter α} {κ : α → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {s : ℝ} (hs0 : 0 < s) :
    ∀ᶠ n in l,
      (1 - s ^ 2) * log (Fintype.card (κ n)) -
          log (2 * √(2 * π) * (s * √(2 * log (Fintype.card (κ n))))) ≤
        log (Fintype.card (κ n) *
          (gaussianReal 0 1).real (Ici (s * √(2 * log (Fintype.card (κ n)))))) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hv : Tendsto (fun n => s * √(2 * log (Fintype.card (κ n)))) l atTop :=
    (tendsto_sqrt_atTop.comp (hL.const_mul_atTop two_pos)).const_mul_atTop hs0
  filter_upwards [hv.eventually_ge_atTop 1, hL.eventually_ge_atTop 0] with n h1 h0
  have h := neg_sq_div_two_sub_log_le_log_measureReal_Ici h1
  rw [mul_pow, sq_sqrt (by positivity)] at h
  rw [log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (measureReal_gaussianReal_Ici_pos _).ne']
  linear_combination h

/-- A logarithmic error is negligible: `(c x - log (K √x)) → ∞` for `c > 0`. -/
private theorem tendsto_mul_sub_log_sqrt {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    Tendsto (fun x => c * x - log (K * √x)) atTop atTop := by
  have h : (fun x => log (K * √x)) =o[atTop] fun x => x := by
    have h1 : (fun x : ℝ => log K + log x / 2) =o[atTop] fun x => x := by
      refine (Asymptotics.isLittleO_const_id_atTop _).add ?_
      have h2 : (fun x : ℝ => 2⁻¹ * log x) =o[atTop] fun x => x :=
        isLittleO_log_id_atTop.const_mul_left _
      simpa only [div_eq_inv_mul] using h2
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [log_mul hK.ne' (sqrt_pos.2 hx).ne', log_sqrt hx.le]
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (half_pos hc))
  filter_upwards [h.def (half_pos hc), eventually_ge_atTop 0] with x hx h0
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg h0] at hx
  simp only [id]
  linarith [le_abs_self (log (K * √x))]

section Limit

variable {α : Type*} {l : Filter α} {κ : α → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]

/-- The expected number of Gaussians above `s √(2 log |ι|)` tends to infinity for `0 < s < 1`. -/
private theorem tendsto_card_mul_tail (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun n => (Fintype.card (κ n) : ℝ) *
      (gaussianReal 0 1).real (Ici (s * √(2 * log (Fintype.card (κ n)))))) l atTop := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hK : 0 < 2 * √(2 * π) * s * √2 := by positivity
  have h := (tendsto_mul_sub_log_sqrt (c := 1 - s ^ 2) (by nlinarith) hK).comp hL
  refine tendsto_atTop_mono' l ?_ (tendsto_exp_atTop.comp h)
  filter_upwards [eventually_log_card_mul_tail hκ hs0] with n hn
  have hpos : 0 < (Fintype.card (κ n) : ℝ) *
      (gaussianReal 0 1).real (Ici (s * √(2 * log (Fintype.card (κ n))))) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (measureReal_gaussianReal_Ici_pos _)
  refine (le_log_iff_exp_le hpos).1 (le_trans (le_of_eq ?_) hn)
  rw [Function.comp_apply, sqrt_mul zero_le_two (log _)]
  ring_nf

/-- **The lower tail**: for `0 < s < 1`, `log ∑ exp (t √(2 L) g)` is at least
`(1 - s² + 2 t s - ε) L` with probability tending to one. -/
private theorem tendsto_measureReal_log_sum_exp_lt
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t s ε : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s)
    (hs1 : s < 1) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i)) <
        (1 - s ^ 2 + 2 * t * s - ε) * log (Fintype.card (κ n))}) l (𝓝 0) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hK : 0 < 8 * √(2 * π) * s * √2 := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_card_mul_tail hκ hs0 hs1).atTop_div_const four_pos))
  filter_upwards [eventually_log_card_mul_tail hκ hs0, hL.eventually_ge_atTop 0,
    ((tendsto_mul_sub_log_sqrt hε hK).comp hL).eventually_ge_atTop 0,
    hL.eventually_gt_atTop 0] with n hn h0 herr hpos
  set L := log (Fintype.card (κ n))
  set v := s * √(2 * L)
  refine le_trans (measureReal_mono fun g hg => ?_)
    (measureReal_pi_log_sum_exp_lt_le (gaussianReal 0 1) (mul_nonneg ht (sqrt_nonneg (2 * L)))
      (measureReal_gaussianReal_Ici_pos v).ne')
  refine lt_of_lt_of_le (show log (∑ i, exp (t * √(2 * L) * g i)) < _ from hg) ?_
  have hm : (Fintype.card (κ n) : ℝ) * (gaussianReal 0 1).real (Ici v) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (measureReal_gaussianReal_Ici_pos _).ne'
  have hv0 : 0 < v := mul_pos hs0 (sqrt_pos.2 (by linarith))
  have hlog : log (8 * √(2 * π) * s * √2 * √L) =
      log 4 + log (2 * √(2 * π) * v) := by
    rw [← log_mul four_ne_zero (by positivity)]
    congr 1
    simp only [v, sqrt_mul zero_le_two]
    ring
  have hav : t * √(2 * L) * v = 2 * t * s * L := by
    have := mul_self_sqrt (show 0 ≤ 2 * L by linarith)
    simp only [v]
    linear_combination t * s * this
  rw [Function.comp_apply, hlog] at herr
  rw [log_div hm four_ne_zero, hav]
  linarith

omit [Nonempty ι] in
/-- The centred Gaussian field `(a g i)` has a Gaussian law with second moments `a²`. -/
theorem hasGaussianLaw_const_mul (a : ℝ) :
    HasGaussianLaw (fun (g : ι → ℝ) (i : ι) => a * g i)
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∀ i : ι, ∫ g, (a * g i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ a ^ 2 := by
  refine ⟨?_, fun i => le_of_eq ?_⟩
  · exact (IsGaussian.hasGaussianLaw_id (μ := Measure.pi fun _ : ι => gaussianReal 0 1)).map_fun
      (a • ContinuousLinearMap.id ℝ (ι → ℝ))
  have h : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at this
    simpa using this
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => (a * x) ^ 2) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, h, mul_one]

/-- The annealed upper bound `E log ∑ exp (t √(2 L) g) ≤ (θ⁻¹ + θ t²) L`. -/
private theorem integral_log_sum_exp_gaussian_le {t θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ g, log (∑ i, exp (t * √(2 * log (Fintype.card ι)) * g i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      (θ⁻¹ + θ * t ^ 2) * log (Fintype.card ι) := by
  set a := t * √(2 * log (Fintype.card ι)) with ha
  obtain ⟨hg, hv⟩ := hasGaussianLaw_const_mul (ι := ι) a
  have hsub (i : ι) : HasSubgaussianMGF (fun g : ι → ℝ => a * g i) (a ^ 2).toNNReal
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    refine (hg.eval i).hasSubgaussianMGF_of_integral_sq_le ?_ (hv i)
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x => x) (by fun_prop), integral_id_gaussianReal, mul_zero]
  refine (integral_log_sum_exp_le_of_hasSubgaussianMGF hsub hθ0 hθ1).trans_eq ?_
  have h0 : 0 ≤ log (Fintype.card ι) := log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  rw [coe_toNNReal _ (sq_nonneg a), ha, mul_pow, sq_sqrt (by positivity)]
  ring

/-- Concentration of `log ∑ exp (t √(2 L) g)` around its mean at scale `L`. -/
private theorem measureReal_log_sum_exp_sub_integral_le (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hL : 0 < log (Fintype.card ι)) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
      {g | ε * log (Fintype.card ι) ≤
        |log (∑ i, exp (t * √(2 * log (Fintype.card ι)) * g i)) -
          ∫ g', log (∑ i, exp (t * √(2 * log (Fintype.card ι)) * g' i))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)|} ≤
      2 * exp (-(ε ^ 2 / (8 * (t ^ 2 + 1))) * log (Fintype.card ι)) := by
  set L := log (Fintype.card ι)
  obtain ⟨hg, hv⟩ := hasGaussianLaw_const_mul (ι := ι) (t * √(2 * L))
  have hv' (i : ι) : ∫ g, (t * √(2 * L) * g i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      2 * (t ^ 2 + 1) * L := by
    refine (hv i).trans ?_
    rw [mul_pow, sq_sqrt (by positivity)]
    nlinarith
  have h := measureReal_abs_sub_integral_ge_le_of_log_sum_exp hg hv' 0 (mul_pos hε hL).le
  simp only [Pi.zero_apply, add_zero] at h
  refine h.trans_eq ?_
  congr 2
  field_simp
  ring

/-- The deviation of `log ∑ exp (t √(2 L) g)` from its mean is negligible compared to `L`. -/
private theorem tendsto_measureReal_log_sum_exp_sub_integral
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ε * log (Fintype.card (κ n)) ≤
        |log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i)) -
          ∫ g', log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g' i))
            ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)|}) l (𝓝 0) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hc : 0 < ε ^ 2 / (8 * (t ^ 2 + 1)) := by positivity
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop hc)).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  simpa only [Function.comp_apply, neg_mul] using
    measureReal_log_sum_exp_sub_integral_le t hε hn

/-- The free entropy `p t` of the random energy model is the supremum of
`1 - s² + 2 t s` over `s ∈ (0, 1)`. -/
private theorem exists_lt_one_sub_sq_add {t b : ℝ} (ht : 0 ≤ t)
    (hb : b < if t ≤ 1 then 1 + t ^ 2 else 2 * t) :
    ∃ s, 0 < s ∧ s < 1 ∧ b < 1 - s ^ 2 + 2 * t * s := by
  have hm : (if t ≤ 1 then 1 + t ^ 2 else 2 * t) =
      1 - (min t 1) ^ 2 + 2 * t * min t 1 := by
    split_ifs with h
    · rw [min_eq_left h]
      ring
    · rw [min_eq_right (not_le.1 h).le]
      ring
  have hc : Continuous fun s : ℝ => 1 - s ^ 2 + 2 * t * s := by fun_prop
  have hclos : min t 1 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_min ht zero_le_one, min_le_right _ _⟩
  obtain ⟨s, hs, hsI⟩ := mem_closure_iff.1 hclos _ (isOpen_Ioi.preimage hc)
    (show b < 1 - (min t 1) ^ 2 + 2 * t * min t 1 from hm ▸ hb)
  exact ⟨s, hsI.1, hsI.2, hs⟩

/-- **The free entropy of the random energy model**, in mean: with `L = log |ι| → ∞`,
`E log ∑ exp (t √(2 L) g) / L` tends to `1 + t²` if `t ≤ 1` and to `2 t` if `t ≥ 1`. -/
theorem tendsto_integral_log_sum_exp_gaussian_div_log_card
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (∫ g, log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i))
        ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) / log (Fintype.card (κ n)))
      l (𝓝 (if t ≤ 1 then 1 + t ^ 2 else 2 * t)) := by
  set p := if t ≤ 1 then 1 + t ^ 2 else 2 * t with hp
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hup : ∀ᶠ n in l, (∫ g, log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i))
      ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) / log (Fintype.card (κ n)) ≤ p := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ hn]
    by_cases h : t ≤ 1
    · refine (integral_log_sum_exp_gaussian_le one_pos le_rfl).trans_eq ?_
      rw [hp, ite_eq_left h, inv_one, one_mul]
    · have h1 := (not_le.1 h)
      have ht0 : 0 < t := zero_lt_one.trans h1
      refine (integral_log_sum_exp_gaussian_le (inv_pos.2 ht0)
        (inv_le_one_of_one_le₀ h1.le)).trans_eq ?_
      rw [hp, ite_eq_right h, inv_inv]
      field_simp
      ring
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => hup.mono fun n hn => hn.trans_lt hb⟩
  obtain ⟨s, hs0, hs1, hs⟩ := exists_lt_one_sub_sq_add ht (hp ▸ hb)
  set ε := (1 - s ^ 2 + 2 * t * s - b) / 3 with hε
  have hε0 : 0 < ε := by positivity [sub_pos.2 hs]
  filter_upwards [hL.eventually_gt_atTop 0,
    (tendsto_measureReal_log_sum_exp_lt hκ ht hs0 hs1 hε0).eventually_lt_const one_half_pos,
    (tendsto_measureReal_log_sum_exp_sub_integral hκ t hε0).eventually_lt_const one_half_pos]
    with n hn h1 h2
  have h12 := (measureReal_union_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves 1))
  obtain ⟨g, hg⟩ := exists_notMem_of_measureReal_lt_one h12
  rw [Set.mem_union, not_or] at hg
  obtain ⟨hg1, hg2⟩ := hg
  rw [mem_ofPred_eq, not_lt] at hg1
  rw [mem_ofPred_eq, not_le] at hg2
  rw [lt_div_iff₀ hn]
  have h3 := (abs_lt.1 hg2).2
  have h4 : b * log (Fintype.card (κ n)) <
      (1 - s ^ 2 + 2 * t * s - ε) * log (Fintype.card (κ n)) -
        ε * log (Fintype.card (κ n)) := by
    rw [← sub_mul]
    exact mul_lt_mul_of_pos_right (by rw [hε] at hε0 ⊢; linarith) hn
  linarith

/-- **The free entropy of the random energy model**, in probability (15.11)–(15.12). -/
theorem tendsto_measureReal_log_sum_exp_gaussian
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ε ≤ |log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i)) /
        log (Fintype.card (κ n)) - if t ≤ 1 then 1 + t ^ 2 else 2 * t|}) l (𝓝 0) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hmean := tendsto_integral_log_sum_exp_gaussian_div_log_card (l := l) hκ ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_measureReal_log_sum_exp_sub_integral hκ t (half_pos hε))
  filter_upwards [hL.eventually_gt_atTop 0,
    (Metric.tendsto_nhds.1 hmean) _ (half_pos hε)] with n hn hm
  refine measureReal_mono fun g hg => ?_
  rw [mem_ofPred_eq] at hg ⊢
  rw [Real.dist_eq] at hm
  set L := log (Fintype.card (κ n))
  set X := log (∑ i, exp (t * √(2 * L) * g i))
  set E := ∫ g', log (∑ i, exp (t * √(2 * L) * g' i)) ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)
  have h : ε / 2 ≤ |X / L - E / L| := by
    have := abs_sub_le (X / L) (E / L) (if t ≤ 1 then 1 + t ^ 2 else 2 * t)
    linarith
  rwa [← sub_div, abs_div, abs_of_pos hn, le_div_iff₀ hn] at h

/-- **The free entropy of the random energy model, almost surely**: if `∑ₙ |κ n| ^ (-c) < ∞` for
every `c > 0` (as for `|κ n| = 2 ^ n`), then for any coupling `G` of the disorders the free entropy
converges almost surely. -/
theorem ae_tendsto_log_sum_exp_gaussian_div_log_card {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {G : ∀ n, Ω → κ n → ℝ} (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ : κ n => gaussianReal 0 1) P)
    (hκ : ∀ c : ℝ, 0 < c → Summable fun n => exp (-c * log (Fintype.card (κ n))))
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * G n ω i)) / log (Fintype.card (κ n)))
      atTop (𝓝 (if t ≤ 1 then 1 + t ^ 2 else 2 * t)) := by
  have : IsProbabilityMeasure P := (hG 0).isProbabilityMeasure_iff.2 inferInstance
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) atTop atTop := by
    have h := (hκ 1 one_pos).tendsto_atTop_zero
    simp only [neg_one_mul] at h
    exact tendsto_neg_atBot_iff.1 (tendsto_exp_comp_nhds_zero.1 h)
  have hcard : Tendsto (fun n => Fintype.card (κ n)) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop ?_ hL)
    exact Eventually.of_forall fun n => (log_le_self (Nat.cast_nonneg _))
  set F : ∀ n, (κ n → ℝ) → ℝ :=
    fun n g => log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i))
  set E : ℕ → ℝ := fun n => ∫ g, F n g ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)
  have hdev : ∀ᵐ ω ∂P, Tendsto (fun n => (F n (G n ω) - E n) / log (Fintype.card (κ n)))
      atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_summable_measureReal fun ε hε =>
      ⟨fun n => 2 * exp (-(ε ^ 2 / (8 * (t ^ 2 + 1))) * log (Fintype.card (κ n))),
        (hκ _ (by positivity)).mul_left 2, ?_⟩
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    have hmeas : MeasurableSet {g : κ n → ℝ | ε * log (Fintype.card (κ n)) ≤ |F n g - E n|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hset : {ω | ε ≤ ‖(F n (G n ω) - E n) / log (Fintype.card (κ n))‖} =
        G n ⁻¹' {g | ε * log (Fintype.card (κ n)) ≤ |F n g - E n|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, norm_eq_abs, abs_div, abs_of_pos hn,
        le_div_iff₀ hn]
    rw [hset, ← map_measureReal_apply_of_aemeasurable (hG n).aemeasurable hmeas, (hG n).map_eq]
    exact measureReal_log_sum_exp_sub_integral_le t hε hn
  filter_upwards [hdev] with ω hω
  have h := hω.add (tendsto_integral_log_sum_exp_gaussian_div_log_card hcard ht)
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [← add_div, sub_add_cancel]

omit [Nonempty ι] in
private theorem hasSubgaussianMGF_eval_pi_gaussianReal (i : ι) :
    HasSubgaussianMGF (fun g : ι → ℝ => g i) 1 (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine (hasSubgaussianMGF_id_gaussianReal 1).congr_identDistrib
    ⟨aemeasurable_id, (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq).symm

/-- **No Gaussian is much larger than `√(2 log |ι|)`** (Exercise 15.3, upper half). -/
theorem tendsto_measureReal_exists_ge_gaussian
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ∃ i, s * √(2 * log (Fintype.card (κ n))) ≤ g i}) l (𝓝 0) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have h0 : Tendsto (fun n => exp (-((s ^ 2 - 1) * log (Fintype.card (κ n))))) l (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (by nlinarith))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h0
  filter_upwards [hL.eventually_ge_atTop 0] with n hn
  set L := log (Fintype.card (κ n)) with hLdef
  set v := s * √(2 * L)
  have hv : 0 ≤ v := mul_nonneg (by linarith) (sqrt_nonneg _)
  refine (HasSubgaussianMGF.measureReal_exists_ge_le
    (hasSubgaussianMGF_eval_pi_gaussianReal (ι := κ n)) hv).trans_eq ?_
  have hcard : (Fintype.card (κ n) : ℝ) = exp L :=
    (exp_log (Nat.cast_pos.2 Fintype.card_pos)).symm
  rw [hcard, ← exp_add]
  congr 1
  simp only [v, NNReal.coe_one, mul_pow, sq_sqrt (show 0 ≤ 2 * L by positivity)]
  ring

/-- **Some Gaussian is almost as large as `√(2 log |ι|)`** (Exercise 15.3, lower half). -/
theorem tendsto_measureReal_forall_lt_gaussian
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ∀ i, g i < s * √(2 * log (Fintype.card (κ n)))}) l (𝓝 0) := by
  simpa only [Set.mem_Ici, not_le] using
    tendsto_measureReal_pi_forall_notMem (μ := fun _ _ => gaussianReal 0 1)
      (fun _ _ => measurableSet_Ici)
      (by simpa only [sum_const, card_univ, nsmul_eq_mul] using tendsto_card_mul_tail hκ hs0 hs1)

omit [∀ n, Nonempty (κ n)] in
/-- A single Gaussian is negligible at the scale `√(2 log |ι|)`. -/
private theorem tendsto_measureReal_abs_eval_ge
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) (i : ∀ n, κ n) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | c * √(2 * log (Fintype.card (κ n))) ≤ |g (i n)|}) l (𝓝 0) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp
    (hL.const_mul_atTop (pow_pos hc 2))).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hL.eventually_ge_atTop 0] with n hn
  refine ((hasSubgaussianMGF_eval_pi_gaussianReal (i n)).measureReal_abs_ge_le
    (mul_nonneg hc.le (sqrt_nonneg _))).trans_eq ?_
  rw [Function.comp_apply, NNReal.coe_one, mul_pow, sq_sqrt (by positivity)]
  ring_nf

/-- **Denoising a spike by taking the maximum, success** (Exercise 15.3): a spike of height
`t √(2 log |ι|)`, `t > 1`, in standard Gaussian noise is the strict maximum with probability
tending to one. In the notes' normalisation the noise variance is `Δ / log |ι|` and the spike has
height `1`, so `t = 1 / √(2 Δ)`. -/
theorem tendsto_measureReal_forall_lt_spike_gaussian
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) (i₀ : ∀ n, κ n) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ∀ j, j ≠ i₀ n → g j < g (i₀ n) + t * √(2 * log (Fintype.card (κ n)))}) l (𝓝 1) := by
  have h := ((tendsto_measureReal_exists_ge_gaussian hκ (s := (1 + t) / 2) (by linarith)).add
    (tendsto_measureReal_abs_eval_ge hκ i₀ (c := (t - 1) / 2) (by linarith))).const_sub 1
  rw [add_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun n => ?_)
    fun _ => measureReal_le_one
  set S := {g : κ n → ℝ | ∀ j, j ≠ i₀ n →
    g j < g (i₀ n) + t * √(2 * log (Fintype.card (κ n)))}
  have hsub : Sᶜ ⊆ {g | ∃ j, (1 + t) / 2 * √(2 * log (Fintype.card (κ n))) ≤ g j} ∪
      {g | (t - 1) / 2 * √(2 * log (Fintype.card (κ n))) ≤ |g (i₀ n)|} := by
    intro g hg
    by_contra h
    rw [Set.mem_union, not_or] at h
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at h
    refine hg fun j _ => (h.1 j).trans_le ?_
    linear_combination (neg_lt_of_abs_lt h.2).le
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) ((measurable_pi_apply _).add_const _)
  have := (measureReal_mono hsub).trans (measureReal_union_le
    (μ := Measure.pi fun _ : κ n => gaussianReal 0 1) _ _)
  rw [probReal_compl_eq_one_sub hS] at this
  linarith

/-- **Denoising a spike by taking the maximum, failure** (Exercise 15.3): a spike of height
`t √(2 log |ι|)`, `0 < t < 1`, is the maximum only with probability tending to zero. -/
theorem tendsto_measureReal_forall_lt_spike_gaussian_zero
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) (i₀ : ∀ n, κ n) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 1) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ∀ j, j ≠ i₀ n → g j < g (i₀ n) + t * √(2 * log (Fintype.card (κ n)))}) l (𝓝 0) := by
  have h := (tendsto_measureReal_forall_lt_gaussian hκ (s := (1 + t) / 2) (by linarith)
    (by linarith)).add (tendsto_measureReal_abs_eval_ge hκ i₀ (c := (1 - t) / 2) (by linarith))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  refine (measureReal_mono fun g hg => ?_).trans (measureReal_union_le _ _)
  by_contra h
  rw [Set.mem_union, not_or] at h
  simp only [Set.mem_ofPred_eq, not_forall, not_lt, not_le] at h
  obtain ⟨⟨j, hj⟩, h0⟩ := h
  have h0' := lt_of_abs_lt h0
  have hr : 0 ≤ t * √(2 * log (Fintype.card (κ n))) := mul_nonneg ht0.le (sqrt_nonneg _)
  rcases eq_or_ne j (i₀ n) with rfl | hne
  · linarith
  · have := hg j hne
    linarith

end Limit

end ProbabilityTheory
