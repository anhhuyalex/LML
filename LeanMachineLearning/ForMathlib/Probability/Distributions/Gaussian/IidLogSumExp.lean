/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import LeanMachineLearning.ForMathlib.Probability.IidLogSumExpLargeDeviations
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp

/-!
# Exponential sums and maxima of many independent Gaussians

Let `g i`, `i ∈ ι`, be independent standard Gaussians and `L = log |ι|`. Then
`log (∑ i, exp (t * √(2 L) * g i)) / L` tends to `p t`, where `p t = 1 + t²` for `t ≤ 1` and
`2 t` for `t ≥ 1`, in mean and in probability, as `|ι| → ∞`. This is the free entropy of
Derrida's random energy model (Krzakala–Zdeborová, (15.11)–(15.12)), with its condensation
transition at `t = 1`. It is the case of a quadratic limit of the cumulant generating functions in
`ProbabilityTheory.tendsto_measureReal_log_sum_exp_of_isMinOn`. The number of
configurations need not be a power of two. It follows that `max g / √(2 L) → 1` (Exercise 15.3).

## Main results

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

section Limit

variable {α : Type*} {l : Filter α} {κ : α → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]

omit [Nonempty ι] in
/-- The centred Gaussian field `(a g i)` has a Gaussian law with second moments `a²`. -/
theorem hasGaussianLaw_const_mul (a : ℝ) :
    HasGaussianLaw (fun (g : ι → ℝ) (i : ι) => a * g i)
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∀ i : ι, ∫ g, (a * g i) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ a ^ 2 := by
  refine ⟨?_, fun i => le_of_eq ?_⟩
  · exact (IsGaussian.hasGaussianLaw_id (μ := Measure.pi fun _ : ι => gaussianReal 0 1)).map_fun
      (a • ContinuousLinearMap.id ℝ (ι → ℝ))
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => (a * x) ^ 2) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal_zero_one, mul_one]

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

/-- The minimum of `(t / θ) (1 + θ²)` over `θ ∈ (0, t]` is at `θ = min t 1`. -/
private theorem isMinOn_div_mul_one_add_sq {t : ℝ} (ht : 0 < t) :
    IsMinOn (fun θ => t / θ * (1 + θ ^ 2)) (Ioc 0 t) (min t 1) := by
  intro θ hθ
  have hθ0 := hθ.1
  have h : t / θ * (1 + θ ^ 2) = t / θ + t * θ := by field_simp
  simp only [Set.mem_ofPred_eq, h]
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1, div_self ht.ne', one_mul]
    have h2 : t / θ + t * θ - (1 + t ^ 2) = (t - θ) * (1 - t * θ) / θ := by
      field_simp
      ring
    have h3 : t * θ ≤ 1 := (mul_le_mul h1 (hθ.2.trans h1) hθ0.le zero_le_one).trans_eq (one_mul 1)
    have h4 := div_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 h3)) hθ0.le
    linarith
  · rw [min_eq_right h1]
    have h2 : t / θ + t * θ - t / 1 * (1 + 1 ^ 2) = t * (1 - θ) ^ 2 / θ := by
      field_simp
      ring
    have h4 : 0 ≤ t * (1 - θ) ^ 2 / θ := by positivity
    linarith

/-- **The free entropy of the random energy model**, in probability (15.11)–(15.12). This is the
case of a quadratic limit `Λ θ = θ²` of `tendsto_measureReal_log_sum_exp_of_isMinOn`. -/
theorem tendsto_measureReal_log_sum_exp_gaussian
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => gaussianReal 0 1).real
      {g | ε ≤ |log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i)) /
        log (Fintype.card (κ n)) - if t ≤ 1 then 1 + t ^ 2 else 2 * t|}) l (𝓝 0) := by
  set L : α → ℝ := fun n => log (Fintype.card (κ n)) with hLdef
  have hL : Tendsto L l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hL0 := hL.eventually_gt_atTop 0
  rcases ht.eq_or_lt with rfl | ht
  · refine tendsto_const_nhds.congr' (hL0.mono fun n hn => ?_)
    have hn' : log (Fintype.card (κ n)) ≠ 0 := hn.ne'
    simp [div_self hn', hε.not_ge]
  set c : α → ℝ := fun n => √(2 / L n)
  have hc : ∀ᶠ n in l, L n * c n = √(2 * L n) := hL0.mono fun n hn => by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), mul_mul_mul_comm,
      mul_self_sqrt (by positivity)]
    field_simp
  set ν : α → Measure ℝ := fun n => (gaussianReal 0 1).map (c n * ·)
  have : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hval : (if t ≤ 1 then 1 + t ^ 2 else 2 * t) = t / min t 1 * (1 + min t 1 ^ 2) := by
    split_ifs with h
    · rw [min_eq_left h, div_self ht.ne', one_mul]
    · rw [min_eq_right (not_le.1 h).le]
      ring
  have hcgf : ∀ θ, Tendsto (fun n => (L n)⁻¹ * cgf id (ν n) (L n * θ)) l (𝓝 (θ ^ 2)) := by
    refine fun θ => tendsto_const_nhds.congr' ?_
    filter_upwards [hL0, hc] with n hn hcn
    have h : cgf id (ν n) (L n * θ) = cgf id (gaussianReal 0 1) (√(2 * L n) * θ) := by
      rw [cgf, cgf, mgf, mgf, integral_map (by fun_prop) (by fun_prop), ← hcn]
      simp only [id]
      ring_nf
    rw [h, cgf_gaussianReal .id, mul_pow, sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  have h := tendsto_measureReal_log_sum_exp_of_isMinOn (κ := κ) (ν := ν) (Λ := (· ^ 2)) hL one_pos
    (tendsto_const_nhds.congr' (hL0.mono fun n hn => (inv_mul_cancel₀ hn.ne').symm))
    isOpen_univ convex_univ (subset_univ _)
    (fun θ _ => .of_forall fun n => (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (by simpa only [Function.comp_def, ← mul_assoc] using
        integrable_exp_mul_gaussianReal (L n * θ * c n)))
    (fun θ _ => hcgf θ) (by fun_prop) ⟨lt_min ht one_pos, min_le_left _ _⟩
    (isMinOn_div_mul_one_add_sq ht) hε
  refine h.congr' ?_
  filter_upwards [hc] with n hcn
  have hmp : MeasurePreserving (fun (g : κ n → ℝ) i => c n * g i)
      (Measure.pi fun _ => gaussianReal 0 1) (Measure.pi fun _ => ν n) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, rfl⟩
  rw [← hmp.measureReal_preimage (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet,
    hval, ← hcn]
  simp only [Set.preimage_ofPred_eq, div_eq_inv_mul, hLdef]
  ring_nf

/-- **The free entropy of the random energy model**, in mean: with `L = log |ι| → ∞`,
`E log ∑ exp (t √(2 L) g) / L` tends to `1 + t²` if `t ≤ 1` and to `2 t` if `t ≥ 1`. -/
theorem tendsto_integral_log_sum_exp_gaussian_div_log_card
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (∫ g, log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i))
        ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) / log (Fintype.card (κ n)))
      l (𝓝 (if t ≤ 1 then 1 + t ^ 2 else 2 * t)) := by
  have hL : Tendsto (fun n => log (Fintype.card (κ n))) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- a disorder for which the free entropy is close both to its limit and to its mean
  filter_upwards [hL.eventually_gt_atTop 0,
    (tendsto_measureReal_log_sum_exp_gaussian hκ ht (half_pos hε)).eventually_lt_const
      one_half_pos,
    (tendsto_measureReal_log_sum_exp_sub_integral hκ t (half_pos hε)).eventually_lt_const
      one_half_pos] with n hn h1 h2
  have h12 := (measureReal_union_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves 1))
  obtain ⟨g, hg⟩ := exists_notMem_of_measureReal_lt_one h12
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hg
  have h3 := (div_lt_iff₀ hn).2 hg.2
  rw [← abs_of_pos hn, ← abs_div, abs_of_pos hn, sub_div, abs_sub_comm] at h3
  rw [Real.dist_eq]
  linarith [abs_sub_le ((∫ g', log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g' i))
      ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) / log (Fintype.card (κ n)))
    (log (∑ i, exp (t * √(2 * log (Fintype.card (κ n))) * g i)) / log (Fintype.card (κ n)))
    (if t ≤ 1 then 1 + t ^ 2 else 2 * t), hg.1]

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
  -- at `t = 1 / (1 - s)` the free entropy tends to `2 t`. On the event it is at most `1 + 2 t s`
  have hs : 0 < 1 - s := sub_pos.2 hs1
  have ht : 1 < (1 - s)⁻¹ := (one_lt_inv₀ hs).2 (by linarith)
  have h := tendsto_measureReal_log_sum_exp_gaussian hκ (t := (1 - s)⁻¹) (by positivity) one_pos
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hκ)).eventually_gt_atTop 0] with n hn
  refine measureReal_mono fun g hg => ?_
  set L := log (Fintype.card (κ n))
  set t := (1 - s)⁻¹
  have hL : 0 < L := hn
  have hts : t * (1 - s) = 1 := inv_mul_cancel₀ hs.ne'
  have h1 : log (∑ i, exp (t * √(2 * L) * g i)) ≤ L + 2 * t * s * L := by
    have h2 : ∑ i, exp (t * √(2 * L) * g i) ≤ Fintype.card (κ n) * exp (2 * t * s * L) := by
      refine (sum_le_card_nsmul _ _ (exp (2 * t * s * L)) fun i _ => exp_le_exp.2 ?_).trans_eq
        (by rw [card_univ, nsmul_eq_mul])
      calc t * √(2 * L) * g i ≤ t * √(2 * L) * (s * √(2 * L)) := by gcongr; exact (hg i).le
        _ = 2 * t * s * L := by
          linear_combination t * s * mul_self_sqrt (mul_pos two_pos hL).le
    refine (log_le_log (by positivity) h2).trans_eq ?_
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  rw [Set.mem_ofPred_eq, ite_eq_right (not_le.2 ht), abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [le_sub_comm, div_le_iff₀ hL]
  nlinarith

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
