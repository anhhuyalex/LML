/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.GartnerEllis
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LowerTailBoundedSum
public import TauCeti.Analysis.Convex.ContinuousFDeriv
public import Mathlib.Probability.Moments.Basic

/-!
# The random energy model with a general large deviation function

Let `x i`, `i ∈ κ`, be independent with the law `ν` on `ℝ`. Both `κ` and `ν` depend on a parameter
`n`. There is a speed `a → ∞` such that `log |κ| / a → α` and `a⁻¹ log ∫ exp (a t x) dν → Λ t`. This
file finds the limit in probability of the free entropy `a⁻¹ log ∑ i, exp (a λ x i)`. It is
`min_{0 < θ ≤ λ} (λ / θ) (α + Λ θ)`.

If the minimum is at `θ = λ`, then the limit is the annealed value `α + Λ λ`. If it is at `θ < λ`,
then the sum is dominated by few terms (condensation). Derrida's model is the case of centred
Gaussian variables, where `Λ` is quadratic. The rate function is not used. It would be the
Legendre transform of `Λ`.

The upper bound uses the moment of order `θ / λ ≤ 1` of the sum. The lower bound counts the
variables near `Λ' θ`, whose probability is given by the lower bound of the Gärtner–Ellis theorem.
The number of these variables is large if `θ Λ' θ - Λ θ < α`.

## Main results

* `ProbabilityTheory.measureReal_pi_le_log_sum_exp_le`,
  `ProbabilityTheory.measureReal_pi_log_sum_exp_lt_le`: the two bounds for a finite sum.
* `ProbabilityTheory.tendsto_measureReal_le_log_sum_exp`: the upper bound for one `θ`.
* `ProbabilityTheory.tendsto_measureReal_log_sum_exp_lt`: the lower bound for one `θ`.
* `ProbabilityTheory.exists_isMinOn_div_mul_add`: the minimum exists.
* `ProbabilityTheory.tendsto_measureReal_log_sum_exp_of_isMinOn`: the limit in probability.
* `ProbabilityTheory.tendsto_measureReal_exp_div_add_sum_exp_le`,
  `ProbabilityTheory.tendsto_measureReal_le_exp_div_add_sum_exp`: the softmax weight of one
  additional term `exp (a λ m)` tends to one if `α < θ m - Λ θ` for some `θ ∈ (0, λ]`, and to zero
  if `α > θ m - Λ θ` for all these `θ`.

## References

* B. Derrida, *Random-energy model: an exactly solvable model of disordered systems*, Phys. Rev. B
  24 (1981), 2613–2626.
* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301, Appendix A.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Theorem 2.3.6.
-/

public section

open MeasureTheory Filter Finset Set Real
open scoped Topology NNReal

namespace ProbabilityTheory

/-- **Annealed bound for an exponential sum, with a moment of order `θ / λ ≤ 1`.** -/
theorem measureReal_pi_le_log_sum_exp_le {ι : Type*} [Fintype ι] [Nonempty ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {s r : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hint : Integrable (fun x => exp (r * x)) μ) (b : ℝ) :
    (Measure.pi fun _ : ι => μ).real {x | b ≤ log (∑ i, exp (s * x i))} ≤
      exp (log (Fintype.card ι) + cgf id μ r - r / s * b) := by
  have hs : 0 < s := hr.trans_le hrs
  have hsub : {x : ι → ℝ | b ≤ log (∑ i, exp (s * x i))} ⊆
      {x | exp (r / s * b) ≤ ∑ i, exp (r * x i)} := by
    intro x hx
    have hpos : 0 < ∑ i, exp (s * x i) := by positivity
    have h1 : (∑ i, exp (s * x i)) ^ (r / s) ≤ ∑ i, exp (r * x i) := by
      refine (Finset.univ.rpow_sum_exp_le_sum_exp_mul _ (div_pos hr hs)
        ((div_le_one hs).2 hrs)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_assoc, div_mul_cancel₀ r hs.ne']
    refine le_trans ?_ h1
    rw [rpow_def_of_pos hpos, mul_comm]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hx (div_pos hr hs).le)
  have hint' (i : ι) : Integrable (fun x : ι → ℝ => exp (r * x i)) (Measure.pi fun _ : ι => μ) :=
    integrable_comp_eval (μ := fun _ : ι => μ) (i := i) (f := fun y => exp (r * y)) hint
  have hmgf : ∫ x, ∑ i, exp (r * x i) ∂(Measure.pi fun _ : ι => μ) =
      Fintype.card ι * mgf id μ r := by
    rw [integral_finsetSum _ fun i _ => hint' i]
    simp only [integral_comp_eval (μ := fun _ : ι => μ) (f := fun y => exp (r * y))
      hint.aestronglyMeasurable, sum_const, card_univ, nsmul_eq_mul, mgf, id]
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => by positivity)
    (integrable_finsetSum univ fun i _ => hint' i) (exp (r / s * b))
  rw [hmgf] at h
  refine (measureReal_mono hsub).trans ?_
  have hcgf : exp (cgf id μ r) = mgf id μ r := exp_cgf hint
  rw [exp_sub, exp_add, exp_log (Nat.cast_pos.2 Fintype.card_pos), hcgf]
  exact (le_div_iff₀' (exp_pos _)).2 h

/-- **The lower bound on an exponential sum of i.i.d. variables**: with `p = μ [v, ∞)`, the sum
`∑ i, exp (a x i)` is at least `(|ι| p / 4) exp (a v)` up to probability `exp (-|ι| p / 4)`. -/
theorem measureReal_pi_log_sum_exp_lt_le {ι : Type*} [Fintype ι] [Nonempty ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a v : ℝ}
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

section Limit

variable {β : Type*} {l : Filter β} {κ : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {ν : β → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {a : β → ℝ} {α lam : ℝ} {Λ : ℝ → ℝ}

/-- **The upper bound for the free entropy**: for every `θ ∈ (0, λ]` the free entropy is at most
`(λ / θ) (α + Λ θ)`, with probability tending to one. -/
theorem tendsto_measureReal_le_log_sum_exp (ha : Tendsto a l atTop)
    (hκ : Tendsto (fun n => (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) {θ : ℝ} (hθ : 0 < θ)
    (hθl : θ ≤ lam) (hint : ∀ᶠ n in l, Integrable (fun x => exp (a n * θ * x)) (ν n))
    (hΛ : Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * θ)) l (𝓝 (Λ θ))) {b : ℝ}
    (hb : lam / θ * (α + Λ θ) < b) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => ν n).real
      {x | b ≤ (a n)⁻¹ * log (∑ i, exp (a n * lam * x i))}) l (𝓝 0) := by
  have hlam : 0 < lam := hθ.trans_le hθl
  have hneg : α + Λ θ - θ / lam * b < 0 := by
    rw [sub_neg, div_mul_eq_mul_div, lt_div_iff₀ hlam]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hθ] at hb
    linarith
  have hlim := tendsto_exp_atBot.comp (ha.atTop_mul_neg hneg ((hκ.add hΛ).sub_const (θ / lam * b)))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [ha.eventually_gt_atTop 0, hint] with n hn hint
  have h := measureReal_pi_le_log_sum_exp_le (ι := κ n) (ν n) (s := a n * lam) (r := a n * θ)
    (by positivity) (by gcongr) hint (a n * b)
  have hset : {x : κ n → ℝ | b ≤ (a n)⁻¹ * log (∑ i, exp (a n * lam * x i))} =
      {x | a n * b ≤ log (∑ i, exp (a n * lam * x i))} := by
    ext x
    exact le_inv_mul_iff₀ hn
  rw [hset]
  refine h.trans_eq ?_
  rw [Function.comp_apply]
  congr 1
  field_simp

/-- **The lower bound for the free entropy**: if `Λ' θ = x` and the rate `θ x - Λ θ` is less than
`α`, then the free entropy is at least `α - (θ x - Λ θ) + λ x`, with probability tending to one. -/
theorem tendsto_measureReal_log_sum_exp_lt (ha : Tendsto a l atTop)
    (hκ : Tendsto (fun n => (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) (hlam : 0 ≤ lam) {θ x : ℝ}
    (hint : ∀ᶠ t in 𝓝 θ, ∀ᶠ n in l, Integrable (fun x => exp (a n * t * x)) (ν n))
    (hΛ : ∀ᶠ t in 𝓝 θ, Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * t)) l (𝓝 (Λ t)))
    (hd : HasDerivAt Λ x θ) (hx : θ * x - Λ θ < α) {b : ℝ}
    (hb : b < α - (θ * x - Λ θ) + lam * x) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => ν n).real
      {x | (a n)⁻¹ * log (∑ i, exp (a n * lam * x i)) < b}) l (𝓝 0) := by
  -- a rate `r` above the rate at `x`, and a level `v` below `x`
  obtain ⟨r, hr1, hr2⟩ := exists_between (show θ * x - Λ θ < min α (α + lam * x - b) from
    lt_min hx (by linarith))
  have hrα : r < α := hr2.trans_le (min_le_left _ _)
  obtain ⟨v, hv, hvx⟩ : ∃ v, b - α + r < lam * v ∧ v < x := by
    have hc : Tendsto (fun v => lam * v) (𝓝[<] x) (𝓝 (lam * x)) :=
      (Continuous.tendsto (by fun_prop) x).mono_left nhdsWithin_le_nhds
    exact ((hc.eventually_const_lt (by linarith [hr2.trans_le (min_le_right _ _)])).and
      self_mem_nhdsWithin).exists
  have hprob := eventually_exp_le_measure_isOpen_of_hasDerivAt_cgf ha
    (Eventually.of_forall fun n => inferInstance) hint hΛ hd isOpen_Ioi hvx hr1
  -- the logarithm of the expected number of variables above `v`
  have hinv : Tendsto (fun n => (a n)⁻¹ * log 4) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ha).mul_const (log 4)
  have hexp : Tendsto (fun n => a n * ((a n)⁻¹ * log (Fintype.card (κ n)) - r -
      (a n)⁻¹ * log 4)) l atTop := by
    refine ha.atTop_mul_pos (sub_pos.2 hrα) ?_
    simpa using (hκ.sub_const r).sub hinv
  have hlim := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_exp_atTop.comp hexp)
  have hb' : b < α - r - 0 + lam * v := by linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [ha.eventually_gt_atTop 0, hprob,
    (((hκ.sub_const r).sub hinv).add_const (lam * v)).eventually_const_lt hb'] with n hn hp hbn
  have hp' : exp (-(a n * r)) ≤ (ν n).real (Ici v) :=
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hp).trans
      (measureReal_mono Ioi_subset_Ici_self)
  have hp0 : 0 < (ν n).real (Ici v) := (exp_pos _).trans_le hp'
  have hcard : (0 : ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
  have hcount : exp (a n * ((a n)⁻¹ * log (Fintype.card (κ n)) - r - (a n)⁻¹ * log 4)) ≤
      Fintype.card (κ n) * (ν n).real (Ici v) / 4 := by
    have h : a n * ((a n)⁻¹ * log (Fintype.card (κ n)) - r - (a n)⁻¹ * log 4) =
        log (Fintype.card (κ n)) + -(a n * r) - log 4 := by
      field_simp
      ring
    simp only [h, exp_sub, exp_add, exp_log hcard, exp_log four_pos]
    gcongr
  refine (measureReal_mono fun y hy => ?_).trans ((measureReal_pi_log_sum_exp_lt_le (ν n)
    (v := v) (mul_nonneg hn.le hlam) hp0.ne').trans (exp_le_exp.2 (neg_le_neg hcount)))
  have hy' : log (∑ i, exp (a n * lam * y i)) < a n * b := by
    rwa [← inv_mul_lt_iff₀ hn]
  refine hy'.trans_le (le_trans ?_ (add_le_add_left
    ((le_log_iff_exp_le (by positivity)).2 hcount) _))
  rw [mul_assoc, ← mul_add]
  gcongr

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- The limit of scaled cumulant generating functions is convex. -/
theorem convexOn_of_tendsto_inv_mul_cgf [l.NeBot] (ha : Tendsto a l atTop) {D : Set ℝ}
    (hD : Convex ℝ D)
    (hint : ∀ t ∈ D, ∀ᶠ n in l, Integrable (fun x => exp (a n * t * x)) (ν n))
    (hΛ : ∀ t ∈ D, Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * t)) l (𝓝 (Λ t))) :
    ConvexOn ℝ D Λ := by
  refine ⟨hD, fun x hx y hy p q hp hq hpq => ?_⟩
  refine le_of_tendsto_of_tendsto (hΛ _ (hD hx hy hp hq hpq))
    (((hΛ x hx).const_smul p).add ((hΛ y hy).const_smul q)) ?_
  filter_upwards [ha.eventually_gt_atTop 0, hint x hx, hint y hy] with n hn hx hy
  have h := (TauCeti.convexOn_cgf (μ := ν n) (X := id)).2 (x := a n * x) hx
    (y := a n * y) hy hp hq hpq
  simp only [smul_eq_mul] at h ⊢
  rw [show p * (a n * x) + q * (a n * y) = a n * (p * x + q * y) by ring] at h
  calc (a n)⁻¹ * cgf id (ν n) (a n * (p * x + q * y))
      ≤ (a n)⁻¹ * (p * cgf id (ν n) (a n * x) + q * cgf id (ν n) (a n * y)) := by gcongr
    _ = _ := by ring

/-- The function `(λ / θ) (α + Λ θ)` has a minimum on `(0, λ]`, if `α > 0` and `Λ` is continuous
with `Λ 0 = 0`: it tends to infinity at zero. -/
theorem exists_isMinOn_div_mul_add {Λ : ℝ → ℝ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : ContinuousOn Λ (Icc 0 lam)) (h0 : Λ 0 = 0) :
    ∃ θ ∈ Ioc 0 lam, IsMinOn (fun θ => lam / θ * (α + Λ θ)) (Ioc 0 lam) θ := by
  have h1 : Tendsto (fun θ => lam / θ * (α + Λ θ)) (𝓝[>] 0) atTop := by
    have h2 : Tendsto Λ (𝓝[>] 0) (𝓝 0) := by
      have h := hc 0 (left_mem_Icc.2 hlam.le)
      rw [ContinuousWithinAt, h0] at h
      rw [← nhdsWithin_Ioc_eq_nhdsGT hlam]
      exact h.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have h3 : Tendsto (fun θ => lam / θ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hlam
    exact h3.atTop_mul_pos (show 0 < α + 0 by linarith) (h2.const_add α)
  obtain ⟨δ, hδ0, hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (h1.eventually_ge_atTop (lam / lam * (α + Λ lam)))
  have hδ0 : 0 < δ := hδ0
  have hm : 0 < min (δ / 2) lam := lt_min (half_pos hδ0) hlam
  obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (min_le_right (δ / 2) lam))
    (f := fun θ => lam / θ * (α + Λ θ)) (by
      refine ContinuousOn.mul (continuousOn_const.div continuousOn_id fun x hx =>
        (hm.trans_le hx.1).ne') (continuousOn_const.add (hc.mono (Icc_subset_Icc_left hm.le))))
  refine ⟨θ, ⟨hm.trans_le hθ.1, hθ.2⟩, fun x hx => ?_⟩
  rcases le_total (min (δ / 2) lam) x with h | h
  · exact hmin ⟨h, hx.2⟩
  · rcases h.eq_or_lt with h | h
    · exact hmin ⟨h.ge, hx.2⟩
    · exact (hmin (right_mem_Icc.2 (min_le_right _ _))).trans
        (hδ ⟨hx.1, h.trans_le ((min_le_left _ _).trans (half_le_self hδ0.le))⟩)

/-- If `θ m - Λ θ < α` for every `θ ∈ (0, λ]`, then the minimum of `(λ / θ) (α + Λ θ)` is larger
than `λ m`. The gap is uniform in `θ`. -/
theorem exists_pos_forall_mul_add_lt {Λ : ℝ → ℝ} {α lam m : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hc : ContinuousOn Λ (Icc 0 lam)) (h0 : Λ 0 = 0) (hm : ∀ θ ∈ Ioc 0 lam, θ * m - Λ θ < α) :
    ∃ c > 0, ∀ θ ∈ Ioc 0 lam, lam * m + c < lam / θ * (α + Λ θ) := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_isMinOn_div_mul_add hα hlam hc h0
  have hgap : lam * m < lam / θ₀ * (α + Λ θ₀) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hθ₀.1, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith [hm θ₀ hθ₀]) hlam
  obtain ⟨b, hb1, hb2⟩ := exists_between hgap
  exact ⟨b - lam * m, sub_pos.2 hb1, fun θ hθ => by
    rw [add_sub_cancel]
    exact hb2.trans_le (hmin hθ)⟩

/-- At a minimum of `(λ / θ) (α + Λ θ)` over `(0, λ]` the rate `θ Λ' θ - Λ θ` is at most `α`. It is
equal to `α` at a minimum `θ < λ`. -/
private theorem mul_deriv_sub_le_of_isMinOn {Λ : ℝ → ℝ} {α lam θ : ℝ} (hθ : θ ∈ Ioc 0 lam)
    (hd : DifferentiableAt ℝ Λ θ)
    (hmin : IsMinOn (fun θ => lam / θ * (α + Λ θ)) (Ioc 0 lam) θ) :
    θ * deriv Λ θ - Λ θ ≤ α ∧ (θ < lam → θ * deriv Λ θ - Λ θ = α) := by
  have hlam : 0 < lam := hθ.1.trans_le hθ.2
  have hh : HasDerivAt (fun θ => lam / θ * (α + Λ θ))
      (lam / θ ^ 2 * (θ * deriv Λ θ - Λ θ - α)) θ := by
    have h := ((hasDerivAt_const θ lam).div (hasDerivAt_id θ) hθ.1.ne').mul
      (hd.hasDerivAt.const_add α)
    refine h.congr_deriv ?_
    have := hθ.1.ne'
    simp only [id, Pi.div_apply]
    field_simp
    ring
  have hc : 0 < lam / θ ^ 2 := div_pos hlam (pow_pos hθ.1 2)
  constructor
  · have h : lam / θ ^ 2 * (θ * deriv Λ θ - Λ θ - α) ≤ 0 := by
      refine le_of_tendsto (hh.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) ?_
      filter_upwards [Ioo_mem_nhdsLT hθ.1] with x hx
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin ⟨hx.1, hx.2.le.trans hθ.2⟩))
        (sub_nonpos.2 hx.2.le)
    linarith [nonpos_of_mul_nonpos_right h hc]
  · intro hlt
    have h := (hmin.isLocalMin (Ioc_mem_nhds hθ.1 hlt)).hasDerivAt_eq_zero hh
    linarith [(mul_eq_zero.1 h).resolve_left hc.ne']

/-- The value `α - J θ + λ Λ' θ` of the lower bound, with `J θ = θ Λ' θ - Λ θ`, comes close to the
minimum of `(λ / θ) (α + Λ θ)`, at points with `J θ < α`. -/
private theorem exists_lt_of_isMinOn {Λ : ℝ → ℝ} {α lam θ₀ : ℝ} (hα : 0 < α)
    {D : Set ℝ} (hD : IsOpen D) (hsub : Icc 0 lam ⊆ D) (hconv : ConvexOn ℝ D Λ)
    (hd : DifferentiableOn ℝ Λ D) (h0 : Λ 0 = 0) (hθ₀ : θ₀ ∈ Ioc 0 lam)
    (hmin : IsMinOn (fun θ => lam / θ * (α + Λ θ)) (Ioc 0 lam) θ₀) {b : ℝ}
    (hb : b < lam / θ₀ * (α + Λ θ₀)) :
    ∃ θ ∈ Icc 0 lam, θ * deriv Λ θ - Λ θ < α ∧
      b < α - (θ * deriv Λ θ - Λ θ) + lam * deriv Λ θ := by
  have hdc : ContinuousOn (deriv Λ) D := by
    have h : ContinuousOn (fun x => fderiv ℝ Λ x 1) D :=
      (hconv.continuousOn_fderiv hD hd).clm_apply continuousOn_const
    exact h.congr fun x _ => fderiv_apply_one_eq_deriv.symm
  set J : ℝ → ℝ := fun θ => θ * deriv Λ θ - Λ θ with hJ
  have hJc : ContinuousOn J D := (continuousOn_id.mul hdc).sub hd.continuousOn
  have hL (θ : ℝ) (hθ : 0 < θ) (h : J θ = α ∨ θ = lam) :
      α - J θ + lam * deriv Λ θ = lam / θ * (α + Λ θ) := by
    have h1 : α - J θ + lam * deriv Λ θ - lam / θ * (α + Λ θ) = (1 - lam / θ) * (α - J θ) := by
      simp only [hJ]
      field_simp
      ring
    have h2 : (1 - lam / θ) * (α - J θ) = 0 := by
      rcases h with h | h
      · rw [h, sub_self, mul_zero]
      · rw [h, div_self (h ▸ hθ).ne', sub_self, zero_mul]
    linarith
  have hθD := hsub (Ioc_subset_Icc_self hθ₀)
  obtain ⟨hle, heq⟩ := mul_deriv_sub_le_of_isMinOn hθ₀ (hd.differentiableAt (hD.mem_nhds hθD)) hmin
  rcases hle.lt_or_eq with hlt | hJα
  · refine ⟨θ₀, Ioc_subset_Icc_self hθ₀, hlt, ?_⟩
    rwa [hL θ₀ hθ₀.1 (Or.inr (hθ₀.2.eq_or_lt.resolve_right fun h => hlt.ne (heq h)))]
  -- the first point `t` with `J t = α`
  have hsub' : Icc 0 θ₀ ⊆ D := (Icc_subset_Icc_right hθ₀.2).trans hsub
  have hcl : IsClosed (Icc 0 θ₀ ∩ J ⁻¹' Ici α) :=
    (hJc.mono hsub').preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t, ⟨ht, htα⟩, htmin⟩ := (isCompact_Icc.of_isClosed_subset hcl
    inter_subset_left).exists_isLeast ⟨θ₀, right_mem_Icc.2 hθ₀.1.le, hJα.ge⟩
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
    have : α ≤ J t := htα
    rw [← h] at this
    simp only [hJ, h0, zero_mul, sub_zero] at this
    linarith
  have htD : t ∈ D := hsub' ht
  have hlt (k : ℝ) (hk : k ∈ Ioo 0 t) : J k < α :=
    not_le.1 fun h => hk.2.not_ge (htmin ⟨⟨hk.1.le, hk.2.le.trans ht.2⟩, h⟩)
  have hJt : J t = α := le_antisymm (le_of_tendsto ((hJc.continuousAt (hD.mem_nhds htD)).mono_left
    nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsLT ht0) fun k hk => (hlt k hk).le)) htα
  have hLc : Tendsto (fun θ => α - J θ + lam * deriv Λ θ) (𝓝[<] t)
      (𝓝 (α - J t + lam * deriv Λ t)) :=
    (((hJc.continuousAt (hD.mem_nhds htD)).const_sub α).add
      ((hdc.continuousAt (hD.mem_nhds htD)).const_mul lam)).mono_left nhdsWithin_le_nhds
  have htl : t ∈ Ioc 0 lam := ⟨ht0, ht.2.trans hθ₀.2⟩
  obtain ⟨k, hk, hkI⟩ := ((hLc.eventually_const_lt
    (hb.trans_le ((hmin htl).trans_eq (hL t ht0 (Or.inl hJt)).symm))).and
      (Ioo_mem_nhdsLT ht0)).exists
  exact ⟨k, ⟨hkI.1.le, hkI.2.le.trans htl.2⟩, hlt k hkI, hk⟩

/-- **The free entropy of a random energy model with a general large deviation function.** Let the
limit `Λ` of the scaled cumulant generating functions exist and be differentiable on an open convex
set that contains `[0, λ]`, and let `α > 0`. If `θ₀` is a minimum of `(λ / θ) (α + Λ θ)` over
`(0, λ]`, then the free entropy tends to this minimum in probability. -/
theorem tendsto_measureReal_log_sum_exp_of_isMinOn (ha : Tendsto a l atTop) (hα : 0 < α)
    (hκ : Tendsto (fun n => (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) {D : Set ℝ}
    (hD : IsOpen D) (hDc : Convex ℝ D) (hsub : Icc 0 lam ⊆ D)
    (hint : ∀ t ∈ D, ∀ᶠ n in l, Integrable (fun x => exp (a n * t * x)) (ν n))
    (hΛ : ∀ t ∈ D, Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * t)) l (𝓝 (Λ t)))
    (hd : DifferentiableOn ℝ Λ D) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioc 0 lam)
    (hmin : IsMinOn (fun θ => lam / θ * (α + Λ θ)) (Ioc 0 lam) θ₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => ν n).real
      {x | ε ≤ |(a n)⁻¹ * log (∑ i, exp (a n * lam * x i)) - lam / θ₀ * (α + Λ θ₀)|})
        l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hlam : 0 < lam := hθ₀.1.trans_le hθ₀.2
  have hθD := hsub (Ioc_subset_Icc_self hθ₀)
  have h0 : Λ 0 = 0 := by
    refine tendsto_nhds_unique (hΛ 0 (hsub (left_mem_Icc.2 hlam.le))) ?_
    simp [cgf_zero]
  have hconv := convexOn_of_tendsto_inv_mul_cgf ha hDc hint hΛ
  obtain ⟨θ, hθ, hJ, hbθ⟩ := exists_lt_of_isMinOn hα hD hsub hconv hd h0 hθ₀ hmin
    (show lam / θ₀ * (α + Λ θ₀) - ε / 2 < _ by linarith)
  have hθD' := hD.mem_nhds (hsub hθ)
  have hlow := tendsto_measureReal_log_sum_exp_lt ha hκ hlam.le
    (eventually_of_mem hθD' hint) (eventually_of_mem hθD' hΛ)
    (hd.differentiableAt hθD').hasDerivAt hJ hbθ
  have hup := tendsto_measureReal_le_log_sum_exp ha hκ hθ₀.1 hθ₀.2 (hint θ₀ hθD) (hΛ θ₀ hθD)
    (lt_add_of_pos_right _ hε)
  refine tendsto_measureReal_zero_of_subset (tendsto_measureReal_union_zero hlow hup)
    (.of_forall fun n x hx => ?_)
  rcases le_abs.1 (show ε ≤ |_| from hx) with h | h
  · exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
  · exact Or.inl (by simp only [Set.mem_ofPred_eq]; linarith)

/-- **An additional term dominates the exponential sum.** Let `s → m` and `α < θ m - Λ θ` for some
`θ ∈ (0, λ]`. Then the softmax weight of the term `exp (a λ s)` is larger than `1 - exp (-c a)`,
with probability tending to one, for every `c < λ m - (λ / θ) (α + Λ θ)`. -/
theorem tendsto_measureReal_exp_div_add_sum_exp_le (ha : Tendsto a l atTop)
    (hκ : Tendsto (fun n => (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) {θ : ℝ}
    (hθ : θ ∈ Ioc 0 lam) (hint : ∀ᶠ n in l, Integrable (fun x => exp (a n * θ * x)) (ν n))
    (hΛ : Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * θ)) l (𝓝 (Λ θ))) {s : β → ℝ} {m c : ℝ}
    (hs : Tendsto s l (𝓝 m)) (hc : c < lam * m - lam / θ * (α + Λ θ)) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => ν n).real
      {x | exp (a n * lam * s n) / (exp (a n * lam * s n) + ∑ i, exp (a n * lam * x i)) ≤
        1 - exp (-(c * a n))}) l (𝓝 0) := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (show lam / θ * (α + Λ θ) < lam * m - c by linarith)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_measureReal_le_log_sum_exp ha hκ hθ.1 hθ.2 hint hΛ hb1)
  filter_upwards [ha.eventually_gt_atTop 0,
    ((hs.const_mul lam).sub_const c).eventually_const_lt hb2] with n hn hsn
  refine measureReal_mono fun x hx => ?_
  have hx : exp (a n * lam * s n) / (exp (a n * lam * s n) + ∑ i, exp (a n * lam * x i)) ≤
    1 - exp (-(c * a n)) := hx
  have hZ : 0 < ∑ i, exp (a n * lam * x i) := by positivity
  have hE := exp_pos (a n * lam * s n)
  have h1 : exp (-(c * a n)) * exp (a n * lam * s n) ≤ ∑ i, exp (a n * lam * x i) := by
    rw [div_le_iff₀ (by positivity)] at hx
    nlinarith [mul_pos (exp_pos (-(c * a n))) hZ]
  rw [← exp_add, ← le_log_iff_exp_le hZ] at h1
  rw [Set.mem_ofPred_eq, le_inv_mul_iff₀ hn]
  nlinarith [mul_lt_mul_of_pos_left hsn hn]

/-- **An additional term is negligible in the exponential sum.** Under the hypotheses of the limit
theorem let `s → m`. Then the softmax weight of the term `exp (a λ s)` is less than `exp (-c a)`,
with probability tending to one, for every `c` such that `λ m + c < (λ / θ) (α + Λ θ)` for all
`θ ∈ (0, λ]`. -/
theorem tendsto_measureReal_le_exp_div_add_sum_exp (ha : Tendsto a l atTop) (hα : 0 < α)
    (hlam : 0 < lam) (hκ : Tendsto (fun n => (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    {D : Set ℝ} (hD : IsOpen D) (hDc : Convex ℝ D) (hsub : Icc 0 lam ⊆ D)
    (hint : ∀ t ∈ D, ∀ᶠ n in l, Integrable (fun x => exp (a n * t * x)) (ν n))
    (hΛ : ∀ t ∈ D, Tendsto (fun n => (a n)⁻¹ * cgf id (ν n) (a n * t)) l (𝓝 (Λ t)))
    (hd : DifferentiableOn ℝ Λ D) (h0 : Λ 0 = 0) {s : β → ℝ} {m c : ℝ} (hs : Tendsto s l (𝓝 m))
    (hc : ∀ θ ∈ Ioc 0 lam, lam * m + c < lam / θ * (α + Λ θ)) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => ν n).real
      {x | exp (-(c * a n)) ≤ exp (a n * lam * s n) /
        (exp (a n * lam * s n) + ∑ i, exp (a n * lam * x i))}) l (𝓝 0) := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_isMinOn_div_mul_add hα hlam (hd.continuousOn.mono hsub) h0
  obtain ⟨b, hb1, hb2⟩ := exists_between (hc θ₀ hθ₀)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_measureReal_log_sum_exp_of_isMinOn ha hα hκ hD hDc hsub hint hΛ hd hθ₀ hmin
      (sub_pos.2 hb2))
  filter_upwards [ha.eventually_gt_atTop 0,
    ((hs.const_mul lam).add_const c).eventually_lt_const hb1] with n hn hsn
  refine measureReal_mono fun x hx => ?_
  have hx : exp (-(c * a n)) ≤ exp (a n * lam * s n) /
    (exp (a n * lam * s n) + ∑ i, exp (a n * lam * x i)) := hx
  have hZ : 0 < ∑ i, exp (a n * lam * x i) := by positivity
  have h1 := hx.trans (div_le_div_of_nonneg_left (exp_pos _).le hZ
    (le_add_of_nonneg_left (exp_pos (a n * lam * s n)).le))
  rw [le_div_iff₀ hZ, ← exp_log hZ, ← exp_add, exp_le_exp] at h1
  have h2 : (a n)⁻¹ * log (∑ i, exp (a n * lam * x i)) ≤ lam * s n + c := by
    rw [inv_mul_le_iff₀ hn]
    linarith
  rw [Set.mem_ofPred_eq, abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith

end Limit

end ProbabilityTheory
