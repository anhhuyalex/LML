/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SupNormMean
import LeanMachineLearning.ForMathlib.Probability.IidMaximumLargeDeviations
import LeanMachineLearning.ForMathlib.Probability.Moments.CumulantMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Pi

/-!
# The largest of many sums of squares of Gaussian variables

Let `x j i`, `j ∈ κ`, `i ∈ ι`, be independent standard Gaussian variables. Let `V` be the sum over
`i` of `𝔼 max_j (x j i)²`, and let `Σ² = 𝔼 max_j ∑ i, (x j i)²`. These are the strong and the weak
variance of the supremum of the empirical process of `|ι|` standard Gaussian vectors in `ℝ^κ`.

If `(log |κ|) / |ι| → (r - 1 - log r) / 2` with `r ≥ 1`, then `Σ² / |ι| → r`. This gives the limits
of `V / Σ²` in the three regimes in which `(log |κ|) / |ι|` tends to `0`, to a positive number, and
to infinity. Boucheron, Lugosi and Massart claim in the second regime that
`liminf V / (|ι| Σ²) ≥ 2 α / (1 + √(2 α) + 2 α)`, where `α` is the limit of `(log |κ|) / |ι|`. This
is false for `0 < α ≤ 1 / 2`. Their proof gives the bound with `2 √α` in place of `√(2 α)`.

## Main results

* `ProbabilityTheory.tendsto_integral_iSup_sum_sq_gaussian_div`: the limit of `Σ² / |ι|`.
* `ProbabilityTheory.tendsto_strong_div_weak_variance_gaussian_of_tendsto_zero`,
  `ProbabilityTheory.tendsto_strong_div_weak_variance_gaussian`,
  `ProbabilityTheory.tendsto_strong_div_weak_variance_gaussian_of_tendsto_atTop`: the three regimes.
* `ProbabilityTheory.exists_tendsto_strong_div_weak_variance_gaussian_lt`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 11.2.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

private theorem mem_interior_integrableExpSet_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    t ∈ interior (integrableExpSet (fun x ↦ x ^ 2) (gaussianReal 0 1)) := by
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset (Iio_mem_nhds ht) fun s hs ↦ ?_)
  have h := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 s).2
    (by linarith [mem_Iio.1 hs])
  simpa only [one_mul] using h

/-- The cumulant generating function of the square of a standard Gaussian variable. -/
theorem cgf_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    cgf (fun x ↦ x ^ 2) (gaussianReal 0 1) t = -(log (1 - 2 * t) / 2) := by
  have h := TauCeti.Probability.mgf_mul_sq_gaussianReal (t := t) (w := 1) (by linarith)
  simp only [one_mul, mul_one] at h
  rw [cgf, h, log_rpow (by linarith)]
  ring

private theorem deriv_cgf_sq_gaussianReal {t : ℝ} (ht : t < 1 / 2) :
    deriv (cgf (fun x ↦ x ^ 2) (gaussianReal 0 1)) t = (1 - 2 * t)⁻¹ := by
  have h0 : 1 - 2 * t ≠ 0 := by linarith
  have h : HasDerivAt (fun s : ℝ ↦ -(log (1 - 2 * s) / 2)) (1 - 2 * t)⁻¹ t := by
    refine ((((((hasDerivAt_id t).const_mul 2).const_sub 1).log h0).div_const 2).neg).congr_deriv ?_
    simp only [id]
    field
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Iio_mem_nhds ht] with s hs using cgf_sq_gaussianReal hs

private theorem integrable_iSup_sum_sq_gaussian {κ ι : Type*} [Fintype κ] [Fintype ι] :
    Integrable (fun x : κ → ι → ℝ ↦ ⨆ j, ∑ i, x j i ^ 2)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hi (j : κ) : Integrable (fun x : κ → ι → ℝ ↦ ∑ i, x j i ^ 2)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ ↦
      ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).comp
        (measurePreserving_eval (fun _ : κ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) j))
          |>.integrable_comp_of_integrable (memLp_id_gaussianReal 2).integrable_sq
  have h0 (x : κ → ι → ℝ) (j : κ) : 0 ≤ ∑ i, x j i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine integrable_iSup_of_abs_le (fun j ↦ (hi j).aemeasurable)
    (integrable_finsetSum Finset.univ fun j _ ↦ hi j) (ae_of_all _ fun x j ↦ ?_)
  rw [abs_of_nonneg (h0 x j)]
  exact Finset.single_le_sum (f := fun j ↦ ∑ i, x j i ^ 2) (fun j _ ↦ h0 x j) (Finset.mem_univ j)

/-- The maximal inequality for `|κ|` sums of `|ι|` squares, for one exponent `t < 1 / 2`. -/
theorem integral_iSup_sum_sq_gaussian_le {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] {t : ℝ}
    (ht0 : 0 < t) (ht : t < 1 / 2) :
    ∫ x : κ → ι → ℝ, ⨆ j, ∑ i, x j i ^ 2
        ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      (log (Fintype.card κ) + Fintype.card ι * -(log (1 - 2 * t) / 2)) / t := by
  have hev (j : κ) := measurePreserving_eval
    (fun _ : κ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) j
  have hmgf : mgf (fun y : ι → ℝ ↦ ∑ i, y i ^ 2) (Measure.pi fun _ ↦ gaussianReal 0 1) t =
      exp (Fintype.card ι * -(log (1 - 2 * t) / 2)) := by
    rw [TauCeti.mgf_sum_pi (fun _ : ι ↦ fun x : ℝ ↦ x ^ 2), Finset.prod_const, Finset.card_univ]
    rw [exp_natCast_mul, ← cgf_sq_gaussianReal ht, exp_cgf]
    exact interior_subset (mem_interior_integrableExpSet_sq_gaussianReal ht)
  have hint : Integrable (fun y : ι → ℝ ↦ exp (t * ∑ i, y i ^ 2))
      (Measure.pi fun _ ↦ gaussianReal 0 1) := mgf_pos_iff.1 (hmgf ▸ exp_pos _)
  have hint1 : Integrable (fun y : ι → ℝ ↦ ∑ i, y i ^ 2) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)
      |>.integrable_comp_of_integrable (memLp_id_gaussianReal 2).integrable_sq
  have h := integral_sup'_le_of_mgf_le (s := Finset.univ)
    (Z := fun (j : κ) (x : κ → ι → ℝ) ↦ ∑ i, x j i ^ 2) Finset.univ_nonempty ht0
    (fun j _ ↦ (hev j).integrable_comp_of_integrable hint1)
    (fun j _ ↦ (hev j).integrable_comp_of_integrable hint) fun j _ ↦ by
      rw [← hmgf]
      exact (integral_comp_eval (μ := fun _ : κ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1)
        (f := fun y ↦ exp (t * ∑ i, y i ^ 2)) hint.aestronglyMeasurable).le
  simpa only [Finset.sup'_univ_eq_ciSup, Finset.card_univ] using h

/-- The second moment of the largest of finitely many Gaussian variables is positive. -/
private theorem integral_norm_sq_gaussian_pos {κ : Type*} [Fintype κ] [Nonempty κ] :
    0 < ∫ y : κ → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  have hev := measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) j
  have h1 : ∫ y : κ → ℝ, y j ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 1 :=
    (integral_comp_eval (μ := fun _ : κ ↦ gaussianReal 0 1) (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop)).trans integral_sq_gaussianReal_zero_one
  refine one_pos.trans_le (h1.symm.trans_le (integral_mono
    (hev.integrable_comp_of_integrable (memLp_id_gaussianReal 2).integrable_sq)
    (memLp_norm_pi_gaussianReal κ).integrable_sq fun y ↦ ?_))
  exact sq_le_sq.2 ((norm_le_pi_norm y j).trans (le_abs_self _))

variable {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  [∀ n, Fintype (ι n)]

/-- **The largest of many sums of squares of Gaussian variables.** If `|ι| → ∞` and
`(log |κ|) / |ι|` tends to `(r - 1 - log r) / 2` with `r ≥ 1`, then the expected maximum over `κ` of
the sums of `|ι|` squares of independent standard Gaussian variables is asymptotic to `r |ι|`. -/
theorem tendsto_integral_iSup_sum_sq_gaussian_div
    (hι : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) l atTop) {r : ℝ} (hr : 1 ≤ r)
    (hκ : Tendsto (fun n ↦ log (Fintype.card (κ n)) / Fintype.card (ι n)) l
      (𝓝 ((r - 1 - log r) / 2))) :
    Tendsto (fun n ↦ (∫ x : κ n → ι n → ℝ, ⨆ j, ∑ i, x j i ^ 2
      ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) / Fintype.card (ι n)) l (𝓝 r) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have ht : (1 - r⁻¹) / 2 < 1 / 2 := by linarith [inv_pos.2 hr0]
  have h1 : 1 - 2 * ((1 - r⁻¹) / 2) = r⁻¹ := by ring
  have hd : deriv (cgf (fun x ↦ x ^ 2) (gaussianReal 0 1)) ((1 - r⁻¹) / 2) = r := by
    rw [deriv_cgf_sq_gaussianReal ht, h1, inv_inv]
  have h2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
      simpa only [← pow_mul, id_eq] using
        (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_pow
  have h := tendsto_integral_iSup_average (κ := κ) (ι := ι) (f := fun x : ℝ ↦ x ^ 2)
    (by fun_prop) h2 hι (θ := (1 - r⁻¹) / 2) (div_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hr))
      zero_le_two) (mem_interior_integrableExpSet_sq_gaussianReal ht) (by
      have e : (r - 1 - log r) / 2 = (1 - r⁻¹) / 2 * r - -(log r⁻¹ / 2) := by
        rw [log_inv]
        field
      rw [hd, cgf_sq_gaussianReal ht, h1, ← e]
      exact hκ.congr fun n ↦ (inv_mul_eq_div _ _).symm)
  rw [hd] at h
  refine h.congr fun n ↦ ?_
  simp only [← Real.mul_iSup_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [integral_const_mul, inv_mul_eq_div]

/-- The second moment of the largest of `|κ|` Gaussian variables is at most the expected maximum of
`|κ|` sums of squares. -/
private theorem integral_norm_sq_gaussian_le {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] :
    ∫ y : κ → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤
      ∫ x : κ → ι → ℝ, ⨆ j, ∑ i, x j i ^ 2
        ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmp : MeasurePreserving (fun (x : κ → ι → ℝ) j ↦ x j i₀)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i₀
  have hM := (memLp_norm_pi_gaussianReal κ).integrable_sq
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  refine integral_mono (hmp.integrable_comp_of_integrable hM) integrable_iSup_sum_sq_gaussian
    fun x ↦ ?_
  have h0 : 0 ≤ ⨆ j, ∑ i, x j i ^ 2 :=
    Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) h0).1
    ((pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun j ↦ abs_le_sqrt ?_)
  exact (Finset.single_le_sum (f := fun i ↦ x j i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i₀)).trans (le_ciSup (f := fun j ↦ ∑ i, x j i ^ 2) (finite_range _).bddAbove j)

/-- **The strong and the weak variance of Gaussian vectors, first regime.** Here
`(log |κ|) / |ι| → 0`, and `V / Σ²` is asymptotic to `2 log |κ|`. -/
theorem tendsto_strong_div_weak_variance_gaussian_of_tendsto_zero
    (hι : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) l atTop)
    (hκ' : Tendsto (fun n ↦ Fintype.card (κ n)) l atTop)
    (hκ : Tendsto (fun n ↦ log (Fintype.card (κ n)) / Fintype.card (ι n)) l (𝓝 0)) :
    Tendsto (fun n ↦ Fintype.card (ι n) *
      (∫ y : κ n → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
        (∫ x : κ n → ι n → ℝ, ⨆ j, ∑ i, x j i ^ 2
          ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) /
        (2 * log (Fintype.card (κ n)))) l (𝓝 1) := by
  have h := (tendsto_integral_norm_sq_pi_gaussianReal_div hκ').div
    (tendsto_integral_iSup_sum_sq_gaussian_div hι le_rfl (by simpa using hκ)) one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring

omit [∀ n, Nonempty (κ n)] in
/-- If `log |κ| → ∞` then `|κ| → ∞`. -/
private theorem tendsto_card_of_tendsto_log
    (h : Tendsto (fun n ↦ log (Fintype.card (κ n))) l atTop) :
    Tendsto (fun n ↦ Fintype.card (κ n)) l atTop :=
  tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun _ ↦ log_le_self (Nat.cast_nonneg _)) h)

/-- **The strong and the weak variance of Gaussian vectors, second regime.** If `(log |κ|) / |ι|`
tends to `α = (r - 1 - log r) / 2` with `r > 1`, then `V / (|ι| Σ²)` tends to `2 α / r`. -/
theorem tendsto_strong_div_weak_variance_gaussian
    (hι : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) l atTop) {r : ℝ} (hr : 1 < r)
    (hκ : Tendsto (fun n ↦ log (Fintype.card (κ n)) / Fintype.card (ι n)) l
      (𝓝 ((r - 1 - log r) / 2))) :
    Tendsto (fun n ↦ (∫ y : κ n → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
      ∫ x : κ n → ι n → ℝ, ⨆ j, ∑ i, x j i ^ 2
        ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) l
      (𝓝 ((r - 1 - log r) / r)) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hα : 0 < (r - 1 - log r) / 2 :=
    half_pos (sub_pos.2 (log_lt_sub_one_of_pos hr0 hr.ne'))
  have hlog := hι.num hα hκ
  have h := ((tendsto_integral_norm_sq_pi_gaussianReal_div (tendsto_card_of_tendsto_log hlog)).mul
    (hκ.const_mul 2)).div (tendsto_integral_iSup_sum_sq_gaussian_div hι hr.le hκ) hr0.ne'
  rw [one_mul, mul_div_cancel₀ _ two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [hι.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n h1 h2
  simp only [Pi.div_apply]
  field_simp

/-- **The strong and the weak variance of Gaussian vectors, third regime.** If
`(log |κ|) / |ι| → ∞`, then `V / (|ι| Σ²)` tends to `1`, the largest possible value. The number
`|ι|` of vectors need not tend to infinity. -/
theorem tendsto_strong_div_weak_variance_gaussian_of_tendsto_atTop
    (hκ : Tendsto (fun n ↦ log (Fintype.card (κ n)) / Fintype.card (ι n)) l atTop) :
    Tendsto (fun n ↦ (∫ y : κ n → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
      ∫ x : κ n → ι n → ℝ, ⨆ j, ∑ i, x j i ^ 2
        ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) l (𝓝 1) := by
  have hpos : ∀ᶠ n in l, 0 < log (Fintype.card (κ n)) ∧ 0 < Fintype.card (ι n) := by
    filter_upwards [hκ.eventually_gt_atTop 0] with n hn
    rcases div_pos_iff.1 hn with h | h
    · exact ⟨h.1, Nat.cast_pos.1 h.2⟩
    · exact absurd h.2 (Nat.cast_nonneg _).not_gt
  have hlog : Tendsto (fun n ↦ log (Fintype.card (κ n))) l atTop := by
    refine tendsto_atTop_mono' l (hpos.mono fun n hn ↦ ?_) hκ
    exact div_le_self hn.1.le (Nat.one_le_cast.2 hn.2)
  have hM := tendsto_integral_norm_sq_pi_gaussianReal_div (tendsto_card_of_tendsto_log hlog)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hb one_pos)
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
    set c := -(log (1 - 2 * (s / 2)) / 2)
    have h1 := (hM.mul_const s).div (((hκ.inv_tendsto_atTop).mul_const c).const_add 1)
      (by rw [zero_mul, add_zero]; exact one_ne_zero)
    rw [zero_mul, add_zero, div_one, one_mul] at h1
    filter_upwards [h1.eventually_const_lt ((le_max_left _ _).trans_lt hs), hpos] with n hn hp
    have : Nonempty (ι n) := Fintype.card_pos_iff.1 hp.2
    have hM0 : 0 < ∫ y : κ n → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
      integral_norm_sq_gaussian_pos
    have hS := hM0.trans_le (integral_norm_sq_gaussian_le (κ := κ n) (ι := ι n))
    have hle := integral_iSup_sum_sq_gaussian_le (κ := κ n) (ι := ι n) (half_pos hs0)
      (by linarith)
    change _ ≤ (_ + _ * c) / _ at hle
    refine hn.trans_le ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hM0.le hS hle)
    have hι0 : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.2 hp.2
    have hL := hp.1.ne'
    simp only [Pi.div_apply, Pi.inv_apply]
    field_simp
  · filter_upwards [hpos] with n hp
    have : Nonempty (ι n) := Fintype.card_pos_iff.1 hp.2
    exact (div_le_one_of_le₀ integral_norm_sq_gaussian_le (integral_nonneg fun x ↦
      Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).trans_lt hb

/-- If `r - 1 - log r = s²` with `0 < s ≤ 1` and `r ≥ 1`, then `r > 1 + s + s²`. -/
private theorem one_add_add_sq_lt {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs1 : s ≤ 1)
    (h : r - 1 - log r = s ^ 2) : 1 + s + s ^ 2 < r := by
  by_contra! hle
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : log (1 + s + s ^ 2) - log r ≤ (1 + s + s ^ 2) - r := by
    rw [← log_div (by positivity) hr0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hr0.ne', div_le_iff₀ hr0]
    exact le_mul_of_one_le_right (sub_nonneg.2 hle) hr
  have h2 : exp s < 1 + s + s ^ 2 := by
    have h := exp_bound' hs.le hs1 (n := 2) two_pos
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [pow_pos hs 2]
  have h3 := (lt_log_iff_exp_lt (by positivity)).2 h2
  linarith

/-- For every `α ≥ 0` there are `k n` with `(log (k n + 1)) / n → α`. -/
private theorem tendsto_log_floor_exp_div {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ log (Fintype.card (Fin (⌊exp (α * n)⌋₊ + 1))) /
      Fintype.card (Fin n)) atTop (𝓝 α) := by
  have h2 : Tendsto (fun n : ℕ ↦ α + log 2 / n) atTop (𝓝 α) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (log 2)).const_add α
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn <;>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn <;>
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  · rw [le_div_iff₀ hn']
    exact (le_log_iff_exp_le (by positivity)).2 (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    refine (log_le_iff_le_exp (by positivity)).2 ?_
    rw [exp_add, exp_log two_pos]
    linarith [Nat.floor_le (exp_pos (α * n)).le, one_le_exp (mul_nonneg hα hn'.le)]

/-- **Counterexample to the second regime in the book.** For `α = (r - 1 - log r) / 2` with `r > 1`
and `α ≤ 1 / 2` there are dimensions `d n` with `(log (d n)) / n → α` such that `V / (n Σ²)` for
`n` standard Gaussian vectors in dimension `d n` has a limit less than
`2 α / (1 + √(2 α) + 2 α)`. Boucheron, Lugosi and Massart claim that the lower limit is at least
this number. -/
theorem exists_tendsto_strong_div_weak_variance_gaussian_lt {r : ℝ} (hr : 1 < r)
    (hr1 : r - 1 - log r ≤ 1) : ∃ (d : ℕ → ℕ) (L : ℝ),
      Tendsto (fun n ↦ log (d n) / n) atTop (𝓝 ((r - 1 - log r) / 2)) ∧
      Tendsto (fun n ↦ (∫ y : Fin (d n) → ℝ, ‖y‖ ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
        ∫ x : Fin (d n) → Fin n → ℝ, ⨆ j, ∑ i, x j i ^ 2
          ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)) atTop (𝓝 L) ∧
      L < (r - 1 - log r) / (1 + √(r - 1 - log r) + (r - 1 - log r)) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hα : 0 < r - 1 - log r := sub_pos.2 (log_lt_sub_one_of_pos hr0 hr.ne')
  have h := tendsto_log_floor_exp_div (half_pos hα).le
  refine ⟨fun n ↦ ⌊exp ((r - 1 - log r) / 2 * n)⌋₊ + 1, (r - 1 - log r) / r,
    by simpa only [Fintype.card_fin] using h, ?_, ?_⟩
  · exact tendsto_strong_div_weak_variance_gaussian (ι := fun n ↦ Fin n)
      (by simpa only [Fintype.card_fin] using tendsto_natCast_atTop_atTop) hr h
  · refine div_lt_div_of_pos_left hα (by positivity) ?_
    have h1 := one_add_add_sq_lt hr.le (sqrt_pos.2 hα) (sqrt_le_one.2 hr1) (sq_sqrt hα.le).symm
    rwa [sq_sqrt hα.le] at h1

end ProbabilityTheory
