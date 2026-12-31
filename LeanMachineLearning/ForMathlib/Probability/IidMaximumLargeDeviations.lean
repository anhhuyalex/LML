/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.GartnerEllis
import LeanMachineLearning.ForMathlib.Probability.Moments.CumulantMaximum
import LeanMachineLearning.ForMathlib.Probability.PiHitting
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Moments.Pi

/-!
# The largest of exponentially many independent variables

Let `x i`, `i ∈ κ`, be independent with the law `ν` on `ℝ`. Both `κ` and `ν` depend on a parameter
`n`. There is a speed `a → ∞` such that `log |κ| / a → α` and `a⁻¹ log ∫ exp (a t x) dν → Λ t`. An
example is the average of `n` independent copies of one variable, with `a = n`. This file finds the
limit of the expected maximum of the `x i`. It is the number `m` at which the rate function, the
Legendre transform of `Λ`, reaches the value `α`.

The upper bound is `𝔼 max x i ≤ (log |κ| + log ∫ exp (a θ x) dν) / (a θ)` for one `θ`. For the lower
bound, the Gärtner–Ellis theorem gives a lower bound for the probability that `x i` is near `Λ' θ`.
If the rate `θ Λ' θ - Λ θ` is less than `α`, then the expected number of such `i` tends to infinity.

The free entropy of the same model is in
`LeanMachineLearning.ForMathlib.Probability.IidLogSumExpLargeDeviations`.

## Main results

* `ProbabilityTheory.eventually_integral_iSup_pi_lt`: the upper bound for one `θ`.
* `ProbabilityTheory.eventually_lt_integral_iSup_pi`: the lower bound for one `θ`.
* `ProbabilityTheory.tendsto_integral_iSup_average`: for averages of `n` independent copies of a
  variable with the cumulant generating function `Λ`, and `(log |κ|) / n → θ Λ' θ - Λ θ`, the limit
  is `Λ' θ`.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Theorem 2.3.6.
-/

public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace ProbabilityTheory

/-- The maximum of finitely many independent copies of an integrable variable is integrable. -/
private theorem integrable_iSup_pi {κ : Type*} [Fintype κ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h1 : Integrable id ν) :
    Integrable (fun y : κ → ℝ ↦ ⨆ i, y i) (Measure.pi fun _ : κ ↦ ν) :=
  integrable_iSup_of_abs_le (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((measurePreserving_eval (fun _ : κ ↦ ν) i).integrable_comp_of_integrable h1).abs)
    (ae_of_all _ fun y i ↦ Finset.single_le_sum (f := fun i ↦ |y i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- The expected maximum is at least the mean. -/
theorem integral_id_le_integral_iSup_pi {κ : Type*} [Fintype κ] [Nonempty κ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h1 : Integrable id ν) :
    ∫ x, x ∂ν ≤ ∫ y : κ → ℝ, ⨆ i, y i ∂(Measure.pi fun _ ↦ ν) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hev := measurePreserving_eval (fun _ : κ ↦ ν) i₀
  have e : ∫ y : κ → ℝ, y i₀ ∂(Measure.pi fun _ ↦ ν) = ∫ x, x ∂ν :=
    integral_comp_eval (μ := fun _ : κ ↦ ν) (f := id) h1.aestronglyMeasurable
  rw [← e]
  exact integral_mono (hev.integrable_comp_of_integrable h1) (integrable_iSup_pi h1)
    fun y ↦ le_ciSup (finite_range y).bddAbove i₀

/-- **The expected maximum is at least `c`, up to the probability that all variables are at most
`c`.** The remainder uses only the second moment of one variable. -/
theorem sub_le_integral_iSup_pi {κ : Type*} [Fintype κ] [Nonempty κ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν) {C : ℝ} (hC : ∫ x, x ^ 2 ∂ν ≤ C) (c : ℝ) {η : ℝ}
    (hη : 0 < η) :
    c - η * (2 * c ^ 2 + 2 * C) - (4 * η)⁻¹ *
        (Measure.pi fun _ : κ ↦ ν).real {y | ∀ i, y i ∉ Ioi c} ≤
      ∫ y : κ → ℝ, ⨆ i, y i ∂(Measure.pi fun _ ↦ ν) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hev (i : κ) := measurePreserving_eval (fun _ : κ ↦ ν) i
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν := h2.integrable_sq
  have hS : MeasurableSet {y : κ → ℝ | ∀ i, y i ∉ Ioi c} := by
    simp only [mem_Ioi, not_lt, ofPred_forall]
    exact .iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const
  set S := {y : κ → ℝ | ∀ i, y i ∉ Ioi c}
  have hind : Integrable (S.indicator (1 : (κ → ℝ) → ℝ)) (Measure.pi fun _ : κ ↦ ν) :=
    (integrable_const 1).indicator hS
  have hsup := integrable_iSup_pi (κ := κ) (h2.integrable one_le_two)
  have hpt (y : κ → ℝ) : c - η * (2 * c ^ 2 + 2 * y i₀ ^ 2) - (4 * η)⁻¹ * S.indicator 1 y ≤
      ⨆ i, y i := by
    have hle (i : κ) : y i ≤ ⨆ i, y i := le_ciSup (finite_range y).bddAbove i
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
      refine le_trans ?_ (hle i₀)
      have h1 : 4 * η * (4 * η)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have h2 : 0 ≤ η * (c - y i₀ - 2 * (4 * η)⁻¹) ^ 2 := by positivity
      have h3 : 0 ≤ η * (c + y i₀) ^ 2 := by positivity
      linear_combination h2 + h3 - (c - y i₀ - (4 * η)⁻¹) * h1
    · obtain ⟨i, hi⟩ : ∃ i, c < y i := by simpa [S] using hy
      rw [indicator_of_notMem hy, mul_zero, sub_zero]
      exact (sub_le_self _ (by positivity)).trans (hi.le.trans (hle i))
  have hq : Integrable (fun x : ℝ ↦ 2 * c ^ 2 + 2 * x ^ 2) ν :=
    (integrable_const _).add (hsq.const_mul 2)
  have hg : Integrable (fun x : ℝ ↦ c - η * (2 * c ^ 2 + 2 * x ^ 2)) ν :=
    (integrable_const c).sub (hq.const_mul η)
  have hgν : ∫ x, (c - η * (2 * c ^ 2 + 2 * x ^ 2)) ∂ν =
      c - η * (2 * c ^ 2 + 2 * ∫ x, x ^ 2 ∂ν) := by
    rw [integral_sub (integrable_const c) (hq.const_mul η), integral_const_mul]
    rw [integral_add (integrable_const _) (hsq.const_mul 2)]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  have h := integral_mono (((hev i₀).integrable_comp_of_integrable hg).sub
    (hind.const_mul (4 * η)⁻¹)) hsup hpt
  rw [integral_sub' ((hev i₀).integrable_comp_of_integrable hg) (hind.const_mul _)] at h
  rw [integral_const_mul, integral_indicator_one hS] at h
  have e : ∫ y, ((fun x : ℝ ↦ c - η * (2 * c ^ 2 + 2 * x ^ 2)) ∘ Function.eval i₀) y
      ∂(Measure.pi fun _ : κ ↦ ν) = c - η * (2 * c ^ 2 + 2 * ∫ x, x ^ 2 ∂ν) := by
    rw [← hgν]
    exact integral_comp_eval (μ := fun _ : κ ↦ ν) hg.aestronglyMeasurable
  rw [e] at h
  refine le_trans ?_ h
  gcongr

variable {β : Type*} {l : Filter β} {κ : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {ν : β → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {a : β → ℝ} {α : ℝ} {Λ : ℝ → ℝ}

/-- **The upper bound for the expected maximum**: for every `θ > 0` it is asymptotically at most
`(α + Λ θ) / θ`. -/
theorem eventually_integral_iSup_pi_lt (ha : ∀ᶠ n in l, 0 < a n)
    (hκ : Tendsto (fun n ↦ (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) {θ : ℝ} (hθ : 0 < θ)
    (h1 : ∀ᶠ n in l, Integrable id (ν n))
    (hint : ∀ᶠ n in l, Integrable (fun x ↦ exp (a n * θ * x)) (ν n))
    (hΛ : Tendsto (fun n ↦ (a n)⁻¹ * cgf id (ν n) (a n * θ)) l (𝓝 (Λ θ))) {b : ℝ}
    (hb : (α + Λ θ) / θ < b) :
    ∀ᶠ n in l, ∫ x : κ n → ℝ, ⨆ i, x i ∂(Measure.pi fun _ ↦ ν n) < b := by
  filter_upwards [((hκ.add hΛ).div_const θ).eventually_lt_const hb, ha, h1, hint] with n hn ha h1 hi
  refine lt_of_le_of_lt ?_ hn
  have hev (i : κ n) := measurePreserving_eval (fun _ : κ n ↦ ν n) i
  have h := integral_sup'_le_of_mgf_le (μ := Measure.pi fun _ : κ n ↦ ν n)
    (Z := fun i (x : κ n → ℝ) ↦ x i) Finset.univ_nonempty (mul_pos ha hθ)
    (ψ := cgf id (ν n) (a n * θ)) (fun i _ ↦ (hev i).integrable_comp_of_integrable h1)
    (fun i _ ↦ (hev i).integrable_comp_of_integrable hi) fun i _ ↦ by
      refine le_of_eq (Eq.trans ?_ (exp_cgf (X := id) hi).symm)
      exact integral_comp_eval (μ := fun _ : κ n ↦ ν n) (i := i)
        (f := fun x ↦ exp (a n * θ * x)) hi.aestronglyMeasurable
  simp only [Finset.sup'_univ_eq_ciSup, Finset.card_univ] at h
  refine h.trans_eq ?_
  field_simp

/-- **The lower bound for the expected maximum**: if `Λ' θ = x` and the rate `θ x - Λ θ` is less
than `α`, then the expected maximum is asymptotically at least `x`. The second moments of the laws
must be bounded. -/
theorem eventually_lt_integral_iSup_pi (ha : Tendsto a l atTop)
    (hκ : Tendsto (fun n ↦ (a n)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α)) {C : ℝ}
    (h2 : ∀ᶠ n in l, MemLp id 2 (ν n) ∧ ∫ x, x ^ 2 ∂ν n ≤ C) {θ x : ℝ}
    (hint : ∀ᶠ t in 𝓝 θ, ∀ᶠ n in l, Integrable (fun x ↦ exp (a n * t * x)) (ν n))
    (hΛ : ∀ᶠ t in 𝓝 θ, Tendsto (fun n ↦ (a n)⁻¹ * cgf id (ν n) (a n * t)) l (𝓝 (Λ t)))
    (hd : HasDerivAt Λ x θ) (hx : θ * x - Λ θ < α) {b : ℝ} (hb : b < x) :
    ∀ᶠ n in l, b < ∫ y : κ n → ℝ, ⨆ i, y i ∂(Measure.pi fun _ ↦ ν n) := by
  obtain ⟨c, hbc, hcx⟩ := exists_between hb
  obtain ⟨r, hr, hrα⟩ := exists_between hx
  have hlow := eventually_exp_le_measure_isOpen_of_hasDerivAt_cgf ha
    (Eventually.of_forall fun _ ↦ inferInstance) hint hΛ hd isOpen_Ioi (mem_Ioi.2 hcx) hr
  have hhits : Tendsto (fun n ↦ ∑ _i : κ n, (ν n).real (Ioi c)) l atTop := by
    have h1 := tendsto_exp_atTop.comp (ha.atTop_mul_pos (sub_pos.2 hrα) (hκ.sub_const r))
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hlow, ha.eventually_gt_atTop 0] with n hn hn0
    have h3 : exp (-(a n * r)) ≤ (ν n).real (Ioi c) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn
    have hcard : (0 : ℝ) < Fintype.card (κ n) := Nat.cast_pos.2 Fintype.card_pos
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hcard.le)
    rw [mul_sub, mul_inv_cancel_left₀ hn0.ne', sub_eq_add_neg, exp_add, exp_log hcard]
  have hmiss := tendsto_measureReal_pi_forall_notMem (μ := fun n (_ : κ n) ↦ ν n)
    (A := fun _ _ ↦ Ioi c) (fun _ _ ↦ measurableSet_Ioi) hhits
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, η * (2 * c ^ 2 + 2 * |C|) < (c - b) / 2 := by
    refine ⟨(c - b) / 2 / (2 * c ^ 2 + 2 * |C| + 1), by have := sub_pos.2 hbc; positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (half_pos (sub_pos.2 hbc))
  have hsmall : ∀ᶠ n in l, (4 * η)⁻¹ * (Measure.pi fun _ : κ n ↦ ν n).real
      {y | ∀ i, y i ∉ Ioi c} < (c - b) / 2 := by
    have h := hmiss.const_mul (4 * η)⁻¹
    rw [mul_zero] at h
    exact h.eventually_lt_const (half_pos (sub_pos.2 hbc))
  filter_upwards [h2, hsmall] with n hn hs
  linarith [sub_le_integral_iSup_pi (κ := κ n) hn.1 (hn.2.trans (le_abs_self C)) c hη]

section Average

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}

omit [IsProbabilityMeasure ρ] in
private theorem measurable_average {ι : Type*} [Fintype ι] (hf : Measurable f) :
    Measurable fun x : ι → Ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i) :=
  (Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)).const_mul _

/-- The exponential moments of the average of `f` over independent samples. -/
private theorem integrable_and_cgf_id_map_average {ι : Type*} [Fintype ι] [Nonempty ι]
    (hf : Measurable f) {t : ℝ} (ht : Integrable (fun ω ↦ exp (t * f ω)) ρ) :
    Integrable (fun y ↦ exp (Fintype.card ι * t * y))
        ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) ∧
      (Fintype.card ι : ℝ)⁻¹ * cgf id ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) (Fintype.card ι * t) = cgf f ρ t := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : mgf id ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i))
      (Fintype.card ι * t) = mgf f ρ t ^ Fintype.card ι := by
    have h := TauCeti.mgf_sum_pi (μ := fun _ : ι ↦ ρ) (fun _ ↦ f) t
    rw [Finset.prod_const, Finset.card_univ] at h
    rw [← h, mgf_id_map (measurable_average hf).aemeasurable]
    simp only [mgf, mul_assoc, mul_left_comm t, mul_inv_cancel_left₀ h0]
  have : IsProbabilityMeasure ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_average hf).aemeasurable).2 inferInstance
  refine ⟨mgf_pos_iff.1 (h1 ▸ pow_pos (mgf_pos ht) _), ?_⟩
  rw [cgf, h1, log_pow, inv_mul_cancel_left₀ h0]
  rfl

/-- The expected maximum of independent averages, in terms of the law of one average. -/
private theorem integral_iSup_average_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (hf : Measurable f) :
    ∫ x : κ → ι → Ω, ⨆ j, (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x j i)
        ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ ρ) =
      ∫ y : κ → ℝ, ⨆ j, y j ∂(Measure.pi fun _ ↦
        (Measure.pi fun _ : ι ↦ ρ).map fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) := by
  have hm := measurable_average (ι := ι) hf
  have : IsProbabilityMeasure ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hmp := measurePreserving_pi (fun _ : κ ↦ Measure.pi fun _ : ι ↦ ρ) _
    fun _ ↦ hm.measurePreserving _
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (Measurable.iSup fun j ↦ measurable_pi_apply j).aestronglyMeasurable]

/-- The mean of an average. -/
private theorem integral_id_map_average {ι : Type*} [Fintype ι] [Nonempty ι] (hf : Measurable f)
    (h1 : Integrable f ρ) :
    ∫ y, y ∂((Measure.pi fun _ : ι ↦ ρ).map fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) =
      ∫ ω, f ω ∂ρ := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hi (i : ι) : Integrable (fun x : ι → Ω ↦ f (x i)) (Measure.pi fun _ : ι ↦ ρ) :=
    (measurePreserving_eval (fun _ : ι ↦ ρ) i).integrable_comp_of_integrable h1
  rw [integral_map (measurable_average hf).aemeasurable (by fun_prop), integral_const_mul]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  have he (i : ι) : ∫ x : ι → Ω, f (x i) ∂(Measure.pi fun _ : ι ↦ ρ) = ∫ ω, f ω ∂ρ :=
    integral_comp_eval (μ := fun _ : ι ↦ ρ) hf.aestronglyMeasurable
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ h0 _

/-- The second moment of an average is at most the second moment of one term. -/
private theorem memLp_and_integral_sq_map_average_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (hf : Measurable f) (h2 : MemLp f 2 ρ) :
    MemLp id 2 ((Measure.pi fun _ : ι ↦ ρ).map fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) ∧
      ∫ y, y ^ 2 ∂((Measure.pi fun _ : ι ↦ ρ).map fun x ↦
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) ≤ ∫ ω, f ω ^ 2 ∂ρ := by
  have h0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hm := measurable_average (ι := ι) hf
  have hev (i : ι) := measurePreserving_eval (fun _ : ι ↦ ρ) i
  have hL : MemLp (fun x : ι → Ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) 2
      (Measure.pi fun _ : ι ↦ ρ) :=
    (memLp_finsetSum _ fun i _ ↦ h2.comp_measurePreserving (hev i)).const_mul _
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).2 hL, ?_⟩
  rw [integral_map hm.aemeasurable (by fun_prop)]
  have hi (i : ι) : Integrable (fun x : ι → Ω ↦ f (x i) ^ 2) (Measure.pi fun _ : ι ↦ ρ) :=
    (hev i).integrable_comp_of_integrable h2.integrable_sq
  have hpt (x : ι → Ω) : ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i)) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ f (x i))
    rw [Finset.card_univ] at h
    rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity), sq (Fintype.card ι : ℝ), mul_assoc]
    rwa [mul_inv_cancel_left₀ h0.ne']
  refine (integral_mono hL.integrable_sq
    ((integrable_finsetSum _ fun i _ ↦ hi i).const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
  have he (i : ι) : ∫ x : ι → Ω, f (x i) ^ 2 ∂(Measure.pi fun _ : ι ↦ ρ) = ∫ ω, f ω ^ 2 ∂ρ :=
    integral_comp_eval (μ := fun _ : ι ↦ ρ) (f := fun ω ↦ f ω ^ 2) (by fun_prop)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ h0.ne' _

omit [IsProbabilityMeasure ρ] in
/-- For a variable that is not constant, the rate `t Λ' t - Λ t` is strictly increasing at `θ > 0`,
where `Λ` is the cumulant generating function. -/
private theorem eventually_mul_deriv_cgf_sub_lt {θ : ℝ} (hθ : 0 < θ)
    (hint : θ ∈ interior (integrableExpSet f ρ))
    (hv : Var[f; ρ.tilted fun ω ↦ θ * f ω] ≠ 0) :
    ∀ᶠ t in 𝓝[<] θ, t * deriv (cgf f ρ) t - cgf f ρ t <
      θ * deriv (cgf f ρ) θ - cgf f ρ θ := by
  have han := analyticAt_cgf hint
  have hd : HasDerivAt (fun t ↦ t * deriv (cgf f ρ) t - cgf f ρ t)
      (θ * Var[f; ρ.tilted fun ω ↦ θ * f ω]) θ := by
    have h := ((hasDerivAt_id θ).mul han.deriv.differentiableAt.hasDerivAt).sub
      han.differentiableAt.hasDerivAt
    refine h.congr_deriv ?_
    rw [variance_tilted_mul hint, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt
    (mul_pos hθ ((variance_nonneg _ _).lt_of_ne' hv))
  filter_upwards [hs.filter_mono (nhdsWithin_mono _ fun t ht ↦ ne_of_lt (mem_Iio.1 ht)),
    self_mem_nhdsWithin] with t ht htθ
  rw [slope_def_field, div_pos_iff] at ht
  rcases ht with h | h
  · exact absurd h.2 (sub_neg.2 htθ).not_gt
  · exact sub_neg.1 h.1

/-- If `f` is constant almost everywhere for a tilted measure, then the derivative of its cumulant
generating function is the mean of `f`. -/
private theorem deriv_cgf_eq_integral_of_variance_tilted_eq_zero {θ : ℝ}
    (hint : θ ∈ interior (integrableExpSet f ρ))
    (hv : Var[f; ρ.tilted fun ω ↦ θ * f ω] = 0) : deriv (cgf f ρ) θ = ∫ ω, f ω ∂ρ := by
  have h2 : MemLp f 2 (ρ.tilted fun ω ↦ θ * f ω) := memLp_tilted_mul hint 2
  have hρ := absolutelyContinuous_tilted (μ := ρ) (interior_subset hint)
  have hc := hρ.ae_eq (ae_eq_integral_of_variance_eq_zero h2 hv)
  set c := ∫ ω, f ω ∂(ρ.tilted fun ω ↦ θ * f ω)
  have h : cgf f ρ = fun t ↦ t * c := by
    ext t
    rw [cgf, mgf_congr hc]
    exact cgf_const c
  rw [h, integral_congr_ae hc]
  simp

/-- For every `b > Λ' θ`, some exponent `t > 0` gives an upper bound less than `b`. -/
private theorem exists_pos_rate_add_cgf_div_lt {θ b : ℝ} (hθ : 0 ≤ θ)
    (hint : θ ∈ interior (integrableExpSet f ρ)) (hb : deriv (cgf f ρ) θ < b) :
    ∃ t > 0, t ∈ interior (integrableExpSet f ρ) ∧
      (θ * deriv (cgf f ρ) θ - cgf f ρ θ + cgf f ρ t) / t < b := by
  rcases hθ.eq_or_lt with rfl | hθ0
  · have hs := ((hasDerivAt_iff_tendsto_slope.1
      (analyticAt_cgf hint).differentiableAt.hasDerivAt).eventually_lt_const hb).filter_mono
        (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (mem_Ioi.1 ht))
    obtain ⟨t, ⟨hts, ht0⟩, ht⟩ := ((hs.and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (isOpen_interior.mem_nhds hint))).exists
    refine ⟨t, ht0, ht, ?_⟩
    rw [slope_def_field, cgf_zero, sub_zero, sub_zero] at hts
    rwa [zero_mul, cgf_zero, sub_zero, zero_add]
  · exact ⟨θ, hθ0, hint, by rwa [sub_add_cancel, mul_div_cancel_left₀ _ hθ0.ne']⟩

variable {ι : β → Type*} [∀ n, Fintype (ι n)]

/-- **The largest of exponentially many independent averages.** Let `Λ` be the cumulant generating
function of `f` and let `θ ≥ 0` be in the interior of its domain. For each `j` in a finite set `κ`
take the average of `f` over `|ι|` independent samples. If `|ι| → ∞` and `log |κ| / |ι|` tends to
the rate `θ Λ' θ - Λ θ`, then the expected maximum of the averages tends to `Λ' θ`. -/
theorem tendsto_integral_iSup_average (hf : Measurable f) (h2 : MemLp f 2 ρ)
    (hι : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) l atTop) {θ : ℝ} (hθ : 0 ≤ θ)
    (hint : θ ∈ interior (integrableExpSet f ρ))
    (hκ : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l
      (𝓝 (θ * deriv (cgf f ρ) θ - cgf f ρ θ))) :
    Tendsto (fun n ↦ ∫ x : κ n → ι n → Ω, ⨆ j, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (x j i)
      ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ ρ)) l (𝓝 (deriv (cgf f ρ) θ)) := by
  have hpos : ∀ᶠ n in l, Nonempty (ι n) := (hι.eventually_gt_atTop 0).mono fun n hn ↦
    Fintype.card_pos_iff.1 (Nat.cast_pos.1 hn)
  simp only [integral_iSup_average_eq hf]
  set ν : β → Measure ℝ := fun n ↦ (Measure.pi fun _ : ι n ↦ ρ).map fun x ↦
    (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (x i)
  have hνp (n : β) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_average hf).aemeasurable).2 inferInstance
  have hdom : ∀ᶠ t in 𝓝 θ, t ∈ interior (integrableExpSet f ρ) :=
    isOpen_interior.mem_nhds hint
  have hcgf {t : ℝ} (ht : t ∈ interior (integrableExpSet f ρ)) :
      ∀ᶠ n in l, Integrable (fun x ↦ exp (Fintype.card (ι n) * t * x)) (ν n) ∧
        (Fintype.card (ι n) : ℝ)⁻¹ * cgf id (ν n) (Fintype.card (ι n) * t) = cgf f ρ t :=
    hpos.mono fun n hn ↦ integrable_and_cgf_id_map_average hf (interior_subset ht)
  have hint' : ∀ᶠ t in 𝓝 θ, ∀ᶠ n in l,
      Integrable (fun x ↦ exp (Fintype.card (ι n) * t * x)) (ν n) :=
    hdom.mono fun t ht ↦ (hcgf ht).mono fun _ h ↦ h.1
  have hΛ : ∀ᶠ t in 𝓝 θ, Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)⁻¹ *
      cgf id (ν n) (Fintype.card (ι n) * t)) l (𝓝 (cgf f ρ t)) :=
    hdom.mono fun t ht ↦ tendsto_const_nhds.congr' ((hcgf ht).mono fun _ h ↦ h.2.symm)
  have h2' : ∀ᶠ n in l, MemLp id 2 (ν n) ∧ ∫ x, x ^ 2 ∂ν n ≤ ∫ ω, f ω ^ 2 ∂ρ :=
    hpos.mono fun n hn ↦ memLp_and_integral_sq_map_average_le hf h2
  have hmean : ∀ᶠ n in l, ∫ x, x ∂ν n = ∫ ω, f ω ∂ρ := by
    filter_upwards [hpos] with n hn
    exact integral_id_map_average hf (h2.integrable one_le_two)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases hdeg : deriv (cgf f ρ) θ = ∫ ω, f ω ∂ρ
    · filter_upwards [hmean, h2'] with n hn hn2
      exact (hb.trans_eq (hdeg.trans hn.symm)).trans_le
        (integral_id_le_integral_iSup_pi (hn2.1.integrable one_le_two))
    have hθ0 : 0 < θ := hθ.lt_of_ne fun h ↦ hdeg (by
      rw [← h] at hint ⊢
      rw [deriv_cgf_zero hint, probReal_univ, div_one])
    have hrate := eventually_mul_deriv_cgf_sub_lt hθ0 hint fun hv ↦
      hdeg (deriv_cgf_eq_integral_of_variance_tilted_eq_zero hint hv)
    have hcont := ((analyticAt_cgf hint).deriv.continuousAt.eventually_const_lt hb).filter_mono
      (nhdsWithin_le_nhds (s := Iio θ))
    obtain ⟨t, ⟨ht, htb⟩, htd, hi, hl⟩ := ((hrate.and hcont).and ((hdom.and
      (hint'.eventually_nhds.and hΛ.eventually_nhds)).filter_mono nhdsWithin_le_nhds)).exists
    exact eventually_lt_integral_iSup_pi hι hκ h2' hi hl
      (analyticAt_cgf htd).differentiableAt.hasDerivAt ht htb
  · obtain ⟨t, ht0, ht, htb⟩ := exists_pos_rate_add_cgf_div_lt hθ hint hb
    exact eventually_integral_iSup_pi_lt (hι.eventually_gt_atTop 0) hκ ht0
      (h2'.mono fun n hn ↦ hn.1.integrable one_le_two) ((hcgf ht).mono fun _ h ↦ h.1)
      (tendsto_const_nhds.congr' ((hcgf ht).mono fun _ h ↦ h.2.symm)) htb

end Average

end ProbabilityTheory
