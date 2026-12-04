/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The zero-temperature limit of a Boltzmann measure

For a cost function `E : X → ℝ` on a measure space `(X, μ)`, the Boltzmann measure at inverse
temperature `β` is `μ.tilted (fun x => -(β * E x))`, with density `exp (-β E) / Z β` and partition
function `Z β = ∫ exp (-β E) ∂μ`. The mean energy is `⟨E⟩ β = (∫ E exp (-β E)) / Z β`
(`integral_tilted`), and `⟨E⟩ β = -(d/dβ) log Z β`. Minimization is recovered in the limit
`β → ∞`: the mean energy tends to the essential infimum `e₀` of `E`
(`tendsto_integral_tilted_neg_mul_atTop`).

Assumptions: `E ≥ e₀` almost everywhere, every sublevel set `{E < e₀ + ε}` has positive
measure, and `Z β₀ < ∞` for some `β₀`. There is no finiteness assumption on `μ` (Lebesgue measure
on `ℝᵈ` is allowed), no continuity of `E`, and no attained minimum.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A pointwise bound used for the mean energy: for `ε > 0` and `β ≥ β₀ + 1`,
`d e^{-β d} ≤ ε e^{-β d} + e^{-(β - β₀ - 1) ε} e^{-β₀ d}`. -/
theorem mul_exp_neg_mul_le {d β β₀ ε : ℝ} (hε : 0 < ε) (hβ : β₀ + 1 ≤ β) :
    d * Real.exp (-(β * d)) ≤ ε * Real.exp (-(β * d)) +
      Real.exp (-((β - β₀ - 1) * ε)) * Real.exp (-(β₀ * d)) := by
  have hpos : 0 < Real.exp (-((β - β₀ - 1) * ε)) * Real.exp (-(β₀ * d)) := by positivity
  rcases le_or_gt d ε with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-(β * d))).le]
  · have h1 : d * Real.exp (-d) ≤ 1 := by
      have := Real.add_one_le_exp d
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos d)]
      linarith
    have h2 : Real.exp (-((β - β₀ - 1) * d)) ≤ Real.exp (-((β - β₀ - 1) * ε)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h3 : d * Real.exp (-(β * d)) = (d * Real.exp (-d)) *
        Real.exp (-((β - β₀ - 1) * d)) * Real.exp (-(β₀ * d)) := by
      have : -(β * d) = -d + -((β - β₀ - 1) * d) + -(β₀ * d) := by ring
      rw [this, Real.exp_add, Real.exp_add]
      ring
    have h4 : (d * Real.exp (-d)) * Real.exp (-((β - β₀ - 1) * d)) * Real.exp (-(β₀ * d)) ≤
        Real.exp (-((β - β₀ - 1) * ε)) * Real.exp (-(β₀ * d)) :=
      mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one) (Real.exp_pos _).le
    rw [h3]
    nlinarith [Real.exp_pos (-(β * d))]

variable {d : X → ℝ} {β₀ : ℝ}

/-- The partition function `∫ exp (-β d)` is integrable for `β ≥ β₀` once it is at `β₀`
and `d ≥ 0` almost everywhere. -/
theorem integrable_exp_neg_mul_of_le (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x) (hdm : AEMeasurable d μ)
    (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) {β : ℝ} (hβ : β₀ ≤ β) :
    Integrable (fun x => Real.exp (-(β * d x))) μ := by
  refine hint.mono' (by fun_prop) ?_
  filter_upwards [hd0] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- `d e^{-β d}` is integrable for `β ≥ β₀ + 1` (it is `≤ e^{-β d} + e^{-(β - β₀ - 1)} e^{-β₀ d}`). -/
theorem integrable_mul_exp_neg_mul_of_add_one_le (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x) (hdm : Measurable d)
    (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) {β : ℝ} (hβ : β₀ + 1 ≤ β) :
    Integrable (fun x => d x * Real.exp (-(β * d x))) μ := by
  have hZ := integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint (by linarith : β₀ ≤ β)
  refine (((hZ.const_mul 1).add (hint.const_mul (Real.exp (-((β - β₀ - 1) * 1)))))).mono'
    (by fun_prop) ?_
  filter_upwards [hd0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
  exact mul_exp_neg_mul_le one_pos hβ

/-- The case `β₀ ≥ 0` of `tendsto_integral_mul_exp_neg_div_integral_exp_neg`. -/
private theorem tendsto_ratio_of_nonneg (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x) (hdm : Measurable d)
    (hβ₀ : 0 ≤ β₀) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ)
    (hpos : ∀ ε > 0, 0 < μ {x | d x < ε}) :
    Tendsto (fun β : ℝ => (∫ x, d x * Real.exp (-(β * d x)) ∂μ) /
      ∫ x, Real.exp (-(β * d x)) ∂μ) atTop (𝓝 0) := by
  have hZ : ∀ β, β₀ ≤ β → Integrable (fun x => Real.exp (-(β * d x))) μ := fun β hβ =>
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint hβ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop β₀] with β hβ
    refine lt_of_lt_of_le ha (div_nonneg (integral_nonneg_of_ae ?_)
      (integral_nonneg fun x => (Real.exp_pos _).le))
    filter_upwards [hd0] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  · set ε : ℝ := a / 2 with hε
    have hε0 : 0 < ε := half_pos ha
    set S : Set X := {x | d x < ε / 2} with hS
    have hSfin : μ S < ⊤ := by
      refine lt_of_le_of_lt (measure_mono ?_) (hint.measure_ge_lt_top
        (Real.exp_pos (-(β₀ * (ε / 2)))))
      intro x hx
      have hx' : d x < ε / 2 := hx
      simp only [Set.mem_ofPred_eq]
      exact Real.exp_le_exp.2 (by nlinarith)
    set mS : ℝ := (μ S).toReal with hmS
    have hmS0 : 0 < mS := ENNReal.toReal_pos (hpos (ε / 2) (half_pos hε0)).ne' hSfin.ne
    set K : ℝ := Real.exp ((β₀ + 1) * ε) * (∫ x, Real.exp (-(β₀ * d x)) ∂μ) / mS with hK
    have hKt : Tendsto (fun β : ℝ => K * Real.exp (-(β * (ε / 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => -(β * (ε / 2))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (half_pos hε0))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
    filter_upwards [hKt.eventually (gt_mem_nhds hε0), eventually_ge_atTop (β₀ + 1)] with β hβK hβ
    have hβ0 : β₀ ≤ β := by linarith
    have hZb := hZ β hβ0
    have hZ0 := hZ β₀ le_rfl
    have hε' : 0 < ε := hε0
    -- numerator
    have hNle : ∫ x, d x * Real.exp (-(β * d x)) ∂μ ≤
        ε * ∫ x, Real.exp (-(β * d x)) ∂μ +
          Real.exp (-((β - β₀ - 1) * ε)) * ∫ x, Real.exp (-(β₀ * d x)) ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hZb.const_mul _)
        (hint.const_mul _)]
      refine integral_mono_of_nonneg ?_ ((hZb.const_mul _).add (hint.const_mul _)) ?_
      · filter_upwards [hd0] with x hx
        exact mul_nonneg hx (Real.exp_pos _).le
      · exact ae_of_all _ fun x => mul_exp_neg_mul_le hε' hβ
    -- denominator
    have hZlow : mS * Real.exp (-(β * (ε / 2))) ≤ ∫ x, Real.exp (-(β * d x)) ∂μ := by
      have hSm : MeasurableSet S := measurableSet_lt hdm measurable_const
      calc mS * Real.exp (-(β * (ε / 2))) = ∫ x in S, Real.exp (-(β * (ε / 2))) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ ∫ x in S, Real.exp (-(β * d x)) ∂μ :=
            setIntegral_mono_on (integrableOn_const hSfin.ne) hZb.integrableOn hSm
              fun x hx => Real.exp_le_exp.2 (by
                have hx' : d x < ε / 2 := hx
                nlinarith [show 0 ≤ β by linarith])
        _ ≤ _ := setIntegral_le_integral hZb (ae_of_all _ fun x => (Real.exp_pos _).le)
    have hZb0 : 0 < ∫ x, Real.exp (-(β * d x)) ∂μ :=
      lt_of_lt_of_le (by positivity) hZlow
    rw [div_lt_iff₀ hZb0]
    have hexp : Real.exp (-((β - β₀ - 1) * ε)) * (∫ x, Real.exp (-(β₀ * d x)) ∂μ) ≤
        K * Real.exp (-(β * (ε / 2))) * ∫ x, Real.exp (-(β * d x)) ∂μ := by
      have h1 : Real.exp (-((β - β₀ - 1) * ε)) * (∫ x, Real.exp (-(β₀ * d x)) ∂μ) =
          K * Real.exp (-(β * (ε / 2))) * (mS * Real.exp (-(β * (ε / 2)))) := by
        have hE : Real.exp (-((β - β₀ - 1) * ε)) = Real.exp ((β₀ + 1) * ε) *
            Real.exp (-(β * (ε / 2))) * Real.exp (-(β * (ε / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hK, hE]
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hZlow (by positivity)
    nlinarith [mul_lt_mul_of_pos_right hβK hZb0]

/-- **The Boltzmann mean of a nonnegative cost tends to `0`.** If `d ≥ 0` a.e., `∫ exp (-β₀ d) < ∞`
for some `β₀` and every set `{d < ε}` has positive measure, then
`(∫ d e^{-β d}) / (∫ e^{-β d}) → 0` as `β → ∞`. -/
theorem tendsto_integral_mul_exp_neg_div_integral_exp_neg (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hdm : Measurable d) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ)
    (hpos : ∀ ε > 0, 0 < μ {x | d x < ε}) :
    Tendsto (fun β : ℝ => (∫ x, d x * Real.exp (-(β * d x)) ∂μ) /
      ∫ x, Real.exp (-(β * d x)) ∂μ) atTop (𝓝 0) :=
  tendsto_ratio_of_nonneg hd0 hdm (le_max_right β₀ 0)
    (integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint (le_max_left β₀ 0)) hpos

variable {E : X → ℝ} {e₀ : ℝ}

/-- **Zero-temperature limit of the mean energy.** Let `E` be measurable with `E ≥ e₀` almost
everywhere, such that every sublevel set `{E < e₀ + ε}` has positive measure (so `e₀` is the
essential infimum of `E`), and `∫ exp (-β₀ E) < ∞` for some `β₀`. Then the mean energy under the
Boltzmann measure `μ.tilted (-β E)` tends to `e₀` as `β → ∞`. -/
theorem tendsto_integral_tilted_neg_mul_atTop (hEm : Measurable E) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) :
    Tendsto (fun β : ℝ => ∫ x, E x ∂(μ.tilted fun x => -(β * E x))) atTop (𝓝 e₀) := by
  have : NeZero μ := ⟨fun h => by simpa [h] using hlow 1 one_pos⟩
  set d : X → ℝ := fun x => E x - e₀ with hd
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ d x := by filter_upwards [hE] with x hx; simp only [hd]; linarith
  have hdm : Measurable d := hEm.sub_const e₀
  have hexp : ∀ β x, Real.exp (-(β * E x)) = Real.exp (-(β * e₀)) * Real.exp (-(β * d x)) :=
    fun β x => by rw [← Real.exp_add]; congr 1; simp only [hd]; ring
  have hintd : Integrable (fun x => Real.exp (-(β₀ * d x))) μ := by
    refine (hint.mul_const (Real.exp (β₀ * e₀))).congr (ae_of_all _ fun x => ?_)
    simp only [hd, ← Real.exp_add]; congr 1; ring
  have hposd : ∀ ε > 0, 0 < μ {x | d x < ε} := fun ε hε => by
    have : {x | d x < ε} = {x | E x < e₀ + ε} := by ext x; simp only [hd, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [this]; exact hlow ε hε
  have hlim := tendsto_integral_mul_exp_neg_div_integral_exp_neg hd0 hdm hintd hposd
  have hlim' := (tendsto_const_nhds (x := e₀)).add hlim
  rw [add_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop (max (β₀ + 1) β₀)] with β hβ
  have hβ1 : β₀ + 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hZd := integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hintd (by linarith : β₀ ≤ β)
  have hNd := integrable_mul_exp_neg_mul_of_add_one_le hd0 hdm hintd hβ1
  have hZdpos : 0 < ∫ x, Real.exp (-(β * d x)) ∂μ := integral_exp_pos hZd
  have hZ : ∫ x, Real.exp (-(β * E x)) ∂μ =
      Real.exp (-(β * e₀)) * ∫ x, Real.exp (-(β * d x)) ∂μ := by
    simp_rw [hexp]; rw [integral_const_mul]
  rw [integral_tilted]
  have hnum : ∫ x, (Real.exp (-(β * E x)) / ∫ x, Real.exp (-(β * E x)) ∂μ) • E x ∂μ =
      (Real.exp (-(β * e₀)) * ∫ x, (e₀ * Real.exp (-(β * d x)) + d x * Real.exp (-(β * d x)))
        ∂μ) / (Real.exp (-(β * e₀)) * ∫ x, Real.exp (-(β * d x)) ∂μ) := by
    rw [← hZ, ← integral_const_mul, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, hexp, hd]
    field_simp
    ring
  rw [hnum, integral_add (hZd.const_mul e₀) hNd, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', add_div, mul_div_cancel_right₀ _ hZdpos.ne']

/-- **Counting the minimizers.** For a finite type with counting measure and `E ≥ e₀` everywhere,
`e^{β e₀} Z β = ∑ x, e^{-β (E x - e₀)}` tends, as `β → ∞`, to the number of points where `E = e₀`.
In particular, if `e₀ = min E = 0` then `Z β` tends to the number of minimizers. -/
theorem tendsto_mul_sum_exp_neg_mul_atTop {Y : Type*} [Fintype Y] (E : Y → ℝ)
    {e₀ : ℝ} (h : ∀ y, e₀ ≤ E y) :
    Tendsto (fun β : ℝ => Real.exp (β * e₀) * ∑ y, Real.exp (-(β * E y))) atTop
      (𝓝 (((Finset.univ.filter fun y => E y = e₀).card : ℕ) : ℝ)) := by
  have hterm : ∀ y, Tendsto (fun β : ℝ => Real.exp (β * e₀) * Real.exp (-(β * E y))) atTop
      (𝓝 (if E y = e₀ then 1 else 0)) := fun y => by
    have hexp : ∀ β : ℝ, Real.exp (β * e₀) * Real.exp (-(β * E y)) =
        Real.exp (-(β * (E y - e₀))) := fun β => by rw [← Real.exp_add]; congr 1; ring
    simp_rw [hexp]
    by_cases hy : E y = e₀
    · simp [hy]
    · have hc : 0 < E y - e₀ := sub_pos.2 (lt_of_le_of_ne (h y) (Ne.symm hy))
      simp only [hy, ite_false]
      have h1 : Tendsto (fun β : ℝ => -(β * (E y - e₀))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hc)
      exact Real.tendsto_exp_atBot.comp h1
  have hsum := tendsto_finsetSum Finset.univ fun y _ => hterm y
  simp only [← Finset.mul_sum, Finset.sum_boole] at hsum
  exact hsum

end MeasureTheory
