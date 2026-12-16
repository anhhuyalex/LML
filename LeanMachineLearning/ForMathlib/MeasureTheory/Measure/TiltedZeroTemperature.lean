/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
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

/-- `d e^{-β d}` is integrable for `β ≥ β₀ + 1`: it is at most
`e^{-β d} + e^{-(β - β₀ - 1)} e^{-β₀ d}`. -/
theorem integrable_mul_exp_neg_mul_of_add_one_le (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hdm : AEMeasurable d μ) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) {β : ℝ}
    (hβ : β₀ + 1 ≤ β) :
    Integrable (fun x => d x * Real.exp (-(β * d x))) μ := by
  have hZ := integrable_exp_neg_mul_of_le hd0 hdm hint (by linarith : β₀ ≤ β)
  refine (((hZ.const_mul 1).add (hint.const_mul (Real.exp (-((β - β₀ - 1) * 1)))))).mono'
    (by fun_prop) ?_
  filter_upwards [hd0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
  exact mul_exp_neg_mul_le one_pos hβ

/-- A sublevel set `{d < δ}` has finite measure when `∫ exp (-β₀ d) < ∞` for some `β₀ ≥ 0`. -/
theorem measure_lt_top_sublevel (hβ₀ : 0 ≤ β₀)
    (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) (δ : ℝ) : μ {x | d x < δ} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (hint.measure_ge_lt_top
    (Real.exp_pos (-(β₀ * δ))))
  intro x hx
  have hx' : d x < δ := hx
  simp only [Set.mem_ofPred_eq]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **Lower bound for the partition function.** If `d < δ` on a measurable set `S` of finite
measure and `β ≥ 0`, then `μ.real S * exp (-(β δ)) ≤ ∫ exp (-β d)`. -/
theorem measureReal_mul_exp_neg_le_integral {S : Set X} (hSm : MeasurableSet S) (hSfin : μ S ≠ ⊤)
    {δ β : ℝ} (hβ : 0 ≤ β) (hS : ∀ x ∈ S, d x < δ)
    (hZ : Integrable (fun x => Real.exp (-(β * d x))) μ) :
    μ.real S * Real.exp (-(β * δ)) ≤ ∫ x, Real.exp (-(β * d x)) ∂μ := by
  calc μ.real S * Real.exp (-(β * δ)) = ∫ x in S, Real.exp (-(β * δ)) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in S, Real.exp (-(β * d x)) ∂μ :=
        setIntegral_mono_on (integrableOn_const hSfin) hZ.integrableOn hSm
          fun x hx => Real.exp_le_exp.2 (by nlinarith [hS x hx])
    _ ≤ _ := setIntegral_le_integral hZ (ae_of_all _ fun x => (Real.exp_pos _).le)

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
    have hSfin : μ S < ⊤ := measure_lt_top_sublevel hβ₀ hint (ε / 2)
    set mS : ℝ := μ.real S with hmS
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
    have hZlow : mS * Real.exp (-(β * (ε / 2))) ≤ ∫ x, Real.exp (-(β * d x)) ∂μ :=
      measureReal_mul_exp_neg_le_integral (measurableSet_lt hdm measurable_const) hSfin.ne
        (by linarith) (fun x hx => hx) hZb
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

/-- **The Boltzmann log-partition function of a nonnegative cost grows subexponentially.** If
`d ≥ 0` a.e., `∫ exp (-β₀ d) < ∞` for some `β₀` and every set `{d < ε}` has positive measure, then
`β⁻¹ log ∫ exp (-β d) → 0` as `β → ∞`. -/
theorem tendsto_inv_mul_log_integral_exp_neg_mul_atTop_of_nonneg (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hdm : Measurable d) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ)
    (hpos : ∀ ε > 0, 0 < μ {x | d x < ε}) :
    Tendsto (fun β : ℝ => β⁻¹ * Real.log (∫ x, Real.exp (-(β * d x)) ∂μ)) atTop (𝓝 0) := by
  have : NeZero μ := ⟨fun h => by simpa [h] using hpos 1 one_pos⟩
  set β₁ : ℝ := max β₀ 0 with hβ₁
  have hβ₁0 : 0 ≤ β₁ := le_max_right _ _
  have hZ : ∀ β, β₁ ≤ β → Integrable (fun x => Real.exp (-(β * d x))) μ := fun β hβ =>
    integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint ((le_max_left _ _).trans hβ)
  set C : ℝ := Real.log (∫ x, Real.exp (-(β₁ * d x)) ∂μ) with hC
  have hCt : Tendsto (fun β : ℝ => β⁻¹ * C) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const C
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set ε : ℝ := -a with hε
    have hε0 : 0 < ε := neg_pos.2 ha
    have hSfin : μ {x | d x < ε / 2} < ⊤ := measure_lt_top_sublevel hβ₁0 (hZ β₁ le_rfl) (ε / 2)
    set mS : ℝ := μ.real {x | d x < ε / 2} with hmS
    have hmS0 : 0 < mS := ENNReal.toReal_pos (hpos (ε / 2) (half_pos hε0)).ne' hSfin.ne
    have hmSt : Tendsto (fun β : ℝ => β⁻¹ * Real.log mS) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (Real.log mS)
    filter_upwards [hmSt.eventually (lt_mem_nhds (by linarith : a / 2 < 0)),
      eventually_ge_atTop β₁, eventually_gt_atTop 0] with β h1 hβ hβ0
    have hlow := measureReal_mul_exp_neg_le_integral (measurableSet_lt hdm measurable_const)
      hSfin.ne hβ0.le (fun x hx => hx) (hZ β hβ)
    have hlog : Real.log mS - β * (ε / 2) ≤ Real.log (∫ x, Real.exp (-(β * d x)) ∂μ) := by
      have h := Real.log_le_log (mul_pos hmS0 (Real.exp_pos _)) hlow
      rw [Real.log_mul hmS0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hβ0.le)
    have h3 : β⁻¹ * (Real.log mS - β * (ε / 2)) = β⁻¹ * Real.log mS - ε / 2 := by
      field_simp
    linarith
  · filter_upwards [hCt.eventually (gt_mem_nhds ha), eventually_ge_atTop β₁,
      eventually_gt_atTop 0] with β h1 hβ hβ0
    have hmono : ∫ x, Real.exp (-(β * d x)) ∂μ ≤ ∫ x, Real.exp (-(β₁ * d x)) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
        (hZ β₁ le_rfl) ?_
      filter_upwards [hd0] with x hx
      exact Real.exp_le_exp.2 (by nlinarith)
    have hlogle : Real.log (∫ x, Real.exp (-(β * d x)) ∂μ) ≤ C :=
      Real.log_le_log (integral_exp_pos (hZ β hβ)) hmono
    calc β⁻¹ * Real.log (∫ x, Real.exp (-(β * d x)) ∂μ) ≤ β⁻¹ * C :=
          mul_le_mul_of_nonneg_left hlogle (inv_nonneg.2 hβ0.le)
      _ < a := h1

variable {E : X → ℝ} {e₀ : ℝ}

/-- Shifting the cost by `e₀` multiplies the Boltzmann weight by the constant `exp (-(β e₀))`. -/
theorem integral_exp_neg_mul_eq_mul_shift (β : ℝ) :
    ∫ x, Real.exp (-(β * E x)) ∂μ =
      Real.exp (-(β * e₀)) * ∫ x, Real.exp (-(β * (E x - e₀))) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.exp (-(β * E x)) = Real.exp (-(β * e₀)) * Real.exp (-(β * (E x - e₀)))
  rw [← Real.exp_add]; congr 1; ring

/-- The partition function of the shifted cost `E - e₀` is integrable at `β₀` when that of `E`
is. -/
theorem integrable_exp_neg_mul_shift
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ) :
    Integrable (fun x => Real.exp (-(β₀ * (E x - e₀)))) μ := by
  refine (hint.mul_const (Real.exp (β₀ * e₀))).congr (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add]; congr 1; ring

omit [MeasurableSpace X] in
/-- Sublevel sets `{E < e₀ + ε}` and `{E - e₀ < ε}` coincide. -/
theorem setOf_sub_lt_eq_setOf_lt_add (ε : ℝ) :
    {x | E x - e₀ < ε} = {x | E x < e₀ + ε} := by
  ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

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
  have hintd : Integrable (fun x => Real.exp (-(β₀ * d x))) μ := integrable_exp_neg_mul_shift hint
  have hposd : ∀ ε > 0, 0 < μ {x | d x < ε} := fun ε hε => by
    rw [hd, setOf_sub_lt_eq_setOf_lt_add]; exact hlow ε hε
  have hlim := tendsto_integral_mul_exp_neg_div_integral_exp_neg hd0 hdm hintd hposd
  have hlim' := (tendsto_const_nhds (x := e₀)).add hlim
  rw [add_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop (max (β₀ + 1) β₀)] with β hβ
  have hβ1 : β₀ + 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hZd := integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hintd (by linarith : β₀ ≤ β)
  have hNd := integrable_mul_exp_neg_mul_of_add_one_le hd0 hdm.aemeasurable hintd hβ1
  have hZdpos : 0 < ∫ x, Real.exp (-(β * d x)) ∂μ := integral_exp_pos hZd
  have hexp : ∀ x, Real.exp (-(β * E x)) = Real.exp (-(β * e₀)) * Real.exp (-(β * d x)) :=
    fun x => by rw [← Real.exp_add]; congr 1; simp only [hd]; ring
  have hZ : ∫ x, Real.exp (-(β * E x)) ∂μ =
      Real.exp (-(β * e₀)) * ∫ x, Real.exp (-(β * d x)) ∂μ := integral_exp_neg_mul_eq_mul_shift β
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

/-- **Logarithmic form of the Laplace principle** (the `β → ∞` limit of the free entropy). Under
the hypotheses of `tendsto_integral_tilted_neg_mul_atTop`,
`β⁻¹ log ∫ exp (-β E) → -e₀` as `β → ∞`. -/
theorem tendsto_inv_mul_log_integral_exp_neg_mul_atTop (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x) (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) :
    Tendsto (fun β : ℝ => β⁻¹ * Real.log (∫ x, Real.exp (-(β * E x)) ∂μ)) atTop (𝓝 (-e₀)) := by
  have : NeZero μ := ⟨fun h => by simpa [h] using hlow 1 one_pos⟩
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ E x - e₀ := by filter_upwards [hE] with x hx; linarith
  have hlim := tendsto_inv_mul_log_integral_exp_neg_mul_atTop_of_nonneg hd0 (hEm.sub_const e₀)
    (integrable_exp_neg_mul_shift (e₀ := e₀) hint)
    (fun ε hε => by rw [setOf_sub_lt_eq_setOf_lt_add]; exact hlow ε hε)
  have hlim' := (tendsto_const_nhds (x := -e₀)).add hlim
  rw [add_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (max β₀ 0)] with β hβ hβ₀
  have hZd := integrable_exp_neg_mul_of_le hd0 (hEm.sub_const e₀).aemeasurable
    (integrable_exp_neg_mul_shift (e₀ := e₀) hint) ((le_max_left _ _).trans hβ₀)
  rw [integral_exp_neg_mul_eq_mul_shift (E := E) (e₀ := e₀) β,
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hZd).ne', Real.log_exp]
  field_simp

/-- The partition function of `E` is integrable at every `β ≥ β₀` when it is at `β₀` and `E ≥ e₀`
almost everywhere. -/
theorem integrable_exp_neg_mul_of_le_of_ae_ge (hEm : AEMeasurable E μ) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ) {β : ℝ} (hβ : β₀ ≤ β) :
    Integrable (fun x => Real.exp (-(β * E x))) μ := by
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ E x - e₀ := by filter_upwards [hE] with x hx; linarith
  refine ((integrable_exp_neg_mul_of_le hd0 (hEm.sub_const e₀)
    (integrable_exp_neg_mul_shift (e₀ := e₀) hint) hβ).const_mul (Real.exp (-(β * e₀)))).congr
    (ae_of_all _ fun x => ?_)
  change Real.exp (-(β * e₀)) * Real.exp (-(β * (E x - e₀))) = Real.exp (-(β * E x))
  rw [← Real.exp_add]; congr 1; ring

/-- **Concentration at zero temperature.** Under the hypotheses of
`tendsto_integral_tilted_neg_mul_atTop`, the Boltzmann measure `μ.tilted (-β E)` of the set
`{E ≥ e₀ + δ}` tends to `0` as `β → ∞`, for every `δ > 0`. -/
theorem tendsto_measureReal_tilted_neg_mul_setOf_add_le (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ => (μ.tilted fun x => -(β * E x)).real {x | e₀ + δ ≤ E x}) atTop (𝓝 0) := by
  have hμ : NeZero μ := ⟨fun h => by simpa [h] using hlow 1 one_pos⟩
  have h := ((tendsto_integral_tilted_neg_mul_atTop hEm hE hint hlow).sub_const e₀).div_const δ
  rw [sub_self, zero_div] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop (β₀ + 1)] with β hβ
  have hexp := integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint
    (β := β) (by linarith)
  have hprob : IsProbabilityMeasure (μ.tilted fun x => -(β * E x)) :=
    isProbabilityMeasure_tilted hexp
  have hac : ∀ᵐ x ∂(μ.tilted fun x => -(β * E x)), 0 ≤ E x - e₀ :=
    (tilted_absolutelyContinuous μ _).ae_le (hE.mono fun x hx => sub_nonneg.2 hx)
  have hi0 : Integrable (fun x => E x - e₀) (μ.tilted fun x => -(β * E x)) := by
    rw [integrable_tilted_iff hexp]
    have := integrable_mul_exp_neg_mul_of_add_one_le (μ := μ) (d := fun x => E x - e₀) (β₀ := β₀)
      (hE.mono fun x hx => sub_nonneg.2 hx) (hEm.sub_const _).aemeasurable
      (integrable_exp_neg_mul_shift hint) hβ
    refine (this.mul_const (Real.exp (-(β * e₀)))).congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add, mul_comm]
    congr 2; ring
  have hm := mul_meas_ge_le_integral_of_nonneg hac hi0 δ
  have hI : ∫ x, (E x - e₀) ∂(μ.tilted fun x => -(β * E x)) =
      (∫ x, E x ∂(μ.tilted fun x => -(β * E x))) - e₀ := by
    rw [integral_sub ((hi0.add (integrable_const e₀)).congr (ae_of_all _ fun x => by simp))
      (integrable_const _)]
    simp
  rw [hI] at hm
  rw [le_div_iff₀ hδ, mul_comm]
  refine (le_of_eq ?_).trans hm
  congr 3
  ext x
  exact le_sub_iff_add_le'.symm

/-- A real inequality for the domination in `hasDerivAt_log_integral_exp_neg_mul`: if `x ≥ e₀`,
`β₀ < γ < r` and `|r| ≤ R`, then
`|x| e^{-r x} ≤ e^{|e₀| R} (|e₀| + 1 / (γ - β₀)) e^{β₀ e₀} e^{-β₀ x}`. -/
theorem abs_mul_exp_neg_mul_le {x e₀ β₀ γ r R : ℝ} (hx : e₀ ≤ x) (hγ : β₀ < γ) (hr : γ < r)
    (hrR : |r| ≤ R) :
    |x| * Real.exp (-(r * x)) ≤
      Real.exp (|e₀| * R) * (|e₀| + 1 / (γ - β₀)) * Real.exp (β₀ * e₀) * Real.exp (-(β₀ * x)) := by
  set d : ℝ := x - e₀ with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hδ : 0 < γ - β₀ := by linarith
  have h1 : Real.exp (-(r * x)) = Real.exp (-(r * e₀)) * Real.exp (-(r * d)) := by
    rw [← Real.exp_add]; congr 1; rw [hd]; ring
  have h2 : Real.exp (-(r * e₀)) ≤ Real.exp (|e₀| * R) := by
    refine Real.exp_le_exp.2 ?_
    have : |r * e₀| ≤ R * |e₀| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hrR (abs_nonneg _)
    nlinarith [neg_abs_le (r * e₀), le_abs_self (r * e₀), abs_nonneg e₀]
  have h3 : Real.exp (-(r * d)) ≤ Real.exp (-(β₀ * d)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : d * Real.exp (-(r * d)) ≤ 1 / (γ - β₀) * Real.exp (-(β₀ * d)) := by
    have e1 : d * Real.exp (-(r * d)) =
        (d * Real.exp (-((r - β₀) * d))) * Real.exp (-(β₀ * d)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have e2 : Real.exp (-((r - β₀) * d)) ≤ Real.exp (-((γ - β₀) * d)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e3 : d * Real.exp (-((γ - β₀) * d)) ≤ 1 / (γ - β₀) := by
      have := Real.add_one_le_exp ((γ - β₀) * d)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_div,
        inv_mul_eq_div, le_div_iff₀ hδ]
      nlinarith
    rw [e1]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left e2 hd0).trans e3)
      (Real.exp_pos _).le
  have h5 : |x| ≤ |e₀| + d := by
    have : x = e₀ + d := by rw [hd]; ring
    rw [this]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hd0])
  have h6 : Real.exp (-(β₀ * d)) = Real.exp (β₀ * e₀) * Real.exp (-(β₀ * x)) := by
    rw [← Real.exp_add]; congr 1; rw [hd]; ring
  calc |x| * Real.exp (-(r * x)) ≤ (|e₀| + d) * Real.exp (-(r * x)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = Real.exp (-(r * e₀)) * (|e₀| * Real.exp (-(r * d)) + d * Real.exp (-(r * d))) := by
        rw [h1]; ring
    _ ≤ Real.exp (|e₀| * R) * (|e₀| * Real.exp (-(β₀ * d)) +
          1 / (γ - β₀) * Real.exp (-(β₀ * d))) := by
        refine mul_le_mul h2 (add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h4)
          (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [h6]; ring

/-- **`-(d/dβ) log Z(β) = ⟨E⟩_β`.** If `E ≥ e₀` almost everywhere and `∫ exp (-β₀ E) < ∞`, then
for every `β > β₀` the log-partition function `r ↦ log ∫ exp (-r E)` is differentiable at `β` with
derivative `-∫ E d(μ.tilted (-β E))`. No bound on `E` from above is needed. -/
theorem hasDerivAt_log_integral_exp_neg_mul [NeZero μ] (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x) (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ) {β : ℝ}
    (hβ : β₀ < β) :
    HasDerivAt (fun r : ℝ => Real.log (∫ x, Real.exp (-(r * E x)) ∂μ))
      (-∫ x, E x ∂(μ.tilted fun x => -(β * E x))) β := by
  set γ : ℝ := (β₀ + β) / 2 with hγ
  have hγβ₀ : β₀ < γ := by rw [hγ]; linarith
  have hγβ : γ < β := by rw [hγ]; linarith
  set R : ℝ := |γ| + |β| + 1 with hR
  set K : ℝ := Real.exp (|e₀| * R) * (|e₀| + 1 / (γ - β₀)) * Real.exp (β₀ * e₀) with hK
  have hs : Set.Ioo γ (β + 1) ∈ 𝓝 β := Ioo_mem_nhds hγβ (by linarith)
  have key := MeasureTheory.hasDerivAt_log_integral_exp_of_dominated (μ := μ)
    (E := fun r x => -(r * E x)) (E' := fun _ x => -E x) (t := β) hs
    (Filter.Eventually.of_forall fun r => (hEm.const_mul r).neg.exp.aestronglyMeasurable)
    (integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint hβ.le)
    ((hEm.neg.mul (hEm.const_mul β).neg.exp).aestronglyMeasurable)
    (b := fun x => K * Real.exp (-(β₀ * E x))) (hint.const_mul K) ?_ ?_
  · simpa [integral_neg] using key
  · filter_upwards [hE] with x hx r hr
    have hr' : |r| ≤ R := by
      rw [abs_le]; constructor <;> [skip; skip] <;>
        · rcases hr with ⟨h1, h2⟩
          have := neg_abs_le γ; have := le_abs_self γ; have := neg_abs_le β
          have := le_abs_self β; have := abs_nonneg γ; have := abs_nonneg β
          rw [hR]; linarith
    have := abs_mul_exp_neg_mul_le hx hγβ₀ hr.1 hr'
    simpa [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), hK, mul_assoc] using this
  · filter_upwards with x r _
    exact (hasDerivAt_mul_const (E x)).neg

/-- **Zero temperature, in terms of the free entropy.** Under the hypotheses of
`tendsto_integral_tilted_neg_mul_atTop`, `-(d/dβ) log ∫ exp (-β E) → e₀` as `β → ∞`. -/
theorem tendsto_neg_deriv_log_integral_exp_neg_mul_atTop (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x) (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) :
    Tendsto (fun β : ℝ => -deriv (fun r : ℝ => Real.log (∫ x, Real.exp (-(r * E x)) ∂μ)) β)
      atTop (𝓝 e₀) := by
  have : NeZero μ := ⟨fun h => by simpa [h] using hlow 1 one_pos⟩
  refine (tendsto_integral_tilted_neg_mul_atTop hEm hE hint hlow).congr' ?_
  filter_upwards [eventually_gt_atTop β₀] with β hβ
  rw [(hasDerivAt_log_integral_exp_neg_mul hEm hE hint hβ).deriv, neg_neg]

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
