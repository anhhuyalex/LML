/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The zero-temperature limit of a Boltzmann measure

For a cost function `E : X → ℝ` on a measure space `(X, μ)`, the Boltzmann measure at inverse
temperature `β` is `μ.tilted (fun x => -(β * E x))`, with density `exp (-β E) / Z β` and partition
function `Z β = ∫ exp (-β E) ∂μ`. The mean energy is `⟨E⟩ β = (∫ E exp (-β E)) / Z β`
(`integral_tilted`), and `⟨E⟩ β = -(d/dβ) log Z β`. Minimization is recovered in the limit
`β → ∞`: the mean energy tends to the essential infimum `e₀` of `E`
(`tendsto_integral_tilted_neg_mul_atTop`). This is a case of a general statement: the average of an
observable `g` tends to `c` if `g` is near `c` where `E` is near `e₀`
(`tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le`).

The costs may also vary: if `|E_q - E| ≤ η_q (1 + E - e₀)` with `η_q → 0`, the same limit holds
(`tendsto_integral_tilted_neg_mul_of_abs_sub_le`).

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

/-- **A lower bound for a partition function**: if the energy is at least `a` on a measurable set
`s` of finite measure, then `∫ exp e ≥ μ(s) exp a`. -/
theorem measureReal_mul_exp_le_integral_exp {e : X → ℝ}
    (he : Integrable (fun x => Real.exp (e x)) μ) {s : Set X}
    (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) {a : ℝ} (ha : ∀ x ∈ s, a ≤ e x) :
    μ.real s * Real.exp a ≤ ∫ x, Real.exp (e x) ∂μ := by
  rw [mul_comm]
  exact (setIntegral_ge_of_const_le_real hs hμs (fun x hx => Real.exp_le_exp.2 (ha x hx))
    he.integrableOn).trans (setIntegral_le_integral he (ae_of_all _ fun _ => (Real.exp_pos _).le))

variable {E : X → ℝ} {e₀ : ℝ}

/-- Shifting the cost by `e₀` multiplies the Boltzmann weight by the constant `exp (-(β e₀))`. -/
theorem integral_exp_neg_mul_eq_mul_shift (β : ℝ) :
    ∫ x, Real.exp (-(β * E x)) ∂μ =
      Real.exp (-(β * e₀)) * ∫ x, Real.exp (-(β * (E x - e₀))) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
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

/-- The partition function of `E` is integrable at every `β ≥ β₀` when it is at `β₀` and `E ≥ e₀`
almost everywhere. -/
theorem integrable_exp_neg_mul_of_le_of_ae_ge (hEm : AEMeasurable E μ) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ) {β : ℝ} (hβ : β₀ ≤ β) :
    Integrable (fun x => Real.exp (-(β * E x))) μ := by
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ E x - e₀ := by filter_upwards [hE] with x hx; linarith
  refine ((integrable_exp_neg_mul_of_le hd0 (hEm.sub_const e₀)
    (integrable_exp_neg_mul_shift (e₀ := e₀) hint) hβ).const_mul (Real.exp (-(β * e₀)))).congr
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← Real.exp_add]; congr 1; ring

/-- At low temperature, every level above the essential infimum of the energy has a weight which
is small compared with the partition function: `exp (-β (e₀ + δ)) / ∫ exp (-β E) → 0`. -/
theorem tendsto_exp_neg_mul_div_integral_exp_neg_mul (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x) (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ => Real.exp (-(β * (e₀ + δ))) / ∫ x, Real.exp (-(β * E x)) ∂μ)
      atTop (𝓝 0) := by
  have hZ {β : ℝ} (hβ : β₀ ≤ β) :=
    integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint hβ
  have hfin : μ {x | E x < e₀ + δ / 2} ≠ ⊤ :=
    (measure_lt_top_sublevel (le_max_right β₀ 0) (hZ (le_max_left β₀ 0)) _).ne
  have hm : 0 < μ.real {x | E x < e₀ + δ / 2} :=
    ENNReal.toReal_pos (hlow _ (half_pos hδ)).ne' hfin
  have hlim : Tendsto (fun β : ℝ => (μ.real {x | E x < e₀ + δ / 2})⁻¹ *
      Real.exp (-(β * (δ / 2)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (half_pos hδ))).const_mul (μ.real {x | E x < e₀ + δ / 2})⁻¹
  refine squeeze_zero' (.of_forall fun β => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (max β₀ 0)] with β hβ
  have h := measureReal_mul_exp_le_integral_exp (hZ ((le_max_left _ _).trans hβ))
    (measurableSet_lt hEm measurable_const) hfin fun x hx =>
      neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt hx) ((le_max_right _ _).trans hβ))
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h).trans_eq ?_
  rw [div_mul_eq_div_div_swap, ← Real.exp_sub, div_eq_inv_mul]
  ring_nf

variable {D : X → ℝ} {β η : ℝ}

/-- The Boltzmann weight of a perturbed cost `D`, with `|D - d| ≤ η (1 + d)` and `d ≥ 0`, is
integrable at inverse temperatures `β` with `β (1 - η) ≥ β₀`. -/
theorem integrable_exp_neg_mul_of_abs_sub_le (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x) (hdm : AEMeasurable d μ)
    (hD : AEMeasurable D μ) (hclose : ∀ᵐ x ∂μ, |D x - d x| ≤ η * (1 + d x))
    (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ) (hβ : 0 ≤ β)
    (hββ : β₀ ≤ β * (1 - η)) : Integrable (fun x => Real.exp (-(β * D x))) μ := by
  refine ((integrable_exp_neg_mul_of_le hd0 hdm hint hββ).const_mul (Real.exp (β * η))).mono'
    ((hD.const_mul β).neg.exp).aestronglyMeasurable (hclose.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hβ])

/-- A lower bound for the partition function of a perturbed cost, from the sublevel set
`{d < τ}`. -/
theorem measureReal_mul_exp_le_integral_exp_neg_mul_of_abs_sub_le {τ : ℝ} (hdm : Measurable d)
    (hclose : ∀ᵐ x ∂μ, |D x - d x| ≤ η * (1 + d x))
    (hw : Integrable (fun x => Real.exp (-(β * D x))) μ) (hfin : μ {x | d x < τ} ≠ ⊤)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    μ.real {x | d x < τ} * Real.exp (-(β * ((1 + η) * τ + η))) ≤
      ∫ x, Real.exp (-(β * D x)) ∂μ := by
  have hs : MeasurableSet {x | d x < τ} := measurableSet_lt hdm measurable_const
  have hae : ∀ᵐ x ∂μ, x ∈ {x | d x < τ} →
      Real.exp (-(β * ((1 + η) * τ + η))) ≤ Real.exp (-(β * D x)) := by
    filter_upwards [hclose] with x hx hxs
    have hxd : d x < τ := hxs
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
    nlinarith [(abs_le.1 hx).2]
  rw [← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on_ae (integrableOn_const hfin) hw.integrableOn hs hae).trans
    (setIntegral_le_integral hw (ae_of_all _ fun _ => (Real.exp_pos _).le))

/-- The weighted deviation of `g` from `c` is at most `ε` times the weight where `d < δ`, and
exponentially small times the reference weight elsewhere. -/
private theorem ae_norm_exp_neg_mul_smul_sub_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : X → G} {c : G} {δ ε : ℝ} (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hlow : ∀ᵐ x ∂μ, β * (1 - η) * d x - β * η ≤ β * D x) (hββ : β₀ ≤ β * (1 - η))
    (hε : 0 ≤ ε) (hgc : ∀ᵐ x ∂μ, d x < δ → ‖g x - c‖ ≤ ε) :
    ∀ᵐ x ∂μ, ‖Real.exp (-(β * D x)) • (g x - c)‖ ≤ ε * Real.exp (-(β * D x)) +
      Real.exp (β * η + β₀ * δ - β * (1 - η) * δ) *
        ‖Real.exp (-(β₀ * d x)) • (g x - c)‖ := by
  filter_upwards [hlow, hgc, hd0] with x h1 h2 h3
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases lt_or_ge (d x) δ with h | h
  · rw [mul_comm ε]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h2 h) (Real.exp_pos _).le)
      (by positivity)
  · rw [← mul_assoc, ← Real.exp_add]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hββ)]

variable {δ : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {g : X → G} {c : G}

/-- **A Boltzmann average for a perturbed cost.** Let `d ≥ 0`, let `D` differ from `d` by at most
`η (1 + d)`, and let `g` be within `ε` of `c` where `d < δ`. Then the average of `g` under
`μ.tilted (-β D)` is within `ε` of `c`, up to an exponentially small term. -/
theorem norm_integral_tilted_neg_mul_sub_le (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x) (hdm : Measurable d)
    (hD : AEMeasurable D μ) (hclose : ∀ᵐ x ∂μ, |D x - d x| ≤ η * (1 + d x))
    (hβ₀ : 0 ≤ β₀) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ)
    (hg : Integrable (fun x => Real.exp (-(β₀ * d x)) • (g x - c)) μ)
    (hg' : AEStronglyMeasurable g μ) (hδ : 0 < δ) (hβ : 0 ≤ β) (hββ : β₀ ≤ β * (1 - η))
    (hηδ : η ≤ δ / 16) (hη1 : η ≤ 1 / 4) (hη0 : 0 ≤ η) (hm : 0 < μ {x | d x < δ / 4})
    {ε : ℝ} (hε : 0 ≤ ε) (hgc : ∀ᵐ x ∂μ, d x < δ → ‖g x - c‖ ≤ ε) :
    ‖(∫ x, g x ∂μ.tilted fun x => -(β * D x)) - c‖ ≤
      ε + (∫ x, ‖Real.exp (-(β₀ * d x)) • (g x - c)‖ ∂μ) / μ.real {x | d x < δ / 4} *
        Real.exp (β₀ * δ - β * (δ / 4)) := by
  have : NeZero μ := ⟨fun h => by simp [h] at hm⟩
  set M := ∫ x, ‖Real.exp (-(β₀ * d x)) • (g x - c)‖ ∂μ
  set m := μ.real {x | d x < δ / 4} with hmdef
  have hfin : μ {x | d x < δ / 4} ≠ ⊤ := (measure_lt_top_sublevel hβ₀ hint _).ne
  have hm0 : 0 < m := ENNReal.toReal_pos hm.ne' hfin
  have hlow : ∀ᵐ x ∂μ, β * (1 - η) * d x - β * η ≤ β * D x := by
    filter_upwards [hclose] with x hx
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hβ]
  have hw := integrable_exp_neg_mul_of_abs_sub_le hd0 hdm.aemeasurable hD hclose hint hβ hββ
  have hwm := hw.aestronglyMeasurable
  have hZ0 := integral_exp_pos hw
  have hpt := ae_norm_exp_neg_mul_smul_sub_le hd0 hlow hββ hε hgc
  have hb := (hw.const_mul ε).add (hg.norm.const_mul
    (Real.exp (β * η + β₀ * δ - β * (1 - η) * δ)))
  have hi : Integrable (fun x => Real.exp (-(β * D x)) • (g x - c)) μ :=
    hb.mono' (hwm.smul (hg'.sub aestronglyMeasurable_const)) hpt
  have : IsProbabilityMeasure (μ.tilted fun x => -(β * D x)) := isProbabilityMeasure_tilted hw
  have hgt : Integrable g (μ.tilted fun x => -(β * D x)) :=
    (((integrable_tilted_iff hw _).2 hi).add (integrable_const c)).congr
      (ae_of_all _ fun x => sub_add_cancel (g x) c)
  have hsub : ∫ x, g x ∂(μ.tilted fun x => -(β * D x)) - c =
      ∫ x, (g x - c) ∂(μ.tilted fun x => -(β * D x)) := by
    rw [integral_sub hgt (integrable_const c), integral_const, probReal_univ, one_smul]
  have h2 := norm_integral_le_of_norm_le hb hpt
  simp only [Pi.add_apply] at h2
  rw [integral_add (hw.const_mul _) (hg.norm.const_mul _), integral_const_mul,
    integral_const_mul] at h2
  have h3 := measureReal_mul_exp_le_integral_exp_neg_mul_of_abs_sub_le hdm hclose hw hfin hβ hη0
  rw [hsub, integral_tilted]
  simp only [div_eq_inv_mul, mul_smul, integral_smul]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hZ0.le, inv_mul_le_iff₀ hZ0]
  refine h2.trans ?_
  have he : Real.exp (β * η + β₀ * δ - β * (1 - η) * δ) ≤
      Real.exp (β₀ * δ - β * (δ / 4)) * Real.exp (-(β * ((1 + η) * (δ / 4) + η))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : η + η * δ + η + (1 + η) * (δ / 4) + δ / 4 ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  have h4 : Real.exp (-(β * ((1 + η) * (δ / 4) + η))) ≤
      (∫ x, Real.exp (-(β * D x)) ∂μ) / m := (le_div_iff₀' hm0).2 h3
  have h5 := mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le))
    (show 0 ≤ M from integral_nonneg fun _ => norm_nonneg _)
  calc _ ≤ ε * (∫ x, Real.exp (-(β * D x)) ∂μ) + Real.exp (β₀ * δ - β * (δ / 4)) *
        ((∫ x, Real.exp (-(β * D x)) ∂μ) / m) * M := by gcongr
    _ = _ := by ring_nf

/-- The weighted observable stays integrable at lower temperatures. -/
private theorem integrable_exp_neg_mul_smul_of_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : X → G} {β : ℝ} (hEm : AEMeasurable E μ) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hg : Integrable (fun x => Real.exp (-(β₀ * E x)) • g x) μ) (hgm : AEStronglyMeasurable g μ)
    (hβ : β₀ ≤ β) : Integrable (fun x => Real.exp (-(β * E x)) • g x) μ := by
  refine (hg.norm.const_mul (Real.exp (-((β - β₀) * e₀)))).mono'
    (((hEm.const_mul β).neg.exp).aestronglyMeasurable.smul hgm) (hE.mono fun x hx => ?_)
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hβ)]

/-- **Zero-temperature limit for a converging cost.** As `theorem
tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le`, for costs `Eq q` which differ from `E`
by at most `η q (1 + (E - e₀))` with `η q → 0`, at inverse temperatures `β q → ∞`. The error
`β q η q` need not vanish. -/
theorem tendsto_integral_tilted_neg_mul_of_abs_sub_le {ι : Type*} {l : Filter ι} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : X → G} {c : G}
    {Eq : ι → X → ℝ} {β η : ι → ℝ} (hEm : Measurable E) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε})
    (hg : Integrable (fun x => Real.exp (-(β₀ * E x)) • g x) μ)
    (hgc : ∀ ε > 0, ∃ δ > 0, ∀ᵐ x ∂μ, E x < e₀ + δ → ‖g x - c‖ ≤ ε)
    (hEqm : ∀ᶠ q in l, AEMeasurable (Eq q) μ)
    (hclose : ∀ᶠ q in l, ∀ᵐ x ∂μ, |Eq q x - E x| ≤ η q * (1 + (E x - e₀)))
    (hη0 : ∀ᶠ q in l, 0 ≤ η q) (hβ : Tendsto β l atTop) (hη : Tendsto η l (𝓝 0)) :
    Tendsto (fun q => ∫ x, g x ∂(μ.tilted fun x => -(β q * Eq q x))) l (𝓝 c) := by
  have : NeZero μ := ⟨fun h => by simpa [h] using hlow 1 one_pos⟩
  set d : X → ℝ := fun x => E x - e₀ with hd
  set b := max β₀ 0 with hb
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ d x := hE.mono fun x hx => sub_nonneg.2 hx
  have hdm : Measurable d := hEm.sub_const e₀
  have hmul (x : X) : Real.exp (-(b * d x)) = Real.exp (b * e₀) * Real.exp (-(b * E x)) := by
    rw [← Real.exp_add, hd]; congr 1; ring
  have hEb := integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint (le_max_left β₀ 0)
  have hdi : Integrable (fun x => Real.exp (-(b * d x))) μ := by
    simp only [hmul]; exact hEb.const_mul _
  have hgm : AEStronglyMeasurable g μ := by
    refine ((by fun_prop : AEStronglyMeasurable (fun x => Real.exp (β₀ * E x)) μ).smul
      hg.aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply', smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hdg : Integrable (fun x => Real.exp (-(b * d x)) • (g x - c)) μ := by
    have h := (integrable_exp_neg_mul_smul_of_le hEm.aemeasurable hE hg hgm (le_max_left β₀ 0)).smul
      (Real.exp (b * e₀))
    simp only [smul_sub]
    refine (h.congr (ae_of_all _ fun x => ?_)).sub (hdi.smul_const c)
    simp only [Pi.smul_apply, smul_smul, hmul]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun q => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hgc (a / 2) (half_pos ha)
  have hlim := ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left l (b * δ)
      (tendsto_neg_atTop_atBot.comp (hβ.atTop_mul_const (by positivity : 0 < δ / 4))))).const_mul
    ((∫ x, ‖Real.exp (-(b * d x)) • (g x - c)‖ ∂μ) / μ.real {x | d x < δ / 4}))
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos ha)), hEqm, hclose, hη0,
    hη.eventually (ge_mem_nhds 
      (lt_min (by positivity : 0 < δ / 16) (by norm_num : (0 : ℝ) < 1 / 4))),
    hβ.eventually_ge_atTop (max (2 * b) 0)] with q h1 hm hc h0 hsmall hβq
  have hηδ := hsmall.trans (min_le_left _ _)
  have hη1 := hsmall.trans (min_le_right _ _)
  have hβ0 : 0 ≤ β q := (le_max_right _ _).trans hβq
  have hββ : b ≤ β q * (1 - η q) := by
    nlinarith [(le_max_left (2 * b) 0).trans hβq, mul_le_mul_of_nonneg_left hη1 hβ0]
  rw [show (fun x => -(β q * Eq q x)) = fun x => -(β q * (Eq q x - e₀)) + -(β q * e₀) from
    funext fun x => by ring, Measure.tilted_add_const]
  have h2 := norm_integral_tilted_neg_mul_sub_le (d := d) (D := fun x => Eq q x - e₀) (g := g)
    (c := c) (β := β q) (η := η q) (δ := δ) (β₀ := b) hd0 hdm (hm.sub_const e₀)
    (hc.mono fun x hx => by simpa only [hd, sub_sub_sub_cancel_right] using hx)
    (le_max_right _ _) hdi hdg hgm hδ hβ0 hββ hηδ hη1 h0
    (by rw [setOf_sub_lt_eq_setOf_lt_add]; exact hlow _ (by positivity)) (half_pos ha).le
    (h.mono fun x hx hxδ => hx (by simp only [hd] at hxδ; linarith))
  have h3 : Real.exp (b * δ - β q * (δ / 4)) = Real.exp (b * δ + -(β q * (δ / 4))) := by
    rw [sub_eq_add_neg]
  simp only [Function.comp_apply, ← h3] at h1
  linarith

/-- **Zero-temperature limit of the average of an observable.** Let `E ≥ e₀` almost everywhere,
such that every sublevel set `{E < e₀ + ε}` has positive measure, and suppose that `exp (-β₀ E)` and
`exp (-β₀ E) • g` are integrable for some `β₀`. If `g` is near `c` almost everywhere where the
energy is near `e₀`, then the average of `g` under `μ.tilted (-β E)` tends to `c` as `β → ∞`. There
is no topology on the space, and `g` may be unbounded. -/
theorem tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : X → G} {c : G}
    (hEm : Measurable E) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε})
    (hg : Integrable (fun x => Real.exp (-(β₀ * E x)) • g x) μ)
    (hgc : ∀ ε > 0, ∃ δ > 0, ∀ᵐ x ∂μ, E x < e₀ + δ → ‖g x - c‖ ≤ ε) :
    Tendsto (fun β : ℝ => ∫ x, g x ∂(μ.tilted fun x => -(β * E x))) atTop (𝓝 c) := by
  exact tendsto_integral_tilted_neg_mul_of_abs_sub_le (Eq := fun _ => E) (β := id) (η := 0) hEm
    hE hint hlow hg hgc (.of_forall fun _ => hEm.aemeasurable)
    (.of_forall fun _ => ae_of_all _ fun x => by simp) (.of_forall fun _ => le_rfl) tendsto_id
    tendsto_const_nhds

/-- **The Boltzmann mean of a nonnegative cost tends to `0`.** If `d ≥ 0` a.e., `∫ exp (-β₀ d) < ∞`
for some `β₀` and every set `{d < ε}` has positive measure, then
`(∫ d e^{-β d}) / (∫ e^{-β d}) → 0` as `β → ∞`. -/
theorem tendsto_integral_mul_exp_neg_div_integral_exp_neg (hd0 : ∀ᵐ x ∂μ, 0 ≤ d x)
    (hdm : Measurable d) (hint : Integrable (fun x => Real.exp (-(β₀ * d x))) μ)
    (hpos : ∀ ε > 0, 0 < μ {x | d x < ε}) :
    Tendsto (fun β : ℝ => (∫ x, d x * Real.exp (-(β * d x)) ∂μ) /
      ∫ x, Real.exp (-(β * d x)) ∂μ) atTop (𝓝 0) := by
  have hlow : ∀ ε > 0, 0 < μ {x | d x < 0 + ε} := by simpa only [zero_add] using hpos
  have h := tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le (g := d) (c := 0) hdm hd0
    (integrable_exp_neg_mul_of_le hd0 hdm.aemeasurable hint (by linarith : β₀ ≤ β₀ + 1)) hlow
    (by simpa only [smul_eq_mul, mul_comm] using
      integrable_mul_exp_neg_mul_of_add_one_le hd0 hdm.aemeasurable hint le_rfl)
    fun ε hε => ⟨ε, hε, hd0.mono fun x hx h => by
      rw [sub_zero, Real.norm_of_nonneg hx]
      linarith only [h]⟩
  refine h.congr fun β => ?_
  rw [integral_tilted, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)

/-- **Zero-temperature limit of the mean energy.** Let `E` be measurable with `E ≥ e₀` almost
everywhere, such that every sublevel set `{E < e₀ + ε}` has positive measure (so `e₀` is the
essential infimum of `E`), and `∫ exp (-β₀ E) < ∞` for some `β₀`. Then the mean energy under the
Boltzmann measure `μ.tilted (-β E)` tends to `e₀` as `β → ∞`. -/
theorem tendsto_integral_tilted_neg_mul_atTop (hEm : Measurable E) (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) :
    Tendsto (fun β : ℝ => ∫ x, E x ∂(μ.tilted fun x => -(β * E x))) atTop (𝓝 e₀) := by
  have hd0 : ∀ᵐ x ∂μ, 0 ≤ E x - e₀ := hE.mono fun x hx => sub_nonneg.2 hx
  have hβ : β₀ ≤ β₀ + 1 := by linarith
  refine tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le hEm hE
    (integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint hβ) hlow ?_
    fun ε hε => ⟨ε, hε, hE.mono fun x hx h => ?_⟩
  · -- `E exp (-β E)` is a combination of `(E - e₀) exp (-β (E - e₀))` and `exp (-β E)`
    refine (((integrable_mul_exp_neg_mul_of_add_one_le hd0 (hEm.sub_const e₀).aemeasurable
      (integrable_exp_neg_mul_shift hint) le_rfl).mul_const (Real.exp (-((β₀ + 1) * e₀)))).add
      ((integrable_exp_neg_mul_of_le_of_ae_ge hEm.aemeasurable hE hint hβ).const_mul e₀)).congr
      (ae_of_all _ fun x => ?_)
    have h : Real.exp (-((β₀ + 1) * (E x - e₀))) * Real.exp (-((β₀ + 1) * e₀)) =
        Real.exp (-((β₀ + 1) * E x)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [Pi.add_apply, smul_eq_mul, mul_assoc, h]
    ring
  · rw [Real.norm_of_nonneg (sub_nonneg.2 hx)]
    linarith only [h]

/-- **Concentration at zero temperature.** Under the hypotheses of
`tendsto_integral_tilted_neg_mul_atTop`, the Boltzmann measure `μ.tilted (-β E)` of the set
`{E ≥ e₀ + δ}` tends to `0` as `β → ∞`, for every `δ > 0`. -/
theorem tendsto_measureReal_tilted_neg_mul_setOf_add_le (hEm : Measurable E)
    (hE : ∀ᵐ x ∂μ, e₀ ≤ E x)
    (hint : Integrable (fun x => Real.exp (-(β₀ * E x))) μ)
    (hlow : ∀ ε > 0, 0 < μ {x | E x < e₀ + ε}) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : ℝ => (μ.tilted fun x => -(β * E x)).real {x | e₀ + δ ≤ E x}) atTop (𝓝 0) := by
  have hm : MeasurableSet {x | e₀ + δ ≤ E x} := measurableSet_le measurable_const hEm
  have h := tendsto_integral_tilted_neg_mul_of_forall_ae_norm_sub_le
    (g := {x | e₀ + δ ≤ E x}.indicator (1 : X → ℝ)) (c := 0) hEm hE hint hlow
    ((hint.indicator hm).congr (ae_of_all _ fun x => by simp [indicator_apply]))
    fun ε hε => ⟨δ, hδ, ae_of_all _ fun x hx => by
      rw [indicator_of_notMem (by simpa using hx), sub_zero, norm_zero]
      exact hε.le⟩
  simpa only [integral_indicator_one hm] using h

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
    have hlow := measureReal_mul_exp_le_integral_exp (hZ β hβ)
      (measurableSet_lt hdm measurable_const) hSfin.ne
      fun x hx => neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt hx) hβ0.le)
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
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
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
