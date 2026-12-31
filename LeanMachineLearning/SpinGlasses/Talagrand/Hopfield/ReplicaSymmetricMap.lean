/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import TauCeti.Analysis.Real.Sqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates

/-!
# The map of the replica-symmetric equations of the Hopfield model

The replica-symmetric equations of the Hopfield model at load `α`, inverse temperature `β` and
field `h` are (Talagrand, *Mean Field Models for Spin Glasses*, Volume II, (10.3)-(10.5))
`q = 𝔼 tanh² (β (z √r + μ) + h)`, `μ = 𝔼 tanh (β (z √r + μ) + h)` and
`r = α q / (1 - β (1 - q))²`. Here the patterns other than the first one have a coupling `b ≤ β` of
their own: `Y = b √r z + β μ + h` and `r = α q / (1 - b (1 - q))²`. The Hopfield model is the case
`b = β`. In the coordinates `μ` and `t = b √r`, the standard deviation of the random field, the
equations say that `(μ, t)` is a fixed point of the map `hopfieldRSMap α β b h`. The coordinate `t`
replaces `r` because the map is smooth in `t` up to `t = 0`, so a load `α = 0` or a coupling `b = 0`
needs no separate treatment, and because the map contracts in the maximum distance of `ℝ × ℝ`.

## Main results

* `SpinGlasses.hopfieldRSMap`: the map.
* `SpinGlasses.exists_const_hopfieldRSMap_contraction`: if `m = tanh (β m + h) > 0`, then in the
  admissible region (10.1) of Volume II the map sends a rectangle around `(m, 0)` into itself and
  contracts there with ratio `1 - m² / 4`, for every coupling `b ∈ [0, β]`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.2 and 10.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-- The map of the replica-symmetric equations of the Hopfield model at load `α`, inverse
temperature `β`, coupling `b` of the patterns other than the first one, and field `h`, in the
coordinates `p = (μ, t)` with `t = b √r`: with `Q = 𝔼 tanh² (t z + β μ + h)`, its value is
`(𝔼 tanh (t z + β μ + h), b √(α Q) / (1 - b (1 - Q)))`. The Hopfield model has `b = β`. -/
noncomputable def hopfieldRSMap (α β b h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ∂gaussianReal 0 1,
    b * √(α * ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1) /
      (1 - b * (1 - ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1)))

/-- The defining formula of `hopfieldRSMap`. -/
theorem hopfieldRSMap_def (α β b h : ℝ) (p : ℝ × ℝ) :
    hopfieldRSMap α β b h p =
      (∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ∂gaussianReal 0 1,
        b * √(α * ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1) /
          (1 - b * (1 - ∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1))) :=
  (rfl)

/-- Lipschitz estimate for `Q ↦ √Q / (1 - β (1 - Q))` on `[s₀², s₁²]`, where the denominator is at
least `D₀ > 0`. -/
theorem abs_sqrt_div_sub_sqrt_div_le {β s₀ s₁ D₀ Q Q' : ℝ} (hβ : 0 ≤ β) (hs₀ : 0 < s₀)
    (hs₁ : 0 ≤ s₁) (hD₀ : 0 < D₀) (hQ : s₀ ^ 2 ≤ Q) (hQ' : s₀ ^ 2 ≤ Q') (hQ₁ : Q' ≤ s₁ ^ 2)
    (hD : D₀ ≤ 1 - β * (1 - Q)) (hD' : D₀ ≤ 1 - β * (1 - Q')) :
    |√Q / (1 - β * (1 - Q)) - √Q' / (1 - β * (1 - Q'))| ≤
      (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * |Q - Q'| := by
  set D := 1 - β * (1 - Q) with hDdef
  set D' := 1 - β * (1 - Q') with hDdef'
  have hDp : 0 < D := hD₀.trans_le hD
  have hDp' : 0 < D' := hD₀.trans_le hD'
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans hQ
  have hQ0' : 0 ≤ Q' := (sq_nonneg _).trans hQ'
  have hr : s₀ ≤ √Q := Real.le_sqrt_of_sq_le hQ
  have hr' : s₀ ≤ √Q' := Real.le_sqrt_of_sq_le hQ'
  have hr₁ : √Q' ≤ s₁ := Real.sqrt_le_iff.2 ⟨hs₁, hQ₁⟩
  have hsub : |√Q - √Q'| ≤ 1 / (2 * s₀) * |Q - Q'| := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity),
      ← Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt Q Q' hQ0 hQ0']
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hid : √Q / D - √Q' / D' = (√Q - √Q') / D + √Q' * (β * (Q' - Q)) / (D * D') := by
    field_simp
    rw [hDdef, hDdef']
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_div, abs_mul, abs_of_pos hDp, abs_of_pos hDp', abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg hβ, abs_sub_comm Q' Q]
  have e1 : |√Q - √Q'| / D ≤ 1 / (2 * s₀) * |Q - Q'| / D₀ :=
    div_le_div₀ (by positivity) hsub hD₀ hD
  have e2 : √Q' * (β * |Q - Q'|) / (D * D') ≤ s₁ * (β * |Q - Q'|) / (D₀ * D₀) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hr₁ (by positivity)) (by positivity)
      (mul_le_mul hD hD' hD₀.le hDp.le)
  refine (add_le_add e1 e2).trans_eq ?_
  field_simp

/-- For `0 ≤ b ≤ β`, the standard deviation `b √(α Q) / (1 - b (1 - Q))` is Lipschitz in the
overlap `Q ∈ [s₀², s₁²]`, with a constant that does not depend on `b`. -/
theorem abs_mul_sqrt_mul_div_sub_le {α β b s₀ s₁ D₀ Q Q' : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b)
    (hb : b ≤ β) (hs₀ : 0 < s₀) (hs₁ : 0 ≤ s₁) (hD₀ : 0 < D₀) (hQ : s₀ ^ 2 ≤ Q)
    (hQ' : s₀ ^ 2 ≤ Q') (hQ₁ : Q' ≤ s₁ ^ 2) (hD : D₀ ≤ 1 - b * (1 - Q))
    (hD' : D₀ ≤ 1 - b * (1 - Q')) :
    |b * √(α * Q) / (1 - b * (1 - Q)) - b * √(α * Q') / (1 - b * (1 - Q'))| ≤
      β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * |Q - Q'| := by
  have hβ : 0 ≤ β := hb0.trans hb
  have h1 := abs_sqrt_div_sub_sqrt_div_le hb0 hs₀ hs₁ hD₀ hQ hQ' hQ₁ hD hD'
  calc _ = b * √α * |√Q / (1 - b * (1 - Q)) - √Q' / (1 - b * (1 - Q'))| := by
        rw [Real.sqrt_mul hα, Real.sqrt_mul hα]
        conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ b * √α), ← abs_mul]
        congr 1
        ring
    _ ≤ b * √α * ((1 / (2 * s₀ * D₀) + s₁ * b / D₀ ^ 2) * |Q - Q'|) := by gcongr
    _ ≤ β * √α * ((1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * |Q - Q'|) := by gcongr
    _ = _ := by ring

/-- For `0 ≤ b ≤ β`, the denominator `1 - b x` is positive if `1 - β x` is, and
`b y / (1 - b x)` increases with `b` for `y ≥ 0`. -/
private theorem one_sub_mul_pos_and_mul_div_le {b β x y : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ β)
    (hD : 0 < 1 - β * x) (hy : 0 ≤ y) :
    0 < 1 - b * x ∧ b * y / (1 - b * x) ≤ β * y / (1 - β * x) := by
  have h1 : 0 < 1 - b * x := by
    rcases le_total 0 x with hx | hx
    · linarith [mul_le_mul_of_nonneg_right hb hx]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hb0 hx]
  refine ⟨h1, (div_le_div_iff₀ h1 hD).2 ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hb hy]

/-- An upper bound `K₀` of `𝔼 cosh⁻²` with `β K₀ ≤ 1 - D₀` gives a lower bound of the denominator
`1 - b (1 - 𝔼 tanh²)` for `0 ≤ b ≤ β`. -/
private theorem nonneg_and_le_one_sub_mul {b β K₀ D₀ a t : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ β)
    (hβK : β * K₀ ≤ 1 - D₀) (h : ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₀) :
    0 ≤ K₀ ∧ D₀ ≤ 1 - b * (1 - ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1) := by
  have h1 : 0 ≤ K₀ := (integral_nonneg fun z => sub_nonneg.2
    (abs_le.1 (Real.abs_tanh_sq_le_one _)).2).trans h
  rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h
  exact ⟨h1, by linarith [mul_le_mul_of_nonneg_left h hb0, mul_le_mul_of_nonneg_right hb h1]⟩

/-- **Contraction of `hopfieldRSMap` from bounds of the Gaussian averages.** On the rectangle
`μ ∈ [μ₀, μ₁]`, `t ∈ [0, τ]`, suppose `𝔼 cosh⁻² ≤ K₀`, `𝔼 |tanh| cosh⁻² ≤ K₁` and
`|𝔼 (tanh²)''| ≤ K₂`, with `β K₀ ≤ 1 - D₀` and `s₀² ≤ 𝔼 tanh² ≤ s₁²`. If the two rows of the
matrix of Lipschitz constants have sum at most `ρ`, then the map contracts distances by `ρ`. -/
private theorem dist_hopfieldRSMap_le {α β b h μ₀ μ₁ τ K₀ K₁ K₂ s₀ s₁ D₀ ρ : ℝ} (hα : 0 ≤ α)
    (hb0 : 0 ≤ b) (hb : b ≤ β) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs₀ : 0 < s₀) (hs₁ : 0 ≤ s₁)
    (hD₀ : 0 < D₀) (hβK : β * K₀ ≤ 1 - D₀)
    (h₀ : ∀ a ∈ Icc (β * μ₀ + h) (β * μ₁ + h), ∀ t ∈ Icc 0 τ,
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₀)
    (h₁ : ∀ a ∈ Icc (β * μ₀ + h) (β * μ₁ + h), ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₁)
    (h₂ : ∀ a ∈ Icc (β * μ₀ + h) (β * μ₁ + h), ∀ t ∈ Icc 0 τ,
      |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
        ∂gaussianReal 0 1| ≤ K₂)
    (hQ : ∀ a ∈ Icc (β * μ₀ + h) (β * μ₁ + h), ∀ t ∈ Icc 0 τ,
      s₀ ^ 2 ≤ ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ∧
        ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ≤ s₁ ^ 2)
    (hρ₁ : β * K₀ + 2 * τ * K₁ ≤ ρ)
    (hρ₂ : β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * (2 * β * K₁ + τ * K₂) ≤ ρ)
    {p p' : ℝ × ℝ} (hp : p ∈ Icc (μ₀, 0) (μ₁, τ)) (hp' : p' ∈ Icc (μ₀, 0) (μ₁, τ)) :
    dist (hopfieldRSMap α β b h p') (hopfieldRSMap α β b h p) ≤ ρ * dist p' p := by
  have hβ : 0 ≤ β := hb0.trans hb
  obtain ⟨μ, t⟩ := p
  obtain ⟨μ', t'⟩ := p'
  have hbox {x y : ℝ} (hx : (x, y) ∈ Icc (μ₀, 0) (μ₁, τ)) :
      β * x + h ∈ Icc (β * μ₀ + h) (β * μ₁ + h) ∧ y ∈ Icc 0 τ :=
    ⟨⟨by linarith [mul_le_mul_of_nonneg_left hx.1.1 hβ],
      by linarith [mul_le_mul_of_nonneg_left hx.2.1 hβ]⟩, hx.1.2, hx.2.2⟩
  obtain ⟨ha, ht⟩ := hbox hp
  obtain ⟨ha', ht'⟩ := hbox hp'
  have hτ : 0 ≤ τ := ht.1.trans ht.2
  set d := dist (μ', t') (μ, t) with hd
  have hdμ : |μ' - μ| ≤ d := le_max_left _ _
  have hdt : |t' - t| ≤ d := le_max_right _ _
  have hd0 : 0 ≤ d := dist_nonneg
  have hda : |β * μ' + h - (β * μ + h)| ≤ β * d := by
    rw [show β * μ' + h - (β * μ + h) = β * (μ' - μ) by ring, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hdμ hβ
  obtain ⟨hK₀, hD₁⟩ := nonneg_and_le_one_sub_mul hb0 hb hβK (h₀ _ ha _ ht)
  obtain ⟨-, hD₂⟩ := nonneg_and_le_one_sub_mul hb0 hb hβK (h₀ _ ha' _ ht')
  have e1 := abs_integral_tanh_mul_add_gaussianReal_sub_le h₀ h₁ ha ha' ht ht'
  have e2 := abs_integral_tanh_sq_mul_add_gaussianReal_sub_le h₁ h₂ ha ha' ht ht'
  obtain ⟨hQ₁, hQ₂⟩ := And.intro (hQ _ ha _ ht) (hQ _ ha' _ ht')
  refine max_le ?_ ?_
  · simp only [hopfieldRSMap_def, Real.dist_eq]
    calc _ ≤ K₀ * (β * d) + 2 * τ * K₁ * d := e1.trans (by gcongr)
      _ = (β * K₀ + 2 * τ * K₁) * d := by ring
      _ ≤ ρ * d := mul_le_mul_of_nonneg_right hρ₁ hd0
  · simp only [hopfieldRSMap_def, Real.dist_eq]
    set Q := ∫ z, Real.tanh (t * z + (β * μ + h)) ^ 2 ∂gaussianReal 0 1
    set Q' := ∫ z, Real.tanh (t' * z + (β * μ' + h)) ^ 2 ∂gaussianReal 0 1
    calc _ ≤ β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * |Q' - Q| :=
          abs_mul_sqrt_mul_div_sub_le hα hb0 hb hs₀ hs₁ hD₀ hQ₂.1 hQ₁.1 hQ₁.2 hD₂ hD₁
      _ ≤ β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) *
          (2 * K₁ * (β * d) + τ * K₂ * d) := by
          have h3 : |Q' - Q| ≤ 2 * K₁ * (β * d) + τ * K₂ * d := e2.trans (by gcongr)
          gcongr
      _ = β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * (2 * β * K₁ + τ * K₂) * d := by ring
      _ ≤ ρ * d := mul_le_mul_of_nonneg_right hρ₂ hd0

/-- **The rectangle on which the replica-symmetric map contracts.** For the root `m = tanh (β m +
h)` and a coupling `b ∈ [0, β]`, the map `hopfieldRSMap α β b h` sends the rectangle
`|μ - m| ≤ m / 40`, `0 ≤ t ≤ τ` into its part `|μ - m| < m / 40`, `0 ≤ t < τ`, and contracts there
with ratio `1 - m² / 4`. The last two fields connect the rectangle with the neighbourhood (10.6) of
Talagrand's Volume II: the overlap `Q` of every point of the rectangle satisfies
`|Q - m²| ≤ m² / (2 β²)`, and every overlap `q` in this range has a positive denominator
`1 - β (1 - q)` and gives a standard deviation at most `τ`. -/
structure IsHopfieldRSContraction (α β b h m τ : ℝ) : Prop where
  /-- The coupling of the patterns other than the first one is at most `β`. -/
  coupling_mem : b ∈ Icc 0 β
  /-- The image of the rectangle stays away from the sides `|μ - m| = m / 40` and `t = τ`. -/
  image_lt : ∀ p ∈ Icc (m - m / 40, 0) (m + m / 40, τ),
    |(hopfieldRSMap α β b h p).1 - m| < m / 40 ∧
      0 ≤ (hopfieldRSMap α β b h p).2 ∧ (hopfieldRSMap α β b h p).2 < τ
  /-- The map contracts on the rectangle. -/
  dist_le : ∀ p ∈ Icc (m - m / 40, 0) (m + m / 40, τ), ∀ p' ∈ Icc (m - m / 40, 0) (m + m / 40, τ),
    dist (hopfieldRSMap α β b h p) (hopfieldRSMap α β b h p') ≤ (1 - m ^ 2 / 4) * dist p p'
  /-- The overlap of a point of the rectangle is close to `m²`. -/
  abs_overlap_sub_le : ∀ p ∈ Icc (m - m / 40, 0) (m + m / 40, τ),
    |∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 - m ^ 2| ≤
      m ^ 2 / (2 * β ^ 2)
  /-- An overlap close to `m²` gives an admissible standard deviation. -/
  sqrt_div_lt : ∀ q, |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2) →
    0 < 1 - β * (1 - q) ∧ b * √(α * q) / (1 - b * (1 - q)) < τ

/-- The denominator `1 - b (1 - q)` is positive for an overlap `q` close to `m²`. -/
theorem IsHopfieldRSContraction.one_sub_mul_pos {α β b h m τ q : ℝ}
    (hC : IsHopfieldRSContraction α β b h m τ) (hq : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)) :
    0 < 1 - b * (1 - q) :=
  (one_sub_mul_pos_and_mul_div_le hC.coupling_mem.1 hC.coupling_mem.2 (hC.sqrt_div_lt q hq).1
    zero_le_one).1

/-- The rectangle is invariant. -/
theorem IsHopfieldRSContraction.mapsTo {α β b h m τ : ℝ}
    (hC : IsHopfieldRSContraction α β b h m τ) :
    MapsTo (hopfieldRSMap α β b h) (Icc (m - m / 40, 0) (m + m / 40, τ))
      (Icc (m - m / 40, 0) (m + m / 40, τ)) := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := hC.image_lt p hp
  exact ⟨⟨by linarith [(abs_lt.1 h1).1], h2⟩, by linarith [(abs_lt.1 h1).2], h3.le⟩

/-- `IsHopfieldRSContraction` from bounds of the Gaussian averages on the rectangle and from
inequalities between the constants. -/
private theorem isHopfieldRSContraction_of_bounds {α β b h m τ K₀ K₁ K₂ s₀ s₁ D₀ : ℝ} (hα : 0 ≤ α)
    (hb : b ∈ Icc 0 β) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) (hτ : 0 ≤ τ) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hs₀ : 0 < s₀) (hs₁ : 0 ≤ s₁) (hD₀ : 0 < D₀) (hβK : β * K₀ ≤ 1 - D₀)
    (h₀ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₀)
    (h₁ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ K₁)
    (h₂ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
        ∂gaussianReal 0 1| ≤ K₂)
    (hQ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      |∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2) ∧
      s₀ ^ 2 ≤ ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ∧
        ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ≤ s₁ ^ 2)
    (hρ₁ : β * K₀ + 2 * τ * K₁ ≤ 1 - m ^ 2 / 4)
    (hρ₂ : β * √α * (1 / (2 * s₀ * D₀) + s₁ * β / D₀ ^ 2) * (2 * β * K₁ + τ * K₂) ≤ 1 - m ^ 2 / 4)
    (hself : β * K₀ * (m / 40) + 2 * τ * K₁ * τ < m / 40)
    (hsqrt : ∀ q, |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2) →
      0 < 1 - β * (1 - q) ∧ β * √(α * q) / (1 - β * (1 - q)) < τ) :
    IsHopfieldRSContraction α β b h m τ := by
  have hβ : 0 ≤ β := hb.1.trans hb.2
  have hbox {p : ℝ × ℝ} (hp : p ∈ Icc (m - m / 40, 0) (m + m / 40, τ)) :
      β * p.1 + h ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h) ∧ p.2 ∈ Icc 0 τ :=
    ⟨⟨by linarith [mul_le_mul_of_nonneg_left hp.1.1 hβ],
      by linarith [mul_le_mul_of_nonneg_left hp.2.1 hβ]⟩, hp.1.2, hp.2.2⟩
  have hc : ((m, 0) : ℝ × ℝ) ∈ Icc (m - m / 40, 0) (m + m / 40, τ) :=
    ⟨⟨by simp only; linarith, le_rfl⟩, by simp only; linarith, hτ⟩
  have hov : ∀ p ∈ Icc (m - m / 40, 0) (m + m / 40, τ),
      |∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ^ 2 ∂gaussianReal 0 1 - m ^ 2| ≤
        m ^ 2 / (2 * β ^ 2) := fun p hp => (hQ _ (hbox hp).1 _ (hbox hp).2).1
  have hsqrt' (q : ℝ) (hq : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)) :
      0 < 1 - b * (1 - q) ∧ b * √(α * q) / (1 - b * (1 - q)) < τ :=
    (one_sub_mul_pos_and_mul_div_le hb.1 hb.2 (hsqrt q hq).1 (Real.sqrt_nonneg _)).imp_right
      fun h1 => h1.trans_lt (hsqrt q hq).2
  refine ⟨hb, fun p hp => ?_, fun p hp p' hp' => ?_, hov,
    fun q hq => ⟨(hsqrt q hq).1, (hsqrt' q hq).2⟩⟩
  · have hμ : |p.1 - m| ≤ m / 40 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.2.1]⟩
    have hK₀ : 0 ≤ K₀ := (integral_nonneg fun z => sub_nonneg.2
      (abs_le.1 (Real.abs_tanh_sq_le_one _)).2).trans (h₀ _ (hbox hp).1 _ (hbox hp).2)
    have e1 := abs_integral_tanh_mul_add_gaussianReal_sub_le h₀ h₁ (hbox hc).1 (hbox hp).1
      (hbox hc).2 (hbox hp).2
    simp only [zero_mul, zero_add, hroot, integral_const, probReal_univ, one_smul,
      sub_zero] at e1
    have e2 : |∫ z, Real.tanh (p.2 * z + (β * p.1 + h)) ∂gaussianReal 0 1 - m| < m / 40 := by
      refine e1.trans_lt (lt_of_le_of_lt ?_ hself)
      rw [show β * p.1 + h - (β * m + h) = β * (p.1 - m) by ring, abs_mul, abs_of_nonneg hβ,
        abs_of_nonneg hp.1.2]
      calc K₀ * (β * |p.1 - m|) + 2 * τ * K₁ * p.2 ≤ K₀ * (β * (m / 40)) + 2 * τ * K₁ * τ := by
            gcongr; exact hp.2.2
        _ = _ := by ring
    obtain ⟨hD, hle⟩ := hsqrt' _ (hov p hp)
    have hb0 := hb.1
    rw [hopfieldRSMap_def]
    exact ⟨e2, by positivity, hle⟩
  · exact dist_hopfieldRSMap_le hα hb.1 hb.2 hK₁ hK₂ hs₀ hs₁ hD₀ hβK h₀ h₁ h₂
      (fun a ha t ht => (hQ a ha t ht).2) hρ₁ hρ₂ hp' hp

/-- At moderate temperature the overlap is within `0.105 m²` of `m²` on the rectangle. -/
private theorem abs_overlap_sub_sq_le_of_le_two {β h m : ℝ} (hβ₂ : β ≤ 2)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) {a t : ℝ}
    (ha : a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h)) (ht : t ∈ Icc 0 (m / 25)) :
    |∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - m ^ 2| ≤ 21 / 200 * m ^ 2 := by
  have h1 := abs_integral_tanh_sq_mul_add_gaussianReal_sub_sq_le t a (β * m + h)
  rw [hroot, abs_of_pos hm] at h1
  have hab : |a - (β * m + h)| ≤ m / 20 := by
    have : β * (m / 40) ≤ 2 * (m / 40) := by gcongr
    exact abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h2 : (a - (β * m + h)) ^ 2 ≤ (m / 20) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hab).1])
    (abs_le.1 hab).2
  have h3 : t ^ 2 ≤ (m / 25) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
  have h4 : 2 * m * |a - (β * m + h)| ≤ 2 * m * (m / 20) := by gcongr
  refine h1.trans ?_
  linarith [sq_nonneg m]

/-- The second row of the matrix of Lipschitz constants at moderate temperature. -/
private theorem overlap_row_le_of_le_two {α β m : ℝ} (hβ0 : 0 ≤ β) (hβ₂ : β ≤ 2) (hm : 0 < m)
    (hm1 : m ≤ 1) (hsα : √α ≤ m ^ 2 / 1000) :
    β * √α * (1 / (2 * (47 / 50 * m) * (9 / 20 * m ^ 2)) +
      53 / 50 * m * β / (9 / 20 * m ^ 2) ^ 2) * (2 * β * (11 / 10 * m) + m / 25 * 2) ≤
      1 - m ^ 2 / 4 := by
  have e1 : β * √α ≤ 2 * (m ^ 2 / 1000) := mul_le_mul hβ₂ hsα (Real.sqrt_nonneg _) zero_le_two
  have e2 : 1 / (2 * (47 / 50 * m) * (9 / 20 * m ^ 2)) +
      53 / 50 * m * β / (9 / 20 * m ^ 2) ^ 2 ≤ 12 / m ^ 3 := by
    have : 53 / 50 * m * β ≤ 53 / 50 * m * 2 := by gcongr
    calc _ ≤ 1 / (2 * (47 / 50 * m) * (9 / 20 * m ^ 2)) +
          53 / 50 * m * 2 / (9 / 20 * m ^ 2) ^ 2 := by gcongr
      _ = (1 / (2 * (47 / 50) * (9 / 20)) + 53 / 50 * 2 / (9 / 20) ^ 2) / m ^ 3 := by
          field_simp
      _ ≤ _ := by gcongr; norm_num
  have e3 : 2 * β * (11 / 10 * m) + m / 25 * 2 ≤ 9 / 2 * m := by
    linarith [mul_le_mul_of_nonneg_right hβ₂ hm.le]
  calc _ ≤ 2 * (m ^ 2 / 1000) * (12 / m ^ 3) * (9 / 2 * m) := by gcongr
    _ = 108 / 1000 := by field_simp; ring
    _ ≤ _ := by linarith [pow_le_one₀ (n := 2) hm.le hm1]

/-- At moderate temperature, an overlap close to `m²` gives a standard deviation below
`m / 25`. -/
private theorem sqrt_div_le_of_le_two {α β m q : ℝ} (hα : 0 ≤ α) (hβ : 1 < β) (hβ₂ : β ≤ 2)
    (hm : 0 < m) (hgap : 2 / 3 * m ^ 2 ≤ 1 - β * (1 - m ^ 2)) (hsα : √α ≤ m ^ 2 / 1000)
    (hq : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)) :
    0 < 1 - β * (1 - q) ∧ β * √(α * q) / (1 - β * (1 - q)) < m / 25 := by
  have hβ0 : 0 < β := by linarith
  have hm2 : 0 < m ^ 2 := by positivity
  have hq1 : m ^ 2 / (2 * β ^ 2) ≤ m ^ 2 / (2 * β) := by
    gcongr
    exact le_self_pow₀ hβ.le two_ne_zero
  have hq2 : β * (m ^ 2 / (2 * β)) = m ^ 2 / 2 := by field_simp
  have hq3 : m ^ 2 / (2 * β) ≤ m ^ 2 / 2 := by
    gcongr
    linarith
  have hD : m ^ 2 / 6 ≤ 1 - β * (1 - q) := by
    have := mul_le_mul_of_nonneg_left ((abs_le.1 (hq.trans hq1)).1) hβ0.le
    linarith
  have hq0 : √q ≤ 5 / 4 * m := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [(abs_le.1 (hq.trans (hq1.trans hq3))).2]
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith), Real.sqrt_mul hα]
  calc β * (√α * √q) ≤ 2 * (m ^ 2 / 1000 * (5 / 4 * m)) := by gcongr
    _ < m / 25 * (m ^ 2 / 6) := by
        have : 0 < m ^ 3 := by positivity
        linarith
    _ ≤ _ := by gcongr

/-- **The contraction at moderate temperature**, `1 < β ≤ 2` and `α ≤ m⁴ / 10⁶`, with
`τ = m / 25`. -/
theorem isHopfieldRSContraction_of_le_two {α β b h m : ℝ} (hb : b ∈ Icc 0 β) (hα : 0 ≤ α)
    (hβ : 1 < β) (hβ₂ : β ≤ 2) (hh : 0 ≤ h) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m)
    (hload : α ≤ m ^ 4 / 10 ^ 6) : IsHopfieldRSContraction α β b h m (m / 25) := by
  have hβ0 : 0 < β := by linarith
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hm2 : 0 < m ^ 2 := by positivity
  have hgap := Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have hsα : √α ≤ m ^ 2 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hload.trans_eq (by ring)⟩
  have hβm := mul_le_mul_of_nonneg_right hβ₂ hm2.le
  have hβK : β * (1 - m ^ 2 + 21 / 200 * m ^ 2) ≤ 1 - 9 / 20 * m ^ 2 := by linarith
  refine isHopfieldRSContraction_of_bounds (K₀ := 1 - m ^ 2 + 21 / 200 * m ^ 2)
    (K₁ := 11 / 10 * m) (K₂ := 2) (s₀ := 47 / 50 * m) (s₁ := 53 / 50 * m)
    (D₀ := 9 / 20 * m ^ 2) hα hb hm hroot (by positivity) (by positivity) zero_le_two
    (by positivity) (by positivity) (by positivity) hβK (fun a ha t ht => ?_)
    (fun a ha t ht => ?_) (fun a _ t _ => abs_integral_tanh_sq_second_deriv_gaussianReal_le_two t a)
    (fun a ha t ht => ?_) (by linarith)
    (overlap_row_le_of_le_two hβ0.le hβ₂ hm hm1.le hsα) ?_
    fun q hq => sqrt_div_le_of_le_two hα hβ hβ₂ hm hgap hsα hq
  · rw [integral_one_sub_tanh_sq_mul_add_gaussianReal]
    linarith [(abs_le.1 (abs_overlap_sub_sq_le_of_le_two hβ₂ hm hroot ha ht)).1]
  · refine (integral_abs_tanh_mul_one_sub_tanh_sq_gaussianReal_le hm t a).trans ?_
    have h1 := (abs_le.1 (abs_overlap_sub_sq_le_of_le_two hβ₂ hm hroot ha ht)).2
    calc _ ≤ (221 / 200 * m ^ 2) / (2 * m) + m / 2 := by gcongr; linarith
      _ = (221 / 400 + 1 / 2) * m := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  · have h1 := abs_overlap_sub_sq_le_of_le_two hβ₂ hm hroot ha ht
    refine ⟨h1.trans ?_, by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
    rw [le_div_iff₀ (by positivity)]
    have : β ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hβ0.le hβ₂ 2
    linarith [mul_le_mul_of_nonneg_left this hm2.le]
  · have h2 := mul_le_mul_of_nonneg_right hβK (by positivity : 0 ≤ m / 40)
    have h3 : 0 < m ^ 3 := by positivity
    linarith

/-- `e^{3.4} ≥ 28.7`. -/
private theorem le_exp_seventeen_fifths : (287 / 10 : ℝ) ≤ Real.exp (17 / 5) := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.exp_pos _).le ?_
  rw [← Real.exp_natCast_mul]
  calc (287 / 10 : ℝ) ^ 5 ≤ 2.7182818283 ^ 17 := by norm_num
    _ ≤ Real.exp 1 ^ 17 := by gcongr; exact Real.exp_one_gt_d9.le
    _ = _ := by rw [← Real.exp_natCast_mul]; norm_num

/-- For `β ≥ 2` the positive root of `m = tanh (β m + h)`, `h ≥ 0`, is at least `0.9`. -/
private theorem nine_tenths_le_of_root {β h m : ℝ} (hβ : 2 ≤ β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) : 9 / 10 ≤ m := by
  by_contra! hlt
  have h1 := Real.tanh_mul_add_sub_self_neg_of_root_lt hh hm hroot hlt
  have h2 : Real.tanh (9 / 5) ≤ Real.tanh (β * (9 / 10) + h) :=
    Real.tanh_strictMono.monotone (by linarith)
  have h3 := Real.one_sub_tanh_sq_le (9 / 5)
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5)] at h3
  have h4 : Real.exp (-(2 * (9 / 5))) ≤ 10 / 287 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans (by norm_num) (le_exp_seventeen_fifths.trans (Real.exp_le_exp.2 ?_))
    norm_num
  have h5 : 0 ≤ Real.tanh (9 / 5) := Real.tanh_nonneg_iff.2 (by norm_num)
  nlinarith

/-- The bound `w = 4 e^{-1.7 β} + β^{-12}` of `𝔼 cosh⁻²` at low temperature satisfies `β w ≤ 0.28`
and `β⁴ w ≤ 12`. -/
private theorem low_temperature_error_le {β : ℝ} (hβ : 2 ≤ β) :
    β * (4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹) ≤ 7 / 25 ∧
      β ^ 4 * (4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹) ≤ 12 := by
  have hβ0 : 0 < β := by linarith
  have hinv (n : ℕ) : (β ^ n)⁻¹ ≤ (2 ^ n)⁻¹ := by gcongr
  constructor
  · have h1 : 287 / 20 * β ≤ Real.exp (17 / 10 * β) := by
      calc 287 / 20 * β ≤ 287 / 10 * (17 / 10 * (β - 2) + 1) := by linarith
        _ ≤ Real.exp (17 / 5) * Real.exp (17 / 10 * (β - 2)) :=
            mul_le_mul le_exp_seventeen_fifths (Real.add_one_le_exp _) (by linarith)
              (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h2 : β * Real.exp (-(17 / 10 * β)) ≤ 20 / 287 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h3 : β * (β ^ 12)⁻¹ = (β ^ 11)⁻¹ := by field_simp
    have h4 := hinv 11
    rw [mul_add, h3]
    norm_num at h4 ⊢
    linarith
  · have h1 := Real.pow_div_factorial_le_exp (17 / 10 * β) (by positivity) 4
    have h2 : β ^ 4 * Real.exp (-(17 / 10 * β)) ≤ 24 / (17 / 10) ^ 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
      norm_num [Nat.factorial]
      ring
    have h3 : β ^ 4 * (β ^ 12)⁻¹ = (β ^ 8)⁻¹ := by field_simp
    have h4 := hinv 8
    rw [mul_add, h3]
    norm_num at h2 h4 ⊢
    linarith

/-- At low temperature `𝔼 cosh⁻² ≤ 4 e^{-1.7 β} + β^{-12}` on the rectangle whose height is
`τ = β / √(32000 log β)`. -/
private theorem integral_one_sub_tanh_sq_le_of_two_le {β h m : ℝ} (hβ : 2 ≤ β) (hh : 0 ≤ h)
    (hm : 9 / 10 ≤ m) {a t : ℝ} (ha : β * (m - m / 40) + h ≤ a)
    (ht : t ∈ Icc 0 (β / √(32000 * Real.log β))) :
    ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤
      4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹ := by
  have hβ0 : 0 < β := by linarith
  have hlog : 0 < Real.log β := Real.log_pos (by linarith)
  have hs : 0 < √(32000 * Real.log β) := Real.sqrt_pos.2 (by positivity)
  have hx : t * (11 / 400 * √(32000 * Real.log β)) ≤ a - 17 / 20 * β := by
    have h1 := mul_le_mul_of_nonneg_right ht.2 (by positivity :
      0 ≤ 11 / 400 * √(32000 * Real.log β))
    have h2 : β / √(32000 * Real.log β) * (11 / 400 * √(32000 * Real.log β)) = 11 / 400 * β := by
      field_simp
    have h3 : β * (9 / 10) ≤ β * m := by gcongr
    linarith
  have h1 := integral_one_sub_tanh_sq_mul_add_gaussianReal_le ht.1 (by positivity) hx
  refine h1.trans (add_le_add (le_of_eq (by ring_nf)) ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul_log hβ0, ← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- The overlap estimates at low temperature. -/
private theorem overlap_bounds_of_two_le {β h m τ w : ℝ} (hβ : 2 ≤ β) (hm : 9 / 10 ≤ m)
    (hm1 : m ≤ 1) (hroot : Real.tanh (β * m + h) = m) (hτ : 0 ≤ τ) (hτβ : τ ≤ β / 148)
    (hw : β * w ≤ 7 / 25) (hw₄ : β ^ 4 * w ≤ 12) (hw0 : 0 ≤ w)
    (h₀ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ w)
    (h₁ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ w)
    (h₂ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
        ∂gaussianReal 0 1| ≤ 4 * w)
    {a t : ℝ} (ha : a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h)) (ht : t ∈ Icc 0 τ) :
    |∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2) ∧
      (9 / 10) ^ 2 ≤ ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ∧
        ∫ z, Real.tanh (t * z + a) ^ 2 ∂gaussianReal 0 1 ≤ 1 ^ 2 := by
  have hβ0 : 0 < β := by linarith
  have hβm : β * (m / 40) ≤ β * (1 / 40) := by gcongr
  have hβm0 : 0 ≤ β * (m / 40) := by positivity
  have h1 := abs_integral_tanh_sq_mul_add_gaussianReal_sub_le h₁ h₂
    (a := β * m + h) (a' := a) (t := 0) (t' := t) ⟨by linarith, by linarith⟩ ha
    ⟨le_rfl, hτ⟩ ht
  simp only [zero_mul, zero_add, hroot, integral_const, probReal_univ, one_smul, sub_zero,
    abs_of_nonneg ht.1] at h1
  have hda : |a - (β * m + h)| ≤ β * (1 / 40) :=
    abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ht0 : 0 ≤ t := ht.1
  have hsum : 2 * w * |a - (β * m + h)| + τ * (4 * w) * t ≤
      2 * w * (β * (1 / 40)) + β / 148 * (4 * w) * (β / 148) := by
    gcongr
    exact ht.2.trans hτβ
  have hw₃ : β ^ 3 * w ≤ 6 := by
    have := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ β ^ 3 * w)
    linarith
  refine ⟨h1.trans (hsum.trans ?_), ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have : (9 / 10) ^ 2 ≤ m ^ 2 := by gcongr
    linarith
  · have h3 := h₀ a ha t ht
    rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h3
    linarith [mul_le_mul_of_nonneg_right hβ hw0]
  · have h3 : 0 ≤ ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 :=
      integral_nonneg fun z => sub_nonneg.2 (abs_le.1 (Real.abs_tanh_sq_le_one _)).2
    rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h3
    linarith

/-- At low temperature, an overlap close to `m²` gives a standard deviation below `τ` as soon as
`β √α ≤ 0.18 τ`. -/
private theorem sqrt_div_le_of_two_le {α β m τ q : ℝ} (hα : 0 ≤ α) (hβ : 2 ≤ β) (hm1 : m ^ 2 ≤ 1)
    (hgap : β * (1 - m ^ 2) ≤ 7 / 25) (hτ : 0 < τ) (hsα : β * √α ≤ 9 / 50 * τ)
    (hq : |q - m ^ 2| ≤ m ^ 2 / (2 * β ^ 2)) :
    0 < 1 - β * (1 - q) ∧ β * √(α * q) / (1 - β * (1 - q)) < τ := by
  have hβ0 : 0 < β := by linarith
  have h1 : m ^ 2 / (2 * β ^ 2) ≤ 1 / (2 * β ^ 2) := by gcongr
  have h2 : β * (1 / (2 * β ^ 2)) ≤ 1 / 4 := by
    rw [show β * (1 / (2 * β ^ 2)) = 1 / (2 * β) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : 1 / (2 * β ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hD : 47 / 100 ≤ 1 - β * (1 - q) := by
    linarith [mul_le_mul_of_nonneg_left ((abs_le.1 (hq.trans h1)).1) hβ0.le]
  have hq0 : √q ≤ 2 := Real.sqrt_le_iff.2
    ⟨zero_le_two, by linarith [(abs_le.1 (hq.trans h1)).2]⟩
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith), Real.sqrt_mul hα, ← mul_assoc]
  calc β * √α * √q ≤ 9 / 50 * τ * 2 := by gcongr
    _ < τ * (47 / 100) := by linarith
    _ ≤ _ := by gcongr

/-- The rows of the matrix of Lipschitz constants at low temperature. -/
private theorem rows_le_of_two_le {α β m τ w : ℝ} (hβ : 2 ≤ β) (hm : 9 / 10 ≤ m) (hm1 : m ≤ 1)
    (hτ : 0 ≤ τ) (hτβ : τ ≤ β / 148) (hsα : β * √α ≤ 9 / 50 * τ) (hw : β * w ≤ 7 / 25)
    (hw₄ : β ^ 4 * w ≤ 12) (hw0 : 0 ≤ w) :
    β * w + 2 * τ * w ≤ 1 - m ^ 2 / 4 ∧
      β * √α * (1 / (2 * (9 / 10) * (18 / 25)) + 1 * β / (18 / 25) ^ 2) *
        (2 * β * w + τ * (4 * w)) ≤ 1 - m ^ 2 / 4 ∧
      β * w * (m / 40) + 2 * τ * w * τ < m / 40 := by
  have hβ0 : 0 < β := by linarith
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hm1
  have hw₃ : β ^ 3 * w ≤ 6 := by
    linarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ β ^ 3 * w)]
  have hw₂ : β ^ 2 * w ≤ 3 := by
    linarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ β ^ 2 * w)]
  refine ⟨?_, ?_, ?_⟩
  · have : 2 * τ * w ≤ 2 * (β / 148) * w := by gcongr
    linarith
  · have h1 : 1 / (2 * (9 / 10) * (18 / 25)) + 1 * β / (18 / 25) ^ 2 ≤ 5 / 2 * β := by
      norm_num
      linarith
    have h2 : β * √α ≤ 9 / 50 * (β / 148) := hsα.trans (by gcongr)
    calc _ ≤ 9 / 50 * (β / 148) * (5 / 2 * β) * (2 * β * w + β / 148 * (4 * w)) :=
          mul_le_mul (mul_le_mul h2 h1 (by positivity) (by positivity)) (by gcongr)
            (by positivity) (by positivity)
      _ = 9 / 50 / 148 * (5 / 2) * (2 + 4 / 148) * (β ^ 3 * w) := by ring
      _ ≤ 9 / 50 / 148 * (5 / 2) * (2 + 4 / 148) * 6 := by gcongr
      _ ≤ _ := by linarith
  · have h1 : 2 * τ * w * τ ≤ 2 * (β / 148) * w * (β / 148) := by gcongr
    have h2 : β * w * (m / 40) ≤ 7 / 25 * (m / 40) := by gcongr
    linarith

/-- **The contraction at low temperature**, `β ≥ 2` and `α ≤ 1 / (10⁶ log β)`, with
`τ = β / √(32000 log β)`. -/
theorem isHopfieldRSContraction_of_two_le {α β b h m : ℝ} (hb : b ∈ Icc 0 β) (hα : 0 ≤ α)
    (hβ : 2 ≤ β) (hh : 0 ≤ h) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m)
    (hload : α ≤ 1 / (10 ^ 6 * Real.log β)) :
    IsHopfieldRSContraction α β b h m (β / √(32000 * Real.log β)) := by
  have hβ0 : 0 < β := by linarith
  have hm9 := nine_tenths_le_of_root hβ hh hm hroot
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hlog : 0.6931 ≤ Real.log β :=
    (by linarith [Real.log_two_gt_d9] : (0.6931 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos hβ)
  have hs148 : 148 ≤ √(32000 * Real.log β) := Real.le_sqrt_of_sq_le (by linarith)
  have hs : 0 < √(32000 * Real.log β) := by linarith
  obtain ⟨hw, hw₄⟩ := low_temperature_error_le hβ
  have hw0 : 0 ≤ 4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹ := by positivity
  have h₀ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h),
      ∀ t ∈ Icc 0 (β / √(32000 * Real.log β)),
      ∫ z, (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤
        4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹ :=
    fun a ha t ht => integral_one_sub_tanh_sq_le_of_two_le hβ hh hm9 ha.1 ht
  have hsα : β * √α ≤ 9 / 50 * (β / √(32000 * Real.log β)) := by
    have : √α ≤ 9 / 50 / √(32000 * Real.log β) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hload.trans ?_⟩
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc _ ≤ β * (9 / 50 / √(32000 * Real.log β)) := by gcongr
      _ = _ := by ring
  have hτβ : β / √(32000 * Real.log β) ≤ β / 148 := by gcongr
  have hτ' : 0 < β / √(32000 * Real.log β) := by positivity
  have hτ := hτ'.le
  generalize β / √(32000 * Real.log β) = τ at *
  generalize 4 * Real.exp (-(17 / 10 * β)) + (β ^ 12)⁻¹ = w at *
  have hβm : 0 ≤ β * (m / 40) := by positivity
  have h₁ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      ∫ z, |Real.tanh (t * z + a)| * (1 - Real.tanh (t * z + a) ^ 2) ∂gaussianReal 0 1 ≤ w :=
    fun a ha t ht => (integral_abs_tanh_mul_one_sub_tanh_sq_gaussianReal_le_integral t a).trans
      (h₀ a ha t ht)
  have h₂ : ∀ a ∈ Icc (β * (m - m / 40) + h) (β * (m + m / 40) + h), ∀ t ∈ Icc 0 τ,
      |∫ z, 2 * (1 - Real.tanh (t * z + a) ^ 2) * (1 - 3 * Real.tanh (t * z + a) ^ 2)
        ∂gaussianReal 0 1| ≤ 4 * w :=
    fun a ha t ht => (abs_integral_tanh_sq_second_deriv_gaussianReal_le t a).trans
      (mul_le_mul_of_nonneg_left (h₀ a ha t ht) zero_le_four)
  obtain ⟨hρ₁, hρ₂, hself⟩ := rows_le_of_two_le hβ hm9 hm1 hτ hτβ hsα hw hw₄ hw0
  have hgap : β * (1 - m ^ 2) ≤ 7 / 25 := by
    have := h₀ (β * m + h) ⟨by linarith, by linarith⟩ 0 ⟨le_rfl, hτ⟩
    simp only [zero_mul, zero_add, hroot, integral_const, probReal_univ, one_smul] at this
    exact (mul_le_mul_of_nonneg_left this hβ0.le).trans hw
  exact isHopfieldRSContraction_of_bounds (D₀ := 18 / 25) hα hb hm hroot hτ hw0
    (by positivity) (by norm_num) zero_le_one (by norm_num) (by linarith) h₀ h₁ h₂
    (fun a ha t ht => overlap_bounds_of_two_le hβ hm9 hm1 hroot hτ hτβ hw hw₄ hw0 h₀ h₁ h₂ ha ht)
    hρ₁ hρ₂ hself fun q hq => sqrt_div_le_of_two_le hα hβ
      (pow_le_one₀ hm.le hm1) hgap hτ' hsα hq

/-- **The replica-symmetric map contracts in the admissible region.** There are a universal
constant `Λ` and a height `τ β m`, continuous in `m`, such that for `β > 1`, `h ≥ 0` and
`m = tanh (β m + h) > 0` we have `√(β / Λ) m ≤ τ β m ≤ β`, and the rectangle `|μ - m| ≤ m / 40`,
`0 ≤ t ≤ τ β m` has the properties of `IsHopfieldRSContraction` for all loads `α` in the region
(10.1) of Talagrand's Volume II, `α ≤ m⁴ / Λ` if `β ≤ 2` and `α ≤ 1 / (Λ log β)` if `β ≥ 2`, and
for all couplings `b ∈ [0, β]` of the patterns other than the first one. -/
theorem exists_const_hopfieldRSMap_contraction :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ τ : ℝ → ℝ → ℝ, (∀ β, Continuous (τ β)) ∧
      ∀ β h m : ℝ, 1 < β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
        √(β / Λ) * m ≤ τ β m ∧ τ β m ≤ β ∧ ∀ α : ℝ, 0 ≤ α →
          (β ≤ 2 ∧ α ≤ m ^ 4 / Λ ∨ 2 ≤ β ∧ α ≤ 1 / (Λ * Real.log β)) →
            ∀ b ∈ Icc 0 β, IsHopfieldRSContraction α β b h m (τ β m) := by
  refine ⟨10 ^ 6, by norm_num,
    fun β m => if β < 2 then m / 25 else β / √(32000 * Real.log β), fun β => ?_,
    fun β h m hβ hh hm hroot => ?_⟩
  · by_cases hβ : β < 2 <;> simp only [hβ, ite_true, ite_false] <;> fun_prop
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  have hlog : 0 < Real.log β := Real.log_pos hβ
  rcases lt_or_ge β 2 with hβ₂ | hβ₂
  · simp only [hβ₂, ite_true]
    refine ⟨?_, by linarith, fun α hα hadm b hb => ?_⟩
    · have : √(β / 10 ^ 6) ≤ 1 / 25 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith [mul_le_mul_of_nonneg_right this hm.le]
    · rcases hadm with h1 | h1
      · exact isHopfieldRSContraction_of_le_two hb hα hβ h1.1 hh hm hroot h1.2
      · exact absurd h1.1 hβ₂.not_ge
  · simp only [hβ₂.not_gt, ite_false]
    have hlog2 : 0.6931 ≤ Real.log β :=
      (by linarith [Real.log_two_gt_d9] : (0.6931 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log two_pos hβ₂)
    refine ⟨?_, ?_, fun α hα hadm b hb => ?_⟩
    · have h1 : √(β / 10 ^ 6) ≤ β / √(32000 * Real.log β) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left (Real.log_le_self hβ0.le) hβ0.le
        linarith [sq_nonneg β]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hm1).trans h1
    · exact div_le_self hβ0.le (Real.one_le_sqrt.2 (by linarith))
    · refine isHopfieldRSContraction_of_two_le hb hα hβ₂ hh hm hroot ?_
      rcases hadm with h1 | h1
      · obtain rfl : β = 2 := le_antisymm h1.1 hβ₂
        refine h1.2.trans ?_
        have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1
        have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · exact h1.2

/-- The load region `α ≤ m⁴ / (L β)` of Section 4.5 is contained in the region (10.1) of
Volume II. -/
theorem hopfield_load_admissible_of_le_div {Λ L α β m : ℝ} (hΛ : 1 ≤ Λ) (hΛL : Λ ≤ L) (hβ : 1 < β)
    (hm : 0 < m) (hm1 : m ≤ 1) (hα : α ≤ m ^ 4 / (L * β)) :
    α ≤ 1 ∧ (β ≤ 2 ∧ α ≤ m ^ 4 / Λ ∨ 2 ≤ β ∧ α ≤ 1 / (Λ * Real.log β)) := by
  have hβ0 : 0 < β := by linarith
  have hL0 : 0 < L := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1
  have hlog : 0 < Real.log β := Real.log_pos hβ
  have h1 : m ^ 4 / (L * β) ≤ m ^ 4 / Λ := by
    gcongr
    exact hΛL.trans (le_mul_of_one_le_right hL0.le hβ.le)
  refine ⟨hα.trans (h1.trans ((div_le_one hΛ0).2 (hm4.trans hΛ))), ?_⟩
  rcases le_total β 2 with h2 | h2
  · exact Or.inl ⟨h2, hα.trans h1⟩
  · refine Or.inr ⟨h2, hα.trans ?_⟩
    gcongr
    exact Real.log_le_self hβ0.le

end SpinGlasses
