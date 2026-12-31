/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog
import LeanMachineLearning.ForMathlib.Probability.Moments.ConcentrationCenter
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.UniformPatternArray
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AnnealedMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AnnealedWeights

/-!
# The free energy of the Hopfield model at high temperature and zero field

Let `N → ∞` and `M / N → α` with `β (1 + √α) < 1`. At zero external field the mean free energy per
site converges to the annealed value `log 2 - (α / 2) log (1 - β)`.

The upper bound is Jensen's inequality. For the lower bound, the truncated second moment gives an
event of probability `exp (-N (β ε + o(1)))` on which `N⁻¹ log Z` is close to the annealed value,
for every `ε > 0`. The concentration of the pressure at the scale `u` has the error
`K exp (-N u² / K)`. For `β ε < u² / K` the two events intersect, so the center of the concentration
is close to the annealed value as well.

## Main results

* `SpinGlasses.tendsto_integral_log_sum_patternEnergy`: the limit for the product of uniform laws.
* `SpinGlasses.tendsto_hopfield_freeEnergy_zero_field`: the limit for the pivot array of this
  chapter.
* `SpinGlasses.tendsto_hopfield_freeEnergy_zero_field_of_uniform`: the limit for independent uniform
  signs.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SpinGlasses

/-- The law of `M` independent patterns with uniform signs. -/
local notation "patternLaw(" κ ", " ι ")" =>
  Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)

section FiniteSize

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Upper bound (Jensen).** For `0 ≤ β < 1` and all sizes, `E log Z` is at most
`N log 2 - (M / 2) log (1 - β)`. -/
theorem integral_log_sum_patternEnergy_le {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∫ c, Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) ∂patternLaw(κ, ι) ≤
      Fintype.card ι * Real.log 2 - Fintype.card κ / 2 * Real.log (1 - β) := by
  have h1 : 0 < 1 - β := by linarith
  have hK : ∫ c, ∑ σ, Real.exp (β / 2 * patternEnergy c σ) ∂patternLaw(κ, ι) ≤
      2 ^ Fintype.card ι * (√(1 - β))⁻¹ ^ Fintype.card κ := by
    rw [integral_finsetSum _ fun σ _ => .of_finite]
    refine (Finset.sum_le_sum fun σ _ => integral_exp_patternEnergy_le σ hβ hβ1).trans ?_
    simp [Fintype.card_units_int]
  refine (integral_log_le_log_of_integral_le (.of_forall fun c => ?_) .of_finite .of_finite
    hK).trans (le_of_eq ?_)
  · exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  · rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_inv, Real.log_sqrt h1.le]
    ring

/-- **The partition function is not small with a probability which is not too small.** If the
truncated mean is at least `2^N w / 2`, then by the truncated second moment
`ℙ (Z ≥ 2^N w / 4) ≥ w² (1 - β)^M e^{-β ε N} (1 - (M / N) y²)^{1/2} / 16`, where
`y = β / (1 - β)`. -/
theorem measureReal_log_sum_patternEnergy_ge (hN : 0 < Fintype.card ι) {β ε w : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hε : 0 ≤ ε)
    (hload : (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2 < 1) (hw : 0 < w)
    (hmean : 2 ^ Fintype.card ι * (w / 2) ≤ ∫ c : κ → ι → ℤˣ, ∑ σ,
      {c | patternEnergy c σ ≤ Fintype.card κ / (1 - β) + ε * Fintype.card ι}.indicator
        (fun c => Real.exp (β / 2 * patternEnergy c σ)) c ∂patternLaw(κ, ι)) :
    w ^ 2 * (1 - β) ^ Fintype.card κ * Real.exp (-(β * ε * Fintype.card ι)) *
        (√(1 - (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2) / 16) ≤
      patternLaw(κ, ι).real {c | Fintype.card ι * Real.log 2 + Real.log w - Real.log 4 ≤
        Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ))} := by
  have hb : 0 < 1 - β := by linarith
  set s := √(1 - (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsecond := integral_sq_truncated_hopfield_le (κ := κ) hN hβ hβ1 hε hload
  rw [← hs] at hsecond
  set X : (κ → ι → ℤˣ) → ℝ := fun c => ∑ σ,
    {c | patternEnergy c σ ≤ Fintype.card κ / (1 - β) + ε * Fintype.card ι}.indicator
      (fun c => Real.exp (β / 2 * patternEnergy c σ)) c with hX
  have hX0 (c : κ → ι → ℤˣ) : 0 ≤ X c :=
    Finset.sum_nonneg fun σ _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hPZ := integral_sq_le_four_mul_integral_sq_mul_measureReal_ge
    (P := patternLaw(κ, ι)) (X := X) (.of_forall hX0) .of_discrete
  set p := patternLaw(κ, ι).real {c | Fintype.card ι * Real.log 2 + Real.log w - Real.log 4 ≤
    Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ))} with hp
  have hsub : patternLaw(κ, ι).real {c | (∫ c', X c' ∂patternLaw(κ, ι)) / 2 ≤ X c} ≤ p := by
    refine measureReal_mono fun c hc => ?_
    have hXZ : X c ≤ ∑ σ, Real.exp (β / 2 * patternEnergy c σ) :=
      Finset.sum_le_sum fun σ _ => Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) _
    have hc' : (∫ c', X c' ∂patternLaw(κ, ι)) / 2 ≤ X c := hc
    have h4 : 2 ^ Fintype.card ι * w / 4 ≤ ∑ σ, Real.exp (β / 2 * patternEnergy c σ) := by
      linarith
    have := Real.log_le_log (by positivity) h4
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hw.ne',
      Real.log_pow] at this
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hexp := Real.exp_pos (β * ε * Fintype.card ι)
  have h1 : (2 ^ Fintype.card ι * (w / 2)) ^ 2 ≤
      4 * (Real.exp (β * ε * Fintype.card ι) * (1 - β)⁻¹ ^ Fintype.card κ *
        ((2 ^ Fintype.card ι) ^ 2 * s⁻¹)) * p := by
    refine (pow_le_pow_left₀ (by positivity) hmean 2).trans (hPZ.trans ?_)
    gcongr
  rw [Real.exp_neg]
  have h2 : (2 ^ Fintype.card ι) ^ 2 * (w ^ 2 / 4) ≤ (2 ^ Fintype.card ι) ^ 2 *
      (4 * (Real.exp (β * ε * Fintype.card ι) * (1 - β)⁻¹ ^ Fintype.card κ * s⁻¹) * p) := by
    linarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  calc _ = w ^ 2 / 4 * ((1 - β) ^ Fintype.card κ * (Real.exp (β * ε * Fintype.card ι))⁻¹ *
        (s / 4)) := by ring
    _ ≤ 4 * (Real.exp (β * ε * Fintype.card ι) * (1 - β)⁻¹ ^ Fintype.card κ * s⁻¹) * p *
        ((1 - β) ^ Fintype.card κ * (Real.exp (β * ε * Fintype.card ι))⁻¹ * (s / 4)) := by gcongr
    _ = p := by
        rw [inv_pow]
        field_simp

/-- At zero field and `β ≥ 0` the pressure is nonnegative. -/
theorem log_sum_patternEnergy_nonneg {β : ℝ} (hβ : 0 ≤ β) (c : κ → ι → ℤˣ) :
    0 ≤ Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) := by
  refine Real.log_nonneg ((Real.one_le_exp ?_).trans
    (Finset.single_le_sum (f := fun σ => Real.exp (β / 2 * patternEnergy c σ))
      (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ 1)))
  rw [patternEnergy_def]
  positivity

end FiniteSize

section Asymptotics

/-- The annealed weight of one pattern is at least one. -/
private theorem one_le_integral_cosh_pow (ι : Type*) [Fintype ι] {b : ℝ} (hb : 0 ≤ b) :
    1 ≤ ∫ z, Real.cosh (√(b / Fintype.card ι) * z) ^ Fintype.card ι ∂gaussianReal 0 1 := by
  rw [← integral_exp_sq_sum_units_eq_integral_cosh_pow (1 : ι → ℤˣ) hb]
  refine le_trans (by simp) (integral_mono (integrable_const (1 : ℝ)) .of_finite fun ε => ?_)
  exact Real.one_le_exp (by positivity)

/-- For `0 ≤ β < 1`, `α ≥ 0` and `ε > 0` there is `lam > 0` such that the configurations with energy
larger than `α / (1 - β) + ε` have an exponentially small part of the annealed weight. -/
private theorem exists_truncation_parameter {α β ε : ℝ} (hα : 0 ≤ α) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ β + lam < 1 ∧
      -(lam / 2 * (α / (1 - β) + ε)) - α / 2 * Real.log (1 - (β + lam)) +
        α / 2 * Real.log (1 - β) < 0 := by
  have hb : 0 < 1 - β := by linarith
  set d := ε * (1 - β) with hd
  have hd0 : 0 < d := by positivity
  set x := d / (2 * (α + d)) with hx
  have hx0 : 0 < x := by positivity
  have hxd : x * (2 * (α + d)) = d := div_mul_cancel₀ _ (by positivity)
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    linarith
  have h1x : 0 < 1 - x := by linarith
  refine ⟨x * (1 - β), by positivity, by nlinarith, ?_⟩
  have hlog : Real.log (1 - (β + x * (1 - β))) = Real.log (1 - β) + Real.log (1 - x) := by
    rw [← Real.log_mul hb.ne' h1x.ne']
    ring_nf
  have h2 := Real.one_sub_inv_le_log_of_pos h1x
  have h3 : α * (1 - x)⁻¹ < α + d := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h1x]
    nlinarith
  have h4 : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by
    field_simp
    ring
  have h5 : x * (1 - β) / 2 * (α / (1 - β) + ε) = x / 2 * (α + d) := by
    rw [hd]
    field_simp
  rw [hlog, h5]
  have h6 : α / 2 * -(x * (1 - x)⁻¹) ≤ α / 2 * Real.log (1 - x) :=
    mul_le_mul_of_nonneg_left (h4 ▸ h2) (by positivity)
  have h7 : x / 2 * (α * (1 - x)⁻¹) < x / 2 * (α + d) := mul_lt_mul_of_pos_left h3 (by positivity)
  linarith

/-- An exponential with a negative limiting rate tends to zero. -/
private theorem tendsto_exp_mul_of_neg {I : Type*} {l : Filter I} {N g : I → ℝ} {c : ℝ}
    (hN : Tendsto N l atTop) (hg : Tendsto g l (𝓝 c)) (hc : c < 0) :
    Tendsto (fun i => Real.exp (N i * g i)) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (hN.atTop_mul_neg hc hg)

variable {I : Type*} {l : Filter I} {ι κ : I → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)] [∀ i, Fintype (κ i)] {α β : ℝ}

omit [∀ i, DecidableEq (ι i)] in
/-- The logarithm of the annealed weight of one pattern tends to `-(1/2) log (1 - β)`. -/
private theorem tendsto_log_integral_cosh_pow (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop) :
    Tendsto (fun i => Real.log (∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^
      Fintype.card (ι i) ∂gaussianReal 0 1)) l (𝓝 (-(Real.log (1 - β) / 2))) := by
  have hb : 0 < 1 - β := by linarith
  have h1 := (tendsto_integral_cosh_pow_atTop hβ hβ1).comp (tendsto_natCast_atTop_iff.1 hN)
  have h2 := h1.log (by positivity)
  rwa [Real.log_inv, Real.log_sqrt hb.le] at h2

/-- **The truncated mean.** For large sizes the truncation removes at most half of the mean of the
partition function. -/
private theorem eventually_truncated_mean_ge (hβ : 0 ≤ β) (hβ1 : β < 1) {ε : ℝ} (hε : 0 < ε)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop) (hα : 0 ≤ α)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    ∀ᶠ i in l, 2 ^ Fintype.card (ι i) * ((∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^
        Fintype.card (ι i) ∂gaussianReal 0 1) ^ Fintype.card (κ i) / 2) ≤
      ∫ c : κ i → ι i → ℤˣ, ∑ σ, {c | patternEnergy c σ ≤
          Fintype.card (κ i) / (1 - β) + ε * Fintype.card (ι i)}.indicator
        (fun c => Real.exp (β / 2 * patternEnergy c σ)) c ∂patternLaw(κ i, ι i) := by
  have hb : 0 < 1 - β := by linarith
  obtain ⟨lam, hlam, hlam1, hneg⟩ := exists_truncation_parameter hα hβ1 hε
  have hu := tendsto_log_integral_cosh_pow hβ hβ1 hN
  have hrate := (((hload.div_const (1 - β)).add_const ε).const_mul (lam / 2)).neg.sub
    ((hload.div_const 2).mul_const (Real.log (1 - (β + lam)))) |>.sub (hload.mul hu)
  have hlim := tendsto_exp_mul_of_neg hN hrate (by linarith)
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hN.eventually_gt_atTop 0] with i hi hNi
  refine le_trans ?_ (integral_truncated_hopfield_ge hβ hlam.le hlam1 _)
  set u := ∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^ Fintype.card (ι i) ∂gaussianReal 0 1
    with hu_def
  have hu0 : 0 < u := zero_lt_one.trans_le (one_le_integral_cosh_pow (ι i) hβ)
  have hs : 0 < 1 - (β + lam) := by linarith
  have key : Real.exp (-(lam / 2 * (Fintype.card (κ i) / (1 - β) + ε * Fintype.card (ι i)))) *
      (√(1 - (β + lam)))⁻¹ ^ Fintype.card (κ i) ≤ u ^ Fintype.card (κ i) / 2 := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hi.le
      (pow_pos hu0 (Fintype.card (κ i))).le) (le_of_eq (by ring)))
    simp only [← Real.exp_natCast_mul_log hu0, ← Real.exp_natCast_mul_log (inv_pos.2
      (Real.sqrt_pos.2 hs)), ← Real.exp_add, Real.log_inv, Real.log_sqrt hs.le]
    congr 1
    field_simp
    ring
  gcongr
  linarith

omit [∀ i, DecidableEq (ι i)] in
/-- **The event of the second moment beats the concentration.** If `β ε < b` and
`β (1 + √α) < 1`, then the lower bound of `measureReal_log_sum_patternEnergy_ge` is eventually
larger than `K exp (-b N)`. -/
private theorem eventually_exp_lt_second_moment_bound (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hαβ : α * (β / (1 - β)) ^ 2 < 1) {ε b K : ℝ} (hεb : β * ε < b)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    ∀ᶠ i in l, K * Real.exp (-(b * Fintype.card (ι i))) <
      ((∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^
          Fintype.card (ι i) ∂gaussianReal 0 1) ^ Fintype.card (κ i)) ^ 2 *
        (1 - β) ^ Fintype.card (κ i) * Real.exp (-(β * ε * Fintype.card (ι i))) *
        (√(1 - (Fintype.card (κ i) : ℝ) / Fintype.card (ι i) * (β / (1 - β)) ^ 2) / 16) := by
  have hb : 0 < 1 - β := by linarith
  have hu := tendsto_log_integral_cosh_pow hβ hβ1 hN
  have hrate := (hload.mul ((hu.const_mul 2).add_const (Real.log (1 - β)))).const_sub
    (-b + β * ε)
  have hlim := tendsto_exp_mul_of_neg hN hrate (by linarith)
  have hs := (((hload.mul_const ((β / (1 - β)) ^ 2)).const_sub 1).sqrt).div_const 16
  have hs0 : 0 < √(1 - α * (β / (1 - β)) ^ 2) / 16 := by
    have := Real.sqrt_pos.2 (sub_pos.2 hαβ)
    positivity
  have hlim' := hlim.const_mul K
  rw [mul_zero] at hlim'
  filter_upwards [hlim'.eventually_lt hs hs0, hN.eventually_gt_atTop 0] with i hi hNi
  set u := ∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^ Fintype.card (ι i) ∂gaussianReal 0 1
  have hu0 : 0 < u := zero_lt_one.trans_le (one_le_integral_cosh_pow (ι i) hβ)
  have hW : 0 < (u ^ Fintype.card (κ i)) ^ 2 * (1 - β) ^ Fintype.card (κ i) *
    Real.exp (-(β * ε * Fintype.card (ι i))) := by positivity
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hi hW)
  rw [mul_left_comm]
  congr 1
  simp only [← Real.exp_natCast_mul_log hu0, ← Real.exp_natCast_mul_log hb, ← Real.exp_natCast_mul,
    ← Real.exp_add]
  congr 1
  field_simp
  push_cast
  ring

/-- **Lower bound for the free energy.** For every `δ ∈ (0, 1]`, the mean free energy is eventually
at least the annealed value minus `3 δ`. -/
private theorem eventually_annealed_sub_le (hβ : 0 < β) (hβ1 : β < 1) (hα : 0 ≤ α)
    (hαβ : α * (β / (1 - β)) ^ 2 < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    ∀ᶠ i in l, Real.log 2 - α / 2 * Real.log (1 - β) - 3 * δ <
      ∫ c, (Fintype.card (ι i) : ℝ)⁻¹ *
        Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) ∂patternLaw(κ i, ι i) := by
  obtain ⟨K, hK, hconc⟩ := exists_const_measureReal_abs_log_sum_patternEnergy_sub_ge_le hβ
    (by linarith : 1 ≤ α + 1)
  set b := δ ^ 2 / K with hb_def
  have hb0 : 0 < b := by positivity
  set ε := b / (2 * β) with hε_def
  have hε : 0 < ε := by positivity
  have hεb : β * ε < b := by
    have : β * ε = b / 2 := by
      rw [hε_def]
      field_simp
    linarith
  have hu := tendsto_log_integral_cosh_pow hβ.le hβ1 hN
  have hT := ((hload.mul hu).const_add (Real.log 2)).sub
    ((tendsto_inv_atTop_zero.comp hN).mul_const (Real.log 4)) |>.sub_const (2 * δ)
  have hexp := (tendsto_exp_mul_of_neg hN (tendsto_const_nhds (x := -b)) (by linarith)).const_mul K
  have hlim := hT.sub (hT.abs.mul hexp)
  filter_upwards [eventually_truncated_mean_ge hβ.le hβ1 hε hN hα hload,
    eventually_exp_lt_second_moment_bound hβ.le hβ1 hαβ (K := K) hεb hN hload,
    hlim.eventually (lt_mem_nhds (by linarith :
      Real.log 2 - α / 2 * Real.log (1 - β) - 3 * δ < _)),
    hload.eventually (gt_mem_nhds (by linarith : α < α + 1)),
    (hload.mul_const ((β / (1 - β)) ^ 2)).eventually (gt_mem_nhds hαβ),
    hN.eventually_gt_atTop 0] with i hmean hlt hval hBi hyi hNi
  set u := ∫ z, Real.cosh (√(β / Fintype.card (ι i)) * z) ^ Fintype.card (ι i) ∂gaussianReal 0 1
  have hu0 : 0 < u := zero_lt_one.trans_le (one_le_integral_cosh_pow (ι i) hβ.le)
  have hN' : 0 < Fintype.card (ι i) := by exact_mod_cast hNi
  have hprob := hlt.trans_le (measureReal_log_sum_patternEnergy_ge hN' hβ.le hβ1 hε.le hyi
    (pow_pos hu0 _) hmean)
  obtain ⟨m, hm⟩ := hconc ((div_lt_iff₀ hNi).1 hBi).le hN'
  have hmδ := hm δ hδ.le hδ1
  refine hval.trans_le (le_trans (le_of_eq ?_) (le_integral_of_measureReal_abs_sub_center_ge_lt
    (T := Real.log 2 + Fintype.card (κ i) / Fintype.card (ι i) * Real.log u -
      (Fintype.card (ι i) : ℝ)⁻¹ * Real.log 4)
    (fun c => mul_nonneg (by positivity) (log_sum_patternEnergy_nonneg hβ.le c)) .of_finite
    hmδ ?_))
  · simp only [Function.comp_apply, hb_def]
    congr 4
    ring
  · refine lt_of_eq_of_lt ?_ (hprob.trans_le (measureReal_mono fun c hc => ?_))
    · rw [hb_def]
      congr 3
      ring
    · have hc' : Fintype.card (ι i) * Real.log 2 + Real.log (u ^ Fintype.card (κ i)) -
        Real.log 4 ≤ Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) := hc
      rw [Real.log_pow] at hc'
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc' (inv_nonneg.2 hNi.le))
      field_simp

/-- **The free energy at high temperature and zero field (uniform patterns).** Let `0 ≤ β < 1` and
`α (β / (1 - β))² < 1`. If `N → ∞` and `M / N → α`, then `N⁻¹ E log Z` converges to the annealed
value `log 2 - (α / 2) log (1 - β)`. -/
theorem tendsto_integral_log_sum_patternEnergy (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hαβ : α * (β / (1 - β)) ^ 2 < 1)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ *
      ∫ c, Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)) ∂patternLaw(κ i, ι i)) l
      (𝓝 (Real.log 2 - α / 2 * Real.log (1 - β))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hload fun i => by positivity
  rcases hβ.eq_or_lt with rfl | hβ0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    simp [Fintype.card_units_int, hi.ne']
  rw [Metric.tendsto_nhds]
  intro η hη
  have hup := ((hload.div_const 2).mul_const (Real.log (1 - β))).const_sub (Real.log 2)
  filter_upwards [eventually_annealed_sub_le hβ0 hβ1 hα hαβ
      (lt_min (div_pos hη (by norm_num : (0 : ℝ) < 4)) one_pos) (min_le_right _ _) hN hload,
    hup.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    hN.eventually_gt_atTop 0] with i h1 h2 hNi
  rw [integral_const_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left
    (integral_log_sum_patternEnergy_le (ι := ι i) (κ := κ i) hβ hβ1) (inv_nonneg.2 hNi.le)
  have h4 : (Fintype.card (ι i) : ℝ)⁻¹ * (Fintype.card (ι i) * Real.log 2 -
      Fintype.card (κ i) / 2 * Real.log (1 - β)) =
      Real.log 2 - Fintype.card (κ i) / Fintype.card (ι i) / 2 * Real.log (1 - β) := by
    field_simp
  have h5 := min_le_left (η / 4) 1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The high temperature region: `β (1 + √α) < 1` gives `β < 1` and `α (β / (1 - β))² < 1`. -/
theorem lt_one_and_mul_sq_div_lt_one_of_mul_one_add_sqrt_lt_one (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (h : β * (1 + √α) < 1) : β < 1 ∧ α * (β / (1 - β)) ^ 2 < 1 := by
  have h0 := mul_nonneg hβ (Real.sqrt_nonneg α)
  have hβ1 : β < 1 := by linarith
  refine ⟨hβ1, ?_⟩
  have hb : 0 < 1 - β := by linarith
  have h1 : √α * (β / (1 - β)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hb]
    linarith
  have h2 : 0 ≤ √α * (β / (1 - β)) := by positivity
  calc α * (β / (1 - β)) ^ 2 = (√α * (β / (1 - β))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα]
    _ < 1 := pow_lt_one₀ h2 h1 two_ne_zero

/-- **The free energy of the Hopfield model at high temperature and zero field.** Let
`β (1 + √α) < 1`. Consider any family of systems with `N → ∞` and `M / N → α`, with first pattern
identically one and independent uniform signs as the other entries. Then the mean free energy per
site converges to `log 2 - (α / 2) log (1 - β)`. -/
theorem tendsto_hopfield_freeEnergy_zero_field {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] (k₀ : ∀ i, κ i)
    {ζ : ∀ i, ι i × κ i → Ω i → ℤˣ} (hζ : ∀ i, IsPivotSignArray (k₀ i) (ζ i) (P i))
    (hβ : 0 ≤ β) (hαβ : β * (1 + √α) < 1)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι i → ℤˣ,
      Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun j k => ζ i (j, k) ω) σ)) ∂P i) l
      (𝓝 (Real.log 2 - α / 2 * Real.log (1 - β))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hload fun i => by positivity
  obtain ⟨hβ1, hy⟩ := lt_one_and_mul_sq_div_lt_one_of_mul_one_add_sqrt_lt_one hβ hα hαβ
  refine (tendsto_integral_log_sum_patternEnergy hβ hβ1 hy hN hload).congr fun i => ?_
  simp only [neg_hopfieldHamiltonian_zero_eq_patternEnergy]
  rw [integral_comp_pivot_array_eq_integral_pi (k₀ i) (hζ i)
    (f := fun c => Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ)))
    fun c r => by rw [sum_exp_patternEnergy_rowFlip]]

/-- **The same limit for independent uniform signs,** without a special first pattern. -/
theorem tendsto_hopfield_freeEnergy_zero_field_of_uniform {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {ζ : ∀ i, ι i × κ i → Ω i → ℤˣ}
    (hind : ∀ i, iIndepFun (ζ i) (P i))
    (hlaw : ∀ i q, HasLaw (ζ i q) (uniformOn (Set.univ : Set ℤˣ)) (P i))
    (hβ : 0 ≤ β) (hαβ : β * (1 + √α) < 1)
    (hN : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop)
    (hload : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 α)) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι i → ℤˣ,
      Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun j k => ζ i (j, k) ω) σ)) ∂P i) l
      (𝓝 (Real.log 2 - α / 2 * Real.log (1 - β))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hα : 0 ≤ α := ge_of_tendsto' hload fun i => by positivity
  obtain ⟨hβ1, hy⟩ := lt_one_and_mul_sq_div_lt_one_of_mul_one_add_sqrt_lt_one hβ hα hαβ
  refine (tendsto_integral_log_sum_patternEnergy hβ hβ1 hy hN hload).congr fun i => ?_
  simp only [neg_hopfieldHamiltonian_zero_eq_patternEnergy]
  rw [integral_comp_uniform_array_eq_integral_pi (hind i) (hlaw i)
    fun c => Real.log (∑ σ, Real.exp (β / 2 * patternEnergy c σ))]

end Asymptotics

end SpinGlasses
