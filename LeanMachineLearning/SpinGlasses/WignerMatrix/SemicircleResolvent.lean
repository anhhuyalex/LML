/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.WignerMatrix.SemicircleLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Stieltjes transform of the semicircle law and its boundary values

The replica and cavity computations of Krzakala--Zdeborová (Sections 3.2.2 and 3.3) give the
Stieltjes transform of the Wigner matrix as a root of `q² + z q + 1 = 0`,
`q_± = (-z ± √(z² - 4)) / 2`.  The root with positive imaginary part on the upper half plane is
`(-z + √(z - 2) √(z + 2)) / 2` with the principal square root of each factor; the product of the
two principal roots, not the principal root of `z² - 4`, is the branch which is analytic off
`(-∞, 2]` (the principal root of `z² - 4` jumps across the imaginary axis).  No name is
introduced for this function: the lemmas are stated for the explicit expression.

* `sq_add_mul_add_one_eq_zero_of_cpow`: it is a root of `q² + z q + 1 = 0`.
* `tendsto_inv_pi_mul_im_cpow_mul_cpow`: **from Stieltjes to the spectrum** (Section 3.2.3):
  `π⁻¹ Im q(λ + i ε) → (2π)⁻¹ √(4 - λ²)` as `ε → 0⁺`, for every real `λ`; the limit is `0` for
  `|λ| ≥ 2` since there the two square roots are real or both purely imaginary.
* `cpow_mul_cpow_ofReal_of_two_le`, `cpow_mul_cpow_ofReal_of_le_neg_two`: on the real axis
  outside `[-2, 2]` the product of the two roots is `±√(λ² - 4)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped NNReal Real

namespace SpinGlasses

/-- The Stieltjes transform `(-z + √(z - 2) √(z + 2)) / 2` of the semicircle law solves the
self-consistency equation `q² + z q + 1 = 0`, equivalently `1 / q + q + z = 0`
(Krzakala--Zdeborová, Section 3.2.2). -/
theorem sq_add_mul_add_one_eq_zero_of_cpow (z : ℂ) :
    ((-z + (z - 2) ^ (2⁻¹ : ℂ) * (z + 2) ^ (2⁻¹ : ℂ)) / 2) ^ 2 +
      z * ((-z + (z - 2) ^ (2⁻¹ : ℂ) * (z + 2) ^ (2⁻¹ : ℂ)) / 2) + 1 = 0 := by
  have h2 : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w => Complex.cpow_ofNat_inv_pow w 2
  have h : ((z - 2) ^ (2⁻¹ : ℂ) * (z + 2) ^ (2⁻¹ : ℂ)) ^ 2 = z ^ 2 - 4 := by
    rw [mul_pow, h2, h2]
    ring
  linear_combination (1 / 4 : ℂ) * h

/-- `z ↦ z ^ (1/2)` is continuous on the closed upper half plane: the principal branch is
continuous off the cut `(-∞, 0]`, and approaching the cut from above the argument tends to `π`. -/
theorem continuousWithinAt_cpow_inv_two (z : ℂ) :
    ContinuousWithinAt (fun w : ℂ => w ^ (2⁻¹ : ℂ)) {w : ℂ | 0 ≤ w.im} z := by
  by_cases h : 0 ≤ z.re ∨ z.im ≠ 0
  · exact (continuousAt_cpow_const_of_re_pos h (by norm_num)).continuousWithinAt
  · rw [not_or, not_le, not_not] at h
    obtain ⟨hre, him⟩ := h
    have hlog := (continuousWithinAt_log_of_re_neg_of_im_zero hre him).mul_const (2⁻¹ : ℂ)
    refine (hlog.cexp).congr_of_eventuallyEq ?_ ?_
    · have hnear : ∀ᶠ w : ℂ in 𝓝 z, w.re < 0 := continuous_re.tendsto z (gt_mem_nhds hre)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with w hw
      have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
      rw [Complex.cpow_def_of_ne_zero hw0]
    · have hz : z ≠ 0 := fun h0 => by simp [h0] at hre
      rw [Complex.cpow_def_of_ne_zero hz]

/-- The principal square root of a nonnegative real is the real square root. -/
theorem ofReal_cpow_inv_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt x : ℂ) := by
  have := Complex.ofReal_cpow hx 2⁻¹
  push_cast at this
  rw [← this, Real.sqrt_eq_rpow, one_div]

/-- The principal square root of a negative real `x` is `i √(-x)`. -/
theorem ofReal_cpow_inv_two_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt (-x) : ℂ) * I := by
  rw [Complex.ofReal_cpow_of_nonpos hx.le, show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_inv_two_of_nonneg (neg_nonneg.2 hx.le)]
  congr 1
  rw [show (Real.pi : ℂ) * I * 2⁻¹ = (Real.pi / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
  simp

/-- On the real line the imaginary part of `√(λ - 2) √(λ + 2)` is `√(4 - λ²)`, which vanishes for
`|λ| ≥ 2`: this is the semicircle density up to the factor `2π`. -/
theorem im_cpow_mul_cpow_ofReal (x : ℝ) :
    (((x : ℂ) - 2) ^ (2⁻¹ : ℂ) * ((x : ℂ) + 2) ^ (2⁻¹ : ℂ)).im = √(4 - x ^ 2) := by
  have h1 : ((x : ℂ) - 2) = ((x - 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((x : ℂ) + 2) = ((x + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  rcases le_or_gt 2 x with hx | hx
  · rw [ofReal_cpow_inv_two_of_nonneg (by linarith), ofReal_cpow_inv_two_of_nonneg (by linarith),
      ← Complex.ofReal_mul, Complex.ofReal_im, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
  rw [ofReal_cpow_inv_two_of_neg (by linarith)]
  rcases le_or_gt (-2) x with hx' | hx'
  · rw [ofReal_cpow_inv_two_of_nonneg (by linarith)]
    have : (Real.sqrt (-(x - 2)) : ℂ) * I * (Real.sqrt (x + 2) : ℂ)
        = ((Real.sqrt (-(x - 2)) * Real.sqrt (x + 2) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re, ← Real.sqrt_mul (by linarith)]
    congr 1; ring
  · rw [ofReal_cpow_inv_two_of_neg (by linarith)]
    have : (Real.sqrt (-(x - 2)) : ℂ) * I * ((Real.sqrt (-(x + 2)) : ℂ) * I)
        = ((-(Real.sqrt (-(x - 2)) * Real.sqrt (-(x + 2))) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, Complex.ofReal_im, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]

/-- To the right of the spectrum, `√(λ - 2) √(λ + 2) = √(λ² - 4)`. -/
theorem cpow_mul_cpow_ofReal_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    ((x : ℂ) - 2) ^ (2⁻¹ : ℂ) * ((x : ℂ) + 2) ^ (2⁻¹ : ℂ) = (√(x ^ 2 - 4) : ℝ) := by
  have h1 : ((x : ℂ) - 2) = ((x - 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((x : ℂ) + 2) = ((x + 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2, ofReal_cpow_inv_two_of_nonneg (by linarith),
    ofReal_cpow_inv_two_of_nonneg (by linarith), ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by linarith)]
  congr 2
  ring

/-- To the left of the spectrum the product of the two principal roots is `-√(λ² - 4)`, so that
the Stieltjes transform `(-λ + √(λ - 2) √(λ + 2)) / 2` equals `(-λ - √(λ² - 4)) / 2 > 0`, that
of a probability measure supported in `[-2, 2]` evaluated at `λ < -2`. -/
theorem cpow_mul_cpow_ofReal_of_le_neg_two {x : ℝ} (hx : x ≤ -2) :
    ((x : ℂ) - 2) ^ (2⁻¹ : ℂ) * ((x : ℂ) + 2) ^ (2⁻¹ : ℂ) = -((√(x ^ 2 - 4) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) - 2) = ((x - 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((x : ℂ) + 2) = ((x + 2 : ℝ) : ℂ) := by push_cast; rfl
  rcases hx.eq_or_lt with rfl | hlt
  · norm_num [Complex.cpow_def]
  rw [h1, h2, ofReal_cpow_inv_two_of_neg (by linarith), ofReal_cpow_inv_two_of_neg (by linarith)]
  have : (Real.sqrt (-(x - 2)) : ℂ) * I * ((Real.sqrt (-(x + 2)) : ℂ) * I)
      = -((Real.sqrt (-(x - 2)) * Real.sqrt (-(x + 2)) : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [this, ← Real.sqrt_mul (by linarith)]
  congr 3
  ring

/-- The Stieltjes transform of the semicircle law is continuous on the closed upper half plane,
up to the cut. -/
theorem continuousWithinAt_cpow_mul_cpow (z : ℂ) :
    ContinuousWithinAt (fun w : ℂ => (-w + (w - 2) ^ (2⁻¹ : ℂ) * (w + 2) ^ (2⁻¹ : ℂ)) / 2)
      {w : ℂ | 0 ≤ w.im} z := by
  have hsub : ∀ c : ℂ, c.im = 0 → ContinuousWithinAt (fun w : ℂ => (w + c) ^ (2⁻¹ : ℂ))
      {w : ℂ | 0 ≤ w.im} z := fun c hc =>
    (continuousWithinAt_cpow_inv_two (z + c)).comp (f := fun w : ℂ => w + c)
      (continuousWithinAt_id.add_const c) (fun w hw => by simpa [hc] using hw)
  have h2 := hsub (-2) (by simp)
  have h3 := hsub 2 (by simp)
  simp only [← sub_eq_add_neg] at h2
  exact (continuousWithinAt_id.neg.add (h2.mul h3)).div_const 2

/-- **From the Stieltjes transform to the spectrum** (Krzakala--Zdeborová, Section 3.2.3):
the imaginary part of `q(z) = (-z + √(z - 2) √(z + 2)) / 2` on the lines `Im z = ε → 0⁺` recovers
the semicircle density, `π⁻¹ Im q(λ + i ε) → (2π)⁻¹ √(4 - λ²)`, at every real `λ` (the limit is
`0` for `|λ| ≥ 2`). -/
theorem tendsto_inv_pi_mul_im_cpow_mul_cpow (x : ℝ) :
    Tendsto (fun ε : ℝ => π⁻¹ *
      ((-((x : ℂ) + ε * I) + ((x : ℂ) + ε * I - 2) ^ (2⁻¹ : ℂ) *
        ((x : ℂ) + ε * I + 2) ^ (2⁻¹ : ℂ)) / 2).im) (𝓝[>] 0) (𝓝 (√(4 - x ^ 2) / (2 * π))) := by
  have hmap : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0)
      (𝓝[{w : ℂ | 0 ≤ w.im}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => (x : ℂ) + ε * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using le_of_lt hε
  have hlim := (continuousWithinAt_cpow_mul_cpow (x : ℂ)).tendsto.comp hmap
  have him := (Complex.continuous_im.tendsto _).comp hlim
  have hval : π⁻¹ * ((-(x : ℂ) + ((x : ℂ) - 2) ^ (2⁻¹ : ℂ) * ((x : ℂ) + 2) ^ (2⁻¹ : ℂ)) / 2).im =
      √(4 - x ^ 2) / (2 * π) := by
    rw [Complex.div_ofNat_im, Complex.add_im, im_cpow_mul_cpow_ofReal]
    simp
    field_simp
  rw [← hval]
  exact him.const_mul π⁻¹

end SpinGlasses
