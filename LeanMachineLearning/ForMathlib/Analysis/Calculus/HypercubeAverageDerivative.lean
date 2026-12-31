/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.HypercubeExpRatio
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverage

/-!
# Derivatives of averages over the hypercube, Lemma 6.3.3 in differentiated form

For means `x ∈ ℝ^ι` the average `⟨f⟩_x = ∑_η ∏_j (1 + x_j η_j) / 2 · f η` over the hypercube is
affine in each coordinate `x i`, with derivative `⟨Δ_i f⟩_x` (Talagrand's Lemma 6.3.2,
`hasDerivAt_sum_prod_update`). Hence a ratio `⟨g⟩_x / ⟨h⟩_x` of averages with `h > 0` is
differentiable with derivative (6.55) (`hasDerivAt_div_sum_prod_update`), bounded by `2 c` when
`|g| ≤ h` and `|Δ_i g|, |Δ_i h| ≤ c h` (`abs_div_sub_mul_div_sq_le`). For the ratios of exponential
averages of Section 6.3 this is the statement of Lemma 6.3.3: the derivative in `x i` is at most
`o i e^{o i}`, `o i` the oscillation of the exponent in the `i`-th spin
(`exists_hasDerivAt_div_sum_prod_sum_mul_exp`). The integrated form is
`abs_div_sum_prod_sum_mul_exp_sub_le`, which does not need the differentiability.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 6.3.2 and 6.3.3.
-/

@[expose] public section

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 6.3.2 (6.53), derivative form.** The derivative of `⟨f⟩_x` in the coordinate `x i` is
`⟨Δ_i f⟩_x`, `Δ_i f η = (f η⁺ - f η⁻) / 2` (with the means `x i` arbitrary reals, not only in
`[-1, 1]`: the weights are affine in `x i`). -/
theorem hasDerivAt_sum_prod_update (x : ι → ℝ) (i : ι) (f : (ι → ℤˣ) → ℝ) :
    HasDerivAt (fun t => ∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : ℝ)) / 2) * f η)
      (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
        ((f (Function.update η i 1) - f (Function.update η i (-1))) / 2)) (x i) := by
  have h := sum_prod_update_zero_mul_coord x i f
  have hfun : (fun t => ∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : ℝ)) / 2) * f η) =
      fun t => (∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : ℝ)) / 2) * f η) +
        t * ∑ η, (∏ j, (1 + Function.update x i 0 j * ((η j : ℤ) : ℝ)) / 2) *
          (((η i : ℤ) : ℝ) * f η) := funext fun t => sum_prod_update_smul_eq x i t f
  rw [hfun]
  exact (((hasDerivAt_id (x i)).mul_const _).const_add _).congr_deriv (by rw [one_mul, h])

/-- **Lemma 6.3.3, the derivative of a ratio (6.55).** For means in `[-1, 1]` and `h > 0`,
`∂/∂x_i ⟨g⟩_x / ⟨h⟩_x = ⟨Δ_i g⟩_x / ⟨h⟩_x - ⟨g⟩_x ⟨Δ_i h⟩_x / ⟨h⟩_x²`. -/
theorem hasDerivAt_div_sum_prod_update {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) (i : ι)
    {g h : (ι → ℤˣ) → ℝ} (hh : ∀ η, 0 < h η) :
    HasDerivAt (fun t => (∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : ℝ)) / 2) * g η) /
        ∑ η, (∏ j, (1 + Function.update x i t j * ((η j : ℤ) : ℝ)) / 2) * h η)
      ((∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
          ((g (Function.update η i 1) - g (Function.update η i (-1))) / 2)) /
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * h η) -
      (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * g η) *
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
          ((h (Function.update η i 1) - h (Function.update η i (-1))) / 2)) /
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * h η) ^ 2) (x i) := by
  have hpos := sum_prod_mul_pos hx hh
  have hpos' : (∑ η, (∏ j, (1 + Function.update x i (x i) j * ((η j : ℤ) : ℝ)) / 2) * h η) ≠ 0 := by
    rw [Function.update_eq_self]; exact hpos.ne'
  have := (hasDerivAt_sum_prod_update x i g).div (hasDerivAt_sum_prod_update x i h) hpos'
  rw [Function.update_eq_self] at this
  convert this using 1
  field_simp

/-- **Lemma 6.3.3, bound on the derivative of a ratio.** If `h > 0`, `|g| ≤ h` and
`|Δ_i g|, |Δ_i h| ≤ c h`, the derivative (6.55) of `⟨g⟩_x / ⟨h⟩_x` in `x i` is at most `2 c`. -/
theorem abs_div_sub_mul_div_sq_le {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) (i : ι)
    {g h : (ι → ℤˣ) → ℝ} {c : ℝ} (hh : ∀ η, 0 < h η) (hg : ∀ η, |g η| ≤ h η)
    (hΔg : ∀ η, |(g (Function.update η i 1) - g (Function.update η i (-1))) / 2| ≤ c * h η)
    (hΔh : ∀ η, |(h (Function.update η i 1) - h (Function.update η i (-1))) / 2| ≤ c * h η) :
    |(∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
          ((g (Function.update η i 1) - g (Function.update η i (-1))) / 2)) /
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * h η) -
      (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * g η) *
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
          ((h (Function.update η i 1) - h (Function.update η i (-1))) / 2)) /
        (∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * h η) ^ 2| ≤ 2 * c := by
  set H := ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * h η with hH
  have hpos : 0 < H := sum_prod_mul_pos hx hh
  have hb : ∀ u : (ι → ℤˣ) → ℝ, (∀ η, |u η| ≤ c * h η) →
      |∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * u η| ≤ c * H := fun u hu => by
    refine (abs_sum_prod_mul_le hx (v := fun η => c * h η) hu).trans_eq ?_
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    rw [hH]
  have h1 := hb _ hΔg
  have h2 := hb _ hΔh
  have h3 := abs_sum_prod_mul_le hx hg
  rw [← hH] at h3
  set A := ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
    ((g (Function.update η i 1) - g (Function.update η i (-1))) / 2)
  set B := ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) *
    ((h (Function.update η i 1) - h (Function.update η i (-1))) / 2)
  set G := ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : ℝ)) / 2) * g η
  have e : A / H - G * B / H ^ 2 = (A * H - G * B) / H ^ 2 := by field_simp
  rw [e, abs_div, abs_of_pos (pow_pos hpos 2), div_le_iff₀ (pow_pos hpos 2)]
  calc |A * H - G * B| ≤ |A| * H + |G| * |B| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hpos]
    _ ≤ c * H * H + H * (c * H) := by gcongr
    _ = 2 * c * H ^ 2 := by ring

/-- **Lemma 6.3.3, derivative form for exponential averages.** Let `E σ ε` change by at most `o i`
when the spin `σ i` is changed, and `|w ε| ≤ 1`. For means `x ∈ [-1, 1]^ι` the ratio
`⟨∑_ε w ε e^{E · ε}⟩_x / ⟨∑_ε e^{E · ε}⟩_x` is differentiable in `x i`, with derivative at most
`o i e^{o i}` in absolute value. -/
theorem exists_hasDerivAt_div_sum_prod_sum_mul_exp {κ : Type*} [Fintype κ] [Nonempty κ]
    {w : κ → ℝ} (hw : ∀ ε, |w ε| ≤ 1) {E : (ι → ℤˣ) → κ → ℝ} {o : ι → ℝ}
    (hE : ∀ i η a b ε, |E (Function.update η i a) ε - E (Function.update η i b) ε| ≤ o i)
    {x : ι → ℝ} (hx : ∀ j, |x j| ≤ 1) (i : ι) :
    ∃ d : ℝ, HasDerivAt (fun t =>
      (∑ σ : ι → ℤˣ, (∏ j, (1 + Function.update x i t j * ((σ j : ℤ) : ℝ)) / 2) *
          ∑ ε, w ε * Real.exp (E σ ε)) /
        ∑ σ : ι → ℤˣ, (∏ j, (1 + Function.update x i t j * ((σ j : ℤ) : ℝ)) / 2) *
          ∑ ε, Real.exp (E σ ε)) d (x i) ∧ |d| ≤ o i * Real.exp (o i) := by
  have hpos : ∀ σ, 0 < ∑ ε, Real.exp (E σ ε) := fun σ =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hg : ∀ σ, |∑ ε, w ε * Real.exp (E σ ε)| ≤ ∑ ε, Real.exp (E σ ε) := fun σ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hw ε))
  refine ⟨_, hasDerivAt_div_sum_prod_update hx i (g := fun σ => ∑ ε, w ε * Real.exp (E σ ε))
    (h := fun σ => ∑ ε, Real.exp (E σ ε)) hpos, ?_⟩
  have := abs_div_sub_mul_div_sq_le hx i (g := fun σ => ∑ ε, w ε * Real.exp (E σ ε))
    (h := fun σ => ∑ ε, Real.exp (E σ ε)) (c := o i / 2 * Real.exp (o i)) hpos hg
    (fun η => abs_sum_mul_exp_update_sub_div_two_le hE hw i η)
    (fun η => by
      simpa using abs_sum_mul_exp_update_sub_div_two_le hE (w := fun _ => (1 : ℝ))
        (fun _ => by simp) i η)
  refine this.trans_eq ?_
  ring
