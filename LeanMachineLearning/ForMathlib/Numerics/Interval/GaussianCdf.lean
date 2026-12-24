/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Series
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.CdfSeries

/-!
# Computable enclosures of the Gaussian density and distribution function

Interval arithmetic with dyadic endpoints, in the style of Mathlib's
`Inclusion.IntervalDyadicReal`: for a rational `a / b` the functions of this file return a dyadic
interval that contains the standard Gaussian density, respectively the distribution function, at
`a / b`. The definitions evaluate in the kernel, so a numerical inequality can be proved by
`decide +kernel`.

The normalizing constant `(√(2 π))⁻¹` is an argument, so that it is computed only once. The
distribution function is evaluated by its series with positive terms, without cancellation; the
error is relative to the density, which keeps the lower tail accurate.

## Main results

* `invSqrtTwoPi`, `invSqrtTwoPi_mem`: the normalizing constant; `invSqrtTwoPiExplicit` is an
  enclosure with explicit endpoints.
* `gaussianPDF`, `gaussianPDF_mem`: the density.
* `gaussianCDF`, `gaussianCDF_mem`: the distribution function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped Nat

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The dyadic number `n / 2 ^ e`, as a real number. -/
theorem toReal_ofIntWithPrec (n : ℤ) (e : ℕ) :
    Dyadic.toReal (Dyadic.ofIntWithPrec n e) = n / 2 ^ e := by
  rw [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  push_cast
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem ofIntWithPrec_mem (n : ℤ) (e : ℕ) :
    (n / 2 ^ e : ℝ) ∈ Interval.singleton (Dyadic.ofIntWithPrec n e) := by
  rw [← toReal_ofIntWithPrec]
  exact Interval.mem_map_singleton _ Dyadic.toReal

/-- An upper bound for the elements of an interval, from its upper endpoint. -/
theorem le_toReal_of_mem {x : ℝ} {I : Interval Dyadic} {d : Dyadic} (hx : x ∈ I)
    (h : I.ub ≤ (d : WithTop Dyadic)) : x ≤ d.toReal := by
  rcases I with ⟨l, _ | u⟩
  · exact absurd (top_le_iff.1 h) (WithTop.coe_ne_top)
  · exact (((Interval.mem_map_iff _).1 (mem_iff_mem_map.1 hx)).2 u rfl).trans
      (Dyadic.toReal_le_toReal.2 (WithTop.coe_le_coe.1 h))

/-- A lower bound for the elements of an interval, from its lower endpoint. -/
theorem toReal_le_of_mem {x : ℝ} {I : Interval Dyadic} {d : Dyadic} (hx : x ∈ I)
    (h : (d : WithBot Dyadic) ≤ I.lb) : d.toReal ≤ x := by
  rcases I with ⟨_ | l, u⟩
  · exact absurd (le_bot_iff.1 h) (WithBot.coe_ne_bot)
  · exact (Dyadic.toReal_le_toReal.2 (WithBot.coe_le_coe.1 h)).trans
      (((Interval.mem_map_iff _).1 (mem_iff_mem_map.1 hx)).1 l rfl)

/-- An enclosure of an interval that contains `x` contains `x`. It replaces a computed interval by
one with explicit endpoints. -/
theorem mem_Icc_coe_of_mem {x : ℝ} {I : Interval Dyadic} {l u : Dyadic} (hx : x ∈ I)
    (hl : (l : WithBot Dyadic) ≤ I.lb) (hu : I.ub ≤ (u : WithTop Dyadic)) :
    x ∈ (⟨l, u⟩ : Interval Dyadic) :=
  (mem_mk_coe x l u).2 ⟨toReal_le_of_mem hx hl, le_toReal_of_mem hx hu⟩

/-- An enclosure of `(√(2 π))⁻¹`. -/
def invSqrtTwoPi (prec : ℕ) : Interval Dyadic :=
  div (.singleton 1) (sqrt ((Interval.singleton 2).mul (pi (prec + 5))) (prec + 5)) prec

theorem invSqrtTwoPi_def (prec : ℕ) : invSqrtTwoPi prec =
    div (.singleton 1) (sqrt ((Interval.singleton 2).mul (pi (prec + 5))) (prec + 5)) prec := rfl

theorem invSqrtTwoPi_mem (prec : ℕ) : (√(2 * π))⁻¹ ∈ invSqrtTwoPi prec := by
  rw [← one_div, invSqrtTwoPi_def]
  exact div_mem (by simpa using natCast_mem 1)
    (sqrt_mem _ (mul_mem (by simpa using natCast_mem 2) (pi_mem _))) prec

/-- An enclosure of `(√(2 π))⁻¹` of width `2 ^ (-65)`, with explicit endpoints. -/
def invSqrtTwoPiExplicit : Interval Dyadic :=
  ⟨(Dyadic.ofIntWithPrec 14718372293494604904 65 : Dyadic),
    (Dyadic.ofIntWithPrec 14718372293494604905 65 : Dyadic)⟩

theorem invSqrtTwoPiExplicit_def : invSqrtTwoPiExplicit =
    ⟨(Dyadic.ofIntWithPrec 14718372293494604904 65 : Dyadic),
      (Dyadic.ofIntWithPrec 14718372293494604905 65 : Dyadic)⟩ := rfl

theorem invSqrtTwoPiExplicit_mem : (√(2 * π))⁻¹ ∈ invSqrtTwoPiExplicit :=
  mem_Icc_coe_of_mem (invSqrtTwoPi_mem 65) (by decide +kernel) (by decide +kernel)

/-- An enclosure of the standard Gaussian density at `a / b`, from an enclosure `C` of the
normalizing constant `(√(2 π))⁻¹`. -/
def gaussianPDF (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) : Interval Dyadic :=
  roundOut (C.mul (exp (rat (mkRat (-a ^ 2) (2 * b ^ 2)) prec) prec)) prec

theorem gaussianPDF_def (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) :
    gaussianPDF C a b prec =
      roundOut (C.mul (exp (rat (mkRat (-a ^ 2) (2 * b ^ 2)) prec) prec)) prec := rfl

theorem gaussianPDF_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (a : ℤ) (b prec : ℕ) :
    gaussianPDFReal 0 1 (a / b) ∈ gaussianPDF C a b prec := by
  have e : gaussianPDFReal 0 1 (a / b) =
      (√(2 * π))⁻¹ * rexp ((mkRat (-a ^ 2) (2 * b ^ 2) : ℚ) : ℝ) := by
    rw [gaussianPDFReal_def, Rat.mkRat_eq_div]
    push_cast
    rw [mul_one, mul_one, sub_zero, div_pow, neg_div, neg_div, div_div, mul_comm (_ ^ 2) (2 : ℝ)]
  rw [e, gaussianPDF_def]
  exact roundOut_mem (mul_mem hC (exp_mem (ratCast_mem _ prec) prec)) prec

/-- An enclosure of the standard Gaussian distribution function at `a / b`, from an enclosure `P`
of the density at the same point and `n` terms of the series. If `n` is too small for the error
bound, the result is the whole line. -/
def gaussianCDF (P : Interval Dyadic) (a : ℤ) (b n prec : ℕ) : Interval Dyadic :=
  if 2 * a ^ 2 ≤ (2 * n + 3) * b ^ 2 ∧ b ≠ 0 then
    let X := hypergeomPartialSum (fun _ ↦ a ^ 2) (fun j ↦ (2 * j + 3) * b ^ 2) 0 n
    roundOut ((Interval.singleton (Dyadic.ofIntWithPrec 1 1)).add
      (P.mul (ratBall (a * X.sumNum) (2 * |a * X.termNum|) (b * X.den) prec))) prec
  else .univ Dyadic

theorem gaussianCDF_def (P : Interval Dyadic) (a : ℤ) (b n prec : ℕ) :
    gaussianCDF P a b n prec =
      if 2 * a ^ 2 ≤ (2 * n + 3) * b ^ 2 ∧ b ≠ 0 then
        letI X := hypergeomPartialSum (fun _ ↦ a ^ 2) (fun j ↦ (2 * j + 3) * b ^ 2) 0 n
        roundOut ((Interval.singleton (Dyadic.ofIntWithPrec 1 1)).add
          (P.mul (ratBall (a * X.sumNum) (2 * |a * X.termNum|) (b * X.den) prec))) prec
      else .univ Dyadic := rfl

theorem gaussianCDF_mem {P : Interval Dyadic} {a : ℤ} {b : ℕ}
    (hP : gaussianPDFReal 0 1 (a / b) ∈ P) (n prec : ℕ) :
    cdf (gaussianReal 0 1) (a / b) ∈ gaussianCDF P a b n prec := by
  rw [gaussianCDF_def]
  split_ifs with h
  swap
  · exact Interval.mem_map_univ Dyadic.toReal _
  obtain ⟨hn, hb⟩ := h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  obtain ⟨hterm, hsum⟩ := hypergeomPartialSum_spec (Int.castRingHom ℝ) (fun _ ↦ a ^ 2)
    (fun j ↦ (2 * j + 3) * b ^ 2) (fun j ↦ by positivity) 0
    (fun k ↦ ((a : ℝ) / b) ^ (2 * k + 1) / (2 * k + 1)‼)
    (fun j ↦ by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, Nat.doubleFactorial_add_two]
      push_cast [eq_intCast, zero_add]
      rw [pow_add _ (2 * j + 1) 2, div_pow _ _ 2]
      field) n
  set X := hypergeomPartialSum (R := ℤ) (fun _ ↦ a ^ 2) (fun j ↦ (2 * j + 3) * b ^ 2) 0 n
  have hφ : 0 < gaussianPDFReal 0 1 ((a : ℝ) / b) := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hx : 2 * ((a : ℝ) / b) ^ 2 ≤ 2 * n + 3 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have key := abs_cdf_gaussianReal_sub_sum_le hx
  simp only [mul_zero, zero_add, pow_one, show 1‼ = 1 from rfl, Nat.cast_one, div_one,
    eq_intCast] at hterm hsum
  rw [← hsum, ← hterm] at key
  have e : cdf (gaussianReal 0 1) ((a : ℝ) / b) = (1 : ℤ) / 2 ^ 1 + gaussianPDFReal 0 1 (a / b) *
      ((cdf (gaussianReal 0 1) (a / b) - 1 / 2) / gaussianPDFReal 0 1 (a / b)) := by
    rw [mul_div_cancel₀ _ hφ.ne']
    push_cast
    ring
  rw [e]
  refine roundOut_mem (add_mem (ofIntWithPrec_mem 1 1) (mul_mem hP (ratBall_mem ?_ prec))) prec
  rw [div_sub' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  push_cast
  rw [abs_div, abs_mul, abs_div (a : ℝ), Nat.abs_cast, Nat.abs_cast] at key
  rw [abs_mul]
  convert key using 1
  · congr 1
    ring
  · field_simp

end Inclusion.IntervalDyadicReal
