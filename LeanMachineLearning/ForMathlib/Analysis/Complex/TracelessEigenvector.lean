/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The phase of the top eigenvector of a two by two transfer matrix

For `M = C + S (-c σ_z + s σ_x)` with `C² - S² = 1` and `c² + s² = 1`, the eigenvectors of
`M diag(1, t²) M` are determined by its traceless part, whose entries form a complex number that
factorizes. This gives the phase of the square of an eigenvector.

## Main results

* `Matrix.traceless_mul_diagonal_mul_mulVec`: the eigenvector equations of the traceless part.
* `Complex.traceless_entries_eq_neg_mul`: the factorization of the traceless part.
* `Complex.neg_one_sub_mul_I_sq_div_eq`: the phase of the eigenvector.

## References

* B. M. McCoy, T. T. Wu, *The two-dimensional Ising model*, Harvard University Press, 1973,
  Chapter VIII. The statements in this two by two form are not taken from a source.
-/

public section

/-- If `μ (r₀ - i r₁)² = -k e P (r₀² + r₁²)` with `μ, k > 0` and `|e| = 1`, then the unit complex
number `-(r₀ - i r₁)² / (r₀² + r₁²)` is `e P / |P|`. -/
lemma Complex.neg_one_sub_mul_I_sq_div_eq {k μ r₀ r₁ ρ : ℝ} {e P : ℂ} (hr : 0 < r₀) (hμ : 0 < μ)
    (hk : 0 < k) (he : ‖e‖ = 1)
    (h : (μ : ℂ) * (r₀ - r₁ * Complex.I) ^ 2 =
      ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) * -((k : ℂ) * (e * P)))
    (hρ : ρ = r₁ / r₀) :
    -(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) = e * (P / ((‖P‖ : ℝ) : ℂ)) := by
  have hr' : (r₀ : ℂ) ≠ 0 := mod_cast hr.ne'
  have hμ' : (μ : ℂ) ≠ 0 := mod_cast hμ.ne'
  have hN : ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg _)).ne'
  have h1 : -(1 - (ρ : ℂ) * Complex.I) ^ 2 / ((1 + ρ ^ 2 : ℝ) : ℂ) =
      -(r₀ - r₁ * Complex.I) ^ 2 / ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) := by
    have hN' : (r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hN
    rw [hρ]
    push_cast
    field_simp
  have h2 : -(r₀ - r₁ * Complex.I) ^ 2 / ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) =
      ((k / μ : ℝ) : ℂ) * (e * P) := by
    rw [div_eq_iff hN, Complex.ofReal_div]
    field_simp
    linear_combination -h
  have hn : k / μ * ‖P‖ = 1 := by
    have hw : ‖(r₀ : ℂ) - r₁ * Complex.I‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    have := congrArg norm h2
    rw [norm_div, norm_neg, norm_pow, hw, Complex.norm_real, norm_mul, norm_mul, he, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), div_self (Complex.ofReal_ne_zero.1 hN)] at this
    exact this.symm
  rw [h1, h2, eq_inv_of_mul_eq_one_left hn, Complex.ofReal_inv]
  ring

/-- The traceless part of `M diag(1, t²) M`, for `M = C + S (-c σ_z + s σ_x)`, applied to the
image `(r₀, r₁) = M diag(1, t) (b, d)` of an eigenvector `(b, d)` of `diag(1, t) M² diag(1, t)`. -/
lemma Matrix.traceless_mul_diagonal_mul_mulVec {C S c s t b d l : ℝ} (hC : C ^ 2 - S ^ 2 = 1)
    (hc : c ^ 2 + s ^ 2 = 1) (e₁ : (C ^ 2 + S ^ 2 - 2 * S * C * c) * b + b * d = l * b)
    (e₂ : b * b + t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c) * d = l * d) :
    let r₀ := (C - S * c) * b + S * s * (t * d)
    let r₁ := S * s * b + (C + S * c) * (t * d)
    let u := (1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c)
    let v := (1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s)
    let μ := l - (C ^ 2 + S ^ 2 - 2 * S * C * c +
      t ^ 2 * (C ^ 2 + S ^ 2 + 2 * S * C * c)) / 2
    b = t * (2 * S * C * s) → u * r₀ + v * r₁ = μ * r₀ ∧ v * r₀ - u * r₁ = μ * r₁ := by
  intro r₀ r₁ u v μ hb
  subst hb
  constructor
  · linear_combination (C - S * c) * e₁ + S * s * t * e₂ +
      S ^ 2 * ((C - S * c) * (t * (2 * S * C * s)) + S * s * t ^ 3 * d) * hc -
      r₀ / 2 * ((1 - t ^ 2) * hC + 2 * t ^ 2 * S ^ 2 * hc)
  · linear_combination S * s * e₁ + (C + S * c) * t * e₂ +
      S ^ 2 * (S * s * (t * (2 * S * C * s)) + (C + S * c) * t ^ 3 * d) * hc -
      r₁ / 2 * (2 * S ^ 2 * hc - (1 - t ^ 2) * hC)

/-- The same traceless part as a complex number factorizes, with `e = c + i s` and
`z = (1 - t) / (1 + t)`. -/
lemma Complex.traceless_entries_eq_neg_mul {C S c s t z : ℝ} (hC : C ^ 2 - S ^ 2 = 1) (hc : c ^ 2
    + s ^ 2 = 1)
    (hC0 : C ≠ 0) (hS0 : S ≠ 0) (hz : z * (1 + t) = 1 - t) :
    (((1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c) : ℝ) : ℂ) -
        (((1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s) : ℝ) : ℂ) * Complex.I =
      -(((S * C * (1 + t) ^ 2 / 2 : ℝ) : ℂ) * ((c + s * Complex.I) *
        ((1 - ((S / C * z : ℝ) : ℂ) * (c + s * Complex.I)) *
          (1 - ((z / (S / C) : ℝ) : ℂ) * (c - s * Complex.I))))) := by
  set e : ℂ := c + s * Complex.I with he
  set e' : ℂ := c - s * Complex.I with he'
  have hee : e * e' = 1 := by
    have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := mod_cast hc
    rw [he, he']
    linear_combination h - (s : ℂ) ^ 2 * Complex.I_sq
  have hsq : (((1 - t ^ 2) / 2 * (1 + 2 * S ^ 2 * c ^ 2) - (1 + t ^ 2) * (S * C * c) : ℝ) : ℂ) -
        (((1 + t ^ 2) * (S * C * s) - (1 - t ^ 2) * (S ^ 2 * c * s) : ℝ) : ℂ) * Complex.I =
      ((C - S * e) ^ 2 - (t : ℂ) ^ 2 * (C + S * e) ^ 2) / 2 := by
    have h₁ : (C : ℂ) ^ 2 - (S : ℂ) ^ 2 = 1 := mod_cast hC
    have h₂ : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := mod_cast hc
    rw [he]
    push_cast
    linear_combination (-(1 - (t : ℂ) ^ 2) / 2) * h₁ + ((1 - (t : ℂ) ^ 2) * (S : ℂ) ^ 2 / 2) * h₂ -
      ((1 - (t : ℂ) ^ 2) * (S : ℂ) ^ 2 * (s : ℂ) ^ 2 / 2) * Complex.I_sq
  have hC' : (C : ℂ) ≠ 0 := mod_cast hC0
  have hS' : (S : ℂ) ≠ 0 := mod_cast hS0
  have hz' : (z : ℂ) * (1 + t) = 1 - t := mod_cast hz
  have hprod : ((S * C * (1 + t) ^ 2 / 2 : ℝ) : ℂ) * (e *
        ((1 - ((S / C * z : ℝ) : ℂ) * e) * (1 - ((z / (S / C) : ℝ) : ℂ) * e'))) =
      ((C : ℂ) * (1 + t) - S * (z * (1 + t)) * e) *
        ((S : ℂ) * (1 + t) * e - C * (z * (1 + t)) * (e * e')) / 2 := by
    push_cast
    field_simp
  rw [hsq, hprod, hz', hee]
  ring
