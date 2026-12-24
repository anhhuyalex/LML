/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Numerics.Interval.GaussianQuadrature
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.SecondOrderTangentBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.CellMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# A computable upper bound for the Gaussian average of `log Φ (a z + b)`

Let `Φ` be the distribution function of the standard Gaussian law and let `a = p / q`, `b = w / q`
be rational. This file encloses `log Φ (a z + b)` and its first two derivatives on dyadic cells,
and it bounds the average of `log Φ (a z + b)` over a standard Gaussian `z` from above by an
interval that evaluates in the kernel. On the left tail the concave function is bounded by its
tangent line, and on the right tail it is bounded by `0`.

The second derivative on a cell is enclosed by the hazard rate at the centre of the cell, because
the hazard rate and its difference from the identity are Lipschitz with constant `1`.

## Main results

* `logGaussianCDFCell`: the enclosures on a cell.
* `logGaussianCDFBound`, `exists_mem_logGaussianCDFBound_integral_le`: the bound for the average.
* `integral_log_cdf_le_of_logGaussianCDFBound`: an explicit bound from one comparison of dyadic
  numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- Enclosures of the ratio `φ / Φ` of the standard Gaussian density and distribution function and
of `log Φ` at `a / b`. -/
def gaussianRatioLog (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) :
    Interval Dyadic × Interval Dyadic :=
  let N := gaussianNode C a b prec
  (div N.1 N.2 prec, log N.2 prec)

theorem gaussianRatioLog_def (C : Interval Dyadic) (a : ℤ) (b prec : ℕ) :
    gaussianRatioLog C a b prec = (div (gaussianNode C a b prec).1 (gaussianNode C a b prec).2 prec,
      log (gaussianNode C a b prec).2 prec) := rfl

theorem gaussianRatioLog_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (a : ℤ) (b prec : ℕ) :
    gaussianHazard (-(a / b)) ∈ (gaussianRatioLog C a b prec).1 ∧
      Real.log (cdf (gaussianReal 0 1) (a / b)) ∈ (gaussianRatioLog C a b prec).2 := by
  rw [gaussianHazard_neg, gaussianRatioLog_def]
  exact ⟨div_mem (gaussianPDFReal_mem_gaussianNode hC a b prec) (cdf_mem_gaussianNode hC a b prec)
    prec, log_mem prec (cdf_mem_gaussianNode hC a b prec)⟩

/-- The symmetric interval `[-t, t]` for `t` in the given interval. -/
def symmetricHull (T : Interval Dyadic) : Interval Dyadic := .Icc T.neg.lb T.ub

theorem symmetricHull_def (T : Interval Dyadic) : symmetricHull T = .Icc T.neg.lb T.ub := rfl

theorem mem_symmetricHull {x t : ℝ} {T : Interval Dyadic} (ht : t ∈ T) (hx : |x| ≤ t) :
    x ∈ symmetricHull T :=
  mem_iff_mem_map.2 (Interval.mem_Icc_of_le (neg_mem ht) (abs_le.1 hx).1 (abs_le.1 hx).2 ht)

/-- Enclosures of `log Φ (a z + b)` and its derivative at the centre of the cell
`[j / 2ᵉ, (j + 1) / 2ᵉ]`, and of its second derivative on the cell, for `a = p / q` and
`b = w / q`. -/
def logGaussianCDFCell (C : Interval Dyadic) (p w : ℤ) (q e prec : ℕ) (j : ℤ) :
    Interval Dyadic × Interval Dyadic × Interval Dyadic :=
  let Y := gaussianRatioLog C (p * (2 * j + 1) + w * 2 ^ (e + 1)) (q * 2 ^ (e + 1)) prec
  let A := rat (mkRat p q) prec
  let H := Y.1.add (symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec))
  (Y.2, A.mul Y.1, (A.mul (A.mul (H.mul (H.add
    (rat (mkRat (p * (2 * j + 1) + w * 2 ^ (e + 1)) (q * 2 ^ (e + 1))) prec))))).neg)

theorem logGaussianCDFCell_def (C : Interval Dyadic) (p w : ℤ) (q e prec : ℕ) (j : ℤ) :
    logGaussianCDFCell C p w q e prec j =
      letI Y := gaussianRatioLog C (p * (2 * j + 1) + w * 2 ^ (e + 1)) (q * 2 ^ (e + 1)) prec
      letI A := rat (mkRat p q) prec
      letI H := Y.1.add (symmetricHull (rat (mkRat |p| (q * 2 ^ (e + 1))) prec))
      (Y.2, A.mul Y.1, (A.mul (A.mul (H.mul (H.add
        (rat (mkRat (p * (2 * j + 1) + w * 2 ^ (e + 1)) (q * 2 ^ (e + 1))) prec))))).neg) := rfl

theorem mkRat_mem (n : ℤ) (d prec : ℕ) : (n / d : ℝ) ∈ rat (mkRat n d) prec := by
  simpa [Rat.mkRat_eq_div] using ratCast_mem (mkRat n d) prec

theorem logGaussianCDFCell_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (p w : ℤ) {q : ℕ}
    (hq : q ≠ 0) (e prec : ℕ) (j : ℤ) :
    Real.log (cdf (gaussianReal 0 1) (p / q * ((2 * j + 1) / 2 ^ (e + 1)) + w / q)) ∈
      (logGaussianCDFCell C p w q e prec j).1 ∧
    p / q * gaussianHazard (-(p / q * ((2 * j + 1) / 2 ^ (e + 1)) + w / q)) ∈
      (logGaussianCDFCell C p w q e prec j).2.1 ∧
    ∀ z ∈ Icc (j / 2 ^ e : ℝ) ((j + 1) / 2 ^ e),
      -(p / q * (p / q * (gaussianHazard (-(p / q * z + w / q)) *
        (gaussianHazard (-(p / q * z + w / q)) + (p / q * z + w / q))))) ∈
        (logGaussianCDFCell C p w q e prec j).2.2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  set a : ℝ := p / q with ha
  set y : ℝ := a * ((2 * j + 1) / 2 ^ (e + 1)) + w / q with hy
  have ey : ((p * (2 * j + 1) + w * 2 ^ (e + 1) : ℤ) : ℝ) / (q * 2 ^ (e + 1) : ℕ) = y := by
    push_cast
    rw [hy, ha]
    field_simp
  obtain ⟨h1, h2⟩ := gaussianRatioLog_mem hC (p * (2 * j + 1) + w * 2 ^ (e + 1))
    (q * 2 ^ (e + 1)) prec
  have hY := mkRat_mem (p * (2 * j + 1) + w * 2 ^ (e + 1)) (q * 2 ^ (e + 1)) prec
  rw [ey] at h1 h2 hY
  have hA := mkRat_mem p q prec
  rw [logGaussianCDFCell_def]
  refine ⟨h2, mul_mem hA h1, fun z hz => neg_mem (mul_mem hA (mul_mem hA ?_))⟩
  -- the distance to the centre of the cell
  have hd : |-(a * z + w / q) - -y| ≤ (|p| : ℤ) / (q * 2 ^ (e + 1) : ℕ) := by
    have e1 : -(a * z + w / q) - -y = -(a * (z - (2 * j + 1) / 2 ^ (e + 1))) := by rw [hy]; ring
    have e2 : ((|p| : ℤ) : ℝ) / (q * 2 ^ (e + 1) : ℕ) = |a| * (1 / 2 ^ (e + 1)) := by
      rw [ha, abs_div, Nat.abs_cast]
      push_cast
      field_simp
    rw [e1, e2, abs_neg, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg _)
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    have e3 : ((2 * j + 1) / 2 ^ (e + 1) : ℝ) = j / 2 ^ e + 1 / 2 ^ (e + 1) := by
      rw [pow_succ]; field_simp
    have e4 : ((j + 1) / 2 ^ e : ℝ) = j / 2 ^ e + 2 * (1 / 2 ^ (e + 1)) := by
      rw [pow_succ]; field_simp
    rw [e3]
    have := hz.1
    have := hz.2
    constructor <;> linarith
  have hT := mkRat_mem |p| (q * 2 ^ (e + 1)) prec
  have k1 := mem_symmetricHull hT ((abs_gaussianHazard_sub_le _ _).trans hd)
  have k2 := mem_symmetricHull hT ((abs_gaussianHazard_sub_self_sub_le _ _).trans hd)
  have m1 := add_mem h1 k1
  have m2 := add_mem (add_mem h1 k2) hY
  rw [add_sub_cancel] at m1
  convert mul_mem m1 m2 using 2
  ring

/-- **Certified quadrature for `log Φ (a z + b)`** over a dyadic interval. -/
theorem setIntegral_log_cdf_mem {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C) (p w : ℤ) {q : ℕ}
    (hq : q ≠ 0) (e prec : ℕ) (m : ℤ) (n : ℕ) :
    ∫ z in Ioc (m / 2 ^ e : ℝ) ((m + n) / 2 ^ e),
        Real.log (cdf (gaussianReal 0 1) (p / q * z + w / q)) ∂gaussianReal 0 1 ∈
      (gaussianQuadrature (logGaussianCDFCell C p w q e prec) C e prec m n).2 :=
  setIntegral_mem_gaussianQuadrature hC e prec m n
    (integrable_log_cdf_affine_gaussianReal _ _) (fun z _ => hasDerivAt_log_cdf_affine _ _ z)
    (fun z _ => hasDerivAt_gaussianHazard_affine _ _ z)
    (fun j _ _ => (logGaussianCDFCell_mem hC p w hq e prec j).1)
    (fun j _ _ => (logGaussianCDFCell_mem hC p w hq e prec j).2.1)
    fun j _ _ => (logGaussianCDFCell_mem hC p w hq e prec j).2.2

/-- **Tangent bound on the left tail:** the integral of `log Φ (a z + b)` over `(-∞, u]` is at most
`log Φ (a u + b) Φ u - a (φ / Φ) (a u + b) (φ u + u Φ u)`. -/
theorem setIntegral_Iic_log_cdf_le (a b u : ℝ) :
    ∫ z in Iic u, Real.log (cdf (gaussianReal 0 1) (a * z + b)) ∂gaussianReal 0 1 ≤
      Real.log (cdf (gaussianReal 0 1) (a * u + b)) * cdf (gaussianReal 0 1) u -
        a * gaussianHazard (-(a * u + b)) *
          (gaussianPDFReal 0 1 u + u * cdf (gaussianReal 0 1) u) := by
  have h2 : Integrable (fun z : ℝ => (z - u) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const _)).integrable_sq
  have h := setIntegral_le_of_deriv2_le (k := 0) ordConnected_Iic (self_mem_Iic (a := u))
    (measure_ne_top _ _) h2.integrableOn
    (integrable_log_cdf_affine_gaussianReal a b).integrableOn
    (fun z _ => hasDerivAt_log_cdf_affine a b z) (fun z _ => hasDerivAt_gaussianHazard_affine a b z)
    fun z _ => by
      have := gaussianHazard_mul_sub_pos (-(a * z + b))
      rw [sub_neg_eq_add] at this
      nlinarith [mul_nonneg (mul_self_nonneg a) this.le]
  rw [setIntegral_Iic_sub_gaussianReal, ← cdf_eq_real] at h
  linarith

/-- An interval whose upper endpoint bounds the average of `log Φ (a z + b)` over a standard
Gaussian `z`, for `a = p / q` and `b = w / q`. It uses `n` cells of length `2⁻ᵉ` that start at
`m / 2ᵉ`, and the tangent line on the left of `m / 2ᵉ`. -/
def logGaussianCDFBound (C : Interval Dyadic) (p w : ℤ) (q e prec : ℕ) (m : ℤ) (n : ℕ) :
    Interval Dyadic :=
  let Y := gaussianRatioLog C (p * m + w * 2 ^ e) (q * 2 ^ e) prec
  let N := gaussianNode C m (2 ^ e) prec
  ((Y.2.mul N.2).sub (((rat (mkRat p q) prec).mul Y.1).mul
    (N.1.add ((Interval.singleton (.ofIntWithPrec m e)).mul N.2)))).add
    (gaussianQuadrature (logGaussianCDFCell C p w q e prec) C e prec m n).2

theorem logGaussianCDFBound_def (C : Interval Dyadic) (p w : ℤ) (q e prec : ℕ) (m : ℤ) (n : ℕ) :
    logGaussianCDFBound C p w q e prec m n =
      letI Y := gaussianRatioLog C (p * m + w * 2 ^ e) (q * 2 ^ e) prec
      letI N := gaussianNode C m (2 ^ e) prec
      ((Y.2.mul N.2).sub (((rat (mkRat p q) prec).mul Y.1).mul
        (N.1.add ((Interval.singleton (.ofIntWithPrec m e)).mul N.2)))).add
        (gaussianQuadrature (logGaussianCDFCell C p w q e prec) C e prec m n).2 := rfl

/-- **Certified upper bound for the average of `log Φ (a z + b)`** over a standard Gaussian `z`:
it is at most some element of the interval `logGaussianCDFBound`. -/
theorem exists_mem_logGaussianCDFBound_integral_le {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C)
    (p w : ℤ) {q : ℕ} (hq : q ≠ 0) (e prec : ℕ) (m : ℤ) (n : ℕ) :
    ∃ x ∈ logGaussianCDFBound C p w q e prec m n,
      ∫ z, Real.log (cdf (gaussianReal 0 1) (p / q * z + w / q)) ∂gaussianReal 0 1 ≤ x := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  set u : ℝ := m / 2 ^ e with hu
  have ey : ((p * m + w * 2 ^ e : ℤ) : ℝ) / (q * 2 ^ e : ℕ) = p / q * u + w / q := by
    push_cast
    rw [hu]
    field_simp
  obtain ⟨h1, h2⟩ := gaussianRatioLog_mem hC (p * m + w * 2 ^ e) (q * 2 ^ e) prec
  have hP := gaussianPDFReal_mem_gaussianNode hC m (2 ^ e) prec
  have hF := cdf_mem_gaussianNode hC m (2 ^ e) prec
  push_cast at hP hF
  rw [ey] at h1 h2
  rw [← hu] at hP hF
  refine ⟨_, add_mem (sub_mem (mul_mem h2 hF) (mul_mem (mul_mem (mkRat_mem p q prec) h1)
    (add_mem hP (mul_mem (ofIntWithPrec_mem m e) hF))))
      (setIntegral_log_cdf_mem hC p w hq e prec m n), ?_⟩
  have hi := integrable_log_cdf_affine_gaussianReal (p / q) (w / q)
  have huv : u ≤ (m + n) / 2 ^ e := by rw [hu]; gcongr; simp
  rw [← integral_add_compl measurableSet_Iic hi (s := Iic ((m + n) / 2 ^ e : ℝ)),
    ← Iic_union_Ioc_eq_Iic huv, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hi.integrableOn hi.integrableOn]
  have h3 := setIntegral_Iic_log_cdf_le (p / q) (w / q) u
  have h4 : ∫ z in (Iic u ∪ Ioc u ((m + n) / 2 ^ e))ᶜ,
      Real.log (cdf (gaussianReal 0 1) (p / q * z + w / q)) ∂gaussianReal 0 1 ≤ 0 :=
    integral_nonpos fun z => log_nonpos (cdf_nonneg _ _) (cdf_le_one _ _)
  linarith

/-- **A certificate for the average of `log Φ (a z + b)`:** one comparison of dyadic numbers, which
can be proved by `decide +kernel`, gives an explicit upper bound. -/
theorem integral_log_cdf_le_of_logGaussianCDFBound {C : Interval Dyadic} (hC : (√(2 * π))⁻¹ ∈ C)
    (p w : ℤ) {q : ℕ} (hq : q ≠ 0) (e prec : ℕ) (m : ℤ) (n : ℕ) {k : ℕ} {u : ℤ}
    (h : (logGaussianCDFBound C p w q e prec m n).ub ≤
      ((Dyadic.ofIntWithPrec u k : Dyadic) : WithTop Dyadic)) :
    ∫ z, Real.log (cdf (gaussianReal 0 1) (p / q * z + w / q)) ∂gaussianReal 0 1 ≤ u / 2 ^ k := by
  obtain ⟨x, hx, hle⟩ := exists_mem_logGaussianCDFBound_integral_le hC p w hq e prec m n
  rw [← toReal_ofIntWithPrec]
  exact hle.trans (le_toReal_of_mem hx h)

end Inclusion.IntervalDyadicReal
