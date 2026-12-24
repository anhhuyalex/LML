/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound

/-!
# Integral bounds from the tangent line and a bound on the second derivative

Let `s` be an interval of the line, bounded or not, let `c ∈ s`, and let `g` have a second
derivative at most `k` on `s`. Then `g z ≤ g c + g' c (z - c) + k (z - c)² / 2` on `s`, and the
integral of `g` over `s` for any measure is at most the integral of the right-hand side, which only
involves the first three moments of the measure on `s`. With the lower bound for `-g` this gives a
two-sided quadrature rule on a cell; with `k = 0` it bounds the integral of a concave function over
a half-line.

## Main results

* `le_tangent_add_of_deriv2_le`: the pointwise bound.
* `setIntegral_le_of_deriv2_le`, `le_setIntegral_of_le_deriv2`: the bounds for the integral.
-/

public section

open MeasureTheory Set

variable {g g' g'' : ℝ → ℝ} {s : Set ℝ} {c k : ℝ}

/-- **Quadratic upper bound at the tangent line:** if `g'' ≤ k` on an interval containing `c`, then
`g z ≤ g c + g' c (z - c) + k (z - c)² / 2` there. -/
theorem le_tangent_add_of_deriv2_le (hs : s.OrdConnected) (hc : c ∈ s)
    (hg : ∀ z ∈ s, HasDerivAt g (g' z) z) (hg' : ∀ z ∈ s, HasDerivAt g' (g'' z) z)
    (hk : ∀ z ∈ s, g'' z ≤ k) {z : ℝ} (hz : z ∈ s) :
    g z ≤ g c + g' c * (z - c) + k * ((z - c) ^ 2 / 2) := by
  have hmono : MonotoneOn (fun t => k * t - g' t) s := by
    refine monotoneOn_of_deriv_nonneg hs.convex (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · exact ((continuousAt_const.mul continuousAt_id).sub (hg' t ht).continuousAt)
        |>.continuousWithinAt
    · exact (((hasDerivAt_id t).const_mul k).sub (hg' t (interior_subset ht)))
        |>.differentiableAt.differentiableWithinAt
    · have h : HasDerivAt (fun t => k * t - g' t) (k * 1 - g'' t) t :=
        ((hasDerivAt_id t).const_mul k).sub (hg' t (interior_subset ht))
      rw [h.deriv]
      linarith [hk t (interior_subset ht)]
  have hsub : uIcc c z ⊆ s := hs.uIcc_subset hc hz
  have key := le_sub_mul_sq_of_hasDerivAt (κ := -k) (m := c) (z := z)
    (f := fun t => g t - g' c * (t - c)) (f' := fun t => g' t - g' c)
    (fun t ht => ((hg t (hsub ht)).sub (((hasDerivAt_id t).sub_const c).const_mul (g' c)))
      |>.congr_deriv (by ring))
    fun t ht => by
      rcases le_total c t with h | h
      · have := hmono hc (hsub ht) h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 this)]
      · have := hmono (hsub ht) hc h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 this)]
  simp only [sub_self, mul_zero, sub_zero] at key
  linarith

variable {μ : Measure ℝ}

/-- **Integral upper bound from a tangent line:** if `g'' ≤ k` on an interval `s` containing `c`,
the integral of `g` over `s` is at most the integral of `g c + g' c (z - c) + k (z - c)² / 2`. -/
theorem setIntegral_le_of_deriv2_le (hs : s.OrdConnected) (hc : c ∈ s) (hμ : μ s ≠ ⊤)
    (h2 : IntegrableOn (fun z => (z - c) ^ 2) s μ) (hi : IntegrableOn g s μ)
    (hg : ∀ z ∈ s, HasDerivAt g (g' z) z) (hg' : ∀ z ∈ s, HasDerivAt g' (g'' z) z)
    (hk : ∀ z ∈ s, g'' z ≤ k) :
    ∫ z in s, g z ∂μ ≤ g c * μ.real s + g' c * ∫ z in s, (z - c) ∂μ +
      k * ((∫ z in s, (z - c) ^ 2 ∂μ) / 2) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have h1 : IntegrableOn (fun z => z - c) s μ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 h2).integrable one_le_two
  have e : ∫ z in s, (g c + g' c * (z - c) + k * ((z - c) ^ 2 / 2)) ∂μ =
      g c * μ.real s + g' c * ∫ z in s, (z - c) ∂μ + k * ((∫ z in s, (z - c) ^ 2 ∂μ) / 2) := by
    have ha : IntegrableOn (fun z => g c + g' c * (z - c)) s μ :=
      (integrable_const _).add (h1.const_mul _)
    rw [integral_add ha ((h2.div_const 2).const_mul _),
      integral_add (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      integral_div, setIntegral_const, smul_eq_mul, mul_comm (g c)]
  rw [← e]
  exact setIntegral_mono_on hi (((integrable_const _).add (h1.const_mul _)).add
    ((h2.div_const 2).const_mul _)) hs.measurableSet
    fun z hz => le_tangent_add_of_deriv2_le hs hc hg hg' hk hz

/-- **Integral lower bound from a tangent line:** if `k ≤ g''` on an interval `s` containing `c`,
the integral of `g` over `s` is at least the integral of `g c + g' c (z - c) + k (z - c)² / 2`. -/
theorem le_setIntegral_of_le_deriv2 (hs : s.OrdConnected) (hc : c ∈ s) (hμ : μ s ≠ ⊤)
    (h2 : IntegrableOn (fun z => (z - c) ^ 2) s μ) (hi : IntegrableOn g s μ)
    (hg : ∀ z ∈ s, HasDerivAt g (g' z) z) (hg' : ∀ z ∈ s, HasDerivAt g' (g'' z) z)
    (hk : ∀ z ∈ s, k ≤ g'' z) :
    g c * μ.real s + g' c * ∫ z in s, (z - c) ∂μ + k * ((∫ z in s, (z - c) ^ 2 ∂μ) / 2) ≤
      ∫ z in s, g z ∂μ := by
  have h := setIntegral_le_of_deriv2_le (g := fun z => -g z) (g' := fun z => -g' z)
    (g'' := fun z => -g'' z) (k := -k) hs hc hμ h2 hi.neg (fun z hz => (hg z hz).neg)
    (fun z hz => (hg' z hz).neg) fun z hz => neg_le_neg (hk z hz)
  rw [integral_neg] at h
  linarith
