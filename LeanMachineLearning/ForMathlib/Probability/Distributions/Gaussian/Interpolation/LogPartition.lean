/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# Gaussian interpolation for the free energy

Let `X` and `Y` be independent centered Gaussian fields on a finite set `α` (jointly Gaussian with
`𝔼 X(a) Y(b) = 0`).  Along the trigonometric path `u_s = cos s X + sin s Y + h` the expected free
energy `φ(s) = 𝔼 log ∑ₐ exp (u_s(a))` has an explicit derivative, given by Gaussian integration
by parts for the Gibbs measure (Lemma 1.1).  This file proves that derivative formula; the
comparison inequality `𝔼 log ∑ₐ exp (Y(a) + h(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + h(a))`, the smooth form of
Slepian's inequality behind the Guerra–Toninelli superadditivity ([Panchenko, 2013, §1.3]), is
`ProbabilityTheory.integral_log_sum_exp_le_of_covariance_le` in
`ForMathlib/Probability/Gibbs/Gaussian/FreeEnergyComparison.lean`.  No definitions are introduced.

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_trig`: along the path
  `u_s = cos s X + sin s Y + h`, the derivative of `φ(s) = 𝔼 log ∑ₐ exp (u_s(a))` is, by
  Gaussian integration by parts for the Gibbs measure (Lemma 1.1), `sin s cos s` times the Gibbs
  average of `(B - A)(σ¹, σ¹) - (B - A)(σ¹, σ²)` with `A = Cov X`, `B = Cov Y`.
* `ProbabilityTheory.hasDerivAt_integral_log_integral_cosh_trig`: the corresponding derivative for
  the logarithm of a Gibbs average of `cosh`, obtained by adjoining one Ising sign.

The trigonometric path `cos s X + sin s Y` (rather than `√t X + √(1 - t) Y`) is smooth on all of
`ℝ`, so no endpoint continuity or singular derivative has to be handled.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2–1.3.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology Real

namespace ProbabilityTheory

variable {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : α → Ω → ℝ}

/-- Covariance of two linear combinations of square-integrable families `X, Y` with `𝔼 X Y = 0`:
`𝔼 (p X(a) + q Y(a)) (r X(b) + s Y(b)) = p r 𝔼 X(a)X(b) + q s 𝔼 Y(a)Y(b)`. For a Gaussian pair,
pass `fun i => (hXY.eval i).memLp_two`. -/
theorem integral_lincomb_mul_lincomb
    (hXY : ∀ i, MemLp (fun ω => Sum.elim X Y i ω) 2 P)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (p q r s : ℝ) (a b : α) :
    ∫ ω, (p * X a ω + q * Y a ω) * (r * X b ω + s * Y b ω) ∂P =
      p * r * ∫ ω, X a ω * X b ω ∂P + q * s * ∫ ω, Y a ω * Y b ω ∂P := by
  have hX : ∀ a, MemLp (X a) 2 P := fun a => hXY (Sum.inl a)
  have hY : ∀ a, MemLp (Y a) 2 P := fun a => hXY (Sum.inr a)
  have e : ∀ ω, (p * X a ω + q * Y a ω) * (r * X b ω + s * Y b ω) =
      p * r * (X a ω * X b ω) + (p * s * (X a ω * Y b ω) + (q * r * (Y a ω * X b ω) +
        q * s * (Y a ω * Y b ω))) := fun ω => by ring
  have hYX : ∫ ω, Y a ω * X b ω ∂P = 0 := by
    simp_rw [mul_comm (Y a _) (X b _)]
    exact h0 b a
  have hf1 : Integrable (fun ω => p * r * (X a ω * X b ω)) P :=
    ((hX a).integrable_mul (hX b)).const_mul _
  have hf2 : Integrable (fun ω => p * s * (X a ω * Y b ω)) P :=
    ((hX a).integrable_mul (hY b)).const_mul _
  have hf3 : Integrable (fun ω => q * r * (Y a ω * X b ω)) P :=
    ((hY a).integrable_mul (hX b)).const_mul _
  have hf4 : Integrable (fun ω => q * s * (Y a ω * Y b ω)) P :=
    ((hY a).integrable_mul (hY b)).const_mul _
  have hf34 : Integrable (fun ω => q * r * (Y a ω * X b ω) + q * s * (Y a ω * Y b ω)) P :=
    hf3.add hf4
  have hf234 : Integrable (fun ω => p * s * (X a ω * Y b ω) +
      (q * r * (Y a ω * X b ω) + q * s * (Y a ω * Y b ω))) P := hf2.add hf34
  simp_rw [e]
  rw [integral_add hf1 hf234, integral_add hf2 hf34, integral_add hf3 hf4]
  simp only [integral_const_mul, h0 a b, hYX]
  ring

section Path

/-- The centered combination `p X(a) + q Y(a)` has mean zero. -/
lemma integral_lincomb_eq_zero (hX : ∀ a, ∫ ω, X a ω ∂P = 0)
    (hY : ∀ a, ∫ ω, Y a ω ∂P = 0) (hXi : ∀ a, Integrable (X a) P)
    (hYi : ∀ a, Integrable (Y a) P) (p q : ℝ) (a : α) :
    ∫ ω, (p * X a ω + q * Y a ω) ∂P = 0 := by
  rw [integral_add ((hXi a).const_mul p) ((hYi a).const_mul q), integral_const_mul,
    integral_const_mul, hX a, hY a]
  simp

/-- **Derivative of the interpolating free energy** along `u_s = cos s X + sin s Y + h`: for jointly
Gaussian centered `(X, Y)` with `𝔼 X Y = 0`, writing `A = 𝔼 X X`, `B = 𝔼 Y Y` and `⟨·⟩_s` for the
Gibbs average of `u_s`,
`φ'(s) = sin s cos s · 𝔼 ⟨(B - A)(σ¹, σ¹) - (B - A)(σ¹, σ²)⟩_s`
with `φ(s) = 𝔼 log ∑ₐ exp (u_s(a))`.  This is Lemma 1.1 applied to the field
`x_s = u_s' = -sin s X + cos s Y` against `u_s`, whose covariance `𝔼 x_s(a) u_s(b)` is
`sin s cos s (B - A)(a, b)`. -/
theorem hasDerivAt_integral_log_sum_exp_trig [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (h : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, Real.log (∑ a, Real.exp (Real.cos s * X a ω +
        Real.sin s * Y a ω + h a)) ∂P)
      (∫ ω, ∫ p : α × α, Real.sin t * Real.cos t *
          ((∫ ω', Y p.1 ω' * Y p.1 ω' ∂P - ∫ ω', X p.1 ω' * X p.1 ω' ∂P) -
            (∫ ω', Y p.1 ω' * Y p.2 ω' ∂P - ∫ ω', X p.1 ω' * X p.2 ω' ∂P))
        ∂((Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a).prod
          (Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + h a)) ∂P) t := by
  have hP := hXY.isProbabilityMeasure
  have hXm : ∀ a, AEMeasurable (X a) P := fun a => (hXY.eval (Sum.inl a)).aemeasurable
  have hYm : ∀ a, AEMeasurable (Y a) P := fun a => (hXY.eval (Sum.inr a)).aemeasurable
  have hXi : ∀ a, Integrable (X a) P := fun a => (hXY.eval (Sum.inl a)).integrable
  have hYi : ∀ a, Integrable (Y a) P := fun a => (hXY.eval (Sum.inr a)).integrable
  have hlin := hasGaussianLaw_sumElim_lincomb hXY (-Real.sin t) (Real.cos t) (Real.cos t)
    (Real.sin t)
  have hcov := fun a b => integral_lincomb_mul_lincomb (fun i => (hXY.eval i).memLp_two)
      h0 (-Real.sin t) (Real.cos t)
    (Real.cos t) (Real.sin t) a b
  have hmain := integral_gibbs_average_gaussian (P := P)
    (fun a ω => -Real.sin t * X a ω + Real.cos t * Y a ω)
    (fun a ω => Real.cos t * X a ω + Real.sin t * Y a ω) hlin
    (integral_lincomb_eq_zero hX hY hXi hYi _ _)
    (fun a b => ∫ ω, (-Real.sin t * X a ω + Real.cos t * Y a ω) *
      (Real.cos t * X b ω + Real.sin t * Y b ω) ∂P) (fun a b => rfl) h
  have hpath := hasDerivAt_integral_log_sum_exp_path (μ := P) (t := t) (S := Set.univ)
    (f := fun s ω a => Real.cos s * X a ω + Real.sin s * Y a ω + h a)
    (f' := fun s ω a => -Real.sin s * X a ω + Real.cos s * Y a ω)
    Filter.univ_mem
    (fun s a => ((hXm a).const_mul _).add ((hYm a).const_mul _) |>.add_const _)
    (integrable_log_sum_exp fun a =>
      (((hXi a).const_mul _).add ((hYi a).const_mul _)).add (integrable_const _))
    (fun ω s _ a => Real.hasDerivAt_cos_mul_add_sin_mul (X a ω) (Y a ω) (h a) s)
    (B := fun ω => ∑ a, (|X a ω| + |Y a ω|))
    (integrable_finsetSum _ fun a _ => (hXi a).abs.add (hYi a).abs)
    (fun ω s _ a => Real.abs_neg_sin_mul_add_cos_mul_le_sum (fun b => X b ω) (fun b => Y b ω) s a)
  refine hpath.congr_deriv ?_
  rw [hmain]
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun p => ?_))
  simp only [hcov]
  ring

/-- **Adjoining a sign to a Gaussian pair.** The signed fields `ε X a`, `ε Y a`, indexed by
`(a, ε) ∈ α × ℤˣ`, are again jointly Gaussian, centered and uncorrelated. -/
private theorem sign_mul_trig_data [Finite α]
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) :
    HasGaussianLaw (fun ω s => Sum.elim (fun (x : α × ℤˣ) ω => (x.2 : ℝ) * X x.1 ω)
      (fun (x : α × ℤˣ) ω => (x.2 : ℝ) * Y x.1 ω) s ω) P ∧
    (∀ x : α × ℤˣ, ∫ ω, (x.2 : ℝ) * X x.1 ω ∂P = 0) ∧
    (∀ x : α × ℤˣ, ∫ ω, (x.2 : ℝ) * Y x.1 ω ∂P = 0) ∧
    ∀ x y : α × ℤˣ, ∫ ω, (x.2 : ℝ) * X x.1 ω * ((y.2 : ℝ) * Y y.1 ω) ∂P = 0 := by
  refine ⟨?_, fun x => by rw [integral_const_mul, hX, mul_zero],
    fun x => by rw [integral_const_mul, hY, mul_zero], fun x y => ?_⟩
  · convert hXY.reindex_mul (Sum.map Prod.fst Prod.fst)
      (Sum.elim (fun x : α × ℤˣ => (x.2 : ℝ)) fun x : α × ℤˣ => (x.2 : ℝ)) using 1
    funext ω s
    rcases s with ⟨a, ε⟩ | ⟨a, ε⟩ <;> rfl
  · have e (ω : Ω) : (x.2 : ℝ) * X x.1 ω * ((y.2 : ℝ) * Y y.1 ω) =
        (x.2 : ℝ) * (y.2 : ℝ) * (X x.1 ω * Y y.1 ω) := by ring
    simp only [e, integral_const_mul, h0, mul_zero]

/-- **The logarithm of a Gibbs average of `cosh` is a log-partition function with one more sign:**
`log ∑_{a, ε} exp (c ε X a + d ε Y a + A a + ε h a) =
  log 2 + log ∑ₐ exp (A a) + log ⟨cosh (c X + d Y + h)⟩_A`. -/
private theorem log_sum_exp_sign_mul_eq [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (A h x y : α → ℝ) (c d : ℝ) :
    Real.log (∑ p : α × ℤˣ, Real.exp (c * ((p.2 : ℝ) * x p.1) + d * ((p.2 : ℝ) * y p.1) +
        (A p.1 + (p.2 : ℝ) * h p.1))) =
      Real.log 2 + Real.log (∑ a, Real.exp (A a)) +
        Real.log (∫ a, Real.cosh (c * x a + d * y a + h a) ∂Measure.count.tilted A) := by
  rw [← log_sum_exp_prod_units (α := α) A (fun a => c * x a + d * y a + h a)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => congrArg Real.exp (by ring)

/-- **Gaussian derivative of a logarithmic `cosh` Gibbs average.**  An auxiliary Ising sign
rewrites `log ⟨cosh (Z + h)⟩` as a log partition function on `α × ℤˣ`, so the general Gaussian
log-partition derivative applies directly.  This is the model-independent `f = cosh`
specialization of Talagrand's Eq. (1.178); unlike a quotient differentiation proof, it needs no
new smooth-functional or integrability API. -/
theorem hasDerivAt_integral_log_integral_cosh_trig [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (A h : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω,
      Real.log (∫ a, Real.cosh (Real.cos s * X a ω + Real.sin s * Y a ω + h a)
        ∂Measure.count.tilted A) ∂P)
      (∫ ω, ∫ p : (α × ℤˣ) × (α × ℤˣ), Real.sin t * Real.cos t *
        ((∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.1.2 : ℝ) * Y p.1.1 ω') ∂P -
            ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.1.2 : ℝ) * X p.1.1 ω') ∂P) -
          (∫ ω', (p.1.2 : ℝ) * Y p.1.1 ω' * ((p.2.2 : ℝ) * Y p.2.1 ω') ∂P -
            ∫ ω', (p.1.2 : ℝ) * X p.1.1 ω' * ((p.2.2 : ℝ) * X p.2.1 ω') ∂P))
        ∂((Measure.count.tilted fun x : α × ℤˣ =>
          Real.cos t * ((x.2 : ℝ) * X x.1 ω) +
          Real.sin t * ((x.2 : ℝ) * Y x.1 ω) + A x.1 + (x.2 : ℝ) * h x.1).prod
          (Measure.count.tilted fun x : α × ℤˣ =>
            Real.cos t * ((x.2 : ℝ) * X x.1 ω) +
            Real.sin t * ((x.2 : ℝ) * Y x.1 ω) + A x.1 + (x.2 : ℝ) * h x.1)) ∂P) t := by
  let _ := Fintype.ofFinite α
  have hP := hXY.isProbabilityMeasure
  obtain ⟨hXYs, hXs, hYs, h0s⟩ := sign_mul_trig_data hXY hX hY h0
  have hd := hasDerivAt_integral_log_sum_exp_trig hXYs hXs hYs h0s
    (fun x : α × ℤˣ => A x.1 + (x.2 : ℝ) * h x.1) t
  have hlog (s : ℝ) := integrable_log_sum_exp (μ := P)
    (H := fun ω (x : α × ℤˣ) => Real.cos s * ((x.2 : ℝ) * X x.1 ω) +
      Real.sin s * ((x.2 : ℝ) * Y x.1 ω) + (A x.1 + (x.2 : ℝ) * h x.1)) fun x =>
    ((((hXYs.eval (Sum.inl x)).integrable).const_mul _).add
      (((hXYs.eval (Sum.inr x)).integrable).const_mul _)).add (integrable_const _)
  have e (s : ℝ) (ω : Ω) :=
    log_sum_exp_sign_mul_eq A h (fun a => X a ω) (fun a => Y a ω) (Real.cos s) (Real.sin s)
  simp only [e] at hd hlog
  -- the additive constant does not change the derivative
  have hphi (s : ℝ) := (integrable_add_iff_integrable_right' (integrable_const _)).1 (hlog s)
  simp only [integral_add (integrable_const _) (hphi _)] at hd
  simpa only [add_assoc] using (hasDerivAt_const_add_iff _).1 hd

end Path

end ProbabilityTheory
