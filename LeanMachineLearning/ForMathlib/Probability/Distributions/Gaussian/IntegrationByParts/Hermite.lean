/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.Wick
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Integration by parts of order `k` against a standard Gaussian

For a smooth function `f` with bounded derivatives and a standard Gaussian `g`,
`E f⁽ᵏ⁾(g) = E f(g) He_k(g)`, where `He_k` is the Hermite polynomial. Hence the size of
`E f⁽ᵏ⁾(g)` is governed by the size of `f` and not of its derivatives:
`|E f⁽ᵏ⁾(g)| ≤ √(k!) sup |f|`. This is the one-variable case of Talagrand, *Mean Field Models for
Spin Glasses*, Volume II, Lemma 9.4.1, with an explicit constant; several directions and several
variables are in `IntegrationByParts.Wick`.

## Main results

* `ProbabilityTheory.integral_iteratedDeriv_gaussianReal_eq_integral_mul_hermite`
* `ProbabilityTheory.abs_integral_iteratedDeriv_gaussianReal_le`
-/

public section

open MeasureTheory Polynomial
open scoped Nat

namespace ProbabilityTheory

private theorem integrable_eval_gaussianReal (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a =>
    simpa only [eval_monomial] using (TauCeti.integrable_pow_gaussianReal 0 1 n).const_mul a

private theorem integrable_mul_eval_gaussianReal {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (p : ℝ[X]) :
    Integrable (fun x => f x * p.eval x) (gaussianReal 0 1) :=
  (integrable_eval_gaussianReal p).bdd_mul hf.aestronglyMeasurable (.of_forall hC)

/-- One step of the integration by parts: a derivative of `f` raises the degree of the Hermite
weight by one. -/
private theorem integral_deriv_mul_hermite_gaussianReal {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {C C' : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hC' : ∀ x, |f' x| ≤ C') (m : ℕ) :
    ∫ x, f' x * aeval x (hermite m) ∂gaussianReal 0 1 =
      ∫ x, f x * aeval x (hermite (m + 1)) ∂gaussianReal 0 1 := by
  set p : ℝ[X] := (hermite m).map (Int.castRingHom ℝ) with hp
  have hev (n : ℕ) (x : ℝ) :
      aeval x (hermite n) = ((hermite n).map (Int.castRingHom ℝ)).eval x := by
    rw [aeval_def, eval_map, algebraMap_int_eq]
  have hsucc (x : ℝ) : aeval x (hermite (m + 1)) = x * p.eval x - p.derivative.eval x := by
    rw [hev, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, eval_sub, eval_mul,
      eval_X, derivative_map]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hxp : Integrable (fun x => x * (f x * p.eval x)) (gaussianReal 0 1) :=
    (integrable_mul_eval_gaussianReal hfc hC (X * p)).congr (.of_forall fun x => by
      simp only [eval_mul, eval_X]
      ring)
  have h1 := integrable_mul_eval_gaussianReal hf' hC' p
  have h2 := integrable_mul_eval_gaussianReal hfc hC p.derivative
  have h := integral_id_smul_gaussianReal_eq 1 (F := fun x => f x * p.eval x)
    (F' := fun x => f' x * p.eval x + f x * p.derivative.eval x)
    (fun x => (hf x).mul (p.hasDerivAt x)) hxp (h1.fun_add h2)
  simp only [smul_eq_mul, NNReal.coe_one, one_mul] at h
  rw [integral_add h1 h2] at h
  simp only [hsucc, hev m, ← hp, mul_sub]
  simp only [mul_left_comm (f _)]
  rw [integral_sub hxp h2]
  linarith

/-- **Integration by parts of order `k`** for a standard Gaussian: the `k`-th derivative of `f`
has the same mean as `f` times the `k`-th Hermite polynomial. -/
theorem integral_iteratedDeriv_gaussianReal_eq_integral_mul_hermite {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ k f) (hb : ∀ j ≤ k, ∃ C, ∀ x, |iteratedDeriv j f x| ≤ C) :
    ∫ x, iteratedDeriv k f x ∂gaussianReal 0 1 =
      ∫ x, f x * aeval x (hermite k) ∂gaussianReal 0 1 := by
  have h (m : ℕ) (hm : m ≤ k) : ∫ x, iteratedDeriv k f x ∂gaussianReal 0 1 =
      ∫ x, iteratedDeriv (k - m) f x * aeval x (hermite m) ∂gaussianReal 0 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hk : k - m = k - (m + 1) + 1 := by omega
      obtain ⟨C, hC⟩ := hb (k - (m + 1)) (by omega)
      obtain ⟨C', hC'⟩ := hb (k - m) (by omega)
      have hd (x : ℝ) :
          HasDerivAt (iteratedDeriv (k - (m + 1)) f) (iteratedDeriv (k - m) f x) x := by
        rw [hk, iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv _ (by exact_mod_cast (by omega : _ < k))
          x).hasDerivAt
      rw [ih (by omega)]
      exact integral_deriv_mul_hermite_gaussianReal hd
        (hf.continuous_iteratedDeriv _ (by exact_mod_cast Nat.sub_le k m)) hC hC' m
  simpa using h k le_rfl

/-- **The mean of a derivative is controlled by the size of the function** (Talagrand, Volume II,
Lemma 9.4.1, in one variable, with the constant `√(k!)`). -/
theorem abs_integral_iteratedDeriv_gaussianReal_le {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (hb : ∀ j ≤ k, ∃ C, ∀ x, |iteratedDeriv j f x| ≤ C) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |∫ x, iteratedDeriv k f x ∂gaussianReal 0 1| ≤ √(k ! : ℝ) * B := by
  have hbF (j : ℕ) (hj : j ≤ k) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hb j hj
  have h := abs_integral_iteratedFDeriv_stdGaussian_le (E := ℝ) (fun _ : Fin k => 1) hf hbF hB
  simpa [TauCeti.Probability.stdGaussian_real, iteratedDeriv_eq_iteratedFDeriv] using h

end ProbabilityTheory
