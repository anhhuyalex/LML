/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.AlgebraizationEstimates
public import LeanMachineLearning.ForMathlib.Analysis.Complex.AnalyticLog
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coefficient bounds for the logarithm of a root of zero free polynomials

Suppose that the powers `g ^ V` of a power series agree to arbitrarily high order with polynomials
which have no zero on a fixed disk and grow at most like `exp (a V)` there. Then the coefficients of
`log g` grow at most geometrically, uniformly in `V`. This is how a free energy per site inherits a
radius of convergence from zero free finite volume partition functions.
-/

public section

open Metric Set Polynomial

open scoped PowerSeries

namespace Complex

/-- **Taylor coefficients from a one sided bound.** If `ℓ` is holomorphic on the disk of radius `t`,
vanishes at `0` and has real part at most `M`, then its `n`-th Taylor coefficient at `0` is at most
`2 M (2 / t) ^ n`, by the Borel–Carathéodory theorem and Cauchy's estimate. -/
theorem norm_iteratedDeriv_div_factorial_le_of_re_le {ℓ : ℂ → ℂ} {t M : ℝ} (ht : 0 < t)
    (hM : 0 < M) (hℓ : DifferentiableOn ℂ ℓ (ball 0 t)) (hre : ∀ z ∈ ball (0 : ℂ) t, (ℓ z).re ≤ M)
    (hℓ0 : ℓ 0 = 0) (n : ℕ) :
    ‖iteratedDeriv n ℓ 0 / n.factorial‖ ≤ 2 * M * (2 / t) ^ n := by
  have hsph : ∀ z ∈ sphere (0 : ℂ) (t / 2), ‖ℓ z‖ ≤ 2 * M := fun z hz => by
    have hzn : ‖z‖ = t / 2 := mem_sphere_zero_iff_norm.1 hz
    have hzt : z ∈ ball (0 : ℂ) t := mem_ball_zero_iff.2 (by linarith)
    refine (borelCaratheodory_zero hM hℓ hre ht hzt hℓ0).trans_eq ?_
    rw [hzn]
    field_simp
    ring
  have hC := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos ht)
    (hℓ.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (half_lt_self ht)))).diffContOnCl hsph
  rw [norm_div, norm_natCast, div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos)]
  refine hC.trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

end Complex

namespace PowerSeries

/-- The logarithmic derivative identity for a polynomial with an analytic logarithm, as an identity
of formal power series. -/
theorem derivative_coe_eq_mul_derivative_taylor {E : ℂ[X]} {ℓ : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hℓ : AnalyticOnNhd ℂ ℓ (ball 0 t)) (hexp : ∀ z ∈ ball (0 : ℂ) t, Complex.exp (ℓ z) =
      E.eval z) :
    derivative (R := ℂ) (E : ℂ⟦X⟧) = (E : ℂ⟦X⟧) *
      derivative (R := ℂ) (mk fun n => iteratedDeriv n ℓ 0 / n.factorial) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) t := mem_ball_self ht
  have hpoly (p : ℂ[X]) (n : ℕ) : iteratedDeriv n (fun z => p.eval z) 0 = n.factorial * p.coeff
    n := by
    refine Complex.iteratedDeriv_eq_factorial_mul_of_hasSum (.of_forall fun z => ?_) n
    rw [eval_eq_sum, Polynomial.sum]
    exact hasSum_sum_of_ne_finset_zero fun l hl => by rw [notMem_support_iff.1 hl, zero_mul]
  have hder : EqOn (fun z => (Polynomial.derivative E).eval z)
      (fun z => E.eval z * deriv ℓ z) (ball 0 t) := fun z hz => by
    have h1 : HasDerivAt (fun w => Complex.exp (ℓ w)) (Complex.exp (ℓ z) * deriv ℓ z) z :=
      (hℓ z hz).differentiableAt.hasDerivAt.cexp
    have h2 : (fun w => Complex.exp (ℓ w)) =ᶠ[nhds z] fun w => E.eval w :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hexp
    dsimp only
    rw [← hexp z hz]
    exact (Polynomial.hasDerivAt E z).unique (h1.congr_of_eventuallyEq h2.symm)
  ext n
  rw [PowerSeries.derivative_coe, Polynomial.coeff_coe, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  refine mul_left_cancel₀ hn ?_
  rw [← hpoly, (hder.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).iteratedDeriv_eq n,
    iteratedDeriv_fun_mul ((Polynomial.differentiable E).contDiff.contDiffAt)
      ((hℓ 0 h0).deriv.contDiffAt), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hmk : coeff (n - i) (derivative (R := ℂ) (mk fun n => iteratedDeriv n ℓ 0 / n.factorial))
      = iteratedDeriv (n - i + 1) ℓ 0 / (n - i).factorial := by
    rw [coeff_derivative, coeff_mk, Nat.factorial_succ]
    push_cast
    field_simp
    exact mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero _)
  rw [hpoly, hmk, Polynomial.coeff_coe, ← iteratedDeriv_succ', ←
    Nat.choose_mul_factorial_mul_factorial hin]
  have : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
  push_cast
  field_simp

/-- **Geometric coefficient bound for `log g`.** Suppose that for every `N` there are `V ≥ 1` and a
polynomial `E`, with `E 0 = 1`, zero free and of norm at most `exp (a V)` on the disk of radius `t`,
which agrees with `g ^ V` below degree `N`. Then the coefficients of `f = log g` satisfy
`‖f n‖ ≤ 2 a (2 / t) ^ n`. -/
theorem norm_coeff_le_of_zero_free_pow {g f : ℂ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℂ) g = g * derivative (R := ℂ) f) {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (h : ∀ N, ∃ V : ℕ, 0 < V ∧ ∃ E : ℂ[X], E.eval 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) t, E.eval z ≠ 0 ∧ ‖E.eval z‖ ≤ Real.exp (a * V)) ∧
      X ^ N ∣ (E : ℂ⟦X⟧) - g ^ V) (n : ℕ) :
    ‖coeff n f‖ ≤ 2 * a * (2 / t) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, hf0, norm_zero]; positivity
  obtain ⟨V, hV, E, hE0, hE, hdvd⟩ := h (n + 1)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) t := mem_ball_self ht
  obtain ⟨ℓ, hℓ, hℓ0, hexp⟩ := Complex.exists_analyticOnNhd_log_of_eq_one
    (Convex.isSimplyConnected (convex_ball (0 : ℂ) t) ⟨0, h0⟩) isOpen_ball
    (AnalyticOnNhd.eval_polynomial (A := ℂ) E |>.mono (subset_univ _)) (fun z hz => (hE z hz).1)
    h0 hE0
  set T : ℂ⟦X⟧ := mk fun n => iteratedDeriv n ℓ 0 / n.factorial with hT
  have hVt : (0 : ℝ) < a * V := mul_pos ha (Nat.cast_pos.2 hV)
  have hbound : ‖coeff n T‖ ≤ 2 * (a * V) * (2 / t) ^ n := by
    rw [hT, coeff_mk]
    refine Complex.norm_iteratedDeriv_div_factorial_le_of_re_le ht hVt hℓ.differentiableOn
      (fun w hw => ?_) hℓ0 n
    have := (hE w hw).2
    rw [← (hexp w hw).1, Complex.norm_exp] at this
    exact Real.exp_le_exp.1 this
  -- The coefficient of `log E` is `V` times that of `f`.
  have hTf : coeff n T = V * coeff n f := by
    have hlog := derivative_coe_eq_mul_derivative_taylor ht hℓ fun z hz => (hexp z hz).1
    have hpow : derivative (R := ℂ) (g ^ V) = g ^ V * ((V : ℂ⟦X⟧) * derivative (R := ℂ) f) := by
      rw [derivative_pow, hf, ← pow_sub_one_mul hV.ne' g]
      ring
    have hEu : IsUnit (E : ℂ⟦X⟧) := by
      refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
      change IsUnit (constantCoeff (E : ℂ⟦X⟧))
      rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, hE0]
      exact isUnit_one
    have hD : X ^ n ∣ derivative (R := ℂ) ((E : ℂ⟦X⟧) - g ^ V) := by
      refine X_pow_dvd_iff.2 fun m hm => ?_
      rw [coeff_derivative, X_pow_dvd_iff.1 hdvd (m + 1) (by lia), zero_mul]
    have key : X ^ n ∣ (E : ℂ⟦X⟧) * (derivative (R := ℂ) T - (V : ℂ⟦X⟧) * derivative (R := ℂ)
      f) := by
      have e : (E : ℂ⟦X⟧) * (derivative (R := ℂ) T - (V : ℂ⟦X⟧) * derivative (R := ℂ) f)
          = derivative (R := ℂ) ((E : ℂ⟦X⟧) - g ^ V)
            - ((E : ℂ⟦X⟧) - g ^ V) * ((V : ℂ⟦X⟧) * derivative (R := ℂ) f) := by
        rw [map_sub, hpow, hlog]
        ring
      rw [e]
      exact dvd_sub hD (dvd_mul_of_dvd_left ((pow_dvd_pow X n.le_succ).trans hdvd) _)
    have := X_pow_dvd_iff.1 (hEu.dvd_mul_left.1 key) (n - 1) (by lia)
    rw [map_sub, sub_eq_zero, ← map_natCast (C (R := ℂ)), coeff_C_mul, coeff_derivative,
      coeff_derivative, Nat.sub_add_cancel hn, ← mul_assoc] at this
    refine mul_right_cancel₀ ?_ this
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hn]
    exact Nat.cast_ne_zero.2 hn.ne'
  rw [hTf, norm_mul, Complex.norm_natCast] at hbound
  refine le_of_mul_le_mul_left (hbound.trans_eq ?_) (Nat.cast_pos.2 hV)
  ring

end PowerSeries
