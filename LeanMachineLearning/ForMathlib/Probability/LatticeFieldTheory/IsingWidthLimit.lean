/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingRowTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import LeanMachineLearning.ForMathlib.Analysis.Fourier.StrongSzego
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RiemannSumTagged

/-!
# The row correlations of the square-lattice Ising model at infinite width

As the width of the infinitely long cylinder grows, the correlation of two spins of a row at
distance `N` tends to the `N × N` Toeplitz determinant of the Fourier coefficients of McCoy and Wu's
symbol `P / |P|`, where `P(θ) = (1 - α₁ e^{iθ}) (1 - α₂ e^{-iθ})`, at every temperature. Below the
critical temperature these determinants tend, as the distance grows, to Yang's value
`(1 - (sinh 2K₁ sinh 2K₂)⁻²) ^ (1 / 4)`, the square of the spontaneous magnetization, by the
strong Szegő limit theorem.

## Main results

* `Ising.tendsto_row_correlation`: the limit of infinite width.
* `Ising.tendsto_det_mcCoyWu_symbol`: the limit of long distance, at low temperature.

## References

* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808–816.
* C. H. Chang, *The spontaneous magnetization of a two-dimensional rectangular Ising model*,
  Phys. Rev. 88 (1952), 1422.
* B. M. McCoy, T. T. Wu, *The two-dimensional Ising model*, Harvard University Press, 1973,
  Chapter VIII.
* E. W. Montroll, R. B. Potts, J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963), 308–322.
-/

public section

open Finset Matrix Filter MeasureTheory
open scoped Topology

namespace Ising

/- McCoy and Wu's function `(1 - α₁ e^{iθ}) (1 - α₂ e^{-iθ})`, with `α₁ = tanh K₁ e^{-2 K₂}` and
`α₂ = e^{-2 K₂} / tanh K₁`. -/
local notation "𝐏[" K₁ ", " K₂ ", " θ "]" =>
  ((1 - ((Real.tanh K₁ * Real.exp (-(2 * K₂)) : ℝ) : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)) *
    (1 - ((Real.exp (-(2 * K₂)) / Real.tanh K₁ : ℝ) : ℂ) *
      Complex.exp (-((θ : ℝ) * Complex.I))))

/-- `1 - e^{-iθ} = 2 sin (θ / 2) · i e^{-iθ/2}`. -/
private lemma one_sub_exp_neg_mul_I (θ : ℝ) :
    1 - Complex.exp (-((θ : ℝ) * Complex.I)) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        (Complex.I * Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) := by
  have h₁ : Complex.exp (-((θ : ℝ) * Complex.I)) =
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have h₂ : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_ofNat, Complex.two_sin, h₁, neg_mul]
  linear_combination (-1 : ℂ) * h₂ + Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) *
    (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) * Complex.I_sq

/-- The symbol `P / |P|` agrees on `(0, π]` with a continuous function, also at the critical point
`α₂ = 1`, where it jumps at `θ = 0`. -/
private lemma exists_continuous_eqOn_symbol {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Set.EqOn g
      (fun θ ↦ 𝐏[K₁, K₂, θ] / ((‖𝐏[K₁, K₂, θ]‖ : ℝ) : ℂ)) (Set.Ioc 0 Real.pi) := by
  set α : ℝ := Real.tanh K₁ * Real.exp (-(2 * K₂))
  set β : ℝ := Real.exp (-(2 * K₂)) / Real.tanh K₁
  have ht : 0 < Real.tanh K₁ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK₁) (Real.cosh_pos _)
  have hα : ‖(α : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.2 (by linarith))).trans_lt
      (Real.tanh_lt_one _)
  have hcont (z : ℂ) (hz : ‖z‖ ≠ 1) (e : ℝ → ℂ) (he : Continuous e) (h1 : ∀ θ, ‖e θ‖ = 1) :
      Continuous fun θ ↦ (1 - z * e θ) / ((‖1 - z * e θ‖ : ℝ) : ℂ) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ h ↦ hz ?_
    rw [Complex.ofReal_eq_zero, norm_eq_zero, sub_eq_zero] at h
    simpa [h1] using (congrArg norm h).symm
  have he₁ (θ : ℝ) : ‖Complex.exp ((θ : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he₂ (θ : ℝ) : ‖Complex.exp (-((θ : ℝ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨h, hh, heq⟩ : ∃ h : ℝ → ℂ, Continuous h ∧ Set.EqOn h
      (fun θ ↦ (1 - (β : ℂ) * Complex.exp (-((θ : ℝ) * Complex.I))) /
        ((‖1 - (β : ℂ) * Complex.exp (-((θ : ℝ) * Complex.I))‖ : ℝ) : ℂ))
      (Set.Ioc 0 Real.pi) := by
    rcases eq_or_ne β 1 with hβ | hβ
    · refine ⟨fun θ ↦ Complex.I * Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)),
        by fun_prop, fun θ hθ ↦ ?_⟩
      have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos])
      have hn : ‖Complex.I * Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, ← neg_mul, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal_mul_I]
      simp only [hβ, Complex.ofReal_one, one_mul, one_sub_exp_neg_mul_I, norm_mul (((_ : ℝ)) : ℂ),
        hn, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg two_pos.le hs.le)]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (mul_pos two_pos hs).ne')]
    · refine ⟨_, hcont _ ?_ _ (by fun_prop) he₂, fun _ _ ↦ rfl⟩
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun θ ↦ (1 - (α : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)) /
      ((‖1 - (α : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)‖ : ℝ) : ℂ) * h θ,
    (hcont _ hα.ne _ (by fun_prop) he₁).mul hh, fun θ hθ ↦ ?_⟩
  simp only [heq hθ, div_mul_div_comm, norm_mul, Complex.ofReal_mul]

/-- For `w` in the right half plane, `exp ((log w - log w̄) / 2)` is the phase `w / |w|`. -/
private lemma exp_log_sub_log_conj_div_two {w : ℂ} (hw : 0 < w.re) :
    Complex.exp ((Complex.log w - Complex.log (starRingEnd ℂ w)) / 2) = w / ((‖w‖ : ℝ) : ℂ) := by
  have harg : w.arg ≠ Real.pi := fun h ↦ (Complex.arg_eq_pi_iff.1 h).1.not_gt hw
  have h : (Complex.log w - Complex.log (starRingEnd ℂ w)) / 2 = (w.arg : ℂ) * Complex.I := by
    rw [Complex.log_conj w harg, Complex.sub_conj, Complex.log_im]
    push_cast
    ring
  have hw0 : ((‖w‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 ↦ by simp [h0] at hw)
  rw [h, eq_div_iff hw0, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- A continuous function with `g (2π - θ) = conj (g θ)` has integral over `(0, 2π)` twice that of
its real part over `(0, π)`. -/
private lemma integral_two_pi_of_conj_symm {g : ℝ → ℂ} (hg : Continuous g)
    (hsymm : ∀ θ, g (2 * Real.pi - θ) = starRingEnd ℂ (g θ)) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, g θ = 2 * ((∫ θ in (0 : ℝ)..Real.pi, (g θ).re : ℝ) : ℂ) := by
  have h : ∫ θ in Real.pi..2 * Real.pi, g θ =
      ∫ θ in (0 : ℝ)..Real.pi, starRingEnd ℂ (g θ) := by
    simp_rw [← hsymm]
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, two_mul, add_sub_cancel_right]
  have hc : Continuous fun θ ↦ starRingEnd ℂ (g θ) := Complex.continuous_conj.comp hg
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 Real.pi)
      (hg.intervalIntegrable _ _), h, ← intervalIntegral.integral_add
      (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  simp_rw [Complex.add_conj]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  push_cast
  ring

/-- The Taylor coefficients of `(log (1 - a z) - log (1 - b z)) / 2`. -/
private lemma coeff_taylorSeries_log_sub_log (a b : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries
      (fun z : ℂ ↦ (Complex.log (1 - a * z) - Complex.log (1 - b * z)) / 2) 0) =
      (b ^ k / k - a ^ k / k) / 2 := by
  have h : HasFPowerSeriesAt
      (fun z : ℂ ↦ (Complex.log (1 - a * z) - Complex.log (1 - b * z)) / 2)
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (b ^ n / n - a ^ n / n) / 2) 0 := by
    have hev (c : ℂ) : ∀ᶠ z : ℂ in 𝓝 0, ‖c * z‖ < 1 := by
      have : Tendsto (fun z : ℂ ↦ ‖c * z‖) (𝓝 0) (𝓝 ‖c * 0‖) :=
        ((continuous_const.mul continuous_id).norm).tendsto 0
      exact this.eventually_lt_const (by simp)
    refine hasFPowerSeriesAt_iff.2 (((hev a).and (hev b)).mono fun z hz ↦ ?_)
    have hsum := ((Complex.hasSum_taylorSeries_neg_log hz.2).sub
      (Complex.hasSum_taylorSeries_neg_log hz.1)).div_const 2
    rw [neg_sub_neg] at hsum
    rw [zero_add]
    refine hsum.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_pow, mul_pow]
    ring
  rw [h.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

/-- **Szegő's constant of McCoy and Wu's symbol.** -/
private lemma tsum_mul_coeff_mul_coeff {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    let f : ℂ → ℂ := fun z ↦ (Complex.log (1 - a * z) - Complex.log (1 - b * z)) / 2
    Complex.exp (∑' k : ℕ, (k : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries f 0) *
      PowerSeries.coeff k (TauCeti.taylorSeries (fun z ↦ -f z) 0)) =
      ((((1 - a ^ 2) * (1 - b ^ 2) / (1 - a * b) ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  intro f
  have hab : |a * b| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.le).trans_lt hb
  have h1 {x : ℝ} (hx : |x| < 1) : 0 < 1 - x := sub_pos.2 (abs_lt.1 hx).2
  have hsq {x : ℝ} (hx : |x| < 1) : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hx two_ne_zero
  have hlog {x : ℝ} (hx : |x| < 1) :
      HasSum (fun k : ℕ ↦ (x : ℂ) ^ k / k) (-(Real.log (1 - x) : ℂ)) := by
    have := Complex.hasSum_taylorSeries_neg_log (z := x) (by rwa [Complex.norm_real])
    rwa [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (h1 hx).le] at this
  have hsum := (((hlog (hsq hb)).sub ((hlog hab).mul_left 2)).add (hlog (hsq ha))).mul_left
    (-(1 / 4) : ℂ)
  have hneg : (fun z ↦ -f z) =
      fun z : ℂ ↦ (Complex.log (1 - b * z) - Complex.log (1 - a * z)) / 2 := by
    funext z
    simp only [f]
    ring
  rw [hneg, (hsum.congr_fun fun k ↦ ?_).tsum_eq,
    Real.rpow_def_of_pos (div_pos (mul_pos (h1 (hsq ha)) (h1 (hsq hb))) (pow_pos (h1 hab) 2)),
    Real.log_div (mul_pos (h1 (hsq ha)) (h1 (hsq hb))).ne' (pow_pos (h1 hab) 2).ne',
    Real.log_mul (h1 (hsq ha)).ne' (h1 (hsq hb)).ne', Real.log_pow, Complex.ofReal_exp]
  · congr 1
    push_cast
    ring
  · rw [coeff_taylorSeries_log_sub_log, coeff_taylorSeries_log_sub_log]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    push_cast
    field_simp
    ring

/- The symbol of the parameters `a`, `b`, before normalization. -/
local notation "𝐐[" a ", " b ", " θ "]" =>
  ((1 - ((a : ℝ) : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)) *
    (1 - ((b : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) * Complex.I))))

/-- `1 - c e^{iθ}` lies in the right half plane for `|c| < 1`. -/
private lemma re_one_sub_mul_exp_pos {c : ℝ} (hc : |c| < 1) (θ : ℝ) :
    0 < (1 - (c : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)).re := by
  have := Complex.re_le_norm ((c : ℂ) * Complex.exp ((θ : ℝ) * Complex.I))
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs] at this
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma conj_one_sub_mul_exp (c θ : ℝ) :
    starRingEnd ℂ (1 - (c : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)) =
      1 - (c : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The symbol `P / |P|` is `exp (f (e^{iθ}) - f (e^{-iθ}))` for
`f z = (log (1 - a z) - log (1 - b z)) / 2`. -/
private lemma exp_mul_exp_neg_eq_symbol {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (θ : ℝ) :
    let f : ℂ → ℂ := fun z ↦ (Complex.log (1 - a * z) - Complex.log (1 - b * z)) / 2
    Complex.exp (f (circleMap 0 1 θ)) * Complex.exp (-f (circleMap 0 1 (-θ))) =
      𝐐[a, b, θ] / ((‖𝐐[a, b, θ]‖ : ℝ) : ℂ) := by
  intro f
  have he : -((θ : ℝ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg, neg_mul]
  rw [he, norm_mul, Complex.ofReal_mul, ← div_mul_div_comm,
    ← exp_log_sub_log_conj_div_two (re_one_sub_mul_exp_pos ha θ),
    ← exp_log_sub_log_conj_div_two (re_one_sub_mul_exp_pos hb (-θ)), ← Complex.exp_add,
    ← Complex.exp_add, conj_one_sub_mul_exp, conj_one_sub_mul_exp, neg_neg]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, f]
  congr 1
  ring

/-- The symbol times `e^{iθx}`, `x` an integer, takes conjugate values at `θ` and `2π - θ`. -/
private lemma symbol_mul_exp_two_pi_sub (a b x θ : ℝ) {n : ℤ} (hx : x = n) :
    𝐐[a, b, 2 * Real.pi - θ] / ((‖𝐐[a, b, 2 * Real.pi - θ]‖ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi - θ) * x : ℝ) * Complex.I) =
      starRingEnd ℂ (𝐐[a, b, θ] / ((‖𝐐[a, b, θ]‖ : ℝ) : ℂ) *
        Complex.exp ((θ * x : ℝ) * Complex.I)) := by
  have h₁ : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((θ : ℝ) * Complex.I)) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
  have h₂ : Complex.exp (-(((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℝ) * Complex.I) := by
    rw [Complex.exp_neg, h₁, ← Complex.exp_neg, neg_neg]
  have hPc : 𝐐[a, b, 2 * Real.pi - θ] = starRingEnd ℂ 𝐐[a, b, θ] := by
    have he : -((θ : ℝ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg, neg_mul]
    rw [h₁, h₂, he, map_mul, conj_one_sub_mul_exp, conj_one_sub_mul_exp, neg_neg]
  have hexp : Complex.exp (((2 * Real.pi - θ) * x : ℝ) * Complex.I) =
      starRingEnd ℂ (Complex.exp ((θ * x : ℝ) * Complex.I)) := by
    have : (((2 * Real.pi - θ) * x : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (2 * Real.pi * Complex.I) + -((θ * x : ℝ) * Complex.I) := by
      rw [hx]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [map_mul, map_div₀, Complex.conj_ofReal, hPc, Complex.norm_conj, hexp]

private lemma continuous_symbol_mul_exp {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (x : ℝ) :
    Continuous fun θ : ℝ ↦ 𝐐[a, b, θ] / ((‖𝐐[a, b, θ]‖ : ℝ) : ℂ) *
      Complex.exp ((θ * x : ℝ) * Complex.I) := by
  have h0 (θ : ℝ) : 𝐐[a, b, θ] ≠ 0 := by
    have h₂ := re_one_sub_mul_exp_pos hb (-θ)
    rw [Complex.ofReal_neg, neg_mul] at h₂
    exact mul_ne_zero (fun h ↦ (re_one_sub_mul_exp_pos ha θ).ne' (congrArg Complex.re h))
      fun h ↦ h₂.ne' (congrArg Complex.re h)
  have hc : Continuous fun θ : ℝ ↦ 𝐐[a, b, θ] := by fun_prop
  exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun θ ↦
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 θ))).mul (by fun_prop)

/-- The Fourier coefficients of `exp (f (e^{iθ}) - f (e^{-iθ}))`, for
`f z = (log (1 - a z) - log (1 - b z)) / 2`, are those of `P / |P|`, written over `(0, π)`. -/
private lemma fourierCoeffOn_symbol {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (n : ℤ) (x : ℝ)
    (hx : x = -n) :
    let f : ℂ → ℂ := fun z ↦ (Complex.log (1 - a * z) - Complex.log (1 - b * z)) / 2
    AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ Complex.exp (f (circleMap 0 1 θ)) * Complex.exp (-f (circleMap 0 1 (-θ)))) n =
      ((Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (𝐐[a, b, θ] / ((‖𝐐[a, b, θ]‖ : ℝ) : ℂ) *
        Complex.exp ((θ * x : ℝ) * Complex.I)).re : ℝ) : ℂ) := by
  intro f
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi,
      AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
        (Complex.exp (f (circleMap 0 1 θ)) * Complex.exp (-f (circleMap 0 1 (-θ)))) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, 𝐐[a, b, θ] / ((‖𝐐[a, b, θ]‖ : ℝ) : ℂ) *
        Complex.exp ((θ * x : ℝ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, exp_mul_exp_neg_eq_symbol ha hb θ, AddCircle.fourier_coe_apply, smul_eq_mul]
    rw [mul_comm, hx]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  rw [AddCircle.fourierCoeffOn_eq_integral, hint,
    integral_two_pi_of_conj_symm (continuous_symbol_mul_exp ha hb x)
      fun θ ↦ symbol_mul_exp_two_pi_sub a b x θ (n := -n) (by rw [hx, Int.cast_neg]),
    sub_zero, Complex.real_smul]
  push_cast
  ring

/-- The midpoint sums over the antiperiodic momenta of a function that agrees on `(0, π]` with a
continuous one tend to its mean over `(0, π)`. -/
private lemma tendsto_momentum_average {f g : ℝ → ℝ} (hg : Continuous g)
    (hfg : Set.EqOn g f (Set.Ioc 0 Real.pi)) :
    Tendsto (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ)⁻¹ * ∑ p : Fin (q + 1),
        f ((2 * (p : ℕ) + 1) * Real.pi / (q + 1 + (q + 1) : ℕ)))
      atTop (𝓝 (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f θ)) := by
  have hint : ∫ θ in (0 : ℝ)..Real.pi, f θ = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun θ hθ ↦ (hfg ?_).symm)
    rwa [Set.uIoc_of_le Real.pi_pos.le] at hθ
  rw [hint]
  refine (((tendsto_sum_smul_midpoint_intervalIntegral Real.pi_pos.le hg.continuousOn).comp
    (tendsto_add_atTop_nat 1)).const_mul Real.pi⁻¹).congr fun q ↦ ?_
  simp only [Function.comp_apply, sub_zero, zero_add, smul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, ← Fin.sum_univ_eq_sum_range
    (fun p ↦ g (((p : ℝ) + 1 / 2) * (Real.pi / (q + 1 : ℕ))))]
  congr 1
  · rw [← mul_div_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_div]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : (p : ℝ) + 1 ≤ (q + 1 : ℕ) := mod_cast p.isLt
    have hθ : (2 * (p : ℕ) + 1) * Real.pi / (q + 1 + (q + 1) : ℕ) =
        ((p : ℝ) + 1 / 2) * (Real.pi / (q + 1 : ℕ)) := by
      push_cast
      field_simp
      ring
    rw [hθ]
    refine hfg ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le

/-- **The row correlations at infinite width** (McCoy and Wu). Take the positive eigenvector `u q`
of the symmetric row transfer matrix at width `2 (q + 1)`, so that `u q ^ 2` normalized is the law
of a row of the infinitely long cylinder. The correlation of `N + 1` consecutive sites of a row,
that is of two spins at distance `N`, tends to the Toeplitz determinant of the Fourier coefficients
of `P / |P|`, where `P(θ) = (1 - α₁ e^{iθ}) (1 - α₂ e^{-iθ})`, `α₁ = tanh K₁ e^{-2 K₂}` and `α₂ =
e^{-2 K₂} / tanh K₁`. Each entry is written over `(0, π)`, using the conjugation symmetry of the
symbol. -/
theorem tendsto_row_correlation {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    let w : (q : ℕ) → (Fin (q + 1 + (q + 1)) → ℤˣ) → ℝ := fun _ s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : (q : ℕ) → Matrix (Fin (q + 1 + (q + 1)) → ℤˣ) (Fin (q + 1 + (q + 1)) → ℤˣ) ℝ :=
      fun q ↦ .of fun s s' ↦
        √(w q s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w q s')
    ∃ u : (q : ℕ) → (Fin (q + 1 + (q + 1)) → ℤˣ) → ℝ, (∀ q s, 0 < u q s) ∧
      (∀ q, ∃ r : ℝ, A q *ᵥ u q = r • u q) ∧
      ∀ (N : ℕ) (i : (q : ℕ) → Fin (N + 1) → Fin (q + 1 + (q + 1))),
        (∀ᶠ q in atTop, ∀ k : Fin N, i q k.castSucc ⋖ i q k.succ) →
        Tendsto (fun q ↦ (∑ s, (s (i q 0) : ℝ) * (s (i q (Fin.last N)) : ℝ) * u q s ^ 2) /
            ∑ s, u q s ^ 2) atTop
          (𝓝 (Matrix.of fun j k : Fin N ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
            (𝐏[K₁, K₂, θ] / ((‖𝐏[K₁, K₂, θ]‖ : ℝ) : ℂ) *
              Complex.exp ((θ * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) : ℝ) * Complex.I)).re).det) := by
  intro w A
  choose r u hu hA hcorr using fun q ↦
    exists_row_correlation_eq_det_momentum (q := q + 1) q.succ_ne_zero hK₁ hK₂
  refine ⟨u, hu, fun q ↦ ⟨r q, hA q⟩, fun N i hi ↦ ?_⟩
  refine Tendsto.congr' (hi.mono fun q hq ↦ (hcorr q N (i q) hq).symm) ?_
  refine (continuous_id.matrix_det.tendsto _).comp
    (tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_)
  obtain ⟨g, hg, heq⟩ := exists_continuous_eqOn_symbol hK₁ hK₂
  refine tendsto_momentum_average (g := fun θ ↦ (g θ *
    Complex.exp ((θ * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) : ℝ) * Complex.I)).re)
    (by fun_prop) fun θ hθ ↦ ?_
  simp only [heq hθ]

/-- Below the critical temperature `α₂ = e^{-2 K₂} / tanh K₁` is smaller than one. -/
private lemma exp_neg_two_mul_lt_tanh {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h : 1 < Real.sinh (2 * K₁) * Real.sinh (2 * K₂)) :
    let t := Real.tanh K₁
    let z := Real.exp (-(2 * K₂))
    z < t ∧ 1 - ((Real.sinh (2 * K₁) * Real.sinh (2 * K₂)) ^ 2)⁻¹ =
      (1 - (t * z) ^ 2) * (1 - (z / t) ^ 2) / (1 - t * z * (z / t)) ^ 2 := by
  intro t z
  have ht : 0 < t := by
    rw [show t = _ from Real.tanh_eq_sinh_div_cosh K₁]
    exact div_pos (Real.sinh_pos_iff.2 hK₁) (Real.cosh_pos _)
  have ht1 : t < 1 := Real.tanh_lt_one _
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h₁ : Real.sinh (2 * K₁) = 2 * t / (1 - t ^ 2) := by
    have hc := (Real.cosh_pos K₁).ne'
    rw [show t = _ from Real.tanh_eq_sinh_div_cosh K₁, Real.sinh_two_mul]
    field_simp
    rw [Real.cosh_sq_sub_sinh_sq]
  have h₂ : Real.sinh (2 * K₂) = (1 - z ^ 2) / (2 * z) := by
    rw [Real.sinh_eq, show Real.exp (2 * K₂) = z⁻¹ by rw [← Real.exp_neg, neg_neg]]
    change (z⁻¹ - z) / 2 = _
    field_simp
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith
  have hk : Real.sinh (2 * K₁) * Real.sinh (2 * K₂) =
      t * (1 - z ^ 2) / (z * (1 - t ^ 2)) := by
    rw [h₁, h₂]
    field_simp
  have hzt : z < t := by
    rw [hk, one_lt_div (mul_pos hz ht2)] at h
    nlinarith [mul_pos hz ht]
  refine ⟨hzt, ?_⟩
  have h' : t * z * (z / t) = z ^ 2 := by field_simp
  rw [hk, h']
  field_simp
  ring

/-- **Yang's spontaneous magnetization** (C. N. Yang 1952, C. H. Chang 1952 for two couplings).
Below the critical temperature, `sinh 2K₁ sinh 2K₂ > 1`, the determinants of
`Ising.tendsto_row_correlation`, the correlations at distance `N` in the infinitely wide cylinder,
tend to `(1 - (sinh 2K₁ sinh 2K₂)⁻²) ^ (1 / 4)`, the square of the spontaneous magnetization. The
proof, by the strong Szegő limit theorem, is that of McCoy and Wu, Chapter X. -/
theorem tendsto_det_mcCoyWu_symbol {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h : 1 < Real.sinh (2 * K₁) * Real.sinh (2 * K₂)) :
    Tendsto (fun N : ℕ ↦ (Matrix.of fun j k : Fin N ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (𝐏[K₁, K₂, θ] / ((‖𝐏[K₁, K₂, θ]‖ : ℝ) : ℂ) *
          Complex.exp ((θ * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) : ℝ) * Complex.I)).re).det)
      atTop (𝓝 ((1 - ((Real.sinh (2 * K₁) * Real.sinh (2 * K₂)) ^ 2)⁻¹) ^ (1 / 4 : ℝ))) := by
  obtain ⟨hzt, hval⟩ := exp_neg_two_mul_lt_tanh hK₁ hK₂ h
  set α : ℝ := Real.tanh K₁ * Real.exp (-(2 * K₂))
  set β : ℝ := Real.exp (-(2 * K₂)) / Real.tanh K₁
  have ht : 0 < Real.tanh K₁ := (Real.exp_pos _).trans hzt
  have hα0 : 0 < α := mul_pos ht (Real.exp_pos _)
  have hβ0 : 0 < β := div_pos (Real.exp_pos _) ht
  have hβ1 : β < 1 := (div_lt_one ht).2 hzt
  have hα1 : α < 1 := (mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.2 (by linarith))).trans_lt
    (Real.tanh_lt_one _)
  set f : ℂ → ℂ := fun z ↦ (Complex.log (1 - α * z) - Complex.log (1 - β * z)) / 2 with hf
  have hre {c : ℝ} (hc0 : 0 < c) {z : ℂ} (hz : c * ‖z‖ < 1) : 0 < (1 - (c : ℂ) * z).re := by
    have := (Complex.re_le_norm ((c : ℂ) * z)).trans_lt
      (by rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le])
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hR : 1 < (max α β)⁻¹ := (one_lt_inv₀ (lt_max_of_lt_left hα0)).2 (max_lt hα1 hβ1)
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 (max α β)⁻¹) := fun z hz ↦ by
    have hm : max α β * ‖z‖ < 1 := by
      rw [mem_ball_zero_iff, inv_eq_one_div, lt_div_iff₀' (lt_max_of_lt_left hα0)] at hz
      exact hz
    have h₁ : α * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt hm
    have h₂ : β * ‖z‖ < 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_lt hm
    exact ((((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).clog
      (.inl (hre hα0 h₁))).sub (((differentiableAt_const _).sub
      (differentiableAt_id.const_mul _)).clog (.inl (hre hβ0 h₂)))).div_const _
      |>.differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [hf]
  have hlim := Complex.tendsto_det_toeplitz_fourierCoeffOn_exp (f := f) (g := fun z ↦ -f z) hR hfd
    hfd.neg hf0 (by rw [hf0, neg_zero])
  rw [hf, tsum_mul_coeff_mul_coeff (abs_lt.2 ⟨by linarith, hα1⟩)
    (abs_lt.2 ⟨by linarith, hβ1⟩), ← hval, ← hf] at hlim
  refine (tendsto_add_atTop_iff_nat 1).1 ((Filter.tendsto_ofReal_iff).1 ?_)
  refine hlim.congr fun n ↦ ?_
  rw [← Matrix.det_transpose, ← Complex.ofRealHom_eq_coe, RingHom.map_det]
  refine congrArg det (Matrix.ext fun j k ↦ ?_)
  refine fourierCoeffOn_symbol (a := α) (b := β) (abs_lt.2 ⟨by linarith, hα1⟩)
    (abs_lt.2 ⟨by linarith, hβ1⟩) _ _ ?_
  push_cast
  ring

end Ising
