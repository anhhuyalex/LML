/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTransition
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FrozenPathBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Almeida–Thouless condition at the best constant path does not imply replica symmetry

Let `(q, r)` solve the replica-symmetric equations of the Ising perceptron with the activation `f`.
If the Almeida–Thouless number of this solution is larger than `1`, then the constant path `q` is
not a minimizer of the variational formula. This file proves that the converse is false, also for
smooth convex activations and also if `q` is the best constant path. For every `ε > 0` there are a
smooth, even and convex `f` with a bounded derivative and a density `α > 0` such that

* `(0, 0)` is a solution with an Almeida–Thouless number at most `ε`;
* the constant path `0` is at least as good as every other constant path;
* no constant path is a minimizer.

So the constant path with the smallest value satisfies the Almeida–Thouless condition with a large
margin, and a path that is not constant has a smaller value. The theorem makes no statement on the
other solutions of the equations at this density. For an even activation every solution with `r > 0`
has an Almeida–Thouless number larger than `1`, see `one_lt_mul_integral_mul_integral_of_even`.

The activation is `f x = log (a + p cosh (β x))` with `p = (1 - a) exp(-β² / 2)`. So `exp f` is a
mixture of the constant `1` and the likelihood ratio of two symmetric shifts, with a small weight
`1 - a`. At the density `2 / (1 - a)` the path with the values `0` and `1` on the two halves of the
unit interval has a smaller value than the constant path `0`. The density of the theorem is at most
`2 / (1 - a)`. It comes from `exists_density_const_zero_le_and_lt_const_of_even`.

## Main results

* `SpinGlasses.exists_convex_almeidaThouless_le_and_lt_const`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped ContDiff

namespace SpinGlasses

variable {a p β : ℝ}

/-- The activation of the counterexample. -/
local notation "g[" a ", " p ", " β "]" => fun x : ℝ => Real.log (a + p * Real.cosh (β * x))

private theorem add_mul_cosh_pos (ha : 0 ≤ a) (hp : 0 < p) (x : ℝ) :
    0 < a + p * Real.cosh (β * x) := by
  have := Real.cosh_pos (β * x)
  positivity

/-- The first two derivatives of `log (a + p cosh (β x))`. -/
private theorem deriv_log_add_mul_cosh (ha : 0 ≤ a) (hp : 0 < p) :
    (deriv g[a, p, β]) =
        (fun x => p * β * Real.sinh (β * x) / (a + p * Real.cosh (β * x))) ∧
      deriv (deriv g[a, p, β]) = fun x =>
        p * β ^ 2 * (a * Real.cosh (β * x) + p) / (a + p * Real.cosh (β * x)) ^ 2 := by
  have hl (x : ℝ) : HasDerivAt (fun x => β * x) β x := by simpa using (hasDerivAt_id x).const_mul β
  have h1 (x : ℝ) : HasDerivAt (fun x => a + p * Real.cosh (β * x))
      (p * (Real.sinh (β * x) * β)) x := ((hl x).cosh.const_mul p).const_add a
  have h2 : (deriv g[a, p, β]) =
      fun x => p * β * Real.sinh (β * x) / (a + p * Real.cosh (β * x)) := funext fun x => by
    rw [((h1 x).log (add_mul_cosh_pos ha hp x).ne').deriv]
    ring_nf
  refine ⟨h2, ?_⟩
  rw [h2]
  funext x
  have h3 := ((hl x).sinh.const_mul (p * β)).fun_div (h1 x) (add_mul_cosh_pos ha hp x).ne'
  rw [h3.deriv]
  congr 1
  linear_combination p ^ 2 * β ^ 2 * Real.cosh_sq_sub_sinh_sq (β * x)

/-- The activation is smooth, convex and even, and its derivative is bounded by `|β|`. -/
private theorem properties_log_add_mul_cosh (ha : 0 ≤ a) (hp : 0 < p) :
    ContDiff ℝ ∞ g[a, p, β] ∧ ConvexOn ℝ univ g[a, p, β] ∧ ∀ x, |deriv g[a, p, β] x| ≤ |β| := by
  have hpos := add_mul_cosh_pos (β := β) ha hp
  obtain ⟨h1, h2⟩ := deriv_log_add_mul_cosh (β := β) ha hp
  have hs : ContDiff ℝ ∞ g[a, p, β] := ContDiff.log
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cosh.comp (by fun_prop))))
      fun x => (hpos x).ne'
  refine ⟨hs, ?_, fun x => ?_⟩
  · refine convexOn_univ_of_deriv2_nonneg (hs.differentiable (by simp)) ?_ fun x => ?_
    · exact (contDiff_infty_iff_deriv.1 hs).2.differentiable (by simp)
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, h2]
      have := Real.cosh_pos (β * x)
      positivity
  · rw [h1]
    simp only
    rw [abs_div, abs_of_pos (hpos x), div_le_iff₀ (hpos x)]
    simp only [abs_mul, abs_of_pos hp]
    rw [mul_comm p, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have h3 : |Real.sinh (β * x)| ≤ Real.cosh (β * x) := abs_le.2
      ⟨by linarith [Real.cosh_add_sinh (β * x), Real.exp_pos (β * x)], (Real.sinh_lt_cosh _).le⟩
    linarith [mul_le_mul_of_nonneg_left h3 hp.le]

/-- The smoothing of the activation with the total variance `1`. -/
private theorem log_integral_exp_log_add_mul_cosh (ha : 0 ≤ a) (hp : 0 < p) (x : ℝ) :
    Real.log (∫ y, Real.exp (Real.log (a + p * Real.cosh (β * (x + y)))) ∂gaussianReal 0 1) =
      Real.log (a + p * Real.exp (β ^ 2 / 2) * Real.cosh (β * x)) := by
  have hi : Integrable (fun y => Real.cosh (β * (x + y))) (gaussianReal 0 1) := by
    have h := integrable_cosh_rpow_affine_gaussianReal 1 β (β * x) (m := 0) (v := 1)
    simp only [Real.rpow_one] at h
    exact h.congr (ae_of_all _ fun y => by ring_nf)
  have h1 : ∫ y, Real.cosh (β * (x + y)) ∂gaussianReal 0 1 =
      Real.cosh (β * x) * Real.exp (β ^ 2 / 2) := by
    rw [mul_comm, ← integral_cosh_mul_add_gaussianReal]
    exact integral_congr_ae (ae_of_all _ fun y => by ring_nf)
  simp only [Real.exp_log (add_mul_cosh_pos ha hp _)]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, h1]
  simp only [integral_const, probReal_univ, one_smul]
  ring_nf

/-- The second replica-symmetric equation holds at `(0, 0)` for even activations. -/
theorem perceptronRhat_zero_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) :
    perceptronRhat f 0 = 0 := by
  have hodd (x : ℝ) : deriv f (-x) = -deriv f x := by
    have h := deriv_comp_neg (f := f) (x := x)
    rw [funext heven] at h
    rw [h, neg_neg]
  have h : ∫ ξ, deriv f ξ * Real.exp (f ξ) ∂gaussianReal 0 1 = 0 := by
    have h1 := integral_neg_eq_self (fun ξ => deriv f ξ * Real.exp (f ξ)) (gaussianReal 0 1)
    simp only [hodd, heven, neg_mul, integral_neg] at h1
    linarith
  simp [perceptronRhat, h]

/-- The mean of the square root of `a + p cosh (β G)`. -/
private theorem integral_exp_half_mul_log_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hp : 0 < p)
    (h : √p * Real.exp (β ^ 2 / 8) = ρ / 8) :
    ∫ y, Real.exp (1 / 2 * Real.log (1 - ρ + p * Real.cosh (β * y))) ∂gaussianReal 0 1 ≤
      1 - ρ / 4 := by
  have ha : 0 ≤ 1 - ρ := sub_nonneg.2 hρ.2.le
  have hi := integrable_cosh_rpow_affine_gaussianReal (1 / 2) β 0 (m := 0) (v := 1)
  have h1 := integral_cosh_rpow_gaussianReal_le (m := 1 / 2) (by norm_num) (by norm_num) β
  simp only [add_zero, ← Real.sqrt_eq_rpow] at hi h1
  have h2 (y : ℝ) : Real.exp (1 / 2 * Real.log (1 - ρ + p * Real.cosh (β * y))) ≤
      √(1 - ρ) + √p * √(Real.cosh (β * y)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (add_mul_cosh_pos ha hp y), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hp.le]
    exact Real.sqrt_add_le_add_sqrt _ _
  have h3 : √(1 - ρ) ≤ 1 - ρ / 2 := Real.sqrt_le_iff.2 ⟨by linarith [hρ.2], by
    linarith [sq_nonneg (ρ / 2), show (1 - ρ / 2) ^ 2 = 1 - ρ + (ρ / 2) ^ 2 by ring]⟩
  have h4 : (2 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    ((integrable_const _).fun_add (hi.const_mul _)) (ae_of_all _ h2)).trans ?_
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have h5 : √p * ∫ y, √(Real.cosh (β * y)) ∂gaussianReal 0 1 ≤ 2 * (ρ / 8) :=
    calc _ ≤ √p * (2 * Real.exp (β ^ 2 / 8)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.sqrt_nonneg p)
          rw [show ((1 / 2 : ℝ) ^ 2 * β ^ 2 / 2) = β ^ 2 / 8 by ring]
          exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = _ := by rw [← h]; ring
  linarith

/-- The three numbers of the counterexample: the curvature of the smoothed activation at `0`, the
annealed value, and a negative variational value at the density `2 / ρ`. -/
private theorem values_log_add_mul_cosh {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hp : 0 < p)
    (h : √p * Real.exp (β ^ 2 / 8) = ρ / 8) (h' : p * Real.exp (β ^ 2 / 2) = ρ) :
    deriv (deriv fun x => Real.log (∫ y, Real.exp (g[1 - ρ, p, β] (x + y)) ∂gaussianReal 0 1)) 0 =
        ρ * β ^ 2 ∧
      Real.log (∫ y, Real.exp (g[1 - ρ, p, β] y) ∂gaussianReal 0 1) = 0 ∧
      perceptronParisiValue g[1 - ρ, p, β] (2 / ρ) < 0 := by
  have ha : 0 ≤ 1 - ρ := sub_nonneg.2 hρ.2.le
  have hρ0 := hρ.1
  have hF := log_integral_exp_log_add_mul_cosh (β := β) ha hp
  rw [h'] at hF
  refine ⟨?_, ?_, ?_⟩
  · simp only [hF]
    rw [(deriv_log_add_mul_cosh ha hρ0).2]
    simp
  · simpa using hF 0
  obtain ⟨hs, -, hD⟩ := properties_log_add_mul_cosh (β := β) ha hp
  have hO := ((hs.differentiable (by simp)).lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have h1 := perceptronParisiValue_le_div_mul_log_integral_exp_mul (m := 1 / 2) (α := 2 / ρ)
    hs.continuous.measurable hO (by positivity) ⟨by norm_num, by norm_num⟩
  have h2 := integral_exp_half_mul_log_le hρ hp h
  set I := ∫ y, Real.exp (1 / 2 * Real.log (1 - ρ + p * Real.cosh (β * y))) ∂gaussianReal 0 1
  have h3 : Real.log I ≤ -(ρ / 4) := by
    rcases (integral_nonneg fun _ => (Real.exp_pos _).le : 0 ≤ I).eq_or_lt with h0 | h0
    · -- `I > 0`, because the integrand is positive and integrable
      refine absurd h0.symm (ne_of_gt (integral_exp_pos ?_))
      have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hs.continuous.measurable hO
        (1 / 2) 0 1
      simpa using hi
    · linarith [Real.log_le_sub_one_of_pos h0]
  have h4 : 2 / ρ / (1 / 2) * Real.log I ≤ -1 := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
    norm_num
  linarith [Real.log_two_lt_d9]

/-- The choice of the parameters: `ρ = 64 exp(-2 s)`, `β² = 8 s` and `p = ρ exp(-β² / 2)` for a
large number `s`. -/
private theorem exists_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ β p : ℝ, ρ ∈ Ioo (0 : ℝ) 1 ∧ 0 < p ∧ √p * Real.exp (β ^ 2 / 8) = ρ / 8 ∧
      p * Real.exp (β ^ 2 / 2) = ρ ∧ 2 * ρ * β ^ 4 ≤ ε := by
  obtain ⟨s, hs, hs3⟩ : ∃ s : ℝ, 8192 * (s ^ 2 * Real.exp (-(2 * s))) ≤ ε ∧ 3 ≤ s := by
    have h : Tendsto (fun s : ℝ => 2048 * ((2 * s) ^ 2 * Real.exp (-(2 * s)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul 2048
    obtain ⟨s, h1, h2⟩ := ((h.eventually_lt_const hε).and (eventually_ge_atTop 3)).exists
    exact ⟨s, by linarith, h2⟩
  set ρ := 64 * Real.exp (-(2 * s)) with hρ
  set β := √(8 * s)
  set p := ρ * Real.exp (-(4 * s)) with hp
  have hβ : β ^ 2 = 8 * s := Real.sq_sqrt (by linarith)
  have hρ0 : 0 < ρ := by positivity
  have hp0 : 0 < p := by positivity
  have hρ1 : ρ < 1 := by
    have h1 : Real.exp (-(2 * s)) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
    have h2 : 64 * Real.exp (-6) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ < Real.exp 1 ^ 6 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) two_pos.le
            (by norm_num)
        _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith
  have e1 : √p * Real.exp (β ^ 2 / 8) = ρ / 8 := by
    have h : p = (8 * Real.exp (-(3 * s))) ^ 2 := by
      simp only [hp, hρ, mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [h, Real.sqrt_sq (by positivity)]
    simp only [hβ, hρ, mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : p * Real.exp (β ^ 2 / 2) = ρ := by
    rw [hp, hβ, mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  refine ⟨ρ, β, p, ⟨hρ0, hρ1⟩, hp0, e1, e2, le_trans (le_of_eq ?_) hs⟩
  rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ, hρ]
  ring

/-- **The Almeida–Thouless condition at the best constant path does not imply replica symmetry.**
For every `ε > 0` there are a smooth, convex and even activation `f` with a bounded derivative and
a density `α > 0` with the following properties. The pair `(q, r) = (0, 0)` solves the two
replica-symmetric equations, and its Almeida–Thouless number
`α 𝔼 F''(√q z)² 𝔼 (1 - tanh² (z √r))²` is at most `ε`. The value of the variational functional of
the Ising perceptron at the constant path `0` is at most its value at every constant path `c`, and
the infimum over all paths is strictly smaller. -/
theorem exists_convex_almeidaThouless_le_and_lt_const {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℝ → ℝ) (α D : ℝ), 0 < α ∧ ContDiff ℝ ∞ f ∧ ConvexOn ℝ univ f ∧ (∀ x, f (-x) = f x) ∧
      (∀ x, |deriv f x| ≤ D) ∧
      (0 = (∫ z, Real.tanh (z * √0) ^ 2 ∂gaussianReal 0 1) ∧ 0 = α * perceptronRhat f 0) ∧
      α * (∫ z, deriv (deriv fun x => Real.log (∫ y, Real.exp (f (x + √(1 - 0) * y))
        ∂gaussianReal 0 1)) (√0 * z) ^ 2 ∂gaussianReal 0 1) *
          (∫ z, (1 - Real.tanh (z * √0) ^ 2) ^ 2 ∂gaussianReal 0 1) ≤ ε ∧
      ∀ c ∈ Icc (0 : ℝ) 1,
        ((α * stepPathRecursion f 1 1 (fun p => p) κ[0] : ℝ) : EReal) +
            isingEntropy (stepPath 1 (fun p => p) κ[0]) ≤
          ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
            isingEntropy (stepPath 1 (fun p => p) κ[c]) ∧
        (perceptronParisiValue f α : EReal) <
          ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
            isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  obtain ⟨ρ, β, p, hρ, hp0, e1, e2, hε'⟩ := exists_parameters (lt_min hε one_half_pos)
  have hρ0 := hρ.1
  obtain ⟨h1, h2, h3⟩ := values_log_add_mul_cosh hρ hp0 e1 e2
  obtain ⟨h4, h5, h6⟩ := properties_log_add_mul_cosh (β := β) (sub_nonneg.2 hρ.2.le) hp0
  have heven (x : ℝ) : Real.log (1 - ρ + p * Real.cosh (β * -x)) =
      Real.log (1 - ρ + p * Real.cosh (β * x)) := by rw [mul_neg, Real.cosh_neg]
  have h7 : 2 / ρ * (ρ * β ^ 2) ^ 2 ≤ min ε (1 / 2) := by
    refine le_of_eq_of_le ?_ hε'
    field_simp
  obtain ⟨α, hα, h⟩ := exists_density_const_zero_le_and_lt_const_of_even (α₀ := 2 / ρ)
    h4.continuous.measurable
    ((h4.differentiable (by simp)).lipschitzWith_of_abs_deriv_le h6).abs_sub_le_mul_one_add_abs_sub
    heven (by positivity) (by rw [h1]; exact h7.trans_lt ((min_le_right _ _).trans_lt
      one_half_lt_one)) (by rw [h2, mul_zero]; exact h3)
  refine ⟨g[1 - ρ, p, β], α, |β|, hα.1, h4, h5, heven, h6,
    ⟨by simp, by rw [perceptronRhat_zero_of_even heven, mul_zero]⟩, ?_, h⟩
  simp only [sub_zero, Real.sqrt_one, one_mul, Real.sqrt_zero, zero_mul, mul_zero,
    Real.tanh_zero, integral_const, probReal_univ, one_smul, h1]
  norm_num
  exact (mul_le_mul_of_nonneg_right hα.2 (sq_nonneg _)).trans (h7.trans (min_le_left _ _))

end SpinGlasses
