/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Moments.Variance

/-!
# Moments of the Poisson distribution

The basic tool is the **Chen–Stein identity** `E[r f(r)] = λ E[f(r + 1)]` for `r` Poisson with
mean `λ`. It gives the factorial moments and the probability generating function used in
Talagrand's Chapter 6 (the diluted SK model): `E r = λ`, `E r (r - 1) = λ²`, `E r² = λ + λ²`,
`E r³ = λ + 3λ² + λ³` (A.64), `E x^r = e^{λ(x - 1)}`, `E r x^{r - 1} = λ e^{λ(x - 1)}` and
`P(r ≠ 0) ≤ λ`.

## Main declarations

* `ProbabilityTheory.lintegral_mul_poissonMeasure`: the Chen–Stein identity for functions with
  values in `ℝ≥0∞` (no integrability needed).
* `ProbabilityTheory.integral_smul_poissonMeasure`: the Chen–Stein identity in a Banach space.
* `ProbabilityTheory.withDensity_natCast_poissonMeasure`: the size-biased Poisson law is the law
  shifted by one.
* `ProbabilityTheory.integral_natCast_poissonMeasure`, `integral_descFactorial_two_poissonMeasure`,
  `integral_sq_poissonMeasure`, `integral_cube_poissonMeasure`,
  `variance_natCast_poissonMeasure`, `integral_pow_poissonMeasure`,
  `integral_mul_pow_sub_one_poissonMeasure`, `poissonMeasure_ne_zero_le`: the moments above.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (A.64) and Chapter 6.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Poisson weights satisfy `p(n + 1) (n + 1) = λ p(n)`. -/
theorem poissonWeight_succ_mul (r : ℝ≥0) (n : ℕ) :
    exp (-r) * r ^ (n + 1) / (n + 1)! * (n + 1) = r * (exp (-r) * r ^ n / n !) := by
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

/-- **Chen–Stein identity** for nonnegative functions: `∫⁻ n f(n) dPo(λ) = λ ∫⁻ f(n + 1) dPo(λ)`. -/
theorem lintegral_mul_poissonMeasure (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * f n ∂poissonMeasure r = r * ∫⁻ n, f (n + 1) ∂poissonMeasure r := by
  simp only [poissonMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  have h := congrArg ENNReal.ofReal (poissonWeight_succ_mul r n)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal] at h
  rw [show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n + 1) by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl, ← mul_assoc, h, mul_assoc]

/-- **Size-biasing a Poisson law shifts it by one** (Krzakala--Zdeborová, Exercise 4.1: the
excess degree of an Erdős–Rényi graph has again the Poisson law of the degree). -/
theorem withDensity_natCast_poissonMeasure (r : ℝ≥0) :
    (poissonMeasure r).withDensity (fun n => (n : ℝ≥0∞)) =
      (r : ℝ≥0∞) • (poissonMeasure r).map (· + 1) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ .of_discrete hf, lintegral_smul_measure,
    lintegral_map hf .of_discrete]
  exact lintegral_mul_poissonMeasure r f

/-- **Chen–Stein identity** in a Banach space: if `n ↦ f (n + 1)` is integrable for `Po(λ)`, then
so is `n ↦ n • f n`, and `∫ n • f n dPo(λ) = λ • ∫ f(n + 1) dPo(λ)`. -/
theorem integrable_smul_poissonMeasure {r : ℝ≥0} {f : ℕ → E}
    (hf : Integrable (fun n => f (n + 1)) (poissonMeasure r)) :
    Integrable (fun n : ℕ => (n : ℝ) • f n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff] at hf ⊢
  rw [← summable_nat_add_iff 1]
  convert hf.mul_left (r : ℝ) using 1
  funext n
  rw [norm_smul, Real.norm_natCast, ← mul_assoc]
  have := poissonWeight_succ_mul r n
  push_cast at this ⊢
  linear_combination ‖f (n + 1)‖ * this

theorem integral_smul_poissonMeasure [CompleteSpace E] {r : ℝ≥0} {f : ℕ → E}
    (hf : Integrable (fun n => f (n + 1)) (poissonMeasure r)) :
    ∫ n, (n : ℝ) • f n ∂poissonMeasure r = (r : ℝ) • ∫ n, f (n + 1) ∂poissonMeasure r := by
  refine (hasSum_integral_poissonMeasure (integrable_smul_poissonMeasure hf)).unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_smul, smul_zero,
    sub_zero]
  convert (hasSum_integral_poissonMeasure hf).const_smul (r : ℝ) using 1
  funext n
  rw [smul_smul, smul_smul]
  congr 1
  have := poissonWeight_succ_mul r n
  push_cast at this ⊢
  linear_combination this

/-- The mean of the Poisson distribution: `∫ n dPo(λ) = λ`. -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) : ∫ n, (n : ℝ) ∂poissonMeasure r = r := by
  simpa using integral_smul_poissonMeasure (r := r) (f := fun _ => (1 : ℝ)) (integrable_const _)

theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  simpa using integrable_smul_poissonMeasure (r := r) (f := fun _ => (1 : ℝ)) (integrable_const _)

/-- **The Poisson mean of a linearly bounded sequence:** if `‖g n‖ ≤ B + C n` for every `n`, then
`‖∫ g dPo(r)‖ ≤ B + C r`. -/
theorem norm_integral_poissonMeasure_le_of_norm_le {g : ℕ → E} {B C : ℝ}
    (hg : ∀ n, ‖g n‖ ≤ B + C * n) (r : ℝ≥0) : ‖∫ n, g n ∂poissonMeasure r‖ ≤ B + C * r := by
  have hlin := (integrable_natCast_poissonMeasure r).const_mul C
  refine (norm_integral_le_of_norm_le ((integrable_const B).add hlin) (ae_of_all _ hg)).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _) hlin, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_natCast_poissonMeasure]

/-- The second factorial moment (A.64): `∫ n (n - 1) dPo(λ) = λ²`. -/
theorem integral_descFactorial_two_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) * (n - 1) ∂poissonMeasure r = (r : ℝ) ^ 2 := by
  have := integral_smul_poissonMeasure (r := r) (f := fun n => (n : ℝ) - 1)
    (by simpa using integrable_natCast_poissonMeasure r)
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
  rw [this, integral_natCast_poissonMeasure]; ring

/-- Every moment of the Poisson distribution is finite. -/
theorem integrable_pow_natCast_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ) ^ k) (poissonMeasure r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k) (poissonMeasure r) := by
      refine Integrable.mono' ((ih.add (integrable_const 1)).const_mul (2 ^ (k - 1)))
        measurable_from_nat.aestronglyMeasurable (ae_of_all _ fun n => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa using add_pow_le (Nat.cast_nonneg (α := ℝ) n) zero_le_one k
    refine (integrable_smul_poissonMeasure (f := fun m : ℕ => (m : ℝ) ^ k) h).congr
      (ae_of_all _ fun n => ?_)
    simp only [smul_eq_mul]; ring

/-- The second moment (A.64): `∫ n² dPo(λ) = λ + λ²`. -/
theorem integral_sq_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 2 ∂poissonMeasure r = r + (r : ℝ) ^ 2 := by
  have := integral_smul_poissonMeasure (r := r) (f := fun n => (n : ℝ))
    (by simpa using (integrable_natCast_poissonMeasure r).add (integrable_const 1))
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one] at this
  rw [show (fun n : ℕ => (n : ℝ) ^ 2) = fun n : ℕ => (n : ℝ) * n by funext n; ring, this,
    integral_add (integrable_natCast_poissonMeasure r) (integrable_const 1),
    integral_natCast_poissonMeasure]
  simp; ring

/-- A Poisson variable is square integrable. -/
theorem memLp_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) :=
  (memLp_two_iff_integrable_sq .of_discrete).2 (integrable_pow_natCast_poissonMeasure r 2)

/-- **The variance of a Poisson variable is its mean.** -/
theorem variance_natCast_poissonMeasure (r : ℝ≥0) :
    Var[fun n : ℕ => (n : ℝ); poissonMeasure r] = r := by
  rw [variance_eq_sub (memLp_natCast_poissonMeasure r), integral_natCast_poissonMeasure]
  simp [integral_sq_poissonMeasure]

/-- The third moment (A.64): `∫ n³ dPo(λ) = λ + 3λ² + λ³`. -/
theorem integral_cube_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 3 ∂poissonMeasure r = r + 3 * (r : ℝ) ^ 2 + (r : ℝ) ^ 3 := by
  have h2 := integrable_pow_natCast_poissonMeasure r 2
  have h1 := integrable_natCast_poissonMeasure r
  have hf : Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2) (poissonMeasure r) := by
    refine ((h2.add (h1.const_mul 2)).add (integrable_const 1)).congr (ae_of_all _ fun n => ?_)
    simp only [Pi.add_apply]; push_cast; ring
  have h3 : Integrable (fun n : ℕ => (n : ℝ) ^ 2 + 2 * n) (poissonMeasure r) :=
    h2.add (h1.const_mul 2)
  have := integral_smul_poissonMeasure (r := r) (f := fun n => (n : ℝ) ^ 2) hf
  simp only [smul_eq_mul] at this
  rw [show (fun n : ℕ => (n : ℝ) ^ 3) = fun n : ℕ => (n : ℝ) * n ^ 2 by funext n; ring, this,
    show (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2) = fun n : ℕ => ((n : ℝ) ^ 2 + 2 * n) + 1 by
      funext n; push_cast; ring,
    integral_add h3 (integrable_const 1), integral_add h2 (h1.const_mul 2),
    integral_const_mul, integral_sq_poissonMeasure, integral_natCast_poissonMeasure]
  simp; ring

/-- The probability generating function: `∫ x^n dPo(λ) = e^{λ(x - 1)}`. -/
theorem hasSum_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    HasSum (fun n : ℕ => exp (-r) * r ^ n / n ! * x ^ n) (exp (r * (x - 1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * x)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h.mul_left (exp (-r)) using 1
  · funext n; rw [mul_pow]; ring
  · rw [← Real.exp_add]; ring_nf

theorem integrable_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ => x ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [norm_pow, Real.norm_eq_abs] using (hasSum_pow_poissonMeasure r |x|).summable

theorem integral_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    ∫ n, x ^ n ∂poissonMeasure r = exp (r * (x - 1)) := by
  refine (hasSum_integral_poissonMeasure (integrable_pow_poissonMeasure r x)).unique ?_
  simpa [smul_eq_mul] using hasSum_pow_poissonMeasure r x

/-- `∫ n x^{n - 1} dPo(λ) = λ e^{λ(x - 1)}` (the derivative of the generating function). -/
theorem integral_mul_pow_sub_one_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    ∫ n, (n : ℝ) * x ^ (n - 1) ∂poissonMeasure r = r * exp (r * (x - 1)) := by
  have := integral_smul_poissonMeasure (r := r) (f := fun n => x ^ (n - 1))
    (by simpa using integrable_pow_poissonMeasure r x)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at this
  rw [this, integral_pow_poissonMeasure]

theorem integrable_mul_pow_sub_one_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ => (n : ℝ) * x ^ (n - 1)) (poissonMeasure r) := by
  simpa using integrable_smul_poissonMeasure (r := r) (f := fun n => x ^ (n - 1))
    (by simpa using integrable_pow_poissonMeasure r x)

/-- The shift identity `(n + 1) x^n = x (n x^(n-1)) + x^n` behind the second moment, in any
commutative semiring. -/
theorem natCast_add_one_mul_pow {S : Type*} [CommSemiring S] (x : S) (n : ℕ) :
    ((n + 1 : ℕ) : S) * x ^ (n + 1 - 1) = x * ((n : S) * x ^ (n - 1)) + x ^ n := by
  rcases n with _ | n
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]; ring

theorem integrable_natCast_add_one_mul_pow_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) (poissonMeasure r) :=
  (((integrable_mul_pow_sub_one_poissonMeasure r x).const_mul x).add
    (integrable_pow_poissonMeasure r x)).congr
      (ae_of_all _ fun n => (natCast_add_one_mul_pow x n).symm)

/-- Integrability of `n ↦ n² x^(n-1)` under `Po(λ)`. -/
theorem integrable_sq_mul_pow_sub_one_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2 * x ^ (n - 1)) (poissonMeasure r) := by
  have := integrable_smul_poissonMeasure (r := r) (f := fun n => (n : ℝ) * x ^ (n - 1))
    (integrable_natCast_add_one_mul_pow_poissonMeasure r x)
  simp only [smul_eq_mul] at this
  exact this.congr (ae_of_all _ fun n => by simp only; ring)

/-- `∫ n² x^{n - 1} dPo(λ) = λ (1 + λ x) e^{λ(x - 1)}`. -/
theorem integral_sq_mul_pow_sub_one_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    ∫ n, (n : ℝ) ^ 2 * x ^ (n - 1) ∂poissonMeasure r =
      r * (1 + r * x) * exp (r * (x - 1)) := by
  have := integral_smul_poissonMeasure (r := r) (f := fun n => (n : ℝ) * x ^ (n - 1))
    (integrable_natCast_add_one_mul_pow_poissonMeasure r x)
  simp only [smul_eq_mul] at this
  have hsq : ∀ n : ℕ, (n : ℝ) ^ 2 * x ^ (n - 1) = n * (n * x ^ (n - 1)) := fun n => by ring
  simp_rw [hsq]
  rw [this]
  simp_rw [natCast_add_one_mul_pow]
  rw [integral_add ((integrable_mul_pow_sub_one_poissonMeasure r x).const_mul x)
    (integrable_pow_poissonMeasure r x), integral_const_mul,
    integral_mul_pow_sub_one_poissonMeasure, integral_pow_poissonMeasure]
  ring

/-- `P(r ≠ 0) ≤ λ`. -/
theorem poissonMeasure_ne_zero_le (r : ℝ≥0) : poissonMeasure r {0}ᶜ ≤ r := by
  calc poissonMeasure r {0}ᶜ = ∫⁻ n, ({0}ᶜ : Set ℕ).indicator 1 n ∂poissonMeasure r :=
        (lintegral_indicator_one (measurableSet_singleton 0).compl).symm
    _ ≤ ∫⁻ n, n * 1 ∂poissonMeasure r := lintegral_mono fun n => by
        rcases n with _ | n <;> simp
    _ = r := by rw [lintegral_mul_poissonMeasure]; simp

end ProbabilityTheory
