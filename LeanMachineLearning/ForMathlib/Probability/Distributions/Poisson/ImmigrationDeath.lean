/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Shift
public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.MeasureTheory.Integral.Bind
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GeneratingFunction
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# The semigroup of the immigration-death process

In the immigration-death process with rate `r`, a new individual arrives at rate `r` and every
individual dies at rate `1`. If there are `k` individuals at time `0`, then at time `t` the number
of survivors is binomial with parameters `k` and `p = e ^ (-t)`, and the number of the others is an
independent Poisson variable of mean `r (1 - p)`. So the law at time `t` is
`Bin(k, p) ∗ Po(r (1 - p))`. We take this formula as the definition, with `p ∈ [0, 1]` as the
parameter: composing the laws multiplies the parameters. No stochastic process is constructed.

## Main definitions

* `ProbabilityTheory.immigrationDeathLaw r p k`: the measure `Bin(k, p) ∗ Po(r (1 - p))` on `ℕ`.

## Main results

* `ProbabilityTheory.bind_immigrationDeathLaw`: the semigroup property.
* `ProbabilityTheory.poissonMeasure_bind_immigrationDeathLaw`: `Po(r)` is stationary.
* `ProbabilityTheory.integral_immigrationDeathLaw_add_one_sub`: the commutation of the semigroup
  with differences, `P_t f (k + 1) - P_t f k = e ^ (-t) P_t (f (· + 1) - f) k`.
* `ProbabilityTheory.hasDerivAt_integral_immigrationDeathLaw`: the derivative in `p`.
* `ProbabilityTheory.hasDerivAt_integral_immigrationDeathLaw_exp_neg`: the Kolmogorov equation. The
  derivative in `t` is the generator `r (f (k + 1) - f k) - k (f k - f (k - 1))` applied to `P_t f`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.9(a)–(d).
-/

open MeasureTheory unitInterval
open scoped NNReal Topology

public section

namespace ProbabilityTheory

/-- The law at time `t` of the immigration-death process with rate `r` started at `k`, where
`p = e ^ (-t)`: the number of survivors has the law `Bin(k, p)`, and the number of new individuals
is independent with the law `Po(r (1 - p))`. -/
noncomputable def immigrationDeathLaw (r : ℝ≥0) (p : I) (k : ℕ) : Measure ℕ :=
  Bin(k, p) ∗ poissonMeasure (r * toNNReal (σ p))

variable {r : ℝ≥0} {p q : I} {k : ℕ}

theorem immigrationDeathLaw_def (r : ℝ≥0) (p : I) (k : ℕ) :
    immigrationDeathLaw r p k = Bin(k, p) ∗ poissonMeasure (r * toNNReal (σ p)) := (rfl)

instance : IsProbabilityMeasure (immigrationDeathLaw r p k) := by
  rw [immigrationDeathLaw_def]
  infer_instance

/-- At time `0` the process is at its starting point. -/
@[simp]
theorem immigrationDeathLaw_one : immigrationDeathLaw r 1 k = Measure.dirac k := by
  simp [immigrationDeathLaw_def]

/-- At time `∞` the process has the stationary law. -/
@[simp]
theorem immigrationDeathLaw_zero : immigrationDeathLaw r 0 k = poissonMeasure r := by
  simp [immigrationDeathLaw_def]

/-- Without individuals at time `0` the law is Poisson at all times. -/
theorem immigrationDeathLaw_zero_right :
    immigrationDeathLaw r p 0 = poissonMeasure (r * toNNReal (σ p)) := by
  have h : Bin(0, p) = Measure.dirac 0 := by simp [binomial]
  simp [immigrationDeathLaw_def, h]

/-- The first of `k + 1` individuals survives with probability `p`. -/
theorem immigrationDeathLaw_add_one : immigrationDeathLaw r p (k + 1) =
    (toNNReal p : ENNReal) • (immigrationDeathLaw r p k).map (· + 1) +
      (toNNReal (σ p) : ENNReal) • immigrationDeathLaw r p k := by
  have h : (Bin(k, p)).map (· + 1) = Measure.dirac 1 ∗ Bin(k, p) := by
    rw [Measure.dirac_conv]
    simp [add_comm]
  have h' : (immigrationDeathLaw r p k).map (· + 1) =
      Measure.dirac 1 ∗ immigrationDeathLaw r p k := by
    rw [Measure.dirac_conv]
    simp [add_comm]
  rw [h', immigrationDeathLaw_def, TauCeti.Probability.binomial_add_one]
  rw [Measure.add_conv, h]
  simp only [ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_assoc, immigrationDeathLaw_def]

/-- The generating function of the immigration-death law. -/
theorem pgf_immigrationDeathLaw (t : ℝ) :
    TauCeti.Probability.pgf id (immigrationDeathLaw r p k) t =
      (1 - p + p * t) ^ k * Real.exp (r * (1 - p) * (t - 1)) := by
  rw [immigrationDeathLaw_def, Measure.pgf_conv,
    TauCeti.Probability.pgf_binomial, TauCeti.Probability.pgf_poissonMeasure]
  simp

/-- **The semigroup property**: running the process for the times `-log p` and `-log q` is the same
as running it for the time `-log (p q)`. -/
theorem bind_immigrationDeathLaw : (immigrationDeathLaw r p k).bind (immigrationDeathLaw r q) =
    immigrationDeathLaw r (p * q) k := by
  have hm : AEMeasurable (immigrationDeathLaw r q) (immigrationDeathLaw r p k) :=
    Measurable.of_discrete.aemeasurable
  have : IsProbabilityMeasure ((immigrationDeathLaw r p k).bind (immigrationDeathLaw r q)) :=
    isProbabilityMeasure_bind hm (ae_of_all _ fun _ ↦ inferInstance)
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun t ht ↦ ?_
  have ht1 : |t| ≤ 1 := (abs_lt.2 ht).le
  have hint : Integrable (fun n : ℕ ↦ t ^ n)
      ((immigrationDeathLaw r p k).bind (immigrationDeathLaw r q)) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id ht1
  have hq (n : ℕ) : ∫ m, t ^ m ∂immigrationDeathLaw r q n =
      (1 - q + q * t) ^ n * Real.exp (r * (1 - q) * (t - 1)) := by
    simpa only [TauCeti.Probability.pgf_def, id_eq] using pgf_immigrationDeathLaw t
  have hp := pgf_immigrationDeathLaw (r := r) (p := p) (k := k) (1 - q + q * t)
  rw [pgf_immigrationDeathLaw t]
  simp only [TauCeti.Probability.pgf_def, id_eq] at hp ⊢
  rw [Measure.integral_bind hm hint]
  simp only [hq, integral_mul_const, hp]
  rw [mul_assoc, ← Real.exp_add]
  congr 2 <;> push_cast <;> ring

/-- **The Poisson law is stationary** for the immigration-death process. -/
theorem poissonMeasure_bind_immigrationDeathLaw :
    (poissonMeasure r).bind (immigrationDeathLaw r p) = poissonMeasure r := by
  have h := bind_immigrationDeathLaw (r := r) (p := 0) (q := p) (k := 0)
  rwa [immigrationDeathLaw_zero, zero_mul, immigrationDeathLaw_zero] at h

variable {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {C : ℝ≥0}

/-- A sequence with bounded increments is integrable for the immigration-death laws. -/
theorem integrable_immigrationDeathLaw_of_norm_succ_sub_le (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) :
    Integrable f (immigrationDeathLaw r p k) := by
  induction k generalizing f with
  | zero =>
    rw [immigrationDeathLaw_zero_right]
    exact (lipschitzWith_of_norm_succ_sub_le hf).integrable_of_integrable_dist .of_discrete 0
      (by simpa only [Nat.dist_eq, Nat.cast_zero, sub_zero] using
        (TauCeti.Probability.integrable_natCast_poissonMeasure _).abs)
  | succ k ih =>
    rw [immigrationDeathLaw_add_one]
    exact (((integrable_map_measure .of_discrete Measurable.of_discrete.aemeasurable).2
      (ih fun n ↦ hf (n + 1))).smul_measure ENNReal.coe_ne_top).add_measure
      ((ih hf).smul_measure ENNReal.coe_ne_top)

variable [NormedSpace ℝ E]

/-- The first of `k + 1` individuals survives with probability `p`, for expectations. -/
theorem integral_immigrationDeathLaw_add_one (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) :
    ∫ n, f n ∂immigrationDeathLaw r p (k + 1) =
      (p : ℝ) • ∫ n, f (n + 1) ∂immigrationDeathLaw r p k +
        (1 - p : ℝ) • ∫ n, f n ∂immigrationDeathLaw r p k := by
  have h1 : Integrable (fun n ↦ f (n + 1)) (immigrationDeathLaw r p k) :=
    integrable_immigrationDeathLaw_of_norm_succ_sub_le fun n ↦ hf (n + 1)
  have h1' : Integrable f ((immigrationDeathLaw r p k).map (· + 1)) :=
    (integrable_map_measure .of_discrete Measurable.of_discrete.aemeasurable).2 h1
  rw [immigrationDeathLaw_add_one,
    integral_add_measure (h1'.smul_measure ENNReal.coe_ne_top)
      ((integrable_immigrationDeathLaw_of_norm_succ_sub_le hf).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure]
  rw [integral_smul_measure, integral_map Measurable.of_discrete.aemeasurable .of_discrete]
  simp

/-- **The semigroup commutes with differences up to the factor `p = e ^ (-t)`**: two processes
started at `k + 1` and `k` can be coupled so that they differ by the survival of one individual. -/
theorem integral_immigrationDeathLaw_add_one_sub (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) :
    ∫ n, f n ∂immigrationDeathLaw r p (k + 1) - ∫ n, f n ∂immigrationDeathLaw r p k =
      (p : ℝ) • ∫ n, (f (n + 1) - f n) ∂immigrationDeathLaw r p k := by
  rw [integral_immigrationDeathLaw_add_one hf, integral_sub
    (integrable_immigrationDeathLaw_of_norm_succ_sub_le fun n ↦ hf (n + 1))
    (integrable_immigrationDeathLaw_of_norm_succ_sub_le hf)]
  module

/-- The expectations are continuous in the parameter `p`, up to the end points. -/
theorem continuous_integral_immigrationDeathLaw (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) :
    Continuous fun p ↦ ∫ n, f n ∂immigrationDeathLaw r p k := by
  induction k generalizing f with
  | zero =>
    simp only [immigrationDeathLaw_zero_right]
    have h : LipschitzWith C fun a ↦ ∫ n, f n ∂poissonMeasure a :=
      .of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, NNReal.dist_eq]
        exact norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le hf a b
    exact h.continuous.comp (by fun_prop)
  | succ k ih =>
    simp only [integral_immigrationDeathLaw_add_one hf]
    exact (continuous_subtypeVal.smul (ih fun n ↦ hf (n + 1))).add
      ((continuous_const.sub continuous_subtypeVal).smul (ih hf))

/-- **The derivative of the semigroup in `p = e ^ (-t)`.** -/
theorem hasDerivAt_integral_immigrationDeathLaw [FiniteDimensional ℝ E]
    (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt (fun s ↦ ∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) k)
      ((k : ℝ) • ∫ n, (f (n + 1) - f n)
          ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) (k - 1) -
        (r : ℝ) • ∫ n, (f (n + 1) - f n)
          ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) k) s := by
  have hval {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (Set.projIcc 0 1 zero_le_one u : ℝ) = u := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hu.1.le, hu.2.le⟩]
  have hnear : ∀ᶠ u in 𝓝 s, u ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hs
  induction k generalizing f with
  | zero =>
    have hr {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
        r * toNNReal (σ (Set.projIcc 0 1 zero_le_one u)) = (r * (1 - u)).toNNReal := by
      have h0 : 0 ≤ (r : ℝ) * (1 - u) := mul_nonneg r.val_nonneg (by linarith [hu.2])
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ h0, NNReal.coe_mul]
      rw [coe_toNNReal, coe_symm_eq, hval hu]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa [immigrationDeathLaw_zero_right] using hasDerivAt_const s (f 0)
    have hpos : 0 < (r : ℝ) * (1 - s) :=
      mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)) (by linarith [hs.2])
    have h := (hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le hf hpos).scomp s
      (((hasDerivAt_id s).const_sub 1).const_mul (r : ℝ))
    simp only [immigrationDeathLaw_zero_right, Nat.cast_zero, zero_smul, zero_sub, hr hs]
    refine (h.congr_of_eventuallyEq (hnear.mono fun u hu ↦ ?_)).congr_deriv (by simp)
    simp only [hr hu, Function.comp_apply, id_eq]
  | succ k ih =>
    have hf' (n : ℕ) : ‖f (n + 1 + 1) - f (n + 1)‖ ≤ C := hf (n + 1)
    have h2 (n : ℕ) : ‖f (n + 1 + 1) - f (n + 1) - (f (n + 1) - f n)‖ ≤ (C + C : ℝ≥0) :=
      (norm_sub_le _ _).trans (add_le_add (hf' n) (hf n))
    have h := ((hasDerivAt_id s).smul (ih (f := fun n ↦ f (n + 1)) hf')).add
      (((hasDerivAt_id s).const_sub 1).smul (ih hf))
    refine (h.congr_of_eventuallyEq (hnear.mono fun u hu ↦ ?_)).congr_deriv ?_
    · simp [integral_immigrationDeathLaw_add_one hf, hval hu]
    have hD := integral_sub
      (integrable_immigrationDeathLaw_of_norm_succ_sub_le (r := r)
        (p := Set.projIcc 0 1 zero_le_one s) (k := k) (f := fun n ↦ f (n + 1)) hf')
      (integrable_immigrationDeathLaw_of_norm_succ_sub_le hf)
    have hk : (k : ℝ) • ∫ n, (f (n + 1) - f n)
        ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) k = (k : ℝ) •
          (s • ∫ n, (f (n + 1 + 1) - f (n + 1))
              ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) (k - 1) +
            (1 - s) • ∫ n, (f (n + 1) - f n)
              ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one s) (k - 1)) := by
      cases k with
      | zero => simp
      | succ k => rw [integral_immigrationDeathLaw_add_one h2, hval hs, Nat.add_sub_cancel]
    rw [integral_immigrationDeathLaw_add_one h2, hval hs, Nat.add_sub_cancel, Nat.cast_add_one]
    rw [add_smul, hk, one_smul, hD]
    simp only [id_eq]
    module

/-- **The Kolmogorov equation of the immigration-death process.** With `P_t f k` the mean of `f` at
time `t > 0` for the process started at `k`, the derivative of `P_t f k` in `t` is the generator
`r (f (k + 1) - f k) - k (f k - f (k - 1))` applied to `P_t f`. -/
theorem hasDerivAt_integral_immigrationDeathLaw_exp_neg [FiniteDimensional ℝ E]
    (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun t ↦ ∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one (Real.exp (-t))) k)
      ((r : ℝ) •
          (∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one (Real.exp (-t))) (k + 1) -
            ∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one (Real.exp (-t))) k) -
        (k : ℝ) •
          (∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one (Real.exp (-t))) k -
            ∫ n, f n ∂immigrationDeathLaw r (Set.projIcc 0 1 zero_le_one (Real.exp (-t))) (k - 1)))
      t := by
  have hs : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have hval : (Set.projIcc 0 1 zero_le_one (Real.exp (-t)) : ℝ) = Real.exp (-t) := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.le⟩]
  refine ((hasDerivAt_integral_immigrationDeathLaw hf hs).scomp t
    (hasDerivAt_neg t).exp).congr_deriv ?_
  cases k with
  | zero =>
    rw [integral_immigrationDeathLaw_add_one_sub hf, hval]
    module
  | succ k =>
    rw [integral_immigrationDeathLaw_add_one_sub hf, Nat.add_sub_cancel,
      integral_immigrationDeathLaw_add_one_sub hf, hval]
    module

end ProbabilityTheory
