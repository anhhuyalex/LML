/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Semicontinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPhiEntropy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PhiSobolev

/-!
# Modified logarithmic Sobolev inequalities for Poisson laws

Let `X` have the compound Poisson law with rate `r` and jump law `μ`, let `Y` be an independent jump
with the law `μ`, and let `f > 0`. L. Wu's inequality is
`Ent f(X) ≤ r 𝔼 [f(X + Y) (log f(X + Y) - log f(X)) - (f(X + Y) - f(X))]`.
The integrand is the Bregman divergence of `x log x` from `f(X)` to `f(X + Y)`. If the right-hand
side is finite, then `f(X)` and `f(X) log f(X)` are integrable.

For the Poisson law, with the discrete derivative `D f n = f (n + 1) - f n`, the integrand is at
most `D f · D (log f)` and at most `(D f)² / f`.

## Main results

* `ProbabilityTheory.integrable_and_entropy_compoundPoissonMeasure_le`: Wu's inequality.
* `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le`: the case of the Poisson law.
* `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le_integral_mul`,
  `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le_integral_sq_div`: the two weaker
  forms.

## References

* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probability Theory and Related Fields 118 (2000), 427–438.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.17.
-/

public section

open MeasureTheory Filter Topology Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The Bregman divergence of `x log x`. -/
private theorem bregmanDiv_mul_log (x : ℝ) {y : ℝ} (hy : 0 < y) :
    bregmanDiv (fun x ↦ x * log x) x y = x * (log x - log y) - (x - y) := by
  rw [(hasDerivAt_mul_log hy.ne').bregmanDiv_eq]
  ring

section Compound

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
  {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}

/-- **Wu's modified logarithmic Sobolev inequality for compound Poisson laws.** If the right-hand
side is finite, then the entropy is finite. -/
theorem integrable_and_entropy_compoundPoissonMeasure_le (hf : Measurable f) (hf0 : ∀ x, 0 < f x)
    {r : ℝ≥0} (hi : Integrable (fun p : E × E ↦ f (p.1 + p.2) * (log (f (p.1 + p.2)) -
      log (f p.1)) - (f (p.1 + p.2) - f p.1)) ((compoundPoissonMeasure r μ).prod μ)) :
    Integrable f (compoundPoissonMeasure r μ) ∧
      Integrable (fun x ↦ f x * log (f x)) (compoundPoissonMeasure r μ) ∧
      (compoundPoissonMeasure r μ).entropy f ≤
        r * ∫ p : E × E, (f (p.1 + p.2) * (log (f (p.1 + p.2)) - log (f p.1)) -
          (f (p.1 + p.2) - f p.1)) ∂(compoundPoissonMeasure r μ).prod μ := by
  have key := hasJointlyConvexBregman_mul_log.integrable_and_phiEntropy_compoundPoissonMeasure_le
    (μ := μ) (r := r) tendsto_deriv_mul_log_atTop hf hf0
  simp only [bregmanDiv_mul_log _ (hf0 _), phiEntropy_mul_log] at key
  exact key hi

end Compound

variable {f : ℕ → ℝ} {r : ℝ≥0}

/-- **Wu's modified logarithmic Sobolev inequality for the Poisson law.** -/
theorem integrable_and_entropy_poissonMeasure_le (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n))
      (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤ r * ∫ n, (f (n + 1) * (log (f (n + 1)) - log (f n)) -
        (f (n + 1) - f n)) ∂poissonMeasure r := by
  have hm := measurePreserving_prodMk_one_poissonMeasure r
  have h2 := integrable_and_entropy_compoundPoissonMeasure_le (μ := .dirac 1) (f := f)
    .of_discrete hf0 (r := r)
  have he : MeasurableEmbedding fun n : ℕ ↦ (n, 1) :=
    .of_measurable_inverse (g := Prod.fst) (by fun_prop) .of_discrete measurable_fst fun _ ↦ rfl
  have h3 := h2 ((hm.integrable_comp_emb he).1 hi)
  rwa [← hm.integral_comp he, compoundPoissonMeasure_dirac_one] at h3

/-- A bound for the integrand in Wu's inequality gives a weaker inequality. -/
private theorem integrable_and_entropy_poissonMeasure_le_of_le {g : ℕ → ℝ} (hf0 : ∀ n, 0 < f n)
    (hg : ∀ n, f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n) ≤ g n)
    (hi : Integrable g (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤ r * ∫ n, g n ∂poissonMeasure r := by
  have hD (n : ℕ) : 0 ≤ f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n) := by
    rw [← bregmanDiv_mul_log _ (hf0 _)]
    exact convexOn_mul_log.bregmanDiv_nonneg (hf0 _).le (hf0 _).le
      (hasDerivAt_mul_log (hf0 _).ne').differentiableAt
  have hi' := hi.mono' (f := fun n ↦ f (n + 1) * (log (f (n + 1)) - log (f n)) -
    (f (n + 1) - f n)) .of_discrete (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg (hD n)]
      exact hg n)
  obtain ⟨h1, h2, h3⟩ := integrable_and_entropy_poissonMeasure_le hf0 hi'
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (integral_mono hi' hi hg) r.coe_nonneg)⟩

/-- **The Poisson logarithmic Sobolev inequality** (Boucheron, Lugosi and Massart, Theorem 6.17,
first inequality): `Ent f(X) ≤ r 𝔼 [D f(X) D (log f)(X)]` with `D f n = f (n + 1) - f n`. -/
theorem integrable_and_entropy_poissonMeasure_le_integral_mul (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) * (log (f (n + 1)) - log (f n)))
      (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) * (log (f (n + 1)) - log (f n)) ∂poissonMeasure r := by
  refine integrable_and_entropy_poissonMeasure_le_of_le hf0 (fun n ↦ ?_) hi
  have h := log_le_sub_one_of_pos (div_pos (hf0 (n + 1)) (hf0 n))
  rw [log_div (hf0 _).ne' (hf0 _).ne', ← sub_nonneg] at h
  have h1 := mul_nonneg (hf0 n).le h
  have h2 : f n * (f (n + 1) / f n) = f (n + 1) := mul_div_cancel₀ _ (hf0 n).ne'
  linarith

/-- The second Poisson logarithmic Sobolev inequality for a positive function. -/
private theorem integrable_and_entropy_poissonMeasure_le_integral_sq_div_of_pos (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) ^ 2 / f n ∂poissonMeasure r := by
  refine integrable_and_entropy_poissonMeasure_le_of_le hf0 (fun n ↦ ?_) hi
  have h := log_le_sub_one_of_pos (div_pos (hf0 (n + 1)) (hf0 n))
  rw [log_div (hf0 _).ne' (hf0 _).ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h (hf0 (n + 1)).le
  have h2 : f (n + 1) * (f (n + 1) / f n - 1) - (f (n + 1) - f n) =
      (f (n + 1) - f n) ^ 2 / f n := by
    have := (hf0 n).ne'
    field_simp
  linarith

/-- **The Poisson logarithmic Sobolev inequality** (Boucheron, Lugosi and Massart, Theorem 6.17,
second inequality): `Ent f(X) ≤ r 𝔼 [(D f(X))² / f(X)]` with `D f n = f (n + 1) - f n`. The function
may be `0`, as long as it stays `0` after that. Without this condition the quotient `x / 0 = 0`
would hide the increment of `f` from `0` to a positive value. -/
theorem integrable_and_entropy_poissonMeasure_le_integral_sq_div (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n = 0 → f (n + 1) = 0)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) ^ 2 / f n ∂poissonMeasure r := by
  have hε (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hle (k n : ℕ) : (f (n + 1) + 1 / (k + 1) - (f n + 1 / (k + 1))) ^ 2 / (f n + 1 / (k + 1)) ≤
      (f (n + 1) - f n) ^ 2 / f n := by
    rw [add_sub_add_right_eq_sub]
    rcases (hf0 n).eq_or_lt with h | h
    · simp [hf n h.symm, ← h]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) h (le_add_of_nonneg_right (hε k).le)
  have hi' (k : ℕ) := hi.mono' (g := fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (f := fun n ↦
    (f (n + 1) + 1 / (k + 1) - (f n + 1 / (k + 1))) ^ 2 / (f n + 1 / (k + 1))) .of_discrete
    (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (hf0 n) (hε k).le))]
      exact hle k n)
  have key (k : ℕ) := integrable_and_entropy_poissonMeasure_le_integral_sq_div_of_pos
    (f := fun n ↦ f n + 1 / (k + 1)) (fun n ↦ add_pos_of_nonneg_of_pos (hf0 n) (hε k)) (hi' k)
  refine Measure.integrable_and_entropy_le_of_tendsto
    (fun k ↦ ae_of_all _ fun n ↦ add_nonneg (hf0 n) (hε k).le) (fun k ↦ (key k).1)
    (fun k ↦ (key k).2.1) (ae_of_all _ fun n ↦ ?_) fun k ↦ (key k).2.2.trans ?_
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (f n)
  · exact mul_le_mul_of_nonneg_left (integral_mono (hi' k) hi (hle k)) r.coe_nonneg

end ProbabilityTheory
