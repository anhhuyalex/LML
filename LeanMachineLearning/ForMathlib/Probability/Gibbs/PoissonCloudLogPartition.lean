/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ParameterDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The expected log-partition function of a Poisson cloud of random energy terms

Let `Λ` be a finite set of *sources*, `A` a finite configuration space, and `ε a j ω σ` the energy
at `σ` of the `j`-th term of source `a`, a random variable of `ω ∈ Ω`. A Poisson cloud keeps, for
every source `a`, the first `n a` terms, where the counts `n a ~ Po(x_a)` are independent of `ω`:

`E(n, ω, σ) = ∑_a ∑_{j < n a} ε a j ω σ`, `Z(n, ω) = ∑_σ exp E(n, ω, σ)`.

Talagrand's interpolation (6.122) in the Franz-Leone proof is of this form (clauses and fields are
the sources). Adding one more term of the source `a` multiplies `Z` by a Gibbs average, so the
Poisson derivative of `ParameterDerivative.lean` gives

`d/ds E log Z = ∑_a c_a E[log Z(n + e_a, ω) - log Z(n, ω)]`

along the means `x_a(s) = α_a + s c_a` (`hasDerivAt_integral_log_sum_exp_cloudEnergy`). The only
hypotheses are the measurability of the terms and a uniform bound on their expected size, so no
independence or identical distribution of the terms is needed here.

## Main declarations

* `SpinGlasses.cloudEnergy`: the energy of the cloud.
* `SpinGlasses.hasDerivAt_integral_log_sum_exp_cloudEnergy`: the derivative in the means.
* `SpinGlasses.integral_log_sum_exp_cloudEnergy_le_of_derivative_le`: the mean value step on
  `[0, 1]` (series form: the endpoints, where some mean vanishes, are included).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.5, (6.122).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Λ A Ω : Type*} [Fintype Λ] [Fintype A] [MeasurableSpace Ω]

/-- The energy of a Poisson cloud: the first `n a` terms of every source `a`. -/
noncomputable def cloudEnergy (ε : Λ → ℕ → Ω → A → ℝ) (n : Λ → ℕ) (ω : Ω) (σ : A) : ℝ :=
  ∑ a, ∑ j ∈ range (n a), ε a j ω σ

omit [Fintype A] [MeasurableSpace Ω] in
theorem cloudEnergy_add_single [DecidableEq Λ] (ε : Λ → ℕ → Ω → A → ℝ) (n : Λ → ℕ) (a : Λ)
    (ω : Ω) (σ : A) :
    cloudEnergy ε (n + Pi.single a 1) ω σ = cloudEnergy ε n ω σ + ε a (n a) ω σ := by
  simp only [cloudEnergy, Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (mem_univ a), ← Finset.add_sum_erase _ (fun b =>
    ∑ j ∈ range (n b), ε b j ω σ) (mem_univ a)]
  rw [Pi.single_eq_same, sum_range_succ]
  have : ∑ b ∈ univ.erase a, ∑ j ∈ range (n b + (Pi.single a 1 : Λ → ℕ) b), ε b j ω σ =
      ∑ b ∈ univ.erase a, ∑ j ∈ range (n b), ε b j ω σ :=
    sum_congr rfl fun b hb => by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb), add_zero]
  rw [this]
  ring

/-- `|log ∑_σ exp E σ| ≤ log |A| + b` if `|E| ≤ b`. -/
theorem abs_log_sum_exp_le [Nonempty A] (E : A → ℝ) {b : ℝ} (h : ∀ σ, |E σ| ≤ b) :
    |log (∑ σ, exp (E σ))| ≤ log (Fintype.card A) + b := by
  obtain ⟨σ₀⟩ := ‹Nonempty A›
  have hpos : 0 < ∑ σ, exp (E σ) := sum_pos (fun σ _ => exp_pos _) univ_nonempty
  have hb : 0 ≤ b := (abs_nonneg _).trans (h σ₀)
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hlog : 0 ≤ log (Fintype.card A) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [abs_le]
  constructor
  · have : exp (-b) ≤ ∑ σ, exp (E σ) :=
      (exp_le_exp.2 (by linarith [(abs_le.1 (h σ₀)).1])).trans
        (single_le_sum (fun σ _ => (exp_pos (E σ)).le) (mem_univ σ₀))
    have := (Real.log_le_log (exp_pos _) this)
    rw [Real.log_exp] at this
    linarith
  · have : ∑ σ, exp (E σ) ≤ Fintype.card A * exp b := by
      calc ∑ σ, exp (E σ) ≤ ∑ _σ : A, exp b :=
            sum_le_sum fun σ _ => exp_le_exp.2 ((abs_le.1 (h σ)).2)
        _ = Fintype.card A * exp b := by simp
    have := Real.log_le_log hpos this
    rw [Real.log_mul hcard.ne' (exp_pos _).ne', Real.log_exp] at this
    linarith

section Integrability

variable [Nonempty A] {ε : Λ → ℕ → Ω → A → ℝ} (hmeas : ∀ a j σ, Measurable fun ω => ε a j ω σ)
  (P : Measure Ω) [IsProbabilityMeasure P]

omit [Nonempty A] in
include hmeas in
theorem measurable_log_sum_exp_cloudEnergy (n : Λ → ℕ) :
    Measurable fun ω => log (∑ σ, exp (cloudEnergy ε n ω σ)) :=
  Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
    (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun j _ => hmeas a j σ))

omit [MeasurableSpace Ω] [Nonempty A] in
/-- The cloud energy is bounded by the sum of the sizes `∑_σ |ε a j ω σ|` of its terms. -/
theorem abs_cloudEnergy_le (ε : Λ → ℕ → Ω → A → ℝ) (n : Λ → ℕ) (ω : Ω) (σ : A) :
    |cloudEnergy ε n ω σ| ≤ ∑ a, ∑ j ∈ range (n a), ∑ σ', |ε a j ω σ'| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      single_le_sum (fun σ' _ => abs_nonneg (ε a j ω σ')) (mem_univ σ)))

include hmeas in
/-- `log Z(n, ·)` is integrable if the terms of the cloud are. -/
theorem integrable_log_sum_exp_cloudEnergy
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) (n : Λ → ℕ) :
    Integrable (fun ω => log (∑ σ, exp (cloudEnergy ε n ω σ))) P := by
  have hg : Integrable (fun ω => log (Fintype.card A) +
      ∑ a, ∑ j ∈ range (n a), ∑ σ, |ε a j ω σ|) P :=
    (integrable_const _).add (integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun j _ => hint a j)
  refine Integrable.mono' hg
    (measurable_log_sum_exp_cloudEnergy hmeas n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_sum_exp_le _ (fun σ => abs_cloudEnergy_le ε n ω σ)

include hmeas in
/-- Growth of the expected log-partition function in the counts. -/
theorem abs_integral_log_sum_exp_cloudEnergy_le
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) {M : Λ → ℝ}
    (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (n : Λ → ℕ) :
    |∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P| ≤
      log (Fintype.card A) + ∑ a, n a * M a := by
  refine (abs_integral_le_integral_abs).trans ?_
  have h1 : ∫ ω, |log (∑ σ, exp (cloudEnergy ε n ω σ))| ∂P ≤
      ∫ ω, (log (Fintype.card A) + ∑ a, ∑ j ∈ range (n a), ∑ σ, |ε a j ω σ|) ∂P :=
    integral_mono (integrable_log_sum_exp_cloudEnergy hmeas P hint n).abs
      ((integrable_const _).add (integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun j _ => hint a j)) fun ω =>
      abs_log_sum_exp_le _ (fun σ => abs_cloudEnergy_le ε n ω σ)
  refine h1.trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun j _ => hint a j), integral_const,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hint a j]
  simp only [probReal_univ, one_smul]
  refine add_le_add_left (sum_le_sum fun a _ => ?_) _
  rw [integral_finsetSum _ fun j _ => hint a j]
  calc ∑ j ∈ range (n a), ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ ∑ _j ∈ range (n a), M a :=
        sum_le_sum fun j _ => hM a j
    _ = n a * M a := by simp

end Integrability

end SpinGlasses
