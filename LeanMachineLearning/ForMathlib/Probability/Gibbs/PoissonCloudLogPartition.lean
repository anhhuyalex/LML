/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Shift
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ParameterDerivative
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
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

* `MeasureTheory.cloudEnergy`: the energy of the cloud.
* `MeasureTheory.hasDerivAt_integral_log_sum_exp_cloudEnergy`: the derivative in the means.
* `MeasureTheory.abs_cloudEnergy_sub_le`,
  `MeasureTheory.abs_integral_pi_poissonMeasure_log_sum_exp_cloudEnergy_sub_le`: for terms of
  bounded size, Poisson counts against fixed counts `m`; the error is
  `∑ a, C a (√(q a) + |q a - m a|)`.
* `MeasureTheory.abs_integral_poissonMeasure_log_sum_exp_add_sum_range_sub_le`,
  `MeasureTheory.hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range`: one source of terms
  of size at most `C` added to any base energy; a Poisson number of terms against `m` terms, and the
  derivative in the mean number of terms.
* `MeasureTheory.memLp_two_log_sum_exp_add_sum_range`,
  `MeasureTheory.memLp_two_log_sum_exp_add_sum_range_prod`: square integrability for a fixed and
  for a Poisson number of terms.
* `MeasureTheory.variance_log_sum_exp_add_sum_le_of_abs_le`,
  `MeasureTheory.variance_log_sum_exp_add_sum_range_infinitePi_le_of_abs_le`,
  `MeasureTheory.variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le`: Efron–Stein and
  Poissonized variance bounds for independent bounded terms added to a random base energy.
* `MeasureTheory.integral_log_sum_exp_cloudEnergy_le_of_derivative_le`: the mean value step on
  `[0, 1]` (series form: the endpoints, where some mean vanishes, are included).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.5, (6.122).
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemmas 5.2 and 5.3 (the
  section on a base energy).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Nat

namespace MeasureTheory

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

omit [Fintype A] [MeasurableSpace Ω] in
/-- **Changing the counts of a cloud of bounded terms.** If every term of the source `a` has size
at most `C a`, the cloud energies at the counts `n` and `m` differ by at most
`∑ a, C a |n a - m a|`. -/
theorem abs_cloudEnergy_sub_le (ε : Λ → ℕ → Ω → A → ℝ) {C : Λ → ℝ≥0}
    (hC : ∀ a j ω σ, |ε a j ω σ| ≤ C a) (n m : Λ → ℕ) (ω : Ω) (σ : A) :
    |cloudEnergy ε n ω σ - cloudEnergy ε m ω σ| ≤ ∑ a, C a * |(n a : ℝ) - m a| := by
  simp only [cloudEnergy, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hL := lipschitzWith_of_norm_succ_sub_le (g := fun k => ∑ j ∈ range k, ε a j ω σ)
    (C := C a) fun k => by
      rw [sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs]; exact hC a k ω σ
  rw [← Real.dist_eq, ← Nat.dist_eq]
  exact hL.dist_le_mul (n a) (m a)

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
  exact abs_log_sum_exp_le_of_forall _ (fun σ => abs_cloudEnergy_le ε n ω σ)

include hmeas in
/-- Growth of the expected absolute log-partition function in the counts. -/
theorem integral_abs_log_sum_exp_cloudEnergy_le
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) {M : Λ → ℝ}
    (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (n : Λ → ℕ) :
    ∫ ω, |log (∑ σ, exp (cloudEnergy ε n ω σ))| ∂P ≤
      log (Fintype.card A) + ∑ a, n a * M a := by
  have h1 : ∫ ω, |log (∑ σ, exp (cloudEnergy ε n ω σ))| ∂P ≤
      ∫ ω, (log (Fintype.card A) + ∑ a, ∑ j ∈ range (n a), ∑ σ, |ε a j ω σ|) ∂P :=
    integral_mono (integrable_log_sum_exp_cloudEnergy hmeas P hint n).abs
      ((integrable_const _).add (integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun j _ => hint a j)) fun ω =>
      abs_log_sum_exp_le_of_forall _ (fun σ => abs_cloudEnergy_le ε n ω σ)
  refine h1.trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun j _ => hint a j), integral_const,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hint a j]
  simp only [probReal_univ, one_smul]
  refine add_le_add le_rfl (sum_le_sum fun a _ => ?_)
  rw [integral_finsetSum _ fun j _ => hint a j]
  calc ∑ j ∈ range (n a), ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ ∑ _j ∈ range (n a), M a :=
        sum_le_sum fun j _ => hM a j
    _ = n a * M a := by simp

include hmeas in
/-- Growth of the expected log-partition function in the counts. -/
theorem abs_integral_log_sum_exp_cloudEnergy_le
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) {M : Λ → ℝ}
    (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (n : Λ → ℕ) :
    |∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P| ≤
      log (Fintype.card A) + ∑ a, n a * M a :=
  abs_integral_le_integral_abs.trans (integral_abs_log_sum_exp_cloudEnergy_le hmeas P hint hM n)

include hmeas in
/-- The expected log-partition function is integrable against independent Poisson counts. -/
theorem integrable_integral_log_sum_exp_cloudEnergy
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) {M : Λ → ℝ}
    (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (q : Λ → ℝ≥0) :
    Integrable (fun n : Λ → ℕ => ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P)
      (Measure.pi fun a => poissonMeasure (q a)) := by
  have hcoord : ∀ a, Integrable (fun n : Λ → ℕ => (n a : ℝ))
      (Measure.pi fun a => poissonMeasure (q a)) := fun a =>
    (measurePreserving_eval (fun a => poissonMeasure (q a)) a).integrable_comp_of_integrable
      (g := fun m : ℕ => (m : ℝ)) (integrable_natCast_poissonMeasure (q a))
  have hg : Integrable (fun n : Λ → ℕ => log (Fintype.card A) + ∑ a, n a * M a)
      (Measure.pi fun a => poissonMeasure (q a)) :=
    (integrable_const _).add (integrable_finsetSum _ fun a _ => (hcoord a).mul_const _)
  exact Integrable.mono' hg Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n => abs_integral_log_sum_exp_cloudEnergy_le hmeas P hint hM n)

include hmeas in
/-- **Joint integrability.** `log Z(n, ω)` is integrable for the product of independent Poisson
counts and the law of the terms. -/
theorem integrable_log_sum_exp_cloudEnergy_prod
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) {M : Λ → ℝ}
    (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (q : Λ → ℝ≥0) :
    Integrable (fun z : (Λ → ℕ) × Ω => log (∑ σ, exp (cloudEnergy ε z.1 z.2 σ)))
      ((Measure.pi fun a => poissonMeasure (q a)).prod P) := by
  have hm : Measurable fun z : (Λ → ℕ) × Ω => log (∑ σ, exp (cloudEnergy ε z.1 z.2 σ)) :=
    measurable_from_prod_countable_right fun n => measurable_log_sum_exp_cloudEnergy hmeas n
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun n => integrable_log_sum_exp_cloudEnergy hmeas P hint n, ?_⟩
  have hcoord : ∀ a, Integrable (fun n : Λ → ℕ => (n a : ℝ))
      (Measure.pi fun a => poissonMeasure (q a)) := fun a =>
    (measurePreserving_eval (fun a => poissonMeasure (q a)) a).integrable_comp_of_integrable
      (g := fun m : ℕ => (m : ℝ)) (integrable_natCast_poissonMeasure (q a))
  have hg : Integrable (fun n : Λ → ℕ => log (Fintype.card A) + ∑ a, n a * M a)
      (Measure.pi fun a => poissonMeasure (q a)) :=
    (integrable_const _).add (integrable_finsetSum _ fun a _ => (hcoord a).mul_const _)
  refine Integrable.mono' hg Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun n => ?_)
  have h := integral_abs_log_sum_exp_cloudEnergy_le hmeas P hint hM n
  rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  simpa [Real.norm_eq_abs] using h

include hmeas in
/-- The increment of `E log Z` when one more term of the source `a` is added. -/
theorem integral_log_sum_exp_cloudEnergy_add_single_sub [DecidableEq Λ]
    (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P) (a : Λ) (n : Λ → ℕ) :
    ∫ ω, log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) ω σ)) ∂P -
        ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P =
      ∫ ω, (log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) ω σ)) -
        log (∑ σ, exp (cloudEnergy ε n ω σ))) ∂P :=
  (integral_sub (integrable_log_sum_exp_cloudEnergy hmeas P hint _)
    (integrable_log_sum_exp_cloudEnergy hmeas P hint _)).symm

include hmeas in
/-- **Poisson counts against fixed counts** (OpenAI, Section 5.2, coupling of `⌊αN⌋` patterns
with a Poisson number). If every term of the source `a` has size at most `C a`, the expected
log-partition function for independent counts `n a ~ Po(q a)` is within
`∑ a, C a (√(q a) + |q a - m a|)` of its value at the fixed counts `m`. -/
theorem abs_integral_pi_poissonMeasure_log_sum_exp_cloudEnergy_sub_le {C : Λ → ℝ≥0}
    (hC : ∀ a j ω σ, |ε a j ω σ| ≤ C a) (q : Λ → ℝ≥0) (m : Λ → ℕ) :
    |∫ n, ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P ∂Measure.pi (fun a => poissonMeasure (q a))
        - ∫ ω, log (∑ σ, exp (cloudEnergy ε m ω σ)) ∂P| ≤
      ∑ a, C a * (√(q a) + |(q a : ℝ) - m a|) := by
  set ρ := Measure.pi fun a => poissonMeasure (q a)
  have hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P := fun a j =>
    (integrable_const ((Fintype.card A : ℝ) * C a)).mono' (Finset.measurable_sum _ fun σ _ =>
      continuous_abs.measurable.comp (hmeas a j σ)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sum_nonneg fun σ _ => abs_nonneg _)]
        calc ∑ σ, |ε a j ω σ| ≤ ∑ _σ : A, (C a : ℝ) := sum_le_sum fun σ _ => hC a j ω σ
          _ = _ := by simp)
  have hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ (Fintype.card A : ℝ) * C a := fun a j => by
    calc ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ ∫ _ω, (Fintype.card A : ℝ) * C a ∂P :=
          integral_mono (hint a j) (integrable_const _) fun ω =>
            (sum_le_sum fun σ _ => hC a j ω σ).trans_eq (by simp)
      _ = (Fintype.card A : ℝ) * C a := by simp
  have hcoord : ∀ a, Integrable (fun n : Λ → ℕ => |(n a : ℝ) - q a|) ρ := fun a =>
    ((measurePreserving_eval (fun a => poissonMeasure (q a)) a).integrable_comp_of_integrable
      (g := fun k : ℕ => |(k : ℝ) - q a|)
      ((integrable_natCast_poissonMeasure (q a)).sub (integrable_const _)).abs)
  have hbound : ∀ n, |∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P -
      ∫ ω, log (∑ σ, exp (cloudEnergy ε m ω σ)) ∂P| ≤
        ∑ a, C a * (|(n a : ℝ) - q a| + |(q a : ℝ) - m a|) := fun n => by
    rw [← integral_sub (integrable_log_sum_exp_cloudEnergy hmeas P hint n)
      (integrable_log_sum_exp_cloudEnergy hmeas P hint m)]
    have hpt : ∀ ω, |log (∑ σ, exp (cloudEnergy ε n ω σ)) - log (∑ σ, exp (cloudEnergy ε m ω σ))|
        ≤ ∑ a, C a * (|(n a : ℝ) - q a| + |(q a : ℝ) - m a|) := fun ω => by
      have := abs_log_sum_exp_sub_le_of_forall (fun _ => 0) (cloudEnergy ε n ω)
        (cloudEnergy ε m ω) (abs_cloudEnergy_sub_le ε hC n m ω)
      simp only [add_zero] at this
      exact this.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
        (C a).2)
    refine abs_integral_le_integral_abs.trans ?_
    calc _ ≤ ∫ _ω, ∑ a, (C a : ℝ) * (|(n a : ℝ) - q a| + |(q a : ℝ) - m a|) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = _ := by simp
  have hG := integrable_integral_log_sum_exp_cloudEnergy hmeas P hint hM q
  calc _ = |∫ n, (∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P -
        ∫ ω, log (∑ σ, exp (cloudEnergy ε m ω σ)) ∂P) ∂ρ| := by
        rw [integral_sub hG (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ n, ∑ a, C a * (|(n a : ℝ) - q a| + |(q a : ℝ) - m a|) ∂ρ :=
        abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ => abs_nonneg _) (integrable_finsetSum _ fun a _ =>
            ((hcoord a).add (integrable_const _)).const_mul _) (ae_of_all _ hbound))
    _ ≤ ∑ a, C a * (√(q a) + |(q a : ℝ) - m a|) := by
        rw [integral_finsetSum (f := fun (a : Λ) (n : Λ → ℕ) => (C a : ℝ) * (|(n a : ℝ) - q a| +
          |(q a : ℝ) - m a|)) _ fun a _ => ((hcoord a).add (integrable_const _)).const_mul _]
        refine sum_le_sum fun a _ => ?_
        rw [integral_const_mul, integral_add (f := fun n : Λ → ℕ => |(n a : ℝ) - q a|)
          (g := fun _ => |(q a : ℝ) - m a|) (hcoord a) (integrable_const _), integral_const,
          probReal_univ, one_smul]
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (C a).2
        have h := integral_map (μ := ρ) (measurable_pi_apply a).aemeasurable
          (f := fun k : ℕ => |(k : ℝ) - q a|) Measurable.of_discrete.aestronglyMeasurable
        rw [(measurePreserving_eval (fun a => poissonMeasure (q a)) a).map_eq] at h
        exact h.symm.trans_le (integral_abs_sub_poissonMeasure_le (q a))

section Derivative

variable [DecidableEq Λ] (hint : ∀ a j, Integrable (fun ω => ∑ σ, |ε a j ω σ|) P)
  {M : Λ → ℝ} (hM : ∀ a j, ∫ ω, ∑ σ, |ε a j ω σ| ∂P ≤ M a) (α c : Λ → ℝ)

include hmeas hint hM in
/-- **Series form of the derivative of `E log Z` along the means `α_a + s c_a`**, valid at every
`t` where all the means are nonnegative (boundary means `0` included):
`d/ds E log Z = ∑_a c_a E[log Z(n + e_a, ω) - log Z(n, ω)]`. The function of `s` is `E log Z`
for the independent counts `n_a ~ Po(α_a + s c_a)` as long as all these means are nonnegative. -/
theorem hasDerivAt_tsum_integral_log_sum_exp_cloudEnergy (t : ℝ)
    (ht : ∀ a, 0 ≤ α a + t * c a) :
    HasDerivAt
      (fun s : ℝ => ∑' n : Λ → ℕ,
        (∏ a, exp (-(α a + s * c a)) * (α a + s * c a) ^ n a / (n a)!) •
          ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P)
      (∑ a, c a * ∫ n, ∫ ω, (log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) ω σ)) -
          log (∑ σ, exp (cloudEnergy ε n ω σ))) ∂P
        ∂Measure.pi fun b => poissonMeasure (α b + t * c b).toNNReal) t := by
  have h := hasDerivAt_tsum_pi_poissonMeasure
    (fun n : Λ → ℕ => ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P) α c t
    (fun a => (α a + t * c a + 1).toNNReal) ht
    (fun a => by rw [Real.coe_toNNReal _ (by linarith [ht a])]; linarith)
    (integrable_integral_log_sum_exp_cloudEnergy hmeas P hint hM _)
  refine h.congr_deriv (sum_congr rfl fun a _ => ?_)
  rw [smul_eq_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun n =>
    integral_log_sum_exp_cloudEnergy_add_single_sub hmeas P hint a n)

include hmeas hint hM in
/-- **Derivative of the expected log-partition function of a Poisson cloud in the means.** If
`n_a ~ Po(α_a + s c_a)` are independent, then at every `t` with all means positive,
`d/ds E log Z = ∑_a c_a E[log Z(n + e_a, ω) - log Z(n, ω)]`: the increment is the expected log
of the Gibbs average of one more term of the source `a`. -/
theorem hasDerivAt_integral_log_sum_exp_cloudEnergy (t : ℝ) (ht : ∀ a, 0 < α a + t * c a) :
    HasDerivAt
      (fun s : ℝ => ∫ n, ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P
        ∂Measure.pi fun a => poissonMeasure (α a + s * c a).toNNReal)
      (∑ a, c a * ∫ n, ∫ ω, (log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) ω σ)) -
          log (∑ σ, exp (cloudEnergy ε n ω σ))) ∂P
        ∂Measure.pi fun b => poissonMeasure (α b + t * c b).toNNReal) t := by
  have hpos : ∀ᶠ s in nhds t, ∀ a, 0 < α a + s * c a := by
    refine Filter.eventually_all.2 fun a => ?_
    have hcont : Continuous fun s : ℝ => α a + s * c a := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (ht a))
  refine (hasDerivAt_tsum_integral_log_sum_exp_cloudEnergy hmeas P hint hM α c t
    fun a => (ht a).le).congr_of_eventuallyEq ?_
  filter_upwards [hpos] with s hs
  exact integral_pi_poissonMeasure_toNNReal_eq_tsum (fun a => α a + s * c a)
    (fun a => (hs a).le) _

include hmeas hint hM in
/-- **Mean value step of the interpolation.** If the means `α_a` and `α_a + c_a` are nonnegative
and the derivative `∑_a c_a E[log Z(n + e_a) - log Z(n)]` is at most `B` for every time
`t ∈ (0, 1)`, then `E log Z` at time `1` is at most `E log Z` at time `0` plus `B`. -/
theorem integral_log_sum_exp_cloudEnergy_le_of_derivative_le (h0 : ∀ a, 0 ≤ α a)
    (h1 : ∀ a, 0 ≤ α a + c a) {B : ℝ}
    (hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑ a, c a * ∫ n, ∫ ω, (log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) ω σ)) -
          log (∑ σ, exp (cloudEnergy ε n ω σ))) ∂P
        ∂Measure.pi (fun b => poissonMeasure (α b + t * c b).toNNReal) ≤ B) :
    ∫ n, ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P
        ∂Measure.pi (fun a => poissonMeasure (α a + 1 * c a).toNNReal) ≤
      ∫ n, ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P
        ∂Measure.pi (fun a => poissonMeasure (α a + 0 * c a).toNNReal) + B := by
  set G : ℝ → ℝ := fun s => ∑' n : Λ → ℕ,
    (∏ a, exp (-(α a + s * c a)) * (α a + s * c a) ^ n a / (n a)!) •
      ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P with hG
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a, 0 ≤ α a + t * c a := fun t ht a => by
    have : α a + t * c a = (1 - t) * α a + t * (α a + c a) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (h0 a)) (mul_nonneg ht.1 (h1 a))
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G _ t := fun t ht =>
    hasDerivAt_tsum_integral_log_sum_exp_cloudEnergy hmeas P hint hM α c t (hnn t ht)
  have hd' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => B * s - G s) (B * 1 - _) t :=
    fun t ht => ((hasDerivAt_id' t).const_mul B).sub (hd t ht)
  have hmono : MonotoneOn (fun s => B * s - G s) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd' t ht').deriv]
    linarith [hB t (by rwa [interior_Icc] at ht)]
  have := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have e1 := integral_pi_poissonMeasure_toNNReal_eq_tsum (fun a => α a + 1 * c a)
    (fun a => hnn 1 (Set.right_mem_Icc.2 zero_le_one) a) (fun n =>
      ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P)
  have e0 := integral_pi_poissonMeasure_toNNReal_eq_tsum (fun a => α a + 0 * c a)
    (fun a => hnn 0 (Set.left_mem_Icc.2 zero_le_one) a) (fun n =>
      ∫ ω, log (∑ σ, exp (cloudEnergy ε n ω σ)) ∂P)
  rw [e1, e0]
  simp only [hG] at this
  linarith

end Derivative

end Integrability

/-! ### One source of terms and a base energy

For one source, the Poisson cloud can be combined with any base energy `B`: the arguments only use
that one more term changes the energy of every configuration by at most `C`. -/

section BaseEnergy

variable [Nonempty A] {B : Ω → A → ℝ} {ε : ℕ → Ω → A → ℝ} {C : ℝ}

omit [MeasurableSpace Ω] in
/-- One more term of size at most `C` changes `log ∑_σ exp (B σ + ∑_{j < n} ε j σ)` by at most `C`.
-/
theorem abs_log_sum_exp_add_sum_range_succ_sub_le (hC : ∀ j ω σ, |ε j ω σ| ≤ C) (n : ℕ)
    (ω : Ω) :
    |log (∑ σ, exp (B ω σ + ∑ j ∈ range (n + 1), ε j ω σ)) -
        log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ))| ≤ C := by
  have := abs_log_sum_exp_sub_le_of_forall (fun σ => B ω σ + ∑ j ∈ range n, ε j ω σ)
    (fun σ => ε n ω σ) (fun _ => 0) (fun σ => by simpa using hC n ω σ)
  simp only [zero_add] at this
  convert this using 6
  rw [sum_range_succ]
  ring

omit [MeasurableSpace Ω] in
/-- `n` terms of size at most `C` change `log ∑_σ exp (B σ)` by at most `n * C`. -/
theorem abs_log_sum_exp_add_sum_range_sub_zero_le (hC : ∀ j ω σ, |ε j ω σ| ≤ C) (n : ℕ)
    (ω : Ω) :
    |log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)) - log (∑ σ, exp (B ω σ))| ≤ (n : ℝ) * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := abs_log_sum_exp_add_sum_range_succ_sub_le (B := B) hC n ω
    have htri := abs_sub_le
      (log (∑ σ, exp (B ω σ + ∑ j ∈ range (n + 1), ε j ω σ)))
      (log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)))
      (log (∑ σ, exp (B ω σ)))
    push_cast
    linarith

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- With terms of size at most `C`, the log-partition function with `n` terms is integrable when
the one without terms is. -/
theorem integrable_log_sum_exp_add_sum_range (hB : ∀ σ, AEMeasurable (fun ω => B ω σ) P)
    (hε : ∀ j σ, AEMeasurable (fun ω => ε j ω σ) P) (hC : ∀ j ω σ, |ε j ω σ| ≤ C)
    (h0 : Integrable (fun ω => log (∑ σ, exp (B ω σ))) P) (n : ℕ) :
    Integrable (fun ω => log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ))) P := by
  refine (h0.abs.add (integrable_const ((n : ℝ) * C))).mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact (Finset.aemeasurable_fun_sum _ fun σ _ => ((hB σ).add
      (Finset.aemeasurable_fun_sum _ fun j _ => hε j σ)).exp).log.aestronglyMeasurable
  · have h1 := abs_log_sum_exp_add_sum_range_sub_zero_le (B := B) hC n ω
    have h2 := abs_sub_abs_le_abs_sub
      (log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)))
      (log (∑ σ, exp (B ω σ)))
    rw [Real.norm_eq_abs, Pi.add_apply]
    linarith


variable (hB : ∀ σ, AEMeasurable (fun ω => B ω σ) P)
  (hε : ∀ j σ, AEMeasurable (fun ω => ε j ω σ) P)
  (h0 : Integrable (fun ω => log (∑ σ, exp (B ω σ))) P)
include hB hε h0

/-- One more term of size at most `C` changes the mean log-partition function by at most `C`. -/
theorem abs_integral_log_sum_exp_add_sum_range_succ_sub_le (hC : ∀ j ω σ, |ε j ω σ| ≤ C)
    (n : ℕ) :
    |∫ ω, log (∑ σ, exp (B ω σ + ∑ j ∈ range (n + 1), ε j ω σ)) ∂P -
        ∫ ω, log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)) ∂P| ≤ C := by
  rw [← integral_sub (integrable_log_sum_exp_add_sum_range P hB hε hC h0 _)
    (integrable_log_sum_exp_add_sum_range P hB hε hC h0 _)]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const C)
    (ae_of_all _ fun ω => abs_log_sum_exp_add_sum_range_succ_sub_le hC n ω)).trans_eq (by simp))

/-- **A Poisson number of terms against `m` terms.** If every term has size at most `C` and the
number of terms is a Poisson variable with mean `r`, independent of the terms, then the mean
log-partition function is within `C (√r + |r - m|)` of the one with `m` terms. The terms may have
any joint law. -/
theorem abs_integral_poissonMeasure_log_sum_exp_add_sum_range_sub_le {C : ℝ≥0}
    (hC : ∀ j ω σ, |ε j ω σ| ≤ C) (r : ℝ≥0) (m : ℕ) :
    |∫ n, ∫ ω, log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)) ∂P ∂poissonMeasure r -
        ∫ ω, log (∑ σ, exp (B ω σ + ∑ j ∈ range m, ε j ω σ)) ∂P| ≤
      C * (√r + |(r : ℝ) - m|) := by
  simpa only [Real.norm_eq_abs] using norm_integral_poissonMeasure_sub_le_of_norm_succ_sub_le
    (fun n => (Real.norm_eq_abs _).trans_le
      (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P hB hε h0 hC n)) r m

/-- **The derivative in the mean number of terms.** If the number of terms is a Poisson variable
with mean `t > 0`, then the derivative in `t` of the mean log-partition function is the mean
increment from one more term. -/
theorem hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range {C : ℝ≥0}
    (hC : ∀ j ω σ, |ε j ω σ| ≤ C) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ n, ∫ ω, log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)) ∂P
        ∂poissonMeasure s.toNNReal)
      (∫ n, ∫ ω, (log (∑ σ, exp (B ω σ + ∑ j ∈ range (n + 1), ε j ω σ)) -
        log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ))) ∂P ∂poissonMeasure t.toNNReal) t := by
  refine (hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le (fun n =>
    (Real.norm_eq_abs _).trans_le (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P hB hε h0
      hC n)) ht).congr_deriv (integral_congr_ae (ae_of_all _ fun n => ?_))
  exact (integral_sub (integrable_log_sum_exp_add_sum_range P hB hε hC h0 _)
    (integrable_log_sum_exp_add_sum_range P hB hε hC h0 _)).symm

end BaseEnergy

section BaseEnergyVariance

variable [Nonempty A]

/-- If `log ∑_σ exp (B σ)` is in `L²` and `|ε j ω σ| ≤ C`, then
`log ∑_σ exp (B σ + ∑_{j < n} ε j σ)` is in `L²`. -/
theorem memLp_two_log_sum_exp_add_sum_range (P : Measure Ω) [IsProbabilityMeasure P]
    {B : Ω → A → ℝ} {ε : ℕ → Ω → A → ℝ} {C : ℝ}
    (hB : ∀ σ, AEMeasurable (fun ω => B ω σ) P)
    (hε : ∀ j σ, AEMeasurable (fun ω => ε j ω σ) P)
    (hC : ∀ j ω σ, |ε j ω σ| ≤ C)
    (h0 : MemLp (fun ω => log (∑ σ, exp (B ω σ))) 2 P) (n : ℕ) :
    MemLp (fun ω => log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ))) 2 P := by
  refine (h0.abs.add (memLp_const ((n : ℝ) * C))).mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact (Finset.aemeasurable_fun_sum _ fun σ _ => ((hB σ).add
      (Finset.aemeasurable_fun_sum _ fun j _ => hε j σ)).exp).log.aestronglyMeasurable
  · have h1 := abs_log_sum_exp_add_sum_range_sub_zero_le (B := B) hC n ω
    have h2 := abs_sub_abs_le_abs_sub
      (log (∑ σ, exp (B ω σ + ∑ j ∈ range n, ε j ω σ)))
      (log (∑ σ, exp (B ω σ)))
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply]
    linarith

/-- Joint `L²` integrability under `Po(r) × P` for `log ∑_σ exp (B σ + ∑_{j < n} ε j σ)`. -/
theorem memLp_two_log_sum_exp_add_sum_range_prod (P : Measure Ω) [IsProbabilityMeasure P]
    {B : Ω → A → ℝ} {ε : ℕ → Ω → A → ℝ} {C : ℝ≥0}
    (hB : ∀ σ, Measurable (fun ω => B ω σ))
    (hε : ∀ j σ, Measurable (fun ω => ε j ω σ))
    (hC : ∀ j ω σ, |ε j ω σ| ≤ C)
    (h0 : MemLp (fun ω => log (∑ σ, exp (B ω σ))) 2 P) (r : ℝ≥0) :
    MemLp (fun p : ℕ × Ω =>
      log (∑ σ, exp (B p.2 σ + ∑ j ∈ range p.1, ε j p.2 σ)))
      2 ((poissonMeasure r).prod P) := by
  have hm : Measurable (fun p : ℕ × Ω =>
      log (∑ σ, exp (B p.2 σ + ∑ j ∈ range p.1, ε j p.2 σ))) :=
    measurable_from_prod_countable_right fun n => by
      dsimp only
      exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
        ((hB σ).add (Finset.measurable_sum _ fun j _ => hε j σ)))
  have hdom : MemLp (fun p : ℕ × Ω =>
      |log (∑ σ, exp (B p.2 σ))| + (p.1 : ℝ) * (C : ℝ))
      2 ((poissonMeasure r).prod P) :=
    (h0.abs.comp_snd (poissonMeasure r)).add
      (((memLp_natCast_poissonMeasure r).mul_const (C : ℝ)).comp_fst P)
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h1 := abs_log_sum_exp_add_sum_range_sub_zero_le (B := B) hC p.1 p.2
  have h2 := abs_sub_abs_le_abs_sub
    (log (∑ σ, exp (B p.2 σ + ∑ j ∈ range p.1, ε j p.2 σ)))
    (log (∑ σ, exp (B p.2 σ)))
  rw [Real.norm_eq_abs]
  linarith

/-- **Efron-Stein bound for bounded independent terms added to a fixed base energy.**
If `x : ∀ a, X a` has independent coordinates and `|g a σ t| ≤ C`, then
`Var[log ∑_σ exp (b σ + ∑_a g a σ (x a))] ≤ 2 C² |ι|`. -/
theorem variance_log_sum_exp_add_sum_le_of_abs_le {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ a, MeasurableSpace (X a)]
    (μ : ∀ a, Measure (X a)) [∀ a, IsProbabilityMeasure (μ a)]
    {g : ∀ a, A → X a → ℝ} (hg : ∀ a σ, Measurable (g a σ))
    {C : ℝ} (hC : ∀ a σ t, |g a σ t| ≤ C) (b : A → ℝ) :
    Var[fun x : ∀ a, X a => log (∑ σ, exp (b σ + ∑ a, g a σ (x a))); Measure.pi μ] ≤
      2 * C ^ 2 * Fintype.card ι := by
  classical
  set F : (∀ a, X a) → ℝ := fun x => log (∑ σ, exp (b σ + ∑ a, g a σ (x a)))
  have hFm : Measurable F := Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
    Real.measurable_exp.comp (measurable_const.add
      (Finset.measurable_sum _ fun a _ => (hg a σ).comp (measurable_pi_apply a))))
  have hF_bound : ∀ x, |F x| ≤ |log (∑ σ, exp (b σ))| + Fintype.card ι * |C| := by
    intro x
    have h1 := abs_log_sum_exp_sub_le_of_forall b (fun σ => ∑ a, g a σ (x a)) (fun _ => 0)
      (fun σ => by
        simp only [sub_zero]
        calc |∑ a, g a σ (x a)| ≤ ∑ a, |g a σ (x a)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : ι, |C| := sum_le_sum fun a _ => (hC a σ (x a)).trans (le_abs_self C)
          _ = Fintype.card ι * |C| := by simp)
    simp only [zero_add] at h1
    have h2 := abs_sub_abs_le_abs_sub (F x) (log (∑ σ, exp (b σ)))
    have h1' : |F x - log (∑ σ, exp (b σ))| ≤ Fintype.card ι * |C| := by
      simpa only [F, add_comm] using h1
    linarith
  have hF2 : MemLp F 2 (Measure.pi μ) :=
    MemLp.of_bound hFm.aestronglyMeasurable _ (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hF_bound x)
  rw [variance_eq_integral hFm.aemeasurable]
  refine (integral_sq_sub_integral_le_half_sum_integral_update μ hFm hF2).trans ?_
  have hdiff : ∀ (i : ι) (x : ∀ a, X a) (c : X i),
      (F x - F (Function.update x i c)) ^ 2 ≤ (2 * C) ^ 2 := fun i x c => by
    have h1 : |F x - F (Function.update x i c)| ≤ 2 * C := by
      have hterm : ∀ σ, |(b σ + ∑ a, g a σ (x a)) -
          (b σ + ∑ a, g a σ (Function.update x i c a))| ≤ 2 * C := fun σ => by
        have : (b σ + ∑ a, g a σ (x a)) - (b σ + ∑ a, g a σ (Function.update x i c a)) =
            g i σ (x i) - g i σ c := by
          rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i)]
          have h0 : ∑ a ∈ univ.erase i, (g a σ (x a) - g a σ (Function.update x i c a)) = 0 :=
            sum_eq_zero fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha), sub_self]
          rw [h0, add_zero, Function.update_self]
        rw [this]
        exact (abs_sub _ _).trans (by linarith [hC i σ (x i), hC i σ c])
      simpa [F] using abs_log_sum_exp_sub_le_of_forall (fun _ => 0)
        (fun σ => b σ + ∑ a, g a σ (x a))
        (fun σ => b σ + ∑ a, g a σ (Function.update x i c a)) hterm
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc 2⁻¹ * ∑ i, ∫ x, ∫ c, (F x - F (Function.update x i c)) ^ 2 ∂μ i ∂Measure.pi μ
      ≤ 2⁻¹ * ∑ _i : ι, (2 * C) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
          (integrable_const ((2 * C) ^ 2)) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
        exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (integrable_const ((2 * C) ^ 2)) (ae_of_all _ fun c => hdiff i x c)).trans_eq (by simp)
    _ = 2 * C ^ 2 * Fintype.card ι := by simp; ring

/-- The Efron-Stein bound for the first `n` coordinates of an i.i.d. sequence
`Measure.infinitePi (fun _ => ν)`. -/
theorem variance_log_sum_exp_add_sum_range_infinitePi_le_of_abs_le
    {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {g : ℕ → A → X → ℝ} (hg : ∀ j σ, Measurable (g j σ))
    {C : ℝ} (hC : ∀ j σ t, |g j σ t| ≤ C) (b : A → ℝ) (n : ℕ) :
    Var[fun x : ℕ → X => log (∑ σ, exp (b σ + ∑ j ∈ range n, g j σ (x j)));
      Measure.infinitePi fun _ : ℕ => ν] ≤ 2 * C ^ 2 * n := by
  let proj : (ℕ → X) → (Fin n → X) := fun x j => x j
  have hmp : MeasurePreserving proj (Measure.infinitePi fun _ : ℕ => ν)
      (Measure.pi fun _ : Fin n => ν) := Measure.measurePreserving_prefixMap ν n
  let ψ : (Fin n → X) → ℝ := fun y =>
    log (∑ σ, exp (b σ + ∑ j : Fin n, g j σ (y j)))
  have hψm : Measurable ψ := Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
    Real.measurable_exp.comp (measurable_const.add
      (Finset.measurable_sum _ fun j _ => (hg j σ).comp (measurable_pi_apply j))))
  have heq : (fun x : ℕ → X => log (∑ σ, exp (b σ + ∑ j ∈ range n, g j σ (x j)))) =
      ψ ∘ proj := by
    funext x
    simp only [Function.comp_apply, ψ, proj]
    congr 1; refine sum_congr rfl fun σ _ => congrArg exp (congrArg (b σ + ·) ?_)
    exact (Fin.sum_univ_eq_sum_range (fun j => g j σ (x j)) n).symm
  rw [heq, ← variance_map hψm.aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]
  simpa using variance_log_sum_exp_add_sum_le_of_abs_le (fun _ : Fin n => ν)
    (fun j σ => hg j σ) (fun j σ t => hC j σ t) b

/-- **Variance of `log ∑_σ exp (B σ + ∑_{j < K} g j σ (x j))`** for a random base energy `B`
independent of the i.i.d. bounded terms `g j σ (x j)` with `|g j σ t| ≤ C`, and a Poisson
number of terms `K ~ Po(r)`:
if `Var[log ∑_σ exp (B σ + c σ)] ≤ VB` for every deterministic `c`, then
`Var[log ∑_σ exp (B σ + ∑_{j < K} g j σ (x j))] ≤ VB + 3 C² r`. -/
theorem variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le
    {ΩB X : Type*} [MeasurableSpace ΩB] [MeasurableSpace X]
    (PB : Measure ΩB) [IsProbabilityMeasure PB]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {B : ΩB → A → ℝ} (hB : ∀ σ, Measurable (fun ω => B ω σ))
    {g : ℕ → A → X → ℝ} (hg : ∀ j σ, Measurable (g j σ))
    {C : ℝ≥0} (hC : ∀ j σ t, |g j σ t| ≤ C)
    (hB0 : MemLp (fun ω => log (∑ σ, exp (B ω σ))) 2 PB)
    {VB : ℝ} (hVB : ∀ c : A → ℝ, Var[fun ω => log (∑ σ, exp (B ω σ + c σ)); PB] ≤ VB)
    (r : ℝ≥0) :
    Var[fun p : ℕ × (ΩB × (ℕ → X)) =>
        log (∑ σ, exp (B p.2.1 σ + ∑ j ∈ range p.1, g j σ (p.2.2 j)));
      (poissonMeasure r).prod (PB.prod (Measure.infinitePi fun _ : ℕ => ν))] ≤
      VB + 3 * (C : ℝ) ^ 2 * r := by
  let PX : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => ν
  let P : Measure (ΩB × (ℕ → X)) := PB.prod PX
  have hB' : ∀ σ, Measurable (fun ω : ΩB × (ℕ → X) => B ω.1 σ) := fun σ =>
    (hB σ).comp measurable_fst
  have hε' : ∀ j σ, Measurable (fun ω : ΩB × (ℕ → X) => g j σ (ω.2 j)) := fun j σ =>
    (hg j σ).comp ((measurable_pi_apply j).comp measurable_snd)
  have hC' : ∀ j (ω : ΩB × (ℕ → X)) σ, |g j σ (ω.2 j)| ≤ C := fun j ω σ => hC j σ (ω.2 j)
  have hB0' : MemLp (fun ω : ΩB × (ℕ → X) => log (∑ σ, exp (B ω.1 σ))) 2 P :=
    hB0.comp_fst PX
  have hF : MemLp (fun p : ℕ × (ΩB × (ℕ → X)) =>
      log (∑ σ, exp (B p.2.1 σ + ∑ j ∈ range p.1, g j σ (p.2.2 j))))
      2 ((poissonMeasure r).prod P) :=
    memLp_two_log_sum_exp_add_sum_range_prod P hB' hε' hC' hB0' r
  have hV : ∀ n : ℕ, Var[fun ω : ΩB × (ℕ → X) =>
      log (∑ σ, exp (B ω.1 σ + ∑ j ∈ range n, g j σ (ω.2 j))); P] ≤
      VB + 2 * (C : ℝ) ^ 2 * n := by
    intro n
    have hFn : MemLp (fun ω : ΩB × (ℕ → X) =>
        log (∑ σ, exp (B ω.1 σ + ∑ j ∈ range n, g j σ (ω.2 j)))) 2 P :=
      memLp_two_log_sum_exp_add_sum_range P (fun σ => (hB' σ).aemeasurable)
        (fun j σ => (hε' j σ).aemeasurable) hC' hB0' n
    have hsub := variance_prod_le_add_integral_variance (μ := PB) (ν := PX) hFn
    have h1 : ∫ ωB, Var[fun x : ℕ → X =>
        log (∑ σ, exp (B ωB σ + ∑ j ∈ range n, g j σ (x j))); PX] ∂PB ≤
        2 * (C : ℝ) ^ 2 * n :=
      (integral_mono_of_nonneg (.of_forall fun _ => variance_nonneg _ _) (integrable_const _)
        (.of_forall fun ωB =>
          variance_log_sum_exp_add_sum_range_infinitePi_le_of_abs_le ν hg hC (B ωB) n)).trans_eq
        (by simp)
    have h2 : ∫ x, Var[fun ωB =>
        log (∑ σ, exp (B ωB σ + ∑ j ∈ range n, g j σ (x j))); PB] ∂PX ≤ VB := by
      have h2' := integral_mono_of_nonneg (μ := PX)
        (f := fun x => Var[fun ωB => log (∑ σ, exp (B ωB σ + ∑ j ∈ range n, g j σ (x j))); PB])
        (g := fun _ => VB) (.of_forall fun _ => variance_nonneg _ _) (integrable_const _)
        (.of_forall fun x => hVB (fun σ => ∑ j ∈ range n, g j σ (x j)))
      simpa only [integral_const, probReal_univ, one_smul] using h2'
    calc Var[fun ω : ΩB × (ℕ → X) =>
          log (∑ σ, exp (B ω.1 σ + ∑ j ∈ range n, g j σ (ω.2 j))); P]
        ≤ ∫ ωB, Var[fun x : ℕ → X =>
            log (∑ σ, exp (B ωB σ + ∑ j ∈ range n, g j σ (x j))); PX] ∂PB +
          ∫ x, Var[fun ωB =>
            log (∑ σ, exp (B ωB σ + ∑ j ∈ range n, g j σ (x j))); PB] ∂PX := hsub
      _ ≤ 2 * (C : ℝ) ^ 2 * n + VB := add_le_add h1 h2
      _ = VB + 2 * (C : ℝ) ^ 2 * n := add_comm _ _
  have hCmean : ∀ n : ℕ, |∫ ω : ΩB × (ℕ → X),
      log (∑ σ, exp (B ω.1 σ + ∑ j ∈ range (n + 1), g j σ (ω.2 j))) ∂P -
      ∫ ω : ΩB × (ℕ → X),
      log (∑ σ, exp (B ω.1 σ + ∑ j ∈ range n, g j σ (ω.2 j))) ∂P| ≤ C := fun n =>
    abs_integral_log_sum_exp_add_sum_range_succ_sub_le P (fun σ => (hB' σ).aemeasurable)
      (fun j σ => (hε' j σ).aemeasurable) (hB0'.integrable one_le_two) hC' n
  have hmain := variance_prod_poissonMeasure_le hF hV hCmean
  exact hmain.trans_eq (by ring)

end BaseEnergyVariance

end MeasureTheory
