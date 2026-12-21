/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# Exponential moments of a compound Poisson sum over independent blocks

For independent blocks `(N_C, (X_{C,k})_k)` with `N_C ~ Po(r_C)` and i.i.d. marks `X_{C,k} ~ ν`,
the exponential of `c ∑ N_C + a ∑_{C, k < N_C} g(X_{C,k})` is integrable when `e^{a g}` is, with
integral `exp (Λ (e^c E e^{a g} - 1))`, `Λ = ∑ r_C`. It is used for the weights `e^{2 s}` with
`s` the sum of `S_θ` over the terms of the clauses meeting a site (Lemma 6.4.9).

## Main declaration

* `ProbabilityTheory.integrable_and_integral_exp_count_add_mul_sum_pi_poisson_infinitePi`.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {M T : Type*} [Fintype M] [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
  (r : M → ℝ≥0)

/-- **Exponential moment of a compound Poisson sum over independent blocks.** With
`R = ∑_C N_C` and `s = ∑_{C, k < N_C} g(X_{C,k})`, if `e^{a g}` is integrable then
`exp (c R + a s)` is integrable with integral `exp (Λ (e^c ∫ e^{a g} dν - 1))`, `Λ = ∑ r_C`. -/
theorem integrable_and_integral_exp_count_add_mul_sum_pi_poisson_infinitePi {g : T → ℝ}
    (hg : Measurable g) (c a : ℝ) (hi : Integrable (fun y => exp (a * g y)) ν) :
    Integrable (fun ω : M → ℕ × (ℕ → T) =>
        exp (c * ((∑ C, (ω C).1 : ℕ) : ℝ) + a * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)))
        (Measure.pi fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ ω : M → ℕ × (ℕ → T),
        exp (c * ((∑ C, (ω C).1 : ℕ) : ℝ) + a * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k))
        ∂(Measure.pi fun C : M => (poissonMeasure (r C)).prod
          (Measure.infinitePi fun _ : ℕ => ν)) =
      exp ((∑ C, r C : ℝ≥0) * (exp c * ∫ y, exp (a * g y) ∂ν - 1)) := by
  set P := Measure.pi fun C : M => (poissonMeasure (r C)).prod
    (Measure.infinitePi fun _ : ℕ => ν) with hP
  set Λ : ℝ≥0 := ∑ C, r C with hΛ
  set x : ℝ := ∫ y, exp (a * g y) ∂ν with hx
  have hx0 : 0 ≤ x := integral_nonneg fun _ => (exp_pos _).le
  have hhm : Measurable fun y => exp (a * g y) := Real.measurable_exp.comp (hg.const_mul a)
  set f : (M → ℕ × (ℕ → T)) → ℝ := fun ω =>
    exp (c * ((∑ C, (ω C).1 : ℕ) : ℝ) + a * ∑ C, ∑ k ∈ range (ω C).1, g ((ω C).2 k)) with hf
  have hrw : ∀ ω : M → ℕ × (ℕ → T), ENNReal.ofReal (f ω) =
      ENNReal.ofReal (exp c ^ (∑ C, (ω C).1)) *
        ∏ C, ∏ k ∈ range (ω C).1, ENNReal.ofReal (exp (a * g ((ω C).2 k))) := fun ω => by
    have h1 : f ω = exp c ^ (∑ C, (ω C).1) *
        ∏ C, ∏ k ∈ range (ω C).1, exp (a * g ((ω C).2 k)) := by
      simp only [hf]
      rw [Real.exp_add, ← Real.exp_natCast_mul, mul_sum, Real.exp_sum]
      simp only [mul_sum, Real.exp_sum]
      ring_nf
    rw [h1, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le]
    simp_rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  have hint : ∫⁻ y, ENNReal.ofReal (exp (a * g y)) ∂ν = ENNReal.ofReal x := by
    rw [hx]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm
  have hl := lintegral_mul_prod_pi_poisson_infinitePi ν r (fun m => ENNReal.ofReal (exp c ^ m))
    (h := fun y => ENNReal.ofReal (exp (a * g y)))
    (ENNReal.measurable_ofReal.comp hhm)
  simp_rw [← hrw, hint] at hl
  have hpow : ∀ m : ℕ, ENNReal.ofReal (exp c ^ m) * ENNReal.ofReal x ^ m =
      ENNReal.ofReal ((exp c * x) ^ m) := fun m => by
    rw [← ENNReal.ofReal_pow hx0, ← ENNReal.ofReal_mul (by positivity), mul_pow]
  simp_rw [hpow] at hl
  have hPo : Integrable (fun m : ℕ => (exp c * x) ^ m) (poissonMeasure Λ) :=
    integrable_pow_poissonMeasure Λ _
  have hl2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (exp (Λ * (exp c * x - 1))) := by
    rw [hl, ← integral_pow_poissonMeasure Λ (exp c * x)]
    exact (ofReal_integral_eq_lintegral_ofReal hPo
      (ae_of_all _ fun m => by positivity)).symm
  have hfm : Measurable f := by
    refine Real.measurable_exp.comp ?_
    refine Measurable.add (measurable_const.mul ?_) (measurable_const.mul ?_)
    · exact (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
        (Finset.measurable_sum _ fun C _ => measurable_fst.comp (measurable_pi_apply C))
    · refine Finset.measurable_sum _ fun C _ => ?_
      exact (measurable_from_prod_countable_right (f := fun z : ℕ × (ℕ → T) =>
        ∑ k ∈ range z.1, g (z.2 k)) fun n => by
          change Measurable fun y : ℕ → T => ∑ k ∈ range n, g (y k)
          exact Finset.measurable_sum _ fun k _ => hg.comp (measurable_pi_apply k)).comp
            (measurable_pi_apply C)
  have hfi : Integrable f P := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (exp_pos _).le), hl2]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (exp_pos _).le)
    hfm.aestronglyMeasurable, hl2, ENNReal.toReal_ofReal (exp_pos _).le]

end ProbabilityTheory
