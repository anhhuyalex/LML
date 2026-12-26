/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Polynomials of Gaussian variables lie in every `L^p` with `p` finite

A polynomial in finitely or infinitely many random variables that lie in every `L^q` with `q` finite
lies in every `L^p` with `p` finite. Only Hölder's inequality is used, so the variables may be
dependent, and their joint law plays no role. Gaussian variables satisfy the condition.

For one variable Tau Ceti has `TauCeti.memLp_eval_of_forall_integrable_pow`, and for products of
continuous linear forms under a Gaussian measure `ProbabilityTheory.IsGaussian.integrable_prod_clm`.

## Main results

* `MeasureTheory.memLp_eval_mvPolynomial`: the statement for a finite measure.
* `ProbabilityTheory.HasGaussianLaw.memLp_eval_mvPolynomial`: Gaussian variables on a probability
  space.
* `ProbabilityTheory.IsGaussian.memLp_eval_mvPolynomial`: continuous linear forms on a space with a
  Gaussian measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

variable {Ω ι A : Type*} [MeasurableSpace Ω]

/-- **A polynomial in variables that have all moments has all moments.** The coefficients and the
values lie in a normed commutative ring. -/
theorem MeasureTheory.memLp_eval_mvPolynomial [NormedCommRing A] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → A} (hX : ∀ i, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (X i) q μ) (P : MvPolynomial ι A)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => MvPolynomial.eval (fun i => X i ω) P) p μ := by
  induction P using MvPolynomial.induction_on generalizing p with
  | C a => simpa using memLp_const a
  | add P Q hP hQ =>
    simp only [map_add]
    exact (hP hp).add (hQ hp)
  | mul_X P i hP =>
    have h2 : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]⟩
    simpa using (hP h2).fun_mul (hX i _ h2)

namespace ProbabilityTheory

/-- **A polynomial in Gaussian variables lies in every `L^p` with `p` finite.** The variables need
not be jointly Gaussian. -/
theorem HasGaussianLaw.memLp_eval_mvPolynomial {P : Measure Ω} {X : ι → Ω → ℝ} [IsFiniteMeasure P]
    (hX : ∀ i, HasGaussianLaw (X i) P) (Q : MvPolynomial ι ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => MvPolynomial.eval (fun i => X i ω) Q) p P :=
  MeasureTheory.memLp_eval_mvPolynomial (fun i _ hq => (hX i).memLp hq) Q hp

/-- **A polynomial in continuous linear forms lies in every `L^p` with `p` finite** under a Gaussian
measure. -/
theorem IsGaussian.memLp_eval_mvPolynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (L : ι → StrongDual ℝ E) (Q : MvPolynomial ι ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x => MvPolynomial.eval (fun i => L i x) Q) p μ :=
  MeasureTheory.memLp_eval_mvPolynomial (fun i q hq => IsGaussian.memLp_dual μ (L i) q hq) Q hp

end ProbabilityTheory

end
