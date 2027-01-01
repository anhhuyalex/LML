/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CStarCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Concentration.NormSumBousquet

/-!
# The norm of a sum of independent elements of a C⋆-algebra

Let `X i` be independent centered random elements of a C⋆-algebra, for example random square
matrices with the operator norm, and let `‖X i‖ ≤ b`. The concentration of `Z = ‖∑ i, X i‖` depends
on the second moments `𝔼 g(X i)²` of the functionals `g` of norm at most `1`, and these are at most
`‖𝔼 X i⋆ X i‖`. So the variance bound and Bousquet's inequality for norms give bounds for `Z` with
the norm of a second moment. With `v = ‖∑ i, 𝔼 X i⋆ X i‖ + 2 b 𝔼 Z`, the variance of `Z` is at most
`v`, and both tails have exponential bounds in terms of `v`, by the inequalities of Klein and Rio.
If the elements have the same law, then Bousquet's inequality gives better constants for the upper
tail.

## Main results

* `ProbabilityTheory.variance_norm_sum_pi_le_of_cstarAlgebra`: the variance of the norm.
* `ProbabilityTheory.measureReal_integral_add_le_norm_sum_le_of_cstarAlgebra`,
  `ProbabilityTheory.measureReal_norm_sum_le_integral_sub_le_of_cstarAlgebra`: the tails for
  different laws.
* `ProbabilityTheory.measureReal_integral_add_le_norm_sum_le_bennett_of_cstarAlgebra`: the upper
  tail in Bennett's form.
* `ProbabilityTheory.hasSubgammaMGF_norm_sum_of_cstarAlgebra`: the exponential moments in
  Bernstein's form.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.33.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {ι A : Type*} [Fintype ι] [CStarAlgebra A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, β i → A}

omit [Fintype ι] in
/-- The functionals of a bounded centered element have mean `0`, and their second moments are
bounded. -/
private theorem integral_apply_eq_zero_and_sq_le (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ} (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) (i : ι)
    (g : StrongDual ℝ A) : ∫ x, g (X i x) ∂P i = 0 ∧
      (‖g‖ ≤ 1 → ∫ x, g (X i x) ^ 2 ∂P i ≤ ‖∫ x, star (X i x) * X i x ∂P i‖) := by
  have hL (p : ENNReal) : MemLp (X i) p (P i) := .of_bound (hX i).aestronglyMeasurable b (hle i)
  refine ⟨?_, fun hg ↦ CStarAlgebra.integral_sq_apply_le hg (hL 2)⟩
  rw [g.integral_comp_comm (memLp_one_iff_integrable.1 (hL 1)), h0, map_zero]

/-- **The variance of the norm of a sum of independent elements of a C⋆-algebra** (Boucheron, Lugosi
and Massart, Exercise 13.33, there for symmetric matrices). For independent centered `X i` with
`‖X i‖ ≤ b`, which need not have the same law, and `Z = ‖∑ i, X i‖`, the variance of `Z` is at most
`‖∑ i, 𝔼 X i⋆ X i‖ + 2 b 𝔼 Z`. -/
theorem variance_norm_sum_pi_le_of_cstarAlgebra (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ} (hb : 0 ≤ b) (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) :
    Var[fun x ↦ ‖∑ i, X i (x i)‖; Measure.pi P] ≤
      ‖∑ i, ∫ x, star (X i x) * X i x ∂P i‖ + 2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P :=
  variance_norm_sum_pi_le_add_two_mul hX
    (fun i g ↦ (integral_apply_eq_zero_and_sq_le hX h0 hle i g).1) hb hle fun _ hg ↦
      CStarAlgebra.sum_integral_sq_apply_le hg fun i ↦
        .of_bound (hX i).aestronglyMeasurable b (hle i)

/-- **The upper tail of the norm of a sum of independent elements of a C⋆-algebra with different
laws** (Boucheron, Lugosi and Massart, Exercise 13.33, there for symmetric matrices). For
independent centered `X i` with `‖X i‖ ≤ b` let `Z = ‖∑ i, X i‖` and
`v = ‖∑ i, 𝔼 X i⋆ X i‖ + 2 b 𝔼 Z`. Then the probability of `Z ≥ 𝔼 Z + u` is at most
`exp (-u / (4 b) log (1 + 2 log (1 + b u / v)))`. -/
theorem measureReal_integral_add_le_norm_sum_le_of_cstarAlgebra (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ} (hb : 0 < b) (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ}
    (hv : ‖∑ i, ∫ x, star (X i x) * X i x ∂P i‖ +
      2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real
        {x | (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) + u ≤ ‖∑ i, X i (x i)‖} ≤
      Real.exp (-(u / (4 * b) * Real.log (1 + 2 * Real.log (1 + b * u / v)))) :=
  measureReal_integral_add_le_norm_sum_le hX
    (fun i g ↦ (integral_apply_eq_zero_and_sq_le hX h0 hle i g).1) hb hle
    (fun _ hg ↦ CStarAlgebra.sum_integral_sq_apply_le hg fun i ↦
      .of_bound (hX i).aestronglyMeasurable b (hle i)) hv hu

/-- **The lower tail of the norm of a sum of independent elements of a C⋆-algebra.** In the
situation of `measureReal_integral_add_le_norm_sum_le_of_cstarAlgebra` the probability of
`Z ≤ 𝔼 Z - u` is at most `exp (-v / (9 b²) h (3 b u / v))`, where `h u = (1 + u) log (1 + u) - u`.
-/
theorem measureReal_norm_sum_le_integral_sub_le_of_cstarAlgebra (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ} (hb : 0 < b) (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ}
    (hv : ‖∑ i, ∫ x, star (X i x) * X i x ∂P i‖ +
      2 * b * ∫ x, ‖∑ i, X i (x i)‖ ∂Measure.pi P = v) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi P).real
        {x | ‖∑ i, X i (x i)‖ ≤ (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) - u} ≤
      Real.exp (-(v / (9 * b ^ 2) * Real.bennettH (3 * b * u / v))) :=
  measureReal_norm_sum_le_integral_sub_le hX
    (fun i g ↦ (integral_apply_eq_zero_and_sq_le hX h0 hle i g).1) hb hle
    (fun _ hg ↦ CStarAlgebra.sum_integral_sq_apply_le hg fun i ↦
      .of_bound (hX i).aestronglyMeasurable b (hle i)) hv hu

/-- **Bousquet's inequality in Bennett's form for the norm of a sum of independent elements of a
C⋆-algebra** (Boucheron, Lugosi and Massart, Exercise 13.33, there for symmetric matrices). For `n`
independent centered `X i` with `‖X i‖ ≤ b` let `n ‖𝔼 X i⋆ X i‖ ≤ v`; if the `X i` have the same
law, this is a bound for `‖∑ i, 𝔼 X i⋆ X i‖`. For `Z = ‖∑ i, X i‖` and `w = v + 2 b 𝔼 Z`, the
probability of `Z ≥ 𝔼 Z + t` is at most `exp (-(w / b ^ 2) h (b t / w))`, with
`h u = (1 + u) log (1 + u) - u`. -/
theorem measureReal_integral_add_le_norm_sum_le_bennett_of_cstarAlgebra
    (hX : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ} (hb : 0 < b)
    (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ i, Fintype.card ι * ‖∫ x, star (X i x) * X i x ∂P i‖ ≤ v) {w : ℝ}
    (hw : v + 2 * b * ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P = w) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real
        {x | (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P) + t ≤ ‖∑ i, X i (x i)‖} ≤
      Real.exp (-(w / b ^ 2 * Real.bennettH (b * t / w))) := by
  have h1 := integral_apply_eq_zero_and_sq_le hX h0 hle
  exact measureReal_integral_add_le_norm_sum_le_bennett hX (fun i g ↦ (h1 i g).1) hb hle hv0
    (fun i g hg ↦ (mul_le_mul_of_nonneg_left ((h1 i g).2 hg) (Nat.cast_nonneg _)).trans (hv i))
    hw ht

/-- **Bousquet's inequality in Bernstein's form for the norm of a sum of independent elements of a
C⋆-algebra** (Boucheron, Lugosi and Massart, Exercise 13.33, there for symmetric matrices). For `n`
independent centered `X i` with `‖X i‖ ≤ b` let `n ‖𝔼 X i⋆ X i‖ ≤ v`; if the `X i` have the same
law, this is a bound for `‖∑ i, 𝔼 X i⋆ X i‖`. Then `Z = ‖∑ i, X i‖` minus its mean is sub-gamma on
the right with the variance factor `v + 2 b 𝔼 Z` and the scale parameter `b / 3`. -/
theorem hasSubgammaMGF_norm_sum_of_cstarAlgebra (hX : ∀ i, Measurable (X i))
    (h0 : ∀ i, ∫ x, X i x ∂P i = 0) {b : ℝ≥0} (hb : 0 < b) (hle : ∀ i, ∀ᵐ x ∂P i, ‖X i x‖ ≤ b)
    {v : ℝ≥0} (hv : ∀ i, Fintype.card ι * ‖∫ x, star (X i x) * X i x ∂P i‖ ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ ‖∑ i, X i (x i)‖ - ∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P)
      (v + 2 * b * (∫ y, ‖∑ i, X i (y i)‖ ∂Measure.pi P).toNNReal) (b / 3) (Measure.pi P) := by
  have h1 := integral_apply_eq_zero_and_sq_le hX h0 hle
  exact hasSubgammaMGF_norm_sum_sub_integral hX (fun i g ↦ (h1 i g).1) hb hle fun i g hg ↦
    (mul_le_mul_of_nonneg_left ((h1 i g).2 hg) (Nat.cast_nonneg _)).trans (hv i)

end ProbabilityTheory
