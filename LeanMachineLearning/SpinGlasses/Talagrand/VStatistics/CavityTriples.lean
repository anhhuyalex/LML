/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative

/-!
# The triple sum of the derivative and the last three constraints

Talagrand, Section 5.3, (5.20)--(5.22). The constraint sum `∑_k ν_t(f pd(U_k))` in the derivative
of the smart path (Proposition 5.2.2) is a triple sum `c² ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁}` of the
triple terms `ε ε' w(S_{k₁}, S_{k₂}) w(S'_{k₁}, S'_{k₃})` (`smartPathFieldKernel_pairFieldPartial`).
The `M (M - 1)` terms with `k₂ = k₃` are bounded by `D²` each. When the law of the old rows is
exchangeable, a permutation of the constraints carrying `(k₁, k₂, k₃)` to a fixed triple of
distinct constraints leaves every expected replica average unchanged, so the `M (M - 1) (M - 2)`
remaining terms are all equal to the term `C` of the fixed triple, the book's `C_{1,2}` (5.21).

* `exists_perm_triple` (in `ReplicaPairAverageTriple`): any two triples of distinct constraints are
  related by a permutation;
* `integral_replicaPairAverage_pairTripleKernel_perm`: the exchangeability of the triple terms;
* `abs_sum_integral_replicaPairAverage_pairFieldPartial_sub_le`: (5.20) and the count of the
  distinct triples, for any coefficient `c`;
* `abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le`: (5.22), the book's
  `|A_{1,2} − α³ C_{1,2}| ≤ (K/N) ν_t(|f|)` at `c = 1/(N+1)`, with `K = 8 n² D² α²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

variable {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

/-- **Exchangeability of the triple terms.** For a field energy invariant under a permutation `π`
of the constraints and a law of the old rows invariant under `π`, the expected pair average of
the triple term of `(k₁, k₂, k₃)` equals that of `(π k₁, π k₂, π k₃)`. -/
theorem integral_replicaPairAverage_pairTripleKernel_perm {t : ℝ} {V : (Fin M → ℝ) → ℝ}
    (w : ℝ → ℝ → ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (π : Equiv.Perm (Fin M)) (hV : ∀ S, V (S ∘ π) = V S)
    (hP : Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    (f : (R → PerceptronSpin N) → ℝ) (k₁ k₂ k₃ : Fin M) :
    ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω k₁ k₂ k₃) ∂smartPathDisorder Pold v =
      ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω (π k₁) (π k₂) (π k₃)) ∂smartPathDisorder Pold v :=
  integral_replicaPairAverage_smartPathPerm π (measurePreserving_smartPathDisorderPerm v π hP)
    (measurePreserving_smartPathStatePerm π) (smartPathFieldEnergy_perm π hV t)
    (fun ω a b => pairTripleKernel_perm w t π ω k₁ k₂ k₃ a b) f

/-- **(5.20) and the count of the distinct triples.** For a two-body potential, any coefficient
`c`, exchangeable old rows and three distinct constraints `j₀, j₁, j₂`, the constraint sum of
the derivative differs from `c² M (M - 1) (M - 2)` times the expected pair average `C` of the
triple term of `(j₀, j₁, j₂)` by at most `c² M² · 2 n² D² ν_t(|f|)`. -/
theorem abs_sum_integral_replicaPairAverage_pairFieldPartial_sub_le {t : ℝ}
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    |∑ k, ∫ ω, replicaPairAverage
          ((smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω))
          (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
          (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂smartPathDisorder Pold v -
        c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * ∫ ω, replicaPairAverage
          ((smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω))
          (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
          (pairTripleKernel w t ω j₀ j₁ j₂) ∂smartPathDisorder Pold v| ≤
      c ^ 2 * (M : ℝ) ^ 2 * (2 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 *
        𝔼ᴿ⟨|f fun r => (σ r).1|⟩[ω, σ; R, pairFieldEnergy c u, t, smartPathDisorder Pold v]) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  exact abs_sum_integral_replicaPairAverage_sub_le_of_perm
    (measurable_smartPathFieldEnergy (hu.toField (M := M) c).measurable t)
    (measurable_spin_only f) (fun σ => hC _)
    (fun k₁ k₂ k₃ ω => pairTripleKernel w t ω k₁ k₂ k₃)
    (measurable_pairTripleKernel_joint hu.measurable_partial t)
    (fun k₁ k₂ k₃ ω => abs_pairTripleKernel_le hu.abs_partial_le t ω k₁ k₂ k₃)
    (fun π => integral_replicaPairAverage_pairTripleKernel_perm w v π
      (pairFieldEnergy_comp_perm c u π) (hP π) f)
    (fun k ω => smartPathFieldKernel (pairFieldPartial c w) t ω k) c
    (fun k ω => smartPathFieldKernel_pairFieldPartial c w t ω k) h₀₁ h₀₂ h₁₂

/-- **(5.22).** For a two-body potential, exchangeable old rows and three distinct constraints,
the derivative term `I = (1/N) ∑_k ν_t(f pd(U_k))` of the V-statistics smart path at the book's
`c = 1/N` (the repository's `1/(N + 1)`) differs from `α³ C`, `α = M/N` and `C` the expected
pair average of the triple term of `(j₀, j₁, j₂)` (the book's `C_{1,2}` (5.21)), by at most
`(K/N) ν_t(|f|)` with `K = 8 n² D² α²`. It is the abstract
`abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm` with the exchangeability
`integral_replicaPairAverage_pairTripleKernel_perm`. -/
theorem abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le {t : ℝ}
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    |1 / ((N : ℝ) + 1) * ∑ k, ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
            (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
          (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
          (smartPathFieldKernel (pairFieldPartial (1 / ((N : ℝ) + 1)) w) t ω k)
          ∂smartPathDisorder Pold v -
        ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
            (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
          (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
          (pairTripleKernel w t ω j₀ j₁ j₂) ∂smartPathDisorder Pold v| ≤
      8 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
        𝔼ᴿ⟨|f fun r => (σ r).1|⟩[ω, σ; R, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, t,
          smartPathDisorder Pold v] := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have h := abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm
    (measurable_smartPathFieldEnergy (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable t)
    (P := smartPathDisorder Pold v) (measurable_spin_only f) (fun σ => hC _)
    (fun k₁ k₂ k₃ ω => pairTripleKernel w t ω k₁ k₂ k₃)
    (measurable_pairTripleKernel_joint hu.measurable_partial t)
    (fun k₁ k₂ k₃ ω => abs_pairTripleKernel_le hu.abs_partial_le t ω k₁ k₂ k₃)
    (fun π => integral_replicaPairAverage_pairTripleKernel_perm w v π
      (pairFieldEnergy_comp_perm _ u π) (hP π) f)
    (fun k ω => smartPathFieldKernel (pairFieldPartial (1 / ((N : ℝ) + 1)) w) t ω k)
    (one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1))
    (fun k ω => smartPathFieldKernel_pairFieldPartial _ w t ω k) h₀₁ h₀₂ h₁₂
  rw [mul_one_div] at h
  exact h.trans_eq (by ring)

end SpinGlasses
