/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ExchangeableDisorder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy

/-!
# Pattern exchangeability in the perceptron

The perceptron energy `∑ b, u(b_b(σ)) + H(q, σ)` is symmetric in the independent standard Gaussian
patterns `x_b`. So expected Gibbs averages of observables of one pattern, or of two distinct
patterns, do not depend on which patterns. This turns the empirical covariance
`B_N(σ, σ') = N⁻¹ ∑ a, u'(b_a(σ)) u'(b_a(σ'))` of the paper into one or two fixed patterns, as in
the identification step of the proof of Proposition 6.2 of OpenAI's paper.

## Main declarations

* `SpinGlasses.integral_sum_pattern_eq_card_mul`: `𝔼⟨∑ a, Φ(τ, x_a)⟩ = M 𝔼⟨Φ(τ, x_{a₀})⟩`.
* `SpinGlasses.integral_sum_sum_pattern_eq`: the double sum, split into distinct and equal
  pattern pairs.

The general statements, for any energy invariant under permuting i.i.d. disorder coordinates, are
in `ForMathlib/Probability/Gibbs/ExchangeableDisorder.lean`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped Matrix

namespace SpinGlasses

variable {Ω R : Type*} [Fintype R] {N M : ℕ} {H : Ω → (Fin N → ℤˣ) → ℝ} {u : ℝ → ℝ}

/-- The perceptron energy is symmetric in the patterns. -/
private theorem patternEnergy_comp_perm (π : Equiv.Perm (Fin M)) (y : Fin M → Fin N → ℝ) (q : Ω)
    (σ : Fin N → ℤˣ) :
    ∑ b, u patternField[N, σ, y (π b)] + H q σ = ∑ b, u patternField[N, σ, y b] + H q σ := by
  rw [Equiv.sum_comp π fun b => u patternField[N, σ, y b]]

/-- **Pattern exchangeability, one pattern** (OpenAI, proof of Proposition 6.2). For the Gibbs
measure of `∑ b, u(b_b(σ)) + H(q, σ)` with independent standard Gaussian patterns and `q`
independent of them, the expected replica average of a sum over the patterns of a bounded
observable `Φ(τ, x_a)` is `M` times the term of any one pattern `a₀`. With
`Φ(τ, x) = D(R₁₂) u'(N^{-1/2} τ¹ · x) u'(N^{-1/2} τ² · x)` this is
`𝔼⟨D(R₁₂) B_N(σ¹, σ²)⟩ = (M / N) 𝔼⟨D(R₁₂) A_{a₀}⟩`. -/
theorem integral_sum_pattern_eq_card_mul [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hH : ∀ σ, Measurable fun q => H q σ)
    (hu : Continuous u) {Φ : (R → Fin N → ℤˣ) → (Fin N → ℝ) → ℝ} (hΦ : ∀ τ, Measurable (Φ τ))
    {K : ℝ} (hΦb : ∀ τ x, |Φ τ x| ≤ K) (a₀ : Fin M) :
    ∫ ω, ∫ τ, ∑ a, Φ τ (ω.1 a) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) =
      M * ∫ ω, ∫ τ, Φ τ (ω.1 a₀) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) := by
  rw [integral_integral_pi_count_tilted_finset_sum (μ := patternLaw[M, N].prod Q)
    (fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ) (fun σ => by fun_prop) _
    (fun a (ω : (Fin M → Fin N → ℝ) × Ω) τ => Φ τ (ω.1 a)) (fun a τ => by fun_prop) K
    fun a ω τ => hΦb _ _]
  have h := sum_integral_integral_pi_tilted_eq_card_smul (μ := Measure.count) (R := R)
    (ν := Measure.pi fun _ : Fin N => gaussianReal 0 1) (Q := Q)
    (E := fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
    (fun π y q σ => patternEnergy_comp_perm π y q σ) (fun z τ => Φ τ z.1) a₀
  simpa [nsmul_eq_mul] using h

/-- **Pattern exchangeability, two patterns** (OpenAI, proof of Proposition 6.2). In the setting
of `integral_sum_pattern_eq_card_mul`, a double sum over the patterns of a bounded observable
`Ψ(τ, x_a, x_b)` has expected replica average `M (M - 1)` times the term of two distinct patterns
`a₀ ≠ a₁` plus `M` times the diagonal term. With `Ψ(τ, x, y) = A(x) A(y)` this is
`𝔼⟨B_N(σ¹, σ²)²⟩ = M (M - 1) / N² 𝔼⟨A_{a₀} A_{a₁}⟩ + M / N² 𝔼⟨A_{a₀}²⟩`; the last term is
`O(N⁻¹)` because `A` is bounded. -/
theorem integral_sum_sum_pattern_eq [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hH : ∀ σ, Measurable fun q => H q σ) (hu : Continuous u)
    {Ψ : (R → Fin N → ℤˣ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hΨ : ∀ τ, Measurable (uncurry (Ψ τ))) {K : ℝ} (hΨb : ∀ τ x y, |Ψ τ x y| ≤ K)
    {a₀ a₁ : Fin M} (h01 : a₀ ≠ a₁) :
    ∫ ω, ∫ τ, ∑ a, ∑ b, Ψ τ (ω.1 a) (ω.1 b) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) =
      ((M * (M - 1) : ℕ) : ℝ) * ∫ ω, ∫ τ, Ψ τ (ω.1 a₀) (ω.1 a₁) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) +
      M * ∫ ω, ∫ τ, Ψ τ (ω.1 a₀) (ω.1 a₀) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) := by
  simp_rw [← Fintype.sum_prod_type']
  rw [integral_integral_pi_count_tilted_finset_sum (μ := patternLaw[M, N].prod Q)
    (fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ) (fun σ => by fun_prop) _
    (fun (p : Fin M × Fin M) (ω : (Fin M → Fin N → ℝ) × Ω) τ => Ψ τ (ω.1 p.1) (ω.1 p.2))
    (fun p τ => (hΨ τ).comp (f := fun ω : (Fin M → Fin N → ℝ) × Ω => (ω.1 p.1, ω.1 p.2))
      (by fun_prop)) K fun p ω τ => hΨb _ _ _,
    Fintype.sum_prod_type]
  have h := sum_sum_integral_integral_pi_tilted_eq (μ := Measure.count) (R := R)
    (ν := Measure.pi fun _ : Fin N => gaussianReal 0 1) (Q := Q)
    (E := fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
    (fun π y q σ => patternEnergy_comp_perm π y q σ) (fun z τ => Ψ τ z.1 z.2.1) h01
  simpa [nsmul_eq_mul] using h

end SpinGlasses
