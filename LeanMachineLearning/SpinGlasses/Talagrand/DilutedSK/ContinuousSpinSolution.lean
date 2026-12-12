/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinTheorem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousUnaryClauses

/-!
# Theorems 6.6.4 and 6.6.8: the continuous-spin solution of the diluted model

Combining the conditional bounds `exists_continuousSpinCost_le` and
`exists_coupling_siteDensities_le`, whose hypothesis `h646` is the estimate of the continuous
Proposition 6.4.6, with its proof `transportCost_removedSitesDensity_le_cavityOperator`, the
`ℓ¹(L¹(η))` transport cost between the law of the Gibbs densities of any `k` sites of an
`N`-site system of rate `γ ≤ γ₀` and `μ_γ^{⊗k}`, `μ_γ` a fixed point of `T_γ` on the densities,
is at most `2^{1-n} k + k³ A(n) / N`.

The only hypothesis added to those of the conditional theorems is `hperm`: the law of the clause
parameters `ν` is invariant under the permutations of the slots of `θ`, in the form that every
slot permutation `ψ` is realised by a measurable `ν`-preserving map `e` of the parameter space with
`θ (e t) s = θ t (s ∘ ψ)`. This is the only place where the symmetry of the clause law is used
(Talagrand's "by symmetry" in the proof of Proposition 6.4.6). For a finite spin space it follows
from the form `ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ` of the Ising case on the parameter space
of functions `θ t`.

## Main declarations

* `SpinGlasses.exists_continuousSpinCost_le_of_slot_invariant` (Theorem 6.6.4),
* `SpinGlasses.exists_coupling_siteDensities_le_of_slot_invariant` (Theorem 6.6.8).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorems 6.6.4 and 6.6.8.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe w₁ w₂

/-- **Theorem 6.6.4 (6.152).** Under (6.62) (here `16 γ₀ p E S e^{4S} ≤ 1`) and a law of the clause
parameters that is invariant under permutations of the slots of `θ` (`hperm`), for `A(0) = A₀`
large and `A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)`, `B = 4 E S e^{2S}`: for the Gibbs densities
`Y_i ∈ 𝒟` of the spins of every `N`-site system of rate `γ ≤ γ₀` and every set of `k` sites
(through the supremum `continuousSpinCost`), the transport cost for the `ℓ¹(L¹(η))` cost between
the law of `(Y_i)_{i ∈ A}` and `μ_γ^{⊗ A}` is at most `2^{1-n} k + k³ A(n) / N`, `μ_γ` the fixed
point of Theorem 6.6.1. For `q = 0` (unary clauses, `p = 1`) the cost vanishes
(`continuousSpinCost_unary`) and the bound holds because its right-hand side is nonnegative. -/
theorem exists_continuousSpinCost_le_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
        ∀ t s, θ (e t) s = θ t (s ∘ ψ)) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        continuousSpinCost η θ ν γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, le_rfl, ?_⟩
    intro α _ T _ θ hθm Sθ hSm hθ ν _ _ hU η _ _ _ _ _ _ _ _ A₀ hA₀ _ A hA0 hAsucc n N k γ _ _
    rw [continuousSpinCost_unary η hθm hθ ν]
    have := nonempty_of_isProbabilityMeasure η
    have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary α)
    have hI : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
      integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
    have hγ : (0 : ℝ) ≤ γ₀ := γ₀.2
    have hA₀0 : 0 ≤ A₀ := by norm_num at hA₀; linarith
    have hn := hA₀0.trans (le_of_succ_eq_add_mul (by positivity) hA₀0 hA0 hAsucc n)
    positivity
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_le.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hperm hU η _ _ _ _ _ _ _ h610
  exact hK hθm hSm hθ ν hU η h610
    (fun {ι} _ _ A lam γ hγ _ hA hq' d {μs} _ hμ =>
      transportCost_removedSitesDensity_le_cavityOperator η hθm hθ ν hperm A lam γ hγ hA hq' d
        μs hμ)

/-- **Theorem 6.6.8 (6.165).** Under the hypotheses of
`exists_continuousSpinCost_le_of_slot_invariant`, for every set `A` of at most `k` sites of an
`N`-site system of rate `γ ≤ γ₀` and every `ε > 0` there are random densities `(X_i)_{i ∈ A}`
that are i.i.d. of law `μ_γ`, defined on a common probability space with the Gibbs densities
`(Y_i)_{i ∈ A}` (a coupling `π` of the law of `Y` and `μ_γ^{⊗ ι}`), with
`E ∑_{i ∈ A} ‖Y_i - X_i‖₁ ≤ 2^{1-n} k + k³ A(n) / N + ε`. The slack `ε` replaces the attainment
of the infimum in the transport cost. For `q = 0` the diagonal coupling has cost zero
(`exists_coupling_siteDensities_unary`). -/
theorem exists_coupling_siteDensities_le_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
        ∀ t s, θ (e t) s = θ t (s ∘ ψ)) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = N → ∀ lam : ℝ≥0,
      (lam : ℝ) * (N - 1).choose q = γ → ∀ s : Finset ι, s.card ≤ k →
      ∀ {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ],
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 → continuousSpinOperator η θ ν γ μ = μ →
      ∀ ε : ℝ, 0 < ε →
        ∃ π : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          π.fst = siteDensityLaw η θ ν lam ι ∧ π.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂π ≤
            ENNReal.ofReal (2 * (1 / 2) ^ n * k + k ^ 3 * A n / N + ε) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, le_rfl, ?_⟩
    intro α _ T _ θ hθm Sθ hSm hθ ν _ _ hU η _ _ _ _ _ _ _ _ A₀ hA₀ _ A hA0 hAsucc n N k γ _ _ ι _ _
      _ lam hlam s _ μ _ _ hfix ε hε
    have hl : lam = γ := by
      rw [Nat.choose_zero_right, Nat.cast_one, mul_one] at hlam
      exact_mod_cast hlam
    subst hl
    obtain ⟨π, h1, h2, h3⟩ := exists_coupling_siteDensities_unary η hθm hθ ν s hfix
    refine ⟨π, h1, h2, h3.le.trans (zero_le)⟩
  obtain ⟨K, hK0, hK⟩ := exists_coupling_siteDensities_le.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hperm hU η _ _ _ _ _ _ _ h610
  exact hK hθm hSm hθ ν hU η h610
    (fun {ι} _ _ A lam γ hγ _ hA hq' d {μs} _ hμ =>
      transportCost_removedSitesDensity_le_cavityOperator η hθm hθ ν hperm A lam γ hγ hA hq' d
        μs hμ)

end SpinGlasses
