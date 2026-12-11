/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinRecursion
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricInduction

/-!
# Theorem 6.6.4, conditional on the analogue of Proposition 6.4.6

For continuous spins, the Gibbs densities `Y_i` of the spins of an `N`-site system of rate
`γ ≤ γ₀` are close to i.i.d. samples of the fixed point `μ_γ` of Theorem 6.6.1 in the `ℓ¹(L¹(η))`
transport cost: `continuousSpinCost γ N k ≤ 2^{1-n} k + k³ A(n) / N` for every `n`, through the
induction `cost_le_of_poisson_recursion` (which does not involve the spins) and the recursion of
`ContinuousSpinRecursion`. The estimate of the law of `w` (the analogue of Proposition 6.4.6, which
needs the mark law to be invariant under permutations of the slots of `θ`) is a named hypothesis.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 6.6.4.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

/-- **Theorem 6.6.4 (6.152), conditional on the continuous-spin analogue `h646` of Proposition
6.4.6.** Under (6.62) (here `16 γ₀ p E S e^{4S} ≤ 1`), for `A(0) = A₀` large and
`A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)`, `B = 4 E S e^{2S}`: for the Gibbs densities `Y_i ∈ 𝒟`
of the spins of every `N`-site system of rate `γ ≤ γ₀` and every set of `k` sites (through the
supremum `continuousSpinCost`), the transport cost for the `ℓ¹(L¹(η))` cost between the law of
`(Y_i)_{i ∈ A}` and `μ_γ^{⊗ A}` is at most `2^{1-n} k + k³ A(n) / N`, `μ_γ` the fixed point of
Theorem 6.6.1. The hypothesis `h646` is the estimate of the law of `w` (the cavity densities after
moving the removed site into the last slot) by `T_γ(μ_-)^{⊗ A}`, up to
`4 k² q γ / N + 2 k P(Ω)`: it needs the mark law to be invariant under permutations of the
arguments of `θ` (Remark `rem:sg-tal:continuous-errata`) and is not proved here. -/
theorem exists_continuousSpinCost_le (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μs],
        μs {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 →
        transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) →
      ∀ A₀ : ℝ, 4 * (q + 1) ≤ A₀ →
      2 * K * (∫ t, Real.exp (2 * Sθ t) ∂ν) * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ →
      ∀ A : ℕ → ℝ, A 0 = A₀ →
      (∀ n, A (n + 1) = A₀ + 40 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * A n) →
      ∀ (n N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        continuousSpinCost η θ ν γ N k ≤ 2 * (1 / 2) ^ n * k + k ^ 3 * A n / N := by
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_recursion.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ _ _ h610 h646 A₀ hA₀ hA₀' A hA0 hA n N k γ hγ hN
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp
      (measurable_const.mul hSm))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hE2 : ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν :=
    integral_mono hint2 hU fun t => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  refine cost_le_of_poisson_recursion (p := q + 1) (by omega) (γ₀ := γ₀)
    (B := 4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) (A₀ := A₀) (by positivity) ?_
    (by push_cast; exact hA₀) hA0 hA
    (c := continuousSpinCost η θ ν) (fun γ N k => continuousSpinCost_nonneg γ N k)
    (fun γ N k => continuousSpinCost_le hθm hθ γ N k) ?_ n N k γ hγ hN
  · have h610' : 16 * (γ₀ : ℝ) * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    push_cast
    have hγ₀ : (0 : ℝ) ≤ γ₀ := γ₀.2
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 16 * γ₀ * ((q : ℝ) + 1))]
  · intro γ hγ N k hNk
    exact hK hθm hSm hθ ν hU η h610 h646 A₀ hA₀ hA₀' γ hγ N k hNk


/-- A cost strictly below a bound gives a coupling below the bound. -/
theorem exists_coupling_of_continuousSpinCost_lt {α : Type*} [MeasurableSpace α] {q : ℕ}
    {T : Type*} [MeasurableSpace T] {η : Measure α} [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {θ : T → (Fin (q + 1) → α) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ν : Measure T} [IsProbabilityMeasure ν] {γ : ℝ≥0} {N k : ℕ} {b : ℝ}
    (hb : continuousSpinCost η θ ν γ N k < b) {ι : Type} [Fintype ι] [LinearOrder ι]
    (hN : Fintype.card ι = N) {lam : ℝ≥0} (hlam : (lam : ℝ) * (N - 1).choose q = γ)
    {A : Finset ι} (hA : A.card ≤ k) {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1)
    (hfix : continuousSpinOperator η θ ν γ μ = μ) :
    ∃ π : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
      π.fst = siteDensityLaw η θ ν lam ι ∧ π.snd = Measure.pi (fun _ : ι => μ) ∧
      ∫⁻ p, ∑ i ∈ A, edist (p.1 i) (p.2 i) ∂π ≤ ENNReal.ofReal b := by
  have h1 := toReal_transportCost_le_continuousSpinCost hθm hθ hN hlam hA hμ hfix
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (transportCost_siteDensityLaw_le (η := η) hθm hθ ν lam ι A μ hμ)
  have hlt : transportCost (fun x y : ι → Lp ℝ 1 η => ∑ i ∈ A, edist (x i) (y i))
      (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ) < ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (continuousSpinCost_nonneg γ N k) hb)).2
      (lt_of_le_of_lt h1 hb)
  simp only [transportCost, iInf_lt_iff] at hlt
  obtain ⟨π, ⟨h₁, h₂⟩, hπ⟩ := hlt
  exact ⟨π, h₁, h₂, hπ.le⟩

/-- **Theorem 6.6.8 (6.165), conditional on the analogue `h646` of Proposition 6.4.6.** Under the
hypotheses of `exists_continuousSpinCost_le`, for every set `A` of at most `k` sites of an `N`-site
system of rate `γ ≤ γ₀` and every `ε > 0` there are random densities `(X_i)_{i ∈ A}` that are i.i.d.
of law `μ_γ`, defined on a common probability space with the Gibbs densities `(Y_i)_{i ∈ A}`
(a coupling `π` of the law of `Y` and `μ_γ^{⊗ ι}`), with
`E ∑_{i ∈ A} ‖Y_i - X_i‖₁ ≤ 2^{1-n} k + k³ A(n) / N + ε`. The slack `ε` replaces the attainment
of the infimum in the transport cost. -/
theorem exists_coupling_siteDensities_le (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type w₁} [MeasurableSpace α] {T : Type w₂} [MeasurableSpace T]
      {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        [MeasurableSpace.CountablyGenerated α],
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      (∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι) (lam γ : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → γ ≤ γ₀ →
        A.card < Fintype.card ι → q + 1 < Fintype.card ι → ∀ (d : ℕ × (ℕ → T))
        {μs : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μs],
        μs {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 →
        transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesDensity (q + 1) θ η A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => continuousSpinOperator η θ ν γ μs) ≤
        ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ / Fintype.card ι) +
          2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) →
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
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_le.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ _ _ h610 h646 A₀ hA₀ hA₀' A hA0 hA n N k γ hγ hN
    ι _ _ hι lam hlam A' hA' μ _ hμ hfix ε hε
  have hcost := hK hθm hSm hθ ν hU η h610 h646 A₀ hA₀ hA₀' A hA0 hA n N k γ hγ hN
  exact exists_coupling_of_continuousSpinCost_lt hθm hθ (by linarith) hι hlam hA' hμ hfix

end SpinGlasses
