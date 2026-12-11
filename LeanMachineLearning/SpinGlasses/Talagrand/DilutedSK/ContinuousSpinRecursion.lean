/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousCavityStep
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricRecursion

/-!
# The recursion (6.97) for the cost of Theorem 6.6.4

The cavity step of `ContinuousCavityStep` assembled with the rare event bound (6.79), the number of
terms (a Poisson count) and the elementary arithmetic of `ReplicaSymmetricRecursion` (shared, the
arithmetic does not involve the spins) gives the recursion hypothesis of
`cost_le_of_poisson_recursion` for `continuousSpinCost`, conditional on the estimate `h646` of the
law of `w` by `T_γ(μ_-)^{⊗ A}` (the analogue of Proposition 6.4.6).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.97)-(6.103), Section 6.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe u w₁ w₂

/-- **One cavity step in real form, for continuous spins.** For a system of `N ≥ 2 (q + 1) k²`
sites and a set `A` of `k ≥ 1` sites, the cost is at most `k³ A₀ / N + B E D(N - k, q r)` with `r`
a Poisson count of mean `k γ` (the estimate (6.97)), where `D` bounds the cost of every set of
sites of the smaller systems, given the estimate `h646` (the analogue of Proposition 6.4.6) on the
law of the densities `w`. -/
theorem exists_toReal_transportCost_le_continuous (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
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
      ∀ Dm : ℕ → ℝ, (∀ n, 0 ≤ Dm n) → (∀ n, Dm n ≤ 2 * n) → Monotone Dm →
      ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → 1 ≤ k →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι], Fintype.card ι = N → ∀ lam γ : ℝ≥0,
      (lam : ℝ) * (N - 1).choose q = γ → γ ≤ γ₀ →
      (∀ γ' : ℝ≥0, γ' ≤ γ₀ → ∀ n, continuousSpinCost η θ ν γ' (N - k) n ≤ Dm n) →
      ∀ A : Finset ι, A.card = k → ∀ {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ],
      μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 → continuousSpinOperator η θ ν γ μ = μ →
      (transportCost (fun x y : ι → Lp ℝ 1 η => ∑ i ∈ A, edist (x i) (y i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) *
        ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_siteDensityLaw_le_chain.{w₁, w₂} q hq (γ₀ : ℝ)
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ _ _ h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono
    N k
    hNk hk1 ι _ _ hN lam γ hlam hγ hDmc A hAk μ _ hμ hfix
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  set E : ℝ := ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν with hE
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk1
  have hkk : k < N := by
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have h2 : 4 * k ^ 2 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpN : q + 1 < N := by
    have h2 : 2 * (q + 1) * 1 ≤ 2 * (q + 1) * k ^ 2 := Nat.mul_le_mul_left _ hk2
    omega
  have hkN : k ≤ N := hkk.le
  have hAcard : A.card < Fintype.card ι := by rw [hAk, hN]; exact hkk
  have hpcard : q + 1 < Fintype.card ι := by rw [hN]; exact hpN
  have hcard : Fintype.card {j // j ∉ A} = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hAk, hN]
  -- the smaller system
  set γs : ℝ≥0 := lam * (((N - k - 1).choose q : ℕ) : ℝ≥0) with hγs
  have hγs' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose q = γs := by
    rw [hcard, hγs]; push_cast; rfl
  have hγsγ : γs ≤ γ := by
    rw [← NNReal.coe_le_coe, ← hγs', ← hlam, hcard]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (by omega)) lam.2
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp
      (measurable_const.mul hSm))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE2 : E ≤ ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν :=
    integral_mono hint2 hU fun t => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have h652 : 4 * γs * (q + 1) * E ≤ 1 := by
    have h610' : 16 * (γ₀ : ℝ) * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    have h1 : (γs : ℝ) ≤ γ₀ := (NNReal.coe_le_coe.2 hγsγ).trans hγ
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    have := mul_le_mul h1 hE2 hE0 (by exact_mod_cast γ₀.2 : (0 : ℝ) ≤ γ₀)
    nlinarith [mul_nonneg hq1 (γs.2)]
  obtain ⟨μs, ⟨⟨hμsp, hμs⟩, hfixs⟩, -⟩ :=
    existsUnique_continuousSpinOperator_fixedPoint (η := η) hθm hθ hSm ν γs hint2 h652
  have hD : ∀ s : Finset {j // j ∉ A},
      transportCost (fun x y : {j // j ∉ A} → Lp ℝ 1 η => ∑ i ∈ s, edist (x i) (y i))
        (siteDensityLaw η θ ν lam {j // j ∉ A}) (Measure.pi fun _ => μs) ≤
        ENNReal.ofReal (Dm s.card) := by
    intro s
    have hrate : (lam : ℝ) * ((N - k : ℕ) - 1).choose q = γs := by
      rw [hγs]; push_cast; rfl
    have h1 := toReal_transportCost_le_continuousSpinCost (η := η) (ι := {j // j ∉ A}) hθm hθ
      hcard hrate
      (le_refl s.card) hμs hfixs
    have h2 : continuousSpinCost η θ ν γs (N - k) s.card ≤ Dm s.card :=
      hDmc γs (hγsγ.trans hγ) _
    have hfin := ne_top_of_le_ne_top (by finiteness)
      (transportCost_siteDensityLaw_le (η := η) hθm hθ ν lam {j // j ∉ A} s μs hμs)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  let _ : MeasurableSpace (Finset {j // j ∉ A}) := ⊤
  have : MeasurableSingletonClass (Finset {j // j ∉ A}) := ⟨fun _ => trivial⟩
  have hchain := hK hθm hSm hθ ν hU η h610 A hAcard hpcard lam γ γs (hN ▸ hlam) hγ hγs'
    (0, fun _ => t₀) hμ hμs hfix hfixs hD (X := ENNReal.ofReal (4 * (A.card : ℝ) ^ 2 * q * γ /
      Fintype.card ι) + 2 * A.card * Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
          (removedSitesBad (q + 1) A))
    (h646 A lam γ (hN ▸ hlam) hγ hAcard hpcard (0, fun _ => t₀) hμs)
  -- the Poisson integral
  have hmeanle := sum_rate_meeting_clauses_le q A lam γ hN hAk hlam
  have hIntBound := lintegral_ofReal_blocks_le q A lam ((k : ℝ≥0) * γ) ν hDm0 hDm2 hDmmono hmeanle
  -- the rare event
  set Pf := Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad (q + 1) A)
    with hPf
  have hPfin : Pf ≠ ⊤ := measure_ne_top _ _
  set P : ℝ := Pf.toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hPeq : Pf = ENNReal.ofReal P := (ENNReal.ofReal_toReal hPfin).symm
  have hPb := rareEvent_toReal_le q hq A lam γ ν hN hAk hlam hpN
  -- assembling the bound
  have hcardL : Fintype.card {j // ¬ j ∉ A} = k := by
    rw [← hAk]; simp [Fintype.card_subtype]
  set Ee2 : ℝ := ∫ t, Real.exp (2 * Sθ t) ∂ν with hEe2
  have hEe20 : 0 ≤ Ee2 := integral_nonneg fun t => (Real.exp_pos _).le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNreal : 2 * ((q : ℝ) + 1) * (k : ℝ) ^ 2 ≤ N := by exact_mod_cast hNk
  have hγ0 : (0 : ℝ) ≤ γ := γ.2
  have hArith := cavity_step_arithmetic (k : ℝ) (N : ℝ) (q : ℝ) γ γ₀ K Ee2 P hk1' hq1 hNreal
    hγ0 hγ hK0 hEe20 hPb
  have hI0 : 0 ≤ ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) :=
    integral_nonneg fun r => hDm0 _
  set Iint := ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) with hIint
  rw [hPeq, hN, hAk, hcardL] at hchain
  have hqq : (((q + 1 : ℕ) : ℝ) - 1) = q := by push_cast; ring
  simp only [hqq] at hchain
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNk0 : (0 : ℝ) ≤ (N : ℝ) - k := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hkN
    linarith
  have hN10 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hfinal : transportCost (fun x y : ι → Lp ℝ 1 η => ∑ i ∈ A, edist (x i) (y i))
      (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ) ≤
      ENNReal.ofReal ((k : ℝ) ^ 3 * A₀ / N + 4 * E * Iint) := by
    refine cost_le_ofReal_of_chain (E' := E) (Iint := Iint) (P := P) hchain hIntBound rfl
      (by positivity) (by positivity) (by positivity) hE0 hI0 hP0 ?_
    have h4 : 2 * E * Iint ≤ 4 * E * Iint := by nlinarith [mul_nonneg hE0 hI0]
    have hA0 : (k : ℝ) ^ 3 * (2 * K * Ee2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
        12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
        2 * (q + 1) * (γ₀ : ℝ)) / N ≤ (k : ℝ) ^ 3 * A₀ / N := by
      gcongr
    nlinarith [hArith, h4, hA0]
  have hRHS0 : 0 ≤ (k : ℝ) ^ 3 * A₀ / N + 4 * E * Iint := by
    have : (0 : ℝ) ≤ A₀ := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    positivity
  exact ENNReal.toReal_le_of_le_ofReal hRHS0 hfinal

/-- **The recursion hypothesis (6.97) of `cost_le_of_poisson_recursion`**, for the cost
`continuousSpinCost`, conditional on the estimate `h646` (the analogue of Proposition 6.4.6). -/
theorem exists_continuousSpinCost_recursion (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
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
      ∀ γ ≤ γ₀, ∀ N k : ℕ, 2 * (q + 1) * k ^ 2 ≤ N → ∃ m : ℝ≥0, (m : ℝ) ≤ 2 * k * γ₀ ∧
        continuousSpinCost η θ ν γ N k ≤ k ^ 3 * A₀ / N +
          4 * (∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) * ∫ r : ℕ,
            (⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, continuousSpinCost η θ ν γ' (N - k) (r * (q + 1 - 1)))
              ∂poissonMeasure m := by
  obtain ⟨K, hK0, hK⟩ := exists_toReal_transportCost_le_continuous.{w₁, w₂} q hq γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ T _ θ hθm Sθ hSm hθ ν _ hU η _ _ _ _ _ _ _ h610 h646 A₀ hA₀ hA₀' γ hγ N k hNk
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  set E : ℝ := ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν with hE
  have hE0 : 0 ≤ E := integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  set c : ℝ≥0 → ℕ → ℕ → ℝ := continuousSpinCost η θ ν with hc
  have hc0 : ∀ γ N k, 0 ≤ c γ N k := fun γ N k => continuousSpinCost_nonneg γ N k
  have hc2 : ∀ γ N k, c γ N k ≤ 2 * k := fun γ N k => continuousSpinCost_le hθm hθ γ N k
  have : Nonempty {γ' : ℝ≥0 // γ' ≤ γ₀} := ⟨⟨0, zero_le⟩⟩
  set Dm : ℕ → ℝ := fun n => ⨆ γ' : {γ' : ℝ≥0 // γ' ≤ γ₀}, c γ' (N - k) n with hDm
  have hbdd : ∀ n, BddAbove (Set.range fun γ' : {γ' : ℝ≥0 // γ' ≤ γ₀} => c γ' (N - k) n) :=
    fun n => ⟨2 * n, by rintro _ ⟨γ', rfl⟩; exact hc2 _ _ _⟩
  have hDm0 : ∀ n, 0 ≤ Dm n := fun n => Real.iSup_nonneg fun γ' => hc0 _ _ _
  have hDm2 : ∀ n, Dm n ≤ 2 * n := fun n => ciSup_le fun γ' => hc2 _ _ _
  have hDmmono : Monotone Dm := fun n n' h => ciSup_mono (hbdd n') fun γ' =>
    continuousSpinCost_mono hθm hθ γ' (N - k) h
  have hDmc : ∀ γ' : ℝ≥0, γ' ≤ γ₀ → ∀ n, continuousSpinCost η θ ν γ' (N - k) n ≤ Dm n :=
    fun γ' h n => le_ciSup (hbdd n) (⟨γ', h⟩ : {γ' : ℝ≥0 // γ' ≤ γ₀})
  refine ⟨(k : ℝ≥0) * γ, ?_, ?_⟩
  · push_cast
    have h1 : (γ : ℝ) ≤ γ₀ := hγ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_left h1 hk0
    have h2 : (0 : ℝ) ≤ γ₀ := γ₀.2
    nlinarith [mul_nonneg hk0 h2]
  have hInt0 : 0 ≤ ∫ r : ℕ, Dm (r * (q + 1 - 1)) ∂poissonMeasure ((k : ℝ≥0) * γ) :=
    integral_nonneg fun r => hDm0 _
  have hRHS0 : 0 ≤ (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
      ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    have : (0 : ℝ) ≤ A₀ := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    positivity
  refine Real.sSup_le ?_ hRHS0
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  have hkN : k ≤ N := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · calc k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
        _ ≤ 2 * (q + 1) * k ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ N := hNk
  have hmain : ∀ A : Finset ι, A.card = k →
      (transportCost (fun x y : ι → Lp ℝ 1 η => ∑ i ∈ A, edist (x i) (y i))
        (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ)).toReal ≤
      (k : ℝ) ^ 3 * A₀ / N + 4 * E * ∫ r : ℕ, Dm (r * (q + 1 - 1))
        ∂poissonMeasure ((k : ℝ≥0) * γ) := by
    intro A hAk
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · have h := transportCost_siteDensityLaw_le (η := η) hθm hθ ν lam ι A μ hμ
      rw [hAk, hk0] at h
      have h0 : transportCost (fun x y : ι → Lp ℝ 1 η => ∑ i ∈ A, edist (x i) (y i))
          (siteDensityLaw η θ ν lam ι) (Measure.pi fun _ : ι => μ) = 0 := by
        simpa using h
      rw [h0]
      simpa using hRHS0
    exact hK hθm hSm hθ ν hU η h610 h646 A₀ hA₀ hA₀' Dm hDm0 hDm2 hDmmono N k hNk hk1 hN lam γ
      hlam hγ hDmc A hAk hμ hfix
  obtain ⟨A', hAA', hA'k⟩ := Finset.exists_superset_card_eq hA (hN ▸ hkN : k ≤ Fintype.card ι)
  refine le_trans ?_ (hmain A' hA'k)
  have hfin := ne_top_of_le_ne_top (by finiteness)
    (transportCost_siteDensityLaw_le (η := η) hθm hθ ν lam ι A' μ hμ)
  exact ENNReal.toReal_mono hfin (transportCost_mono (fun x y =>
    Finset.sum_le_sum_of_subset hAA') _ _)


end SpinGlasses
