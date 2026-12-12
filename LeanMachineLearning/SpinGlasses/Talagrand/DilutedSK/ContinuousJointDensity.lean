/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricInduction

/-!
# Quantitative couplings for the continuous-spin diluted model

Talagrand's (6.151) makes the cavity recursion contractive uniformly in the clause rate.
The factor from the initial bound is proportional to the exponential moment of the marks.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v

/-- **Theorem 6.6.8 (6.165).** Under (6.151) and slot-law invariance, the vector of
one-site densities can be coupled with independent fixed-point densities with expected
sum of distances at most `K k³ E exp(2S) / N`. The constant is uniform in the rate and
the mark and reference laws. -/
theorem exists_coupling_siteDensities_le_div (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [TopologicalSpace α]
      [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
      [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      (∀ t, Continuous (θ t)) → Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
        [∀ (L : Type) [Fintype L],
          TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : L => η))]
        {ι : Type} [Fintype ι] [LinearOrder ι], q + 1 ≤ Fintype.card ι →
      ∀ {γ : ℝ≥0}, γ ≤ γ₀ → ∀ lam : ℝ≥0,
      (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ coupling : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          coupling.fst = siteDensityLaw η θ ν lam ι ∧ coupling.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂coupling ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨C, hC0, hC⟩ := exists_continuousSpinCost_le_of_law.{u, v} q γ₀
  let p : ℝ := (q + 1 : ℕ)
  let g : ℝ := γ₀
  let L : ℝ := 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) + 4 * q * g + 2 * p * g
  let K₀ : ℝ := 4 * p + 2 * C * (g + g ^ 2) + L
  have hL : 0 ≤ L := by dsimp [L, p, g]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀, p, g]; positivity
  refine ⟨2 * K₀ + 1, by positivity, ?_⟩
  intro α _ _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ _ _ _ ι _ _ hN
    γ hγ lam hlam s
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU
  let E₂ : ℝ := ∫ t, exp (2 * Sθ t) ∂ν
  have hE₂ : 1 ≤ E₂ := one_le_integral_exp_mul (by norm_num) hS0
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable hS0 2 hU2)
  have hp : 1 ≤ p := by dsimp [p]; exact_mod_cast (Nat.succ_pos q)
  have hp3 : p ≤ p ^ 3 := by
    calc p = p * 1 ^ 2 := by ring
      _ ≤ p * p ^ 2 := by gcongr
      _ = p ^ 3 := by ring
  have hg : 0 ≤ g := γ₀.2
  have hγr : (γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hcoef : 16 * g * p ≤ 320 * p ^ 3 * (g + g ^ 3) := by
    calc 16 * g * p = 16 * p * g := by ring
      _ ≤ 320 * p ^ 3 * g := by gcongr <;> norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hg 3)) (by positivity)
  have h610 : 16 * g * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 :=
    mul_integral_mul_exp_mul_le_of_le hS0 le_rfl hU (by positivity) hcoef h151
  have h652 : 4 * γ * p * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ 1 := by
    refine mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num) hU (by positivity) ?_ h610
    gcongr <;> norm_num
  obtain ⟨μ, hμ, -⟩ := existsUnique_continuousSpinOperator_fixedPoint (η := η) hθm hθ hSm
    ν γ hU2 (by simpa [p] using h652)
  have : IsProbabilityMeasure μ := hμ.1.1
  refine ⟨μ, hμ.1, hμ.2, ?_⟩
  let N := Fintype.card ι
  let k := s.card
  by_cases hs : s = ∅
  · letI := isProbabilityMeasure_siteDensityLaw (η := η) hθm (fun t x => le_of_abs_le (hθ t x)) ν lam ι
    refine ⟨(siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ),
      Measure.fst_prod, Measure.snd_prod, ?_⟩
    simp [hs]
  have hk : 0 < k := card_pos.2 (nonempty_iff_ne_empty.2 hs)
  have hN0 : 0 < N := by omega
  let A₀ := K₀ * E₂
  let c : ℝ := 40 * p ^ 3 * (g + g ^ 3) * (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν)
  have hc0 : 0 ≤ c := by
    have hI : 0 ≤ ∫ t, Sθ t * exp (2 * Sθ t) ∂ν :=
      integral_nonneg_of_ae (hS0.mono fun t ht => mul_nonneg ht (exp_pos _).le)
    dsimp [c]
    positivity
  have hc : c ≤ 1 / 2 := by
    have h := mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num : (2 : ℝ) ≤ 4) hU
      (show 0 ≤ 320 * p ^ 3 * (g + g ^ 3) by positivity) le_rfl h151
    dsimp [c]
    linarith
  let A (n : ℕ) : ℝ := Nat.rec A₀ (fun _ a => A₀ + c * a) n
  have hA : ∀ n, A (n + 1) = A₀ + c * A n := fun _ => rfl
  have hA₀ : 4 * p ≤ A₀ := by
    have hcoef' : 0 ≤ 2 * C * (g + g ^ 2) := by positivity
    have h := mul_le_mul_of_nonneg_left hE₂ hK₀
    dsimp [A₀, K₀] at h ⊢
    nlinarith
  have hA₀' : 2 * C * E₂ * (g + g ^ 2) + L ≤ A₀ := by
    have h := mul_le_mul_of_nonneg_left hE₂ (add_nonneg (by positivity : 0 ≤ 4 * p) hL)
    dsimp [A₀, K₀]
    nlinarith
  have h2 := le_two_mul_of_succ_eq_add_mul
    (le_trans (by positivity : 0 ≤ 4 * p) hA₀) hc0 hc rfl hA
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * k + k ^ 3 * (2 * A₀) / N)
      atTop (𝓝 (k ^ 3 * (2 * A₀) / N)) := by
    simpa using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2).mul_const (k : ℝ)).add_const (k ^ 3 * (2 * A₀) / N)
  have hc' := ge_of_tendsto' hlim fun n => by
    refine (hC hθc hθm hSm hθ ν hperm hU η h610 A₀ (by simpa [p] using hA₀)
      ?_ A rfl hA n N k γ hγ hN).trans ?_
    · convert hA₀' using 1
      dsimp [L, g, p, E₂]
      push_cast
      ring
    · gcongr
      exact h2 n
  have hstrict : continuousSpinCost η θ ν γ N k <
      (2 * K₀ + 1) * k ^ 3 / N * E₂ := by
    refine hc'.trans_lt ?_
    calc _ = 2 * K₀ * k ^ 3 / N * E₂ := by dsimp [A₀]; ring
      _ < _ := by gcongr <;> (first | positivity | linarith)
  exact exists_coupling_of_continuousSpinCost_lt hθm hθ hstrict rfl hlam le_rfl hμ.1.2 hμ.2

end SpinGlasses
