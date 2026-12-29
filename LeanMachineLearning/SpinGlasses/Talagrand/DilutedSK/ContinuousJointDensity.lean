/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityOfReal
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityMarginals
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PoissonCostRecursion
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSiteDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.CountablyGeneratedPi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiRestrictSubtype
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdateL1Contraction
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityProduct
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinCostBound
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinSolution
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.UnaryClauses
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Quantitative couplings for the continuous-spin diluted model

Talagrand's (6.151) makes the cavity recursion contractive uniformly in the clause rate.
The factor from the initial bound is proportional to the exponential moment of the marks.

## Main declarations

* `SpinGlasses.exists_continuousSpinCost_lt_of_slot_invariant`: the bound (6.165) for the cost.
* `SpinGlasses.exists_coupling_siteDensities_le_div`: Theorem 6.6.8 in the form (6.165).
* `SpinGlasses.dilutedJointDensity`: the joint Gibbs density `Y_{N,k}` of a set of spins, and
  `SpinGlasses.map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity`, which identifies it
  as the density of their Gibbs law.
* `SpinGlasses.exists_integral_abs_dilutedJointDensity_sub_prod_marginals_le_div`: the mean distance
  of the joint density to the product of its marginals.
* `SpinGlasses.exists_coupling_dilutedJointDensity_le_div`: Theorem 6.6.4 (6.152).
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w

/-- The coefficient of (6.151) dominates that of (6.62): `16 γ₀ p ≤ 320 p³ (γ₀ + γ₀³)`. -/
theorem sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three (q : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    16 * g * ((q + 1 : ℕ) : ℝ) ≤ 320 * ((q + 1 : ℕ) : ℝ) ^ 3 * (g + g ^ 3) := by
  have hp : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.succ_pos q
  calc 16 * g * ((q + 1 : ℕ) : ℝ) = 16 * ((q + 1 : ℕ) : ℝ) * 1 ^ 2 * g := by ring
    _ ≤ 320 * ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 * g := by gcongr; norm_num
    _ ≤ _ := by
      rw [show 320 * ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 = 320 * ((q + 1 : ℕ) : ℝ) ^ 3 by
        ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hg 3)) (by positivity)

/-- **(6.165) for the cost of the continuous-spin model.** Under (6.151) and slot invariance of the
parameter space, `continuousSpinCost η θ ν γ N k < K k³ E exp(2S) / N` for `γ ≤ γ₀`, `N ≥ 1` and
`k ≥ 1`, with `K` depending on `γ₀` and `p = q + 1` only. For `N ≥ p` this is the limit of the
recursion of `exists_continuousSpinCost_le_of_slot_invariant`; for `N < p` it is the bound `2 k` of
the cost. -/
theorem exists_continuousSpinCost_lt_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
        ∀ t s, θ (e t) s = θ t (s ∘ ψ)) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] {N k : ℕ} {γ : ℝ≥0}, 0 < N → 0 < k → γ ≤ γ₀ →
      continuousSpinCost η θ ν γ N k < K * k ^ 3 / N * ∫ t, exp (2 * Sθ t) ∂ν := by
  obtain ⟨C, hC0, hC⟩ := exists_continuousSpinCost_le_of_slot_invariant.{u, v} q γ₀
  let L : ℝ := 12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
    2 * (q + 1) * (γ₀ : ℝ)
  let K₀ : ℝ := 4 * (q + 1) + (2 * C * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) + L)
  have hK₀ : 4 * ((q : ℝ) + 1) ≤ K₀ := le_add_of_nonneg_right (by dsimp [L]; positivity)
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  refine ⟨2 * K₀ + 1, by positivity, ?_⟩
  intro α _ _ T _ θ hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ N k γ hN0 hk hγ
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hE : 1 ≤ ∫ t, exp (2 * Sθ t) ∂ν := one_le_integral_exp_mul (by norm_num) hS0
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable hS0 2
      (integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  suffices h : continuousSpinCost η θ ν γ N k ≤
      2 * k ^ 3 * (K₀ * ∫ t, exp (2 * Sθ t) ∂ν) / N by
    have hkE : 0 < (k : ℝ) ^ 3 * ∫ t, exp (2 * Sθ t) ∂ν := by positivity
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) hNr
  by_cases hN : q + 1 ≤ N
  · have hc : 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) ≤ 1 / 2 := by
      have h := mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num : (2 : ℝ) ≤ 4) hU
        (by positivity) le_rfl h151
      linarith
    have hc0 : 0 ≤ ∫ t, Sθ t * exp (2 * Sθ t) ∂ν :=
      integral_nonneg_of_ae (hS0.mono fun t ht => mul_nonneg ht (exp_pos _).le)
    have hE' {x : ℝ} (hx : 0 ≤ x) : x ≤ x * ∫ t, exp (2 * Sθ t) ∂ν :=
      le_mul_of_one_le_right hx hE
    let A (n : ℕ) : ℝ := Nat.rec (K₀ * ∫ t, exp (2 * Sθ t) ∂ν) (fun _ a =>
      K₀ * (∫ t, exp (2 * Sθ t) ∂ν) + 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) * a) n
    refine le_two_mul_cube_mul_div_of_forall_le (hK₀0.trans (hE' hK₀0)) (by positivity) hc
      (A := A) rfl (fun _ => rfl) fun n => hC hθm hSm hθ ν hperm hU η ?_ _
        (hK₀.trans (hE' hK₀0)) ?_ A rfl (fun _ => rfl) n N k γ hγ hN
    · exact mul_integral_mul_exp_mul_le_of_le hS0 le_rfl hU (by positivity)
        (sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three q γ₀.val_nonneg) h151
    · have h := hE' (by dsimp [L]; positivity : 0 ≤ 4 * ((q : ℝ) + 1) + L)
      dsimp [K₀, L] at h ⊢
      linarith
  · refine (continuousSpinCost_le (η := η) hθm hθ γ N k).trans ((le_div_iff₀ hNr).2 ?_)
    have hNK : (N : ℝ) ≤ K₀ := by linarith [(by exact_mod_cast (by omega) : (N : ℝ) ≤ q + 1)]
    calc 2 * (k : ℝ) * N ≤ 2 * k * K₀ := by gcongr
      _ ≤ 2 * k ^ 3 * K₀ := by gcongr; exact le_self_pow₀ hk1 (by norm_num)
      _ ≤ 2 * k ^ 3 * (K₀ * ∫ t, exp (2 * Sθ t) ∂ν) := by
        gcongr
        exact le_mul_of_one_le_right hK₀0 hE

/-- **Theorem 6.6.8 (6.165) for measurable (Borel) marks under coupling slot invariance.**
Under (6.151) and slot invariance of the parameter space (`hperm`), the vector of one-site
densities can be coupled with independent fixed-point densities with expected sum of distances at
most `K k³ E exp(2S) / N`. No topology on `α` or continuity of `θ` is assumed; the marks are only
jointly measurable. -/
theorem exists_coupling_siteDensities_le_div_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
        ∀ t s, θ (e t) s = θ t (s ∘ ψ)) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)]
        {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ → ∀ lam : ℝ≥0,
      (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ coupling : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          coupling.fst = siteDensityLaw η θ ν lam ι ∧ coupling.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂coupling ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨K, hK0, hK⟩ := exists_continuousSpinCost_lt_of_slot_invariant.{u, v} q γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ _ T _ θ hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have h652 : 4 * (γ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ 1 := by
    have h := sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three q γ₀.val_nonneg
    have hγ' : (γ : ℝ) ≤ γ₀ := by exact_mod_cast hγ
    refine mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num) hU (by positivity)
      (le_trans ?_ h) h151
    gcongr ?_ * ?_ * _
    · norm_num
    · exact hγ'
  obtain ⟨μ, hμ, -⟩ := existsUnique_continuousSpinOperator_fixedPoint (η := η) hθm hθ hSm
    ν γ (integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU) (by simpa using h652)
  have : IsProbabilityMeasure μ := hμ.1.1
  refine ⟨μ, hμ.1, hμ.2, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have := isProbabilityMeasure_siteDensityLaw (η := η) hθm (fun t x => le_of_abs_le (hθ t x))
      ν lam ι
    exact ⟨(siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ), Measure.fst_prod,
      Measure.snd_prod, by simp⟩
  · exact exists_coupling_of_continuousSpinCost_lt hθm hθ
      (hK hθm hSm hθ ν hperm hU h151 η (hs.card_pos.trans_le (card_le_univ s)) hs.card_pos hγ)
      rfl hlam le_rfl hμ.1.2 hμ.2

/-- **Theorem 6.6.8 (6.165) under function-law slot invariance.** Corollary of
`exists_coupling_siteDensities_le_div_of_slot_invariant` via the canonical model of continuous
bounded marks (`ContinuousBoundedMarks`). The continuity of the marks in the spins is used only
here to pass from the function-law form of slot symmetry to the coupling form. -/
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
        [BorelSpace (Lp ℝ 1 η)]
        {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ → ∀ lam : ℝ≥0,
      (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ coupling : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          coupling.fst = siteDensityLaw η θ ν lam ι ∧ coupling.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂coupling ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨K, hK0, hK⟩ := exists_coupling_siteDensities_le_div_of_slot_invariant.{u, u} q γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hsym hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  have hθ0 : Measurable θ :=
    measurable_pi_iff.2 fun x => hθm.comp (measurable_id.prodMk measurable_const)
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary α)
  have hθK : ∀ t, θ t ∈ ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨hθc t, Sθ t, hθ t⟩
  let f : T → ContinuousBoundedMarks (Fin (q + 1) → α) := fun t => ⟨θ t, hθK t⟩
  have hf : Measurable f := hθ0.subtype_mk
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hjoint := measurable_uncurry_val_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS'm := measurable_iSup_abs_continuousBoundedMarks (X := Fin (q + 1) → α)
  have hS' : ∀ (g : ContinuousBoundedMarks (Fin (q + 1) → α)) x, |g.val x| ≤ ⨆ y, |g.val y| :=
    fun g x => le_iSup_abs_continuousBoundedMarks g x
  have hS'0 : ∀ g : ContinuousBoundedMarks (Fin (q + 1) → α), 0 ≤ ⨆ y, |g.val y| := fun g =>
    (abs_nonneg _).trans (hS' g fun _ => Classical.arbitrary α)
  have h4 := integrable_and_integral_map_comp_le (G := fun s => s * exp (4 * s)) hf hS'm
    (fun t => ciSup_le (hθ t)) hS'0 (by fun_prop) (fun s hs => by positivity)
    (fun a b ha hab => mul_le_mul hab (exp_le_exp.2 (by linarith)) (exp_pos _).le (ha.trans hab))
    hU
  have hE2 : Integrable (fun t => exp (2 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2
      (integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hU)
  have h2e := integrable_and_integral_map_comp_le (G := fun s => exp (2 * s)) hf hS'm
    (fun t => ciSup_le (hθ t)) hS'0 (by fun_prop) (fun s _ => (exp_pos _).le)
    (fun a b _ hab => exp_le_exp.2 (by linarith)) hE2
  have h151' : 320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
      ∫ g, (⨆ y, |g.val y|) * exp (4 * ⨆ y, |g.val y|) ∂ν.map f ≤ 1 :=
    (mul_le_mul_of_nonneg_left h4.2 (by positivity)).trans h151
  obtain ⟨μ, hμ, hfix, coupling, hc1, hc2, hcb⟩ :=
    hK hjoint hS'm hS' (ν.map f) (exists_measurable_map_eq_continuousBoundedMarks hθ0 hθK ν hsym)
      h4.1 h151' η hγ lam hlam s
  have := hμ.1
  rw [← continuousSpinOperator_comp_marks η hf (fun _ => rfl) hjoint
    (fun g x => le_of_abs_le (hS' g x)) ν γ μ hμ.2] at hfix
  rw [← siteDensityLaw_comp_marks η hf (fun _ => rfl) hjoint
    (fun g x => le_of_abs_le (hS' g x)) ν lam ι] at hc1
  refine ⟨μ, hμ, hfix, coupling, hc1, hc2, hcb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  exact h2e.2

section Joint

variable {α T ι : Type*} [MeasurableSpace α] [MeasurableSpace T] [Fintype ι] [LinearOrder ι]
  {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}
  (η : Measure α) [IsProbabilityMeasure η] (s : Finset ι)

local notation "Ω" => (Subtype (fun I : Finset ι => Finset.card I = q + 1) → ℕ × (ℕ → T))
local notation "ηs" => (Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η)

/-- The joint Gibbs density of the spins in `s`, written using the Gibbs law on its complement. -/
noncomputable def dilutedJointDensity (θ : T → (Fin (q + 1) → α) → ℝ)
    (ω : Ω) : ({i : ι // ¬ i ∉ s} → α) → ℝ :=
  cavityDensity (q + 1) θ s η (fun I => (ω I).1) (fun I => (ω I).2)
    ((Measure.pi fun _ : {j // j ∉ s} => η).tilted (dilutedEnergy (q + 1) θ
      (fun I => (ω (restrictClause s I)).1) (fun I => (ω (restrictClause s I)).2)))

omit [MeasurableSpace T] in
/-- The joint Gibbs density is integrable at each disorder realization. -/
theorem integrable_dilutedJointDensity (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) : Integrable (dilutedJointDensity η s θ ω) ηs := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ s η ω
  exact integrable_cavityDensity hθm (fun _ _ => le_of_abs_le (hθ _ _)) s η _ _ _

omit [MeasurableSpace T] in
/-- **`dilutedJointDensity` is Talagrand's `Y_{N,k}` (6.153)-(6.154):** the law of the spins in
`s` under the Gibbs measure has density `dilutedJointDensity` with respect to `η^{⊗ s}`. -/
theorem map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) :
    ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy (q + 1) θ (fun I => (ω I).1)
        (fun I => (ω I).2))).map (fun σ (i : {i : ι // ¬ i ∉ s}) => σ i.val) =
      (Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η).withDensity
        fun ε => ENNReal.ofReal (dilutedJointDensity η s θ ω ε) := by
  have hr : Measurable fun (σ : ι → α) (i : {i : ι // ¬ i ∉ s}) => σ i.val :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hF := integrable_dilutedJointDensity η s hθm hθ ω
  refine Measure.ext fun S hS => ?_
  have h := integral_tilted_dilutedEnergy_comp_eq_integral_mul_cavityDensity (q + 1) hθm hθ η
    (fun I => (ω I).1) (fun I => (ω I).2) s (measurable_const.indicator hS) (M := 1)
    (s := S.indicator fun _ => (1 : ℝ)) fun ε => by
      by_cases hε : ε ∈ S <;> simp [hε]
  rw [Measure.map_apply hr hS, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn
      (ae_of_all _ fun ε => cavityDensity_nonneg s η _ _ _ ε),
    ← ofReal_measureReal]
  refine congrArg ENNReal.ofReal ?_
  rw [← integral_indicator_one (hr hS), ← integral_indicator hS]
  convert h using 1
  · exact integral_congr_ae (ae_of_all _ fun σ => by
      by_cases hσ : (fun i : {i : ι // ¬ i ∉ s} => σ i.val) ∈ S <;> simp [hσ])
  · refine integral_congr_ae (ae_of_all _ fun ε => ?_)
    by_cases hε : ε ∈ S
    · simp only [hε, Set.indicator_of_mem, one_mul, dilutedJointDensity]
      rfl
    · simp [hε]

omit [MeasurableSpace T] in
/-- The joint Gibbs density of the spins in `s`, as a class in `L¹(η^{⊗ s})`, is a probability
density. -/
theorem toL1_dilutedJointDensity_mem (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) :
    0 ≤ᵐ[ηs] (integrable_dilutedJointDensity η s hθm hθ ω).toL1 _ ∧
      ∫ ε, (integrable_dilutedJointDensity η s hθm hθ ω).toL1 _ ε ∂ηs = 1 := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ s η ω
  have hF := (integrable_dilutedJointDensity η s hθm hθ ω).coeFn_toL1
  refine ⟨?_, (integral_congr_ae hF).trans
    (integral_cavityDensity hθm (fun _ _ => le_of_abs_le (hθ _ _)) s η _ _ _)⟩
  filter_upwards [hF] with x hx
  rw [hx]
  exact cavityDensity_nonneg s η _ _ _ x

omit [MeasurableSpace T] in
/-- The `L¹` distance of the joint Gibbs density of the spins in `s` to the product of the one-site
Gibbs densities is its distance to the product of its marginals. -/
theorem norm_toL1_dilutedJointDensity_sub_lpPiProduct (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) :
    ‖(integrable_dilutedJointDensity η s hθm hθ ω).toL1 _ -
        lpPiProduct (fun _ : {i : ι // ¬ i ∉ s} => η) fun i =>
          gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i.val‖ =
      ∫ ε, |dilutedJointDensity η s θ ω ε - ∏ i : {i : ι // ¬ i ∉ s},
        ∫ x, dilutedJointDensity η s θ ω (Function.update x i (ε i)) ∂ηs| ∂ηs := by
  have hF := integrable_dilutedJointDensity η s hθm hθ ω
  have hm (i : {i : ι // ¬ i ∉ s}) :
      ∀ᵐ a ∂η, gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i.val a =
        ∫ x, dilutedJointDensity η s θ ω (Function.update x i a) ∂ηs := by
    rw [gibbsSiteDensity_eq_marginalDensity_cavityDensity η hθm hθ _ _ s i]
    exact coeFn_marginalDensity hF i
  have hp := ae_all_iff.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ => η) (i := i)).eventually (hm i)
  rw [norm_sub_eq_integral_abs_sub]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toL1, coeFn_lpPiProduct (fun _ : {i : ι // ¬ i ∉ s} => η)
    fun i => gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i.val, hp]
    with x hx hy hz
  simp only [hx, hy, hz]

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)]

/-- Assemble the two bounds in the reduction from (6.165) to (6.152). The coupling has the
original disorder as its first marginal and independent densities as its second marginal. -/
theorem exists_coupling_dilutedJointDensity_le_add
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 ηs)] (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ]
    (hμ : μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1)
    {κ : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η))}
    (hκ1 : κ.fst = siteDensityLaw η θ ν lam ι) (hκ2 : κ.snd = Measure.pi fun _ : ι => μ) :
    ∃ ρ : Measure (Ω × ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
      ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
      ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
      (∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)| ∂ηs)
        ∂ρ) ≤
        ENNReal.ofReal (∫ ω, ∫ ε, |dilutedJointDensity η s θ ω ε -
          ∏ i : {i : ι // ¬ i ∉ s}, ∫ x, dilutedJointDensity η s θ ω
            (Function.update x i (ε i)) ∂ηs| ∂ηs ∂dilutedDisorder ι (q + 1) ν lam) +
          ∫⁻ z, ∑ i ∈ s, edist (z.1 i) (z.2 i) ∂κ := by
  let _ : MeasurableSpace (Lp ℝ 1 ηs) := borel _
  have _ : BorelSpace (Lp ℝ 1 ηs) := ⟨rfl⟩
  have hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  let hi (ω : Ω) := integrable_dilutedJointDensity η s hθm' hθ ω
  let D (ω : Ω) : Lp ℝ 1 ηs := (hi ω).toL1 _
  have hD : Measurable D :=
    measurable_toLp_section one_ne_zero ENNReal.one_ne_top (measurable_cavityDensity_tilted hθm s η)
      (fun ω => memLp_one_iff_integrable.2 (hi ω))
  let M₀ (ω : Ω) (i : ι) := gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1) (fun I => (ω I).2) i
  let R (x : ι → Lp ℝ 1 η) (i : {i : ι // ¬ i ∉ s}) := x i.val
  have hR : Measurable R := measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hM₀ : Measurable M₀ := measurable_gibbsSiteDensity η hθm fun t x => le_of_abs_le (hθ t x)
  have hM : Measurable (R ∘ M₀) := hR.comp hM₀
  have hMmem (ω : Ω) (i : {i : ι // ¬ i ∉ s}) :
      (0 ≤ᵐ[η] (R ∘ M₀) ω i) ∧ ∫ x, (R ∘ M₀) ω i x ∂η = 1 :=
    gibbsSiteDensity_mem η (fun I => (ω I).1) (fun I => (ω I).2) hθm'
      (fun t x => le_of_abs_le (hθ t x)) i.val
  have h1 : Measurable fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => R z.1 := hR.comp measurable_fst
  have h2 : Measurable fun z : (ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η) => R z.2 := hR.comp measurable_snd
  have hπ1 : (κ.map fun z => (R z.1, R z.2)).fst =
      (dilutedDisorder ι (q + 1) ν lam).map (R ∘ M₀) := by
    rw [Measure.fst_map_prodMk h1 h2, ← Measure.map_map hR hM₀]
    exact (Measure.map_map hR measurable_fst).symm.trans (congrArg _ hκ1)
  have hπ2 : (κ.map fun z => (R z.1, R z.2)).snd =
      Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) := by
    rw [Measure.snd_map_prodMk h1 h2, ← Measure.map_pi_restrict_subtype μ fun i => ¬ i ∉ s]
    exact (Measure.map_map hR measurable_snd).symm.trans (congrArg _ hκ2)
  have hQ := Measure.ae_forall_pi_of_ae (ι := {i : ι // ¬ i ∉ s}) μ
      ((mem_ae_iff_prob_eq_one (measurableSet_setOf_ae_nonneg_integral_eq_one η)).2 hμ)
  obtain ⟨ρ, hρ1, hρ2, hb⟩ :=
    exists_coupling_lpPiProduct_le_add (fun _ : {i : ι // ¬ i ∉ s} => η) hD hM hMmem hQ hπ1 hπ2
  have hL : (∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε -
        ∏ i, z.2 i (ε i)| ∂ηs) ∂ρ) =
      ∫⁻ z, edist (D z.1) (lpPiProduct (fun _ : {i : ι // ¬ i ∉ s} => η) z.2) ∂ρ :=
    lintegral_congr fun z => (edist_toL1_lpPiProduct _ (hi z.1) z.2).symm
  refine ⟨ρ, hρ1, hρ2, hL.trans_le (hb.trans (add_le_add ?_ ?_))⟩
  · have hin : Integrable (fun ω => ‖D ω - lpPiProduct _ ((R ∘ M₀) ω)‖)
        (dilutedDisorder ι (q + 1) ν lam) :=
      .of_bound (hD.sub (measurable_lpPiProduct_comp _ hM hMmem)).norm.aestronglyMeasurable
        2 (ae_of_all _ fun ω => (norm_norm _).trans_le <| by
          have hD' := toL1_dilutedJointDensity_mem η s hθm' hθ ω
          have hG' := lpPiProduct_mem (fun _ : {i : ι // ¬ i ∉ s} => η) _ (hMmem ω)
          exact norm_sub_le_two_of_ae_nonneg_of_integral_eq_one hD'.1 hD'.2 hG'.1 hG'.2)
    simp_rw [edist_dist, dist_eq_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal hin (ae_of_all _ fun _ => norm_nonneg _)]
    exact (congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ fun ω =>
      norm_toL1_dilutedJointDensity_sub_lpPiProduct η s hθm' hθ ω))).le
  · rw [lintegral_map (by fun_prop) (h1.prodMk h2)]
    refine (lintegral_congr fun z => ?_).le
    exact (Finset.sum_subtype s (fun _ => not_not.symm) fun i => edist (z.1 i) (z.2 i)).symm

end Joint

/-- The arithmetic of the reduction of (6.152) to (6.165): for `1 ≤ k`, `2k ≤ N`, `γ ≤ γ₀` and
`1 ≤ E`, the bound of (6.159) is at most `(4 K (γ₀ + γ₀²) + 12 Q) k³ E / N`, with
`Q = qγ₀ + γ₀² + q²γ₀²`. -/
theorem marginalProductBound_le_cube_div {K g q c x n E : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hcg : c ≤ g) (hq : 0 ≤ q) (hx : 1 ≤ x) (hxn : 2 * x ≤ n) (hE : 1 ≤ E) :
    (1 + x) * (K * (x * c + (x * c) ^ 2) / (n - x) * E +
        2 * (x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2) / (n - 1)) +
      2 * ((x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2) / (n - 1)) ≤
    (4 * K * (g + g ^ 2) + 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2)) * x ^ 3 / n * E := by
  have hg : 0 ≤ g := hc.trans hcg
  have hn : 0 < n := by linarith
  have h1 : 1 / (n - x) ≤ 2 / n := by
    rw [div_le_div_iff₀ (by linarith) hn]
    linarith
  have h2 : 1 / (n - 1) ≤ 2 / n := by
    rw [div_le_div_iff₀ (by linarith) hn]
    linarith
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx (by norm_num)
  have hA : x * c + (x * c) ^ 2 ≤ x ^ 2 * (g + g ^ 2) := by
    have : x * c ≤ x ^ 2 * g := by gcongr
    have : (x * c) ^ 2 ≤ x ^ 2 * g ^ 2 := by rw [mul_pow]; gcongr
    linarith
  have hR : x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2 ≤
      x ^ 2 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) := by
    have : x * c ^ 2 ≤ x ^ 2 * g ^ 2 := by gcongr
    have : x ^ 2 * q * c ≤ x ^ 2 * q * g := by gcongr
    have : x ^ 2 * q ^ 2 * c ^ 2 ≤ x ^ 2 * q ^ 2 * g ^ 2 := by gcongr
    linarith
  set Q := q * g + g ^ 2 + q ^ 2 * g ^ 2
  set R := x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2
  have hQ : 0 ≤ Q := by positivity
  have T1 : K * (x * c + (x * c) ^ 2) / (n - x) * E ≤ K * (x ^ 2 * (g + g ^ 2)) * (2 / n) * E := by
    rw [div_eq_mul_one_div (K * _)]
    gcongr
    exact one_div_nonneg.2 (by linarith)
  have T2 : 2 * R / (n - 1) ≤ 2 * (x ^ 2 * Q) * (2 / n) := by
    rw [div_eq_mul_one_div (2 * R)]
    gcongr
    exact one_div_nonneg.2 (by linarith)
  have T2' : 2 * (R / (n - 1)) ≤ 2 * (x ^ 2 * Q) * (2 / n) := by
    rw [← mul_div_assoc]
    exact T2
  calc _ ≤ (1 + x) * (K * (x ^ 2 * (g + g ^ 2)) * (2 / n) * E + 2 * (x ^ 2 * Q) * (2 / n)) +
        2 * (x ^ 2 * Q) * (2 / n) := by gcongr
    _ = ((1 + x) * (2 * K * x ^ 2 * (g + g ^ 2) * E + 4 * x ^ 2 * Q) + 4 * x ^ 2 * Q) / n := by
        field_simp
        ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      gcongr
      have ha : 0 ≤ K * (g + g ^ 2) * E := by positivity
      have h3 : 0 ≤ x ^ 2 * (x - 1) * (K * (g + g ^ 2) * E) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) ha
      have h4 : 0 ≤ x ^ 2 * (x - 1) * Q := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hQ
      have h5 : 0 ≤ x ^ 3 * Q * (E - 1) :=
        mul_nonneg (mul_nonneg (by positivity) hQ) (by linarith)
      nlinarith

/-- The remaining sizes in the reduction of (6.152) to (6.165): if `N ≤ 2k` or `N ≤ q + 1`, the
trivial bound `2` is at most `(B + 4 (q + 1)) k³ E / N`. -/
private theorem two_le_mul_cube_div_mul {B q x E : ℝ} {N : ℕ} (hB : 0 ≤ B) (hx : 1 ≤ x) (hN : 0 < N)
    (hE : 1 ≤ E) (hq : 0 ≤ q) (h : N ≤ 2 * x ∨ N ≤ q + 1) :
    2 ≤ (B + 4 * (q + 1)) * x ^ 3 / N * E := by
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx (by norm_num)
  have hN2 : 2 * (N : ℝ) ≤ 4 * (q + 1) * x ^ 3 := by
    rcases h with h | h <;> nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hN)]
  calc 2 * (N : ℝ) ≤ 4 * (q + 1) * x ^ 3 * 1 := by linarith
    _ ≤ (B + 4 * (q + 1)) * x ^ 3 * E := by gcongr; linarith

/-- For unary clauses (`p = 1`, `q = 0`), the joint Gibbs density of the spins in `s` equals the
product of its one-site marginals almost everywhere, so the marginal-product error vanishes. -/
theorem integral_abs_dilutedJointDensity_sub_prod_marginals_unary
    {α : Type*} [MeasurableSpace α] {T : Type*} {θ : T → (Fin 1 → α) → ℝ} {Sθ : T → ℝ}
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (η : Measure α) [IsProbabilityMeasure η]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (s : Finset ι)
    (ω : {I : Finset ι // I.card = 1} → ℕ × (ℕ → T)) :
    ∫ ε, |dilutedJointDensity η s θ ω ε - ∏ i : {i : ι // ¬ i ∉ s},
      ∫ x, dilutedJointDensity η s θ ω (Function.update x i (ε i))
        ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η|
      ∂Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => η) = 0 := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ s η ω
  let g (j : ι) (x : α) : ℝ := ∑ k ∈ range (ω (unaryClauseEquiv ι j)).1,
    θ ((ω (unaryClauseEquiv ι j)).2 k) fun _ => x
  have hgm (j : ι) : Measurable (g j) := Finset.measurable_sum _ fun k _ =>
    (hθm _).comp (measurable_pi_iff.2 fun _ => measurable_id)
  have hint (j : ι) : Integrable (fun x => exp (g j x)) η :=
    integrable_exp_of_ae_le (hgm j).aemeasurable
      (ae_of_all _ fun x => Finset.sum_le_sum fun k _ => le_of_abs_le (hθ _ _))
  have hprob (j : ι) : IsProbabilityMeasure (η.tilted (g j)) := isProbabilityMeasure_tilted (hint j)
  let D (j : ι) (x : α) : ℝ := exp (g j x) / ∫ y, exp (g j y) ∂η
  have hD0 (j : ι) (x : α) : 0 ≤ D j x :=
    div_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)
  have hDi (j : ι) : Integrable (D j) η := (hint j).div_const _
  have hF := integrable_dilutedJointDensity η s hθm hθ ω
  have hFae : dilutedJointDensity η s θ ω =ᵐ[Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η]
      fun ε => ∏ i : {i : ι // ¬ i ∉ s}, D i.val (ε i) := by
    refine hF.ae_eq_of_withDensity_ofReal_eq
      (Integrable.fintype_prod fun i : {i : ι // ¬ i ∉ s} => hDi i.val).aemeasurable
      (ae_of_all _ (cavityDensity_nonneg s η _ _ _))
      (ae_of_all _ fun ε => Finset.prod_nonneg fun i _ => hD0 _ _) ?_
    rw [← map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity η s hθm hθ ω,
      tilted_pi_dilutedEnergy_unary]
    refine (Measure.pi_map_comp_of_injective (fun i => η.tilted (g i))
      Subtype.val_injective).trans ((TauCeti.pi_tilted_eq_withDensity _ _).trans ?_)
    congr 1
    funext ε
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hD0 i.val (ε i)).symm
  refine le_antisymm ((integral_abs_sub_prod_integral_update_le η (cavityDensity_nonneg s η _ _ _)
    hF (integral_cavityDensity hθm (fun _ _ => le_of_abs_le (hθ _ _)) s η _ _ _)
    (U := fun i : {i : ι // ¬ i ∉ s} => D i.val)
    (fun i => hD0 _) (fun i => hDi _) fun i => ?_).trans_eq ?_)
    (integral_nonneg fun _ => abs_nonneg _)
  · rw [integral_div, div_self (integral_exp_pos (hint _)).ne']
  · exact (congrArg _ (integral_eq_zero_of_ae (hFae.mono fun ε h =>
      abs_eq_zero.2 (sub_eq_zero.2 h)))).trans (mul_zero _)

/-- **(6.159) with the constants of (6.152).** Under (6.151), the joint Gibbs density `Y_{N,k}` of
the spins in `s` is at mean `L¹` distance at most `K k³ E exp(2S) / N` from the product of its
marginals, with `K` depending on `γ₀` and `p = q + 1` only. -/
theorem exists_integral_abs_dilutedJointDensity_sub_prod_marginals_le_div (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] {ι : Type w} [Fintype ι] [LinearOrder ι]
        {γ : ℝ≥0}, γ ≤ γ₀ → ∀ lam : ℝ≥0, (lam : ℝ) * (Fintype.card ι - 1).choose q = γ →
      ∀ s : Finset ι,
      ∫ ω, ∫ ε, |dilutedJointDensity η s θ ω ε - ∏ i : {i : ι // ¬ i ∉ s},
          ∫ x, dilutedJointDensity η s θ ω (Function.update x i (ε i)) ∂Measure.pi fun _ => η|
          ∂Measure.pi (fun _ => η) ∂dilutedDisorder ι (q + 1) ν lam ≤
        K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, le_rfl, ?_⟩
    intro α _ _ T _ θ hθm Sθ _ hθ ν _ _ _ η _ ι _ _ γ _ lam _ s
    exact (integral_congr_ae (ae_of_all _ fun ω =>
      integral_abs_dilutedJointDensity_sub_prod_marginals_unary
        (fun t => hθm.comp measurable_prodMk_left) hθ η s ω)).trans_le (by simp)
  obtain ⟨K, hK0, hK⟩ := exists_integral_integral_abs_cavityDensity_sub_prod_marginals_le.{w, u, v}
    (q + 1) (by omega) γ₀
  let g : ℝ := γ₀
  have hg : 0 ≤ g := γ₀.val_nonneg
  have hB : 0 ≤ 4 * K * (g + g ^ 2) + 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) := by positivity
  refine ⟨4 * K * (g + g ^ 2) + 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) + 4 * (q + 1),
    by positivity, ?_⟩
  intro α _ _ T _ θ hθm Sθ hSm hθ ν _ hU h151 η _ ι _ _ γ hγ lam hlam s
  have hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hE : 1 ≤ ∫ t, exp (2 * Sθ t) ∂ν := one_le_integral_exp_mul (by norm_num) hS0
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable hS0 2
      (integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU))
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : IsEmpty {i : ι // ¬ i ∉ (∅ : Finset ι)} := ⟨fun i => i.property (notMem_empty _)⟩
    refine (integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_)).trans_le (by simp)
    have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ ∅ η ω
    exact integral_abs_sub_prod_integral_update_of_isEmpty η
      (integral_cavityDensity hθm' (fun _ _ => le_of_abs_le (hθ _ _)) ∅ η _ _ _)
  have hk1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  by_cases hsmall : 2 * s.card ≤ Fintype.card ι ∧ q + 1 < Fintype.card ι
  · refine (hK hθm hSm hθ ν hU η (mul_integral_mul_exp_mul_le_of_le hS0 le_rfl hU (by positivity)
      (sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three q hg) h151) s
      (by have := hs.card_pos; omega) hsmall.2 lam (by simpa [hlam] using hγ)).trans ?_
    simp only [Nat.add_sub_cancel, hlam, Nat.cast_add_one, add_sub_cancel_right]
    refine (marginalProductBound_le_cube_div hK0 γ.val_nonneg (by exact_mod_cast hγ)
      q.cast_nonneg hk1 (by exact_mod_cast hsmall.1) hE).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · refine ((le_abs_self _).trans <| abs_integral_le_of_forall_abs_le _ fun ω => ?_).trans
      (two_le_mul_cube_div_mul hB hk1 (hs.card_pos.trans_le (card_le_univ s)) hE
        q.cast_nonneg ?_)
    · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact integral_abs_cavityDensity_sub_prod_marginals_le_two hθm' hθ s η ω
    · rcases not_and_or.1 hsmall with h | h
      · exact Or.inl (by exact_mod_cast (not_le.1 h).le)
      · exact Or.inr (by exact_mod_cast not_lt.1 h)

/-- **Reduction from (6.165) to (6.152) for measurable (Borel) marks.** There is a constant `K` with
the following property. A coupling `κ` of the one-site densities with `μ^{⊗ ι}` of cost at most
`K' k³ E exp(2S) / N` gives a coupling of the joint Gibbs density `Y_{N,k}` with `∏_ℓ X_ℓ`, the
`X_ℓ` independent of law `μ`, of cost at most `(K' + K) k³ E exp(2S) / N`. -/
theorem exists_coupling_dilutedJointDensity_of_siteDensities (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] {ι : Type w} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ →
      ∀ lam : ℝ≥0, (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ (s : Finset ι)
        {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ],
      μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1 →
      ∀ {κ : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η))}, κ.fst = siteDensityLaw η θ ν lam ι →
      κ.snd = Measure.pi (fun _ : ι => μ) → ∀ {K' : ℝ}, 0 ≤ K' →
      ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂κ ≤
        ENNReal.ofReal (K' * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) →
      ∃ ρ : Measure (({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) ×
          ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
        ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
        ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
        ∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)|
            ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η) ∂ρ ≤
          ENNReal.ofReal ((K' + K) * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_integral_abs_dilutedJointDensity_sub_prod_marginals_le_div.{u, v, w} q γ₀
  refine ⟨K, hK0, ?_⟩
  intro α _ _ T _ θ hθm Sθ hSm hθ ν _ hU h151 η _ _ _ ι _ _ γ hγ lam hlam s μ _ hμ κ hκ1 hκ2
    K' hK' hκ
  obtain ⟨ρ, hρ1, hρ2, hρ⟩ :=
    exists_coupling_dilutedJointDensity_le_add η s hθm hθ ν lam hμ hκ1 hκ2
  refine ⟨ρ, hρ1, hρ2, (hρ.trans (add_le_add (ENNReal.ofReal_le_ofReal
    (hK hθm hSm hθ ν hU h151 η hγ lam hlam s)) hκ)).trans_eq ?_⟩
  have hE : 0 ≤ ∫ t, exp (2 * Sθ t) ∂ν := integral_nonneg fun _ => (exp_pos _).le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Theorem 6.6.4 (6.152) for measurable (Borel) marks under coupling slot invariance.**
As `exists_coupling_dilutedJointDensity_le_div`, with no topology on `α` and no continuity of the
marks `θ`, under the coupling form of slot invariance. Holds for every `p = q + 1 ≥ 1` (including
`p = 1`, where `Y_{N,k}` is a product of its marginals). -/
theorem exists_coupling_dilutedJointDensity_le_div_of_slot_invariant (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ∃ e : T → T, Measurable e ∧ ν.map e = ν ∧
        ∀ t s, θ (e t) s = θ t (s ∘ ψ)) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ →
      ∀ lam : ℝ≥0, (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ ρ : Measure (({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) ×
            ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
          ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
          ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
          ∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)|
              ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η) ∂ρ ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨Kc, hKc0, hKc⟩ := exists_coupling_siteDensities_le_div_of_slot_invariant.{u, v} q γ₀
  obtain ⟨K, hK0, hK⟩ := exists_coupling_dilutedJointDensity_of_siteDensities.{u, v, 0} q γ₀
  refine ⟨Kc + K, add_nonneg hKc0 hK0, ?_⟩
  intro α _ _ T _ θ hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  obtain ⟨μ, hμ, hfix, κ, hκ1, hκ2, hκ⟩ := hKc hθm hSm hθ ν hperm hU h151 η hγ lam hlam s
  have := hμ.1
  exact ⟨μ, hμ, hfix, hK hθm hSm hθ ν hU h151 η hγ lam hlam s hμ.2 hκ1 hκ2 hKc0 hκ⟩

/-- **Theorem 6.6.4 (6.152) under function-law slot invariance.** As
`exists_coupling_dilutedJointDensity_le_div_of_slot_invariant`, with the marks continuous in the
spins and the coupling `hperm` replaced by the invariance
`ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ`. Holds for every `p = q + 1 ≥ 1`. -/
theorem exists_coupling_dilutedJointDensity_le_div (q : ℕ) (γ₀ : ℝ≥0) :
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
        [BorelSpace (Lp ℝ 1 η)] {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ →
      ∀ lam : ℝ≥0, (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ ρ : Measure (({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) ×
            ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
          ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
          ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
          ∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)|
              ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η) ∂ρ ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨Kc, hKc0, hKc⟩ := exists_coupling_siteDensities_le_div.{u, v} q γ₀
  obtain ⟨K, hK0, hK⟩ := exists_coupling_dilutedJointDensity_of_siteDensities.{u, v, 0} q γ₀
  refine ⟨Kc + K, add_nonneg hKc0 hK0, ?_⟩
  intro α _ _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  obtain ⟨μ, hμ, hfix, κ, hκ1, hκ2, hκ⟩ := hKc hθc hθm hSm hθ ν hperm hU h151 η hγ lam hlam s
  have := hμ.1
  exact ⟨μ, hμ, hfix, hK hθm hSm hθ ν hU h151 η hγ lam hlam s hμ.2 hκ1 hκ2 hKc0 hκ⟩

end SpinGlasses
