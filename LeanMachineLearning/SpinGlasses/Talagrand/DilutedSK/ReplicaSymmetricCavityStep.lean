/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetizationTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FixedPointTensorComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSiteRates
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiRestrictSubtype
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMarginal

/-!
# One cavity step of Theorem 6.4.1: the triangle chain

Removing a set `A` of `k` sites, the `ℓ¹` transport cost between the law of the magnetizations
`(⟨σ_ℓ⟩)_{ℓ ∈ A}` and `μ_γ^{⊗A}` is at most the sum of the four estimates of Talagrand's proof
(the proof of Theorem 6.4.1 after (6.96), which is (6.97)): Lemma 6.4.3 (`u` to `v`),
Proposition 6.4.4 (`v` to `w`, with the cost `D` of the smaller system), Proposition 6.4.6 (`w` to
`T_γ(μ_-)^{⊗A}`, here a hypothesis `X`) and Lemma 6.4.7 (`T_γ(μ_-)^{⊗A}` to `μ_γ^{⊗A}`), glued by
the triangle inequality of `transportCost_sum_edist_triangle`.

## Main declarations

* `SpinGlasses.exists_transportCost_magnetizationLaw_le_chain`: the chain, conditional on the
  estimate `X` of Proposition 6.4.6.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.97).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe w₂

/-- **(6.97), the triangle chain.** For `A` with `k` sites, systems of rates `γ` (all sites) and
`γs` (the sites outside `A`) with fixed points `μ` and `μs` concentrated on `[-1, 1]`, a bound `D`
for the cost of every set of sites of the smaller system and a bound `X` for the cost between the
law of `w` and `T_γ(μs)^{⊗A}` (Proposition 6.4.6), the `ℓ¹` cost between the law of
`(⟨σ_ℓ⟩)_{ℓ ∈ A}` and `μ^{⊗A}` is at most the sum of the bounds of Lemma 6.4.3, Proposition 6.4.4,
`X` and Lemma 6.4.7. -/
theorem exists_transportCost_magnetizationLaw_le_chain (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        q + 1 < Fintype.card ι → ∀ (lam γ γs : ℝ≥0),
        (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose q = γ → (γ : ℝ) ≤ γ₀ →
        (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose q = γs →
        ∀ (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
          [MeasurableSingletonClass (Finset {j // j ∉ A})]
          {μ μs : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μs],
        μ (Set.Icc (-1 : ℝ) 1) = 1 → μs (Set.Icc (-1 : ℝ) 1) = 1 →
        dilutedFieldOperator θ ν γ μ = μ → dilutedFieldOperator θ ν γs μs = μs →
        ∀ {D : Finset {j // j ∉ A} → ℝ≥0∞},
        (∀ s, transportCost (fun x y : {j // j ∉ A} → ℝ => ∑ i ∈ s, edist (x i) (y i))
          (magnetizationLaw q (ι := {j // j ∉ A}) θ ν lam) (Measure.pi fun _ => μs) ≤ D s) →
        ∀ {X : ℝ≥0∞},
        transportCost (fun u u' : {j // ¬ j ∉ A} → ℝ => ∑ ℓ, edist (u ℓ) (u' ℓ))
          (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
              (Measure.pi fun _ : {j // j ∉ A} => μs)).map
            fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
          (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs) ≤ X →
        transportCost (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i))
          (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≤
        ENNReal.ofReal (A.card * (K * ((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, Real.exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (((q + 1 : ℕ) : ℝ) - 1) * γ + A.card * (γ : ℝ) ^ 2 +
            (A.card : ℝ) ^ 2 * (((q + 1 : ℕ) : ℝ) - 1) ^ 2 * (γ : ℝ) ^ 2) /
            (Fintype.card ι - 1))) +
        (ENNReal.ofReal (2 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) *
          ∫⁻ ω₁, D (removedSitesBlocks (q + 1) A ω₁) ∂(Measure.pi fun _ :
            {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
          2 * Fintype.card {j // ¬ j ∉ A} * Measure.pi
            (fun _ : {I : Finset ι // I.card = q + 1} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
            (removedSitesBad (q + 1) A)) + X +
        ENNReal.ofReal (2 * (A.card : ℝ) ^ 2 * (q + 1) * γ / Fintype.card ι) := by
  obtain ⟨K, hK0, hK⟩ := exists_transportCost_magnetizations_le.{0, w₂} (q + 1) (by omega) γ₀
  refine ⟨K, hK0, ?_⟩
  intro T _ θ hθm Sθ hSm hθ ν _ hU h610 ι _ _ A hkN hpN lam γ γs hγ hγ₀ hγs d _ _ μ μs _ _
    hμ hμs hfix hfixs D hD X h646
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  -- integrability and (6.52)
  have hint2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν := by
    refine hU.mono' (hSm.mul (Real.measurable_exp.comp
      (measurable_const.mul hSm))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS0 t) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE2 : ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν :=
    integral_mono hint2 hU fun t => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [hS0 t])) (hS0 t)
  have hE20 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hγ0 : (0 : ℝ) ≤ γ := γ.2
  have hcard : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hlam : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (q + 1 - 1) ≤ γ₀ := by
    rw [Nat.add_sub_cancel, hγ]; exact hγ₀
  have h1 := hK hθm hSm hθ ν hU h610 A hkN hpN lam hlam
  rw [Nat.add_sub_cancel, hγ] at h1
  have h2 := transportCost_cavityRatio_le (q + 1) hθm hSm hθ ν hint2 lam A d μs (D := D) hD
  -- Lemma 6.4.7
  have hγsγ : γs ≤ γ := by
    rw [← NNReal.coe_le_coe, ← hγ, ← hγs, hcard]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (by omega)) lam.2
  have hsmall : 4 * (γs + (γ - γs) : ℝ≥0) * ((q : ℝ) + 1) *
      ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1 := by
    rw [add_tsub_cancel_of_le hγsγ]
    have h610' : 16 * γ₀ * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 := by
      simpa using h610
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    calc 4 * (γ : ℝ) * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν
        ≤ 16 * γ₀ * ((q : ℝ) + 1) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν := by
          have := mul_le_mul hγ₀ hE2 hE20 (by linarith [hγ₀, hγ0] : (0 : ℝ) ≤ γ₀)
          nlinarith [mul_nonneg hq1 hγ0]
      _ ≤ 1 := h610'
  have hδ : ((Fintype.card ι : ℕ) : ℝ) * ((γ - γs : ℝ≥0) : ℝ) ≤
      A.card * ((q : ℝ) + 1) * (((γs + (γ - γs) : ℝ≥0)) : ℝ) := by
    rw [add_tsub_cancel_of_le hγsγ, NNReal.coe_sub hγsγ, ← hγ, ← hγs, hcard]
    have := mul_sub_le_mul_mul_of_choose (N := Fintype.card ι) (p := q + 1) (k := A.card)
      lam.2 (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at this
    push_cast at this
    exact this
  have h4 := transportCost_pi_dilutedFieldOperator_le_div hθm hθ hSm ν γs (γ - γs) hint2 hsmall
    hμ hμs (by rw [add_tsub_cancel_of_le hγsγ]; exact hfix) hfixs A.card (Fintype.card ι)
    {j // ¬ j ∉ A} (by simp) (by omega) hδ
  rw [add_tsub_cancel_of_le hγsγ] at h4
  -- the laws on `{j // ¬ j ∉ A} → ℝ`
  set restr : (ι → ℝ) → {j // ¬ j ∉ A} → ℝ := fun x ℓ => x ℓ.1 with hrestr
  have hrm : Measurable restr := measurable_pi_iff.2 fun ℓ => measurable_pi_apply ℓ.1
  have hmagm := measurable_magnetizations (ι := ι) (q := q) (θ := θ) hθm
  have hlawU : (magnetizationLaw q (ι := ι) θ ν lam).map restr =
      (Measure.pi fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        fun ω ℓ => ∫ σ, ((σ ℓ.1 : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)) := by
    rw [magnetizationLaw, Measure.map_map hrm hmagm]
    rfl
  have hlawμ : (Measure.pi fun _ : ι => μ).map restr = Measure.pi fun _ : {j // ¬ j ∉ A} => μ :=
    Measure.map_pi_restrict_subtype μ (fun j => ¬ j ∉ A)
  have hfun : (fun x y : ι → ℝ => ∑ i ∈ A, edist (x i) (y i)) =
      fun x y => ∑ ℓ : {j // ¬ j ∉ A}, edist (restr x ℓ) (restr y ℓ) := by
    funext x y
    exact Finset.sum_subtype A (p := fun j => ¬ j ∉ A) (fun j => by simp)
      (fun i => edist (x i) (y i))
  have hcm : Measurable (Function.uncurry fun u u' : {j // ¬ j ∉ A} → ℝ =>
      ∑ ℓ, edist (u ℓ) (u' ℓ)) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd))
  have hlaw := isProbabilityMeasure_magnetizationLaw (ι := ι) hθm ν lam
  have step0 := transportCost_comp_le hrm hrm hcm (magnetizationLaw q (ι := ι) θ ν lam)
    (Measure.pi fun _ : ι => μ)
  rw [hlawU, hlawμ] at step0
  rw [hfun]
  refine step0.trans ?_
  set Pu := (Measure.pi fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        fun ω (ℓ : {j // ¬ j ∉ A}) => ∫ σ, ((σ ℓ.1 : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)) with hPu
  set Pv := (Measure.pi fun _ : {I : Finset ι // I.card = q + 1} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
    fun ω (ℓ : {j // ¬ j ∉ A}) => cavityRatio (q + 1) θ A (not_not.1 ℓ.2) (fun I => (ω I).1)
      (fun I => (ω I).2) (Measure.pi fun k : {j // j ∉ A} =>
        ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy (q + 1) θ (fun I => (ω (restrictClause A I)).1)
            (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) with hPv
  set Pw := ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 A} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
      (Measure.pi fun _ : {j // j ∉ A} => μs)).map
    fun z (ℓ : {j // ¬ j ∉ A}) => removedSitesField (q + 1) θ A d z.1 z.2 ℓ with hPw
  have hvm := measurable_cavityRatio_marginals (q + 1) hθm A d
  have hPvf : IsFiniteMeasure Pv := by
    have : IsProbabilityMeasure (Pv) := (Measure.isProbabilityMeasure_map_iff hvm.aemeasurable).2
      inferInstance
    infer_instance
  have e1 := transportCost_sum_edist_triangle (ι := {j // ¬ j ∉ A}) Pu Pv
    (Measure.pi fun _ : {j // ¬ j ∉ A} => μ)
  have e2 := transportCost_sum_edist_triangle (ι := {j // ¬ j ∉ A}) Pv Pw
    (Measure.pi fun _ : {j // ¬ j ∉ A} => μ)
  have e3 := transportCost_sum_edist_triangle (ι := {j // ¬ j ∉ A}) Pw
    (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ μs)
    (Measure.pi fun _ : {j // ¬ j ∉ A} => μ)
  calc _ ≤ _ := e1
    _ ≤ _ := add_le_add le_rfl (e2.trans (add_le_add le_rfl e3))
    _ ≤ _ := add_le_add h1 (add_le_add h2 (add_le_add h646 h4))
    _ = _ := by ring

end SpinGlasses
