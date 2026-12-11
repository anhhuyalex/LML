/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityTerms
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ProductApproximation
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites

/-!
# The removed spins: Lemma 6.6.6 and the estimate of Lemma 6.4.3 for general spins

The cavity method for `k` removed sites writes the density of their spins under the Gibbs measure
as `⟨ℰ⟩₋ / ⟨Av ℰ⟩₋` (`SpinGlasses.cavityDensity`). Off the rare event `Ω`, the weight `ℰ` is the
exponential of a sum over terms `j` whose sets `I_j \ A` of further sites are pairwise disjoint, and
replacing the Gibbs average by the average over the diagonal of independent replicas costs the
`L¹(η^{⊗ A})` distance of Lemma 6.6.6, which is Proposition 6.2.7 for the `L¹`-valued observable
`ε ↦ ℰ(·, ε)` (`DilutedBanachPropertyC.integral_integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum`).
Summing over the disorder of the clauses meeting `A` with the exceptional event `Ω` gives the
estimate of Lemma 6.4.3, for an arbitrary spin space.

## Main declarations

* `SpinGlasses.exists_integral_integral_abs_density_terms_sub_diag_le`: Lemma 6.6.6 for the terms
  of the clauses meeting `A`.
* `SpinGlasses.exists_integral_integral_abs_cavityDensity_sub_le`: the full-disorder estimate.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, Lemma 6.4.3,
  and Section 6.6, Lemma 6.6.6 and Proposition 6.6.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w₁ w₂

variable {ι X T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace X]

omit [Fintype ι] in
/-- The spin of a site of `A` in a glued configuration is the glued spin. -/
theorem piEquivPiSubtypeProd_symm_apply_of_mem (A : Finset ι) (ρ : {j // j ∉ A} → X)
    (ε : {j // ¬ j ∉ A} → X) {i : ι} (hi : i ∈ A) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm (ρ, ε) i =
      ε ⟨i, not_not.2 hi⟩ := by
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]

/-- **Proposition 6.2.7 for the terms of the clauses meeting `A`, with the density of the removed
spins (the core of Lemma 6.6.6 and of Proposition 6.6.5).** Fix the clauses that meet `A`, through
counts `r` and parameters `t`, such that the sets `I_j = I \ A` of their terms `j = (I, a)` are
pairwise disjoint of size `p - 1` (off the rare event `Ω`). Then for the random disorder of the
system on the sites outside `A` (rate `lam binom(N-k-1, p-1) ≤ γ₀`) the density of the removed spins
`⟨ℰ(·, ε)⟩ / ⟨Av ℰ⟩` under the Gibbs measure, and the same density under the product of copies of
the Gibbs measure read on the diagonal, differ in `L¹(η^{⊗ A})` and in expectation by at most
`8 |R| (p-1)² K₀ / (N - k) ∑_j e^{2 S_j}`, `R` the set of terms. This is Lemma 6.6.6, for an
arbitrary spin space; `L¹(η^{⊗ A})` must be separable. -/
theorem exists_integral_integral_abs_density_terms_sub_diag_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι) [Nonempty {j // j ∉ A}]
        [TopologicalSpace.SeparableSpace
          (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] (lam : ℝ≥0),
        (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ →
      ∀ (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T),
        Pairwise (Function.onFun Disjoint fun j : (Σ I :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) =>
            j.1.1.1.subtype (· ∉ A)) →
        (∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
          (j.1.1.1.subtype (· ∉ A)).card = p - 1) →
        ∫ ω, ∫ ε, |(∫ ρ, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
            ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
            ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X,
            (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
            Fin (r I.1)) *
            (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card {j // j ∉ A} *
            ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
              exp (2 * Sθ (t j.1.1 j.2)) := by
  set K₀ : ℝ := max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)) with hK₀
  refine ⟨K₀, fun {X T} _ _ {θ} hθm {Sθ} hSm hθ ν _ hU η _ h610 {ι} _ _ A _ _ lam hlam r t hJ hJc =>
    ?_⟩
  have hB := dilutedBanachPropertyC_of_sixteen_mul_le_one.{u, u, max u w₁}
    (E := Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η)) p hθm hSm hθ ν hU η h610
    (Fintype.card {j // j ∉ A})
  have hr := dilutedPropertyC_of_sixteen_mul_le_one.{u, u} p hθm hSm hθ ν hU η h610
    (Fintype.card {j // j ∉ A})
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A},
      Fin (r I.1)), 0 ≤ Sθ (t j.1.1 j.2) := fun j => (abs_nonneg _).trans (hθ _ fun _ => x₀)
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  have hglue : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
      Measurable fun q : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
        θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
          (· ∉ A)).symm q ∘ j.1.1.1.orderEmbOfFin j.1.1.2) := fun j =>
    (hθm' _).comp (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp
      (MeasurableEquiv.measurable _))
  refine (hB.integral_integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum hr hθm hθ rfl lam hlam hJ
    (W := fun j ρ ε => θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
      (· ∉ A)).symm (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2)) (fun j => hglue j) ?_
    (S := fun j => Sθ (t j.1.1 j.2)) ?_).trans ?_
  · intro j ρ ρ' ε hρ
    congr 1
    funext m
    simp only [Function.comp_apply]
    by_cases hm : j.1.1.1.orderEmbOfFin j.1.1.2 m ∈ A
    · rw [piEquivPiSubtypeProd_symm_apply_of_mem A ρ ε hm,
        piEquivPiSubtypeProd_symm_apply_of_mem A ρ' ε hm]
    · have := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ ε ⟨_, hm⟩
      have h' := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ A) ρ' ε ⟨_, hm⟩
      simp only at this h'
      rw [this, h']
      exact hρ ⟨_, hm⟩ (Finset.mem_subtype.2 (Finset.orderEmbOfFin_mem _ _ m))
  · intro j ρ ε
    exact hθ _ _
  · simp only [hJc, sum_const, card_univ, nsmul_eq_mul]
    have hN : (0 : ℝ) < Fintype.card {j // j ∉ A} := Nat.cast_pos.2 Fintype.card_pos
    have hK0 : 0 ≤ K₀ := le_max_of_le_left zero_le_one
    have := two_mul_card_mul_sum_exp_sub_one_le (R := Σ I : {I : {I : Finset ι // I.card = p} //
      ¬ Disjoint I.1 A}, Fin (r I.1)) (p - 1) (S := fun j => Sθ (t j.1.1 j.2)) hS0 hK0 hN
    convert this using 3
    push_cast
    ring

/-- **Lemma 6.4.3 and Proposition 6.6.5 for general spins: the density of the removed spins.** For
`2 ≤ p < N`, a set `A` of `k < N` removed sites, under (6.10) and with rate
`γ = lam binom(N-1, p-1) ≤ γ₀`: the expected `L¹(η^{⊗ A})` distance between the density of the
removed spins under the Gibbs measure of the system on the other sites and the same density under
the product of the marginals of that Gibbs measure is at most
`K (kγ + (kγ)²) / (N - k) · E e^{2S} + 2 (k² (p-1) γ + k γ² + k² (p-1)² γ²) / (N - 1)`: the
good event gives Lemma 6.6.6 and the rare event `Ω` costs at most `2 P(Ω)`. For Ising spins
(`X = ℤˣ`, `η` uniform) the magnetization of Lemma 6.4.3 is the integral of `ε_ℓ` against the
density (`cavityRatio_eq_integral_mul_cavityDensity`), so Lemma 6.4.3 is a corollary. -/
theorem exists_integral_integral_abs_cavityDensity_sub_le (p : ℕ) (hp : 2 ≤ p) (γ₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι),
        A.card < Fintype.card ι → p < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∫ ω, ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
              ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
                (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) ε -
            cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2)
              (Measure.pi fun k : {j // j ∉ A} => ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                  (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k)) ε|
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          K * ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_integral_abs_density_terms_sub_diag_le.{u, w₁, w₂} p γ₀
  refine ⟨8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0, by positivity, ?_⟩
  intro X T _ _ θ hθm Sθ hSm hθ ν _ hUi η _ h610 ι _ _ A hkN hpN _ lam hlam
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  obtain ⟨G, hG⟩ : ∃ G : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
      Measure ({j // j ∉ A} → X), ∀ ω, G ω = (Measure.pi fun _ : {j // j ∉ A} => η).tilted
        (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
          (fun I => (ω (restrictClause A I)).2)) := ⟨_, fun _ => rfl⟩
  simp only [← hG]
  obtain ⟨PM, hPM⟩ : ∃ PM : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) →
      Measure ({j // j ∉ A} → X), ∀ ω, PM ω = Measure.pi fun k : {j // j ∉ A} =>
        (G ω).map (fun σ => σ k) := ⟨_, fun _ => rfl⟩
  simp only [← hPM]
  have hprob : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => by
    rw [hG]
    exact isProbabilityMeasure_tilted_of_ae_le
      (measurable_dilutedEnergy p hθm' _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))
  have hprobPM : ∀ ω, IsProbabilityMeasure (PM ω) := fun ω => by
    have := hprob ω
    have : ∀ k, IsProbabilityMeasure ((G ω).map (fun σ : {j // j ∉ A} → X => σ k)) := fun k =>
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
    rw [hPM]; infer_instance
  have hF0 : ∀ ω, 0 ≤ ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (G ω) ε -
      cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (PM ω) ε|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := fun ω =>
    integral_nonneg fun _ => abs_nonneg _
  have hF2 : ∀ ω, ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (G ω) ε -
      cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (PM ω) ε|
      ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) ≤ 2 := fun ω => by
    have := hprob ω; have := hprobPM ω
    exact integral_abs_cavityDensity_sub_le_two hθm' hθ A η _ _ (G ω) (PM ω)
  have hFm : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ ε, |cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (G ω) ε -
        cavityDensity p θ A η (fun I => (ω I).1) (fun I => (ω I).2) (PM ω) ε|
        ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η) := by
    simp only [hG, hPM]
    exact measurable_integral_abs_cavityDensity_sub hθm hθ A η
  -- the small system
  have hN : Fintype.card {j // j ∉ A} = Fintype.card ι - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hpos : 0 < Fintype.card {j // j ∉ A} := by rw [hN]; omega
  have : Nonempty {j // j ∉ A} := Fintype.card_pos_iff.1 hpos
  have hlam' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ lam.2) hlam
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  obtain ⟨d⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure η
  set d' : ℕ × (ℕ → T) := (0, fun _ => d) with hd'
  have hg : Measurable fun t => exp (2 * Sθ t) := measurable_exp.comp (hSm.const_mul 2)
  have hgi : Integrable (fun t => exp (2 * Sθ t)) ν := by
    refine (integrable_exp_mul_of_integrable_mul_exp (c := 4) hSm.aemeasurable
      (ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)) hUi).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (by nlinarith [(abs_nonneg _).trans (hθ t fun _ => x₀)])
  set Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} with hMm
  set P₁ := Measure.pi (fun _ : Mm => (poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν)) with hP₁
  set C₁ : ℝ := 8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0 / ((Fintype.card ι : ℝ) - A.card) with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := by
      have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast hkN
      linarith
    positivity
  obtain ⟨hhi, hhint⟩ := integrable_and_integral_card_mul_sum_pi_poisson_infinitePi (M := Mm) ν
    (fun _ => lam) hg (fun t => (exp_pos _).le) hgi
  have hBadm : MeasurableSet ((glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
      d')) ⁻¹' removedSitesBad p A) :=
    measurable_glueDisorder_const p A d' (measurableSet_removedSitesBad p A)
  have hfh : ∀ ω₁ ∉ (glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d')) ⁻¹'
      removedSitesBad p A, ∫ ω₀, ∫ ε, |cavityDensity p θ A η
        (fun I => (glueDisorder p A ω₀ ω₁ I).1) (fun I => (glueDisorder p A ω₀ ω₁ I).2)
        (G (glueDisorder p A ω₀ ω₁)) ε - cavityDensity p θ A η
        (fun I => (glueDisorder p A ω₀ ω₁ I).1) (fun I => (glueDisorder p A ω₀ ω₁ I).2)
        (PM (glueDisorder p A ω₀ ω₁)) ε| ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
        C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
          ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) := by
    intro ω₁ hnb
    set ωx := glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d') ω₁ with hωx
    have hωx' : ∀ I : Mm, ωx I.1 = ω₁ I := fun I => glueDisorder_of_not_disjoint p A _ ω₁ I.1 I.2
    obtain ⟨hJ, hJc⟩ := removedSitesBad_blocks p A (show ωx ∉ removedSitesBad p A from hnb)
    have core := hK₀ hθm hSm hθ ν hUi η h610 A lam hlam' (fun I => (ωx I).1) (fun I => (ωx I).2)
      hJ hJc
    refine (le_of_eq ?_).trans (core.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω₀ => ?_)
      refine integral_congr_ae (ae_of_all _ fun ε => ?_)
      simp only
      have hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A →
          (glueDisorder p A ω₀ ω₁ I).1 = (ωx I).1 := fun I hI => by
        rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI, hωx' ⟨I, hI⟩]
      have ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.1 A →
          ∀ k < (glueDisorder p A ω₀ ω₁ I).1, (glueDisorder p A ω₀ ω₁ I).2 k = (ωx I).2 k :=
        fun I hI k _ => by
        rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI, hωx' ⟨I, hI⟩]
      have hres : (fun I => (glueDisorder p A ω₀ ω₁ (restrictClause A I)).1) =
          fun I => (ω₀ I).1 := funext fun I => by
        have := congrFun (glueDisorder_restrictClause p A ω₀ ω₁) I
        simp only [Function.comp_apply] at this
        rw [this]
      have hres2 : (fun I => (glueDisorder p A ω₀ ω₁ (restrictClause A I)).2) =
          fun I => (ω₀ I).2 := funext fun I => by
        have := congrFun (glueDisorder_restrictClause p A ω₀ ω₁) I
        simp only [Function.comp_apply] at this
        rw [this]
      have hGg : G (glueDisorder p A ω₀ ω₁) = (Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) := by
        rw [hG, hres, hres2]
      have hGp0 : IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2))) := by
        rw [← hGg]; exact hprob _
      rw [hPM, hGg, cavityDensity_congr A η hr ht, cavityDensity_congr A η hr ht,
        cavityDensity_pi_marginals hθm' A η _ _ _ ε]
      simp only [cavityDensity, dilutedEnergy_cavity_eq_sum_terms]
    · have hcard : Fintype.card (Σ I : Mm, Fin ((fun I => (ωx I).1) I.1)) =
          ∑ I : Mm, (ω₁ I).1 := by
        rw [Fintype.card_sigma_fin (fun I : Mm => (ωx I.1).1)]
        exact sum_congr rfl fun I _ => by rw [hωx' I]
      have hsum : ∑ j : (Σ I : Mm, Fin ((fun I => (ωx I).1) I.1)),
          exp (2 * Sθ ((fun I => (ωx I).2) j.1.1 j.2)) =
          ∑ I : Mm, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k)) := by
        rw [Finset.sum_sigma_fin_eq_sum_range (fun I : Mm => (ωx I.1).1)
          (fun I k => exp (2 * Sθ ((ωx I.1).2 k)))]
        exact sum_congr rfl fun I _ => by rw [hωx' I]
      rw [hcard, hsum, hN, hC₁]
      have hS0 : 0 ≤ ∑ I : Mm, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k)) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      have hk : ((Fintype.card ι - A.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - A.card := by
        rw [Nat.cast_sub hkN.le]
      rw [hk]
      have hRS : 0 ≤ (∑ I : Mm, (ω₁ I).1 : ℕ) * ∑ I : Mm, ∑ k ∈ range (ω₁ I).1,
          exp (2 * Sθ ((ω₁ I).2 k)) := mul_nonneg (Nat.cast_nonneg _) hS0
      calc _ = (8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀ / ((Fintype.card ι : ℝ) - A.card)) *
            (((∑ I : Mm, (ω₁ I).1 : ℕ) : ℝ) * ∑ I : Mm, ∑ k ∈ range (ω₁ I).1,
              exp (2 * Sθ ((ω₁ I).2 k))) := by push_cast; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hRS
          have hD : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - A.card := by
            have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast hkN
            linarith
          have hmax : K₀ ≤ max K₀ 0 := le_max_left _ _
          have hm0 : (0 : ℝ) ≤ 8 * ((p - 1 : ℕ) : ℝ) ^ 2 := by positivity
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hm0) hD
  have hmain := integral_le_integral_add_mul_measure_glue p A
    ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) _ hF0 hFm hF2 hBadm
    (h := fun ω₁ => C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
          ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))))
    (fun ω₁ => mul_nonneg hC₁0 (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le))) (hhi.const_mul C₁) hfh
  refine hmain.trans ?_
  set γ : ℝ := (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hΛ : ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ≤ A.card * γ := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]
    have := card_filter_not_disjoint_le p A
    have h2 : ((#{I : {I : Finset ι // I.card = p} | ¬ Disjoint I.1 A} : ℕ) : ℝ) ≤
        A.card * ((Fintype.card ι - 1).choose (p - 1) : ℕ) := by exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_right h2 (NNReal.coe_nonneg lam)
    calc _ ≤ _ := h3
      _ = A.card * γ := by rw [hγ]; ring
  have hΛ0 : (0 : ℝ) ≤ ((∑ _ : Mm, lam : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hint : ∫ ω₁, C₁ * (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
      ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) ∂P₁ =
      C₁ * ((((∑ _ : Mm, lam : ℝ≥0) : ℝ) + ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) := by
    rw [integral_const_mul]; congr 1
  have hbad : (P₁ ((glueDisorder p A (fun _ : {J : Finset {j // j ∉ A} // J.card = p} => d')) ⁻¹'
      removedSitesBad p A)) = (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A) :=
    measure_glueDisorder_const_mem_removedSitesBad p A _ d'
  have hbound := measure_removedSites_bad_le ν p A lam hp hpN
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (p : ℝ) < Fintype.card ι := by exact_mod_cast hpN
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hNk : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := by
    have : (A.card : ℝ) < Fintype.card ι := by exact_mod_cast hkN
    linarith
  set Pb := ((Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A)).toReal
    with hPb
  have hPb' : ((Fintype.card ι : ℝ) - 1) * Pb ≤ (A.card : ℝ) ^ 2 * (p - 1) * γ +
      A.card * γ ^ 2 + (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * γ ^ 2 := by
    have h1 := ENNReal.toReal_mono (by finiteness) hbound
    rw [ENNReal.toReal_mul] at h1
    have hc : (Fintype.card ι : ℝ) - 1 = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ENNReal.toReal_natCast] at h1
    simp only [Nat.cast_mul, Nat.cast_pow, hp1] at h1
    convert h1 using 2
    exact hPb
  have hG0 : 0 ≤ ∫ t, exp (2 * Sθ t) ∂ν := integral_nonneg fun t => (exp_pos _).le
  rw [hbad, hint]
  have h1 : C₁ * ((((∑ _ : Mm, lam : ℝ≥0) : ℝ) + ((∑ _ : Mm, lam : ℝ≥0) : ℝ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) ≤ C₁ * (((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) *
        ∫ t, exp (2 * Sθ t) ∂ν) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) hG0) hC₁0
  have h2 : Pb ≤ ((A.card : ℝ) ^ 2 * (p - 1) * γ + A.card * γ ^ 2 +
      (A.card : ℝ) ^ 2 * (p - 1) ^ 2 * γ ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]; linarith
  have h3 : C₁ * (((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) * ∫ t, exp (2 * Sθ t) ∂ν) =
      8 * ((p - 1 : ℕ) : ℝ) ^ 2 * max K₀ 0 * ((A.card : ℝ) * γ + ((A.card : ℝ) * γ) ^ 2) /
        ((Fintype.card ι : ℝ) - A.card) * ∫ t, exp (2 * Sθ t) ∂ν := by
    rw [hC₁]; ring
  calc _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by rw [h3]; ring

end SpinGlasses
