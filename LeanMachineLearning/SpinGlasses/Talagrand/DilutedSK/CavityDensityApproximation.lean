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
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)) =>
            j.1.val.val.subtype (· ∉ A)) →
        (∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
          (j.1.val.val.subtype (· ∉ A)).card = p - 1) →
        ∫ ω, ∫ ε, |(∫ ρ, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
            ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ ρ, (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (ρ, ε) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
            ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : {j // j ∉ A} → {j // j ∉ A} → X,
            (∫ ε, exp (∑ j : (Σ I :
              {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
                (· ∉ A)).symm (fun k => τ k k, ε) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
              ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
            ∂Measure.pi fun _ : {j // j ∉ A} =>
              (Measure.pi fun _ : {j // j ∉ A} => η).tilted
                (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
          ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
          ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * Fintype.card (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
            Fin (r I.val)) *
            (p - 1 : ℕ) ^ 2 * K₀ / Fintype.card {j // j ∉ A} *
            ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
              exp (2 * Sθ (t j.1.val j.2)) := by
  set K₀ : ℝ := max 1 (4 * p * γ₀ * (p * (1 + γ₀) + 1)) with hK₀
  refine ⟨K₀, fun {X T} _ _ {θ} hθm {Sθ} hSm hθ ν _ hU η _ h610 {ι} _ _ A _ _ lam hlam r t hJ hJc =>
    ?_⟩
  have hB := dilutedBanachPropertyC_of_sixteen_mul_le_one.{u, u, max u w₁}
    (E := Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η)) p hθm hSm hθ ν hU η h610
    (Fintype.card {j // j ∉ A})
  have hr := dilutedPropertyC_of_sixteen_mul_le_one.{u, u} p hθm hSm hθ ν hU η h610
    (Fintype.card {j // j ∉ A})
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      Fin (r I.val)), 0 ≤ Sθ (t j.1.val j.2) := fun j => (abs_nonneg _).trans (hθ _ fun _ => x₀)
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  have hglue : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
      Fin (r I.val)),
      Measurable fun q : ({j // j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
        θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
          (· ∉ A)).symm q ∘ j.1.val.val.orderEmbOfFin j.1.val.property) := fun j =>
    (hθm' _).comp (measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp
      (MeasurableEquiv.measurable _))
  refine (hB.integral_integral_abs_gibbs_ratio_sub_diag_le_of_exp_sum hr hθm hθ rfl lam hlam hJ
    (W := fun j ρ ε => θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
      (· ∉ A)).symm (ρ, ε) ∘ j.1.val.val.orderEmbOfFin j.1.val.property)) (fun j => hglue j) ?_
    (S := fun j => Sθ (t j.1.val j.2)) ?_).trans ?_
  · intro j ρ ρ' ε hρ
    congr 1
    funext m
    simp only [Function.comp_apply]
    by_cases hm : j.1.val.val.orderEmbOfFin j.1.val.property m ∈ A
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
      ¬ Disjoint I.val A}, Fin (r I.val)) (p - 1) (S := fun j => Sθ (t j.1.val j.2)) hS0 hK0 hN
    convert this using 3
    push_cast
    ring

/-- The Gibbs measure of the system on the sites outside `A` is a probability measure. -/
theorem isProbabilityMeasure_tilted_dilutedEnergy_restrictClause {p : ℕ}
    {θ : T → (Fin p → X) → ℝ} {Sθ : T → ℝ}
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (η : Measure X)
    [IsProbabilityMeasure η] (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    IsProbabilityMeasure ((Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
      (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2))) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p hθm _ _).aemeasurable
    (C := ∑ I, ∑ k ∈ range (ω (restrictClause A I)).1, Sθ ((ω (restrictClause A I)).2 k))
    (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ σ))

/-- The `L¹(η^{⊗ A})` distance between the densities of the removed spins under the Gibbs measure of
the system on the sites outside `A` and under the product of its marginals. -/
local notation "𝒟[" p ", " θ ", " A ", " η ", " ω "]" =>
  ∫ ε, |cavityDensity p θ A η (fun I => Prod.fst (ω I)) (fun I => Prod.snd (ω I))
        (Measure.tilted (Measure.pi fun _ : {j // j ∉ A} => η) (dilutedEnergy p θ
          (fun I => Prod.fst (ω (restrictClause A I)))
          (fun I => Prod.snd (ω (restrictClause A I))))) ε -
      cavityDensity p θ A η (fun I => Prod.fst (ω I)) (fun I => Prod.snd (ω I))
        (Measure.pi fun k : {j // j ∉ A} => Measure.map (fun σ => σ k)
          (Measure.tilted (Measure.pi fun _ : {j // j ∉ A} => η) (dilutedEnergy p θ
            (fun I => Prod.fst (ω (restrictClause A I)))
            (fun I => Prod.snd (ω (restrictClause A I)))))) ε|
    ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)

/-- **The estimate of Lemma 6.4.3 for fixed data of the clauses meeting `A`.** Off the rare event
`Ω` the mean of the distance over the clauses avoiding `A` is at most
`8 (p - 1)² K₀ / (N - k) R ∑_j e^{2 S_j}`, where `j` runs over the `R` terms of the clauses meeting
`A`. -/
theorem exists_integral_glueDisorder_abs_cavityDensity_sub_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {X : Type w₁} {T : Type w₂} [MeasurableSpace X] [MeasurableSpace T]
      {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ},
      Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν → ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] (A : Finset ι), A.card < Fintype.card ι →
        [TopologicalSpace.SeparableSpace (Lp ℝ 1 (Measure.pi fun _ : {j // ¬ j ∉ A} => η))] →
        ∀ (lam : ℝ≥0), (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1) ≤ γ₀ →
        ∀ (d : ℕ × (ℕ → T))
          (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)),
        glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A →
        ∫ ω₀, 𝒟[p, θ, A, η, glueDisorder p A ω₀ ω₁]
            ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀ / ((Fintype.card ι : ℝ) - A.card) *
            (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
              ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) := by
  obtain ⟨K₀, hK₀⟩ := exists_integral_integral_abs_density_terms_sub_diag_le.{u, w₁, w₂} p γ₀
  refine ⟨max K₀ 0, le_max_right _ _, ?_⟩
  intro X T _ _ θ hθm Sθ hSm hθ ν _ hUi η _ h610 ι _ _ A hkN _ lam hlam d ω₁ hω₁
  have hN : (Fintype.card {j // j ∉ A} : ℝ) = (Fintype.card ι : ℝ) - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub hkN.le]
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := sub_pos.2 (Nat.cast_lt.2 hkN)
  have : Nonempty {j // j ∉ A} := Fintype.card_pos_iff.1 (Nat.cast_pos.1 (hN ▸ hpos))
  have hlam' : (lam : ℝ) * ((Fintype.card {j // j ∉ A} : ℕ) - 1).choose (p - 1) ≤ γ₀ :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.choose_le_choose _
      (Nat.sub_le_sub_right (Fintype.card_subtype_le _) 1))) lam.val_nonneg).trans hlam
  obtain ⟨hJ, hJc⟩ := removedSitesBad_blocks p A hω₁
  have core := hK₀ hθm hSm hθ ν hUi η h610 A lam hlam'
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2) hJ hJc
  refine (integral_congr_ae (ae_of_all _ fun ω₀ => ?_)).trans_le (core.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ε => ?_)
    have hr (I : {I : Finset ι // I.card = p}) (hI : ¬ Disjoint I.val A) :
        glueDisorder p A ω₀ ω₁ I = glueDisorder p A (fun _ => d) ω₁ I := by
      rw [glueDisorder_of_not_disjoint p A _ ω₁ I hI, glueDisorder_of_not_disjoint p A _ ω₁ I hI]
    have hc := cavityDensity_congr (θ := θ) A η (fun I hI => congrArg Prod.fst (hr I hI))
      (fun I hI k _ => congrFun (congrArg Prod.snd (hr I hI)) k)
    simp only [glueDisorder_apply_restrictClause, hc]
    rw [cavityDensity_pi_marginals (θ := θ) (fun t => hθm.comp measurable_prodMk_left) A η _ _ _ ε]
    simp only [cavityDensity, dilutedEnergy_cavity_eq_sum_terms]
  · rw [card_terms_glueDisorder,
      sum_terms_glueDisorder p A (fun _ => d) ω₁ fun t => exp (2 * Sθ t), hN]
    have hS : 0 ≤ ((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
        ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k)) := by positivity
    calc _ = 8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀ / ((Fintype.card ι : ℝ) - A.card) *
          (((∑ I, (ω₁ I).1 : ℕ) : ℝ) *
            ∑ I, ∑ k ∈ range (ω₁ I).1, exp (2 * Sθ ((ω₁ I).2 k))) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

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
          ∂dilutedDisorder ι p ν lam ≤
          K * ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            ((A.card : ℝ) * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1))) ^ 2) /
            (Fintype.card ι - A.card) * ∫ t, exp (2 * Sθ t) ∂ν +
          2 * ((A.card : ℝ) ^ 2 * (p - 1) *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) +
            A.card * ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2 +
            (A.card : ℝ) ^ 2 * (p - 1) ^ 2 *
              ((lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (p - 1)) ^ 2) /
            (Fintype.card ι - 1) := by
  obtain ⟨K₀, hK0, hK₀⟩ := exists_integral_glueDisorder_abs_cavityDensity_sub_le.{u, w₁, w₂} p γ₀
  refine ⟨8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀, by positivity, ?_⟩
  intro X T _ _ θ hθm Sθ hSm hθ ν _ hUi η _ h610 ι _ _ A hkN hpN _ lam hlam
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  obtain ⟨t₀⟩ : Nonempty T := nonempty_of_isProbabilityMeasure ν
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 (t : T) : 0 ≤ Sθ t := (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hgi : Integrable (fun t => exp (2 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 2
      (integrable_mul_exp_mul_of_le hSm.aemeasurable (ae_of_all _ hS0) (by norm_num) hUi)
  have hD : (0 : ℝ) < (Fintype.card ι : ℝ) - A.card := sub_pos.2 (Nat.cast_lt.2 hkN)
  have hN1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 :=
    sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  have hF2 (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) : 𝒟[p, θ, A, η, ω] ≤ 2 := by
    have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ A η ω
    have (k : {j // j ∉ A}) := (Measure.isProbabilityMeasure_map_iff
      (μ := (Measure.pi fun _ : {j // j ∉ A} => η).tilted (dilutedEnergy p θ
        (fun I => (ω (restrictClause A I)).1) (fun I => (ω (restrictClause A I)).2)))
      (measurable_pi_apply k).aemeasurable).2 inferInstance
    exact integral_abs_cavityDensity_sub_le_two hθm' hθ A η _ _ _ _
  obtain ⟨hhi, hhint⟩ := integrable_and_integral_card_mul_sum_pi_poisson_infinitePi
    (M := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) ν (fun _ => lam)
    (hSm.const_mul 2).exp (fun t => (exp_pos _).le) hgi
  have hmain := integral_le_integral_add_mul_measure_glue p A
    ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) _
    (fun ω => integral_nonneg fun _ => abs_nonneg _)
    (measurable_integral_abs_cavityDensity_sub hθm hθ A η) hF2
    (measurable_glueDisorder_const p A (0, fun _ => t₀) (measurableSet_removedSitesBad p A))
    (fun ω₁ => by positivity) (hhi.const_mul _)
    (hK₀ hθm hSm hθ ν hUi η h610 A hkN lam hlam (0, fun _ => t₀))
  refine hmain.trans ?_
  have hbad : (dilutedDisorder ι p ν lam (removedSitesBad p A)).toReal ≤ _ :=
    (le_div_iff₀' hN1).2 (toReal_measure_removedSites_bad_le ν p A lam hp hpN)
  have hG0 : 0 ≤ ∫ t, exp (2 * Sθ t) ∂ν := integral_nonneg fun t => (exp_pos _).le
  rw [integral_const_mul, hhint, mul_div_right_comm (8 * ((p - 1 : ℕ) : ℝ) ^ 2 * K₀) _
    ((Fintype.card ι : ℝ) - A.card), mul_assoc (_ / _)]
  refine add_le_add ?_ ?_
  · have hΛ := sum_rate_not_disjoint_le p A lam
    gcongr
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((congrArg ENNReal.toReal
      (measure_glueDisorder_const_mem_removedSitesBad p A _ _)).trans_le hbad) zero_le_two

end SpinGlasses
