/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Integrals along measure preserving maps, and exchangeable families

* `MeasurePreserving.integral_comp_of_aestronglyMeasurable`: `∫ g (f x) dμ = ∫ g dν` for a
  measure preserving `f`, without a measurable embedding.
* `integral_comp_eq_of_perm_equivariant_of_stronglyMeasurable`,
  `integral_comp_eq_of_perm_equivariant`: if every permutation of the index set is implemented by
  a measure preserving map of the base space, `F_i ∘ φ = F_{π i}`, then `𝔼 G(F_i)` does not
  depend on `i` (the "symmetry between sites" step of Talagrand's Corollary 1.7.8).
* `integral_eq_integral_average_of_measurePreserving`: then the integral of one term is the integral
  of the average of all terms.
* `integral_integral_average_eq_of_measurePreserving`: the same for the mean of a random measure.
-/

@[expose] public section

namespace MeasureTheory

/-- Integral of a function composed with a measure-preserving map. Unlike
`MeasurePreserving.integral_comp` this needs no measurable embedding, which coordinate projections
are not. -/
theorem MeasurePreserving.integral_comp_of_aestronglyMeasurable {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν :=
  calc ∫ x, g (f x) ∂μ = ∫ y, g y ∂(Measure.map f μ) :=
        (integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])).symm
    _ = ∫ y, g y ∂ν := by rw [hf.map_eq]

/-- If a measure preserving map carries the observable `F i` to `F j` almost everywhere, then
`∫ G (F i) = ∫ G (F j)`, for observables in any measurable space and `G` vector-valued. -/
theorem integral_comp_eq_of_measurePreserving_ae_eq {Ω α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {X Y : Ω → α} {G : α → E}
    {φ : Ω → Ω} (hφ : MeasurePreserving φ P P) (h : ∀ᵐ ω ∂P, X (φ ω) = Y ω)
    (hG : AEStronglyMeasurable (fun ω => G (X ω)) P) :
    ∫ ω, G (X ω) ∂P = ∫ ω, G (Y ω) ∂P :=
  (hφ.integral_comp_of_aestronglyMeasurable (g := fun ω => G (X ω)) hG).symm.trans
    (integral_congr_ae (h.mono fun _ h => congrArg G h))

/-- Simultaneous changes of variables in the disorder and every replica preserve an
iterated average when the conditional product laws agree after transport. -/
theorem integral_integral_pi_comp_eq_of_measurePreserving
    {Ω R V : Type*} [MeasurableSpace Ω] [Fintype R]
    {X : R → Type*} [∀ r, MeasurableSpace (X r)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Measure Ω} (G : Ω → (r : R) → Measure (X r)) [∀ d r, SigmaFinite (G d r)]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T P P) (π : ∀ r, X r ≃ᵐ X r)
    (hG : ∀ᵐ d ∂P, ∀ r, G (T d) r = (G d r).map (π r)) (F : (∀ r, X r) → V) :
    (∫ d, ∫ σ, F σ ∂(Measure.pi (G d)) ∂P) =
      ∫ d, ∫ σ, F (fun r => π r (σ r)) ∂(Measure.pi (G d)) ∂P := by
  rw [← hT.integral_comp T.measurableEmbedding (g := fun d =>
    ∫ σ, F σ ∂(Measure.pi (G d)))]
  refine integral_congr_ae (hG.mono fun d hd => ?_)
  have hp : MeasurePreserving (MeasurableEquiv.piCongrRight π)
      (Measure.pi (G d)) (Measure.pi (G (T d))) :=
    measurePreserving_pi _ _ fun r => ⟨(π r).measurable, (hd r).symm⟩
  exact (hp.integral_comp (MeasurableEquiv.piCongrRight π).measurableEmbedding F).symm

/-- **Exchangeability.**  If for every permutation `π` of the index type there is a measure
preserving `φ` with `F i (φ ω) = F (π i) ω`, then `∫ G (F i)` is the same for all `i`. The
observables `F i` take values in any measurable space and `G` is a strongly measurable function
into any real normed space. -/
theorem integral_comp_eq_of_perm_equivariant_of_stronglyMeasurable {Ω ι β E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} (F : ι → Ω → β) (hF : ∀ i, Measurable (F i)) {G : β → E}
    (hG : StronglyMeasurable G)
    (hsymm : ∀ π : Equiv.Perm ι, ∃ φ : Ω → Ω, MeasurePreserving φ P P ∧
      ∀ i ω, F i (φ ω) = F (π i) ω) (i j : ι) :
    ∫ ω, G (F i ω) ∂P = ∫ ω, G (F j ω) ∂P := by
  classical
  obtain ⟨φ, hφ, hφF⟩ := hsymm (Equiv.swap j i)
  refine (integral_comp_eq_of_measurePreserving_ae_eq (X := F j) (Y := F i) (G := G) hφ
    (ae_of_all _ fun ω => ?_) (hG.comp_measurable (hF j)).aestronglyMeasurable).symm
  rw [hφF, Equiv.swap_apply_left]

/-- **Exchangeability.**  If for every permutation `π` of the index type there is a measure
preserving `φ` with `F i (φ ω) = F (π i) ω`, then `∫ G (F i)` is the same for all `i`. The
observables `F i` take values in any measurable space; see
`integral_comp_eq_of_perm_equivariant_of_stronglyMeasurable` for vector-valued `G`. -/
theorem integral_comp_eq_of_perm_equivariant {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω}
    (F : ι → Ω → β) (hF : ∀ i, Measurable (F i)) {G : β → ℝ}
    (hG : Measurable G)
    (hsymm : ∀ π : Equiv.Perm ι, ∃ φ : Ω → Ω, MeasurePreserving φ P P ∧
      ∀ i ω, F i (φ ω) = F (π i) ω) (i j : ι) :
    ∫ ω, G (F i ω) ∂P = ∫ ω, G (F j ω) ∂P :=
  integral_comp_eq_of_perm_equivariant_of_stronglyMeasurable F hF hG.stronglyMeasurable hsymm i j

/-- **Averaging over an exchangeable family.** If for every index `i` there is a measure preserving
`φ` with `F j (φ ω) = F i ω`, then the integral of the one term `F j` is the integral of the average
of all terms. Only `F j` is assumed integrable. A factor that does not change under the maps `φ` can
be part of `F`. -/
theorem integral_eq_integral_average_of_measurePreserving {Ω ι E : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}
    {F : ι → Ω → E} {j : ι} (hF : Integrable (F j) P)
    (hsymm : ∀ i, ∃ φ : Ω → Ω, MeasurePreserving φ P P ∧ ∀ ω, F j (φ ω) = F i ω) :
    ∫ ω, F j ω ∂P = ∫ ω, (Fintype.card ι : ℝ)⁻¹ • ∑ i, F i ω ∂P := by
  have hi (i : ι) : Integrable (F i) P ∧ ∫ ω, F i ω ∂P = ∫ ω, F j ω ∂P := by
    obtain ⟨φ, hφ, h⟩ := hsymm i
    simp only [← hφ.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable, h, and_true]
    exact (hφ.integrable_comp_of_integrable hF).congr (.of_forall h)
  have : Nonempty ι := ⟨j⟩
  rw [integral_smul, integral_finsetSum _ fun i _ => (hi i).1,
    Finset.sum_congr rfl fun i _ => (hi i).2,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The integral of an almost everywhere strongly measurable function of two distinct
replicas, valued in any real normed space, agrees with its integral under the product law. -/
theorem integral_pi_pair_eq_prod_of_aestronglyMeasurable {α J E : Type*}
    [MeasurableSpace α] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) [IsProbabilityMeasure ν] {x y : J} (hxy : x ≠ y)
    (φ : α → α → E) (hφ : AEStronglyMeasurable (fun p : α × α => φ p.1 p.2) (ν.prod ν)) :
    ∫ σ : J → α, φ (σ x) (σ y) ∂(Measure.pi fun _ : J => ν) =
      ∫ p : α × α, φ p.1 p.2 ∂(ν.prod ν) := by
  exact (TauCeti.measurePreserving_eval_pair (fun _ : J => ν)
    hxy).integral_comp_of_aestronglyMeasurable hφ

/-- **Averaging over an exchangeable family, for a random measure.** Let `ν` be a random measure on
`X`. If for every index `i` there are a measure preserving map `S` of the randomness and a map `T`
of `X` such that `ν (S a)` is the image of `ν a` under `T` and `Θ j (S a) (T x) = Θ i a x`, then the
mean of the average of all `Θ i` is the mean of the one term `Θ j`. -/
theorem integral_integral_average_eq_of_measurePreserving {A X ι E : Type*} [MeasurableSpace A]
    [MeasurableSpace X] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Measure A}
    {ν : A → Measure X} {Θ : ι → A → X → E} {j : ι} (hi : ∀ i a, Integrable (Θ i a) (ν a))
    (ho : Integrable (fun a => ∫ x, Θ j a x ∂ν a) Q)
    (hsymm : ∀ i, ∃ (S : A → A) (T : X → X), MeasurePreserving S Q Q ∧ Measurable T ∧
      (∀ a, ν (S a) = (ν a).map T) ∧ ∀ a x, Θ j (S a) (T x) = Θ i a x) :
    ∫ a, ∫ x, (Fintype.card ι : ℝ)⁻¹ • ∑ i, Θ i a x ∂ν a ∂Q = ∫ a, ∫ x, Θ j a x ∂ν a ∂Q := by
  simp only [integral_smul, integral_finsetSum _ fun i _ => hi i _]
  rw [← integral_smul]
  refine (integral_eq_integral_average_of_measurePreserving
    (F := fun i a => ∫ x, Θ i a x ∂ν a) ho fun i => ?_).symm
  obtain ⟨S, T, hS, hT, hν, hΘ⟩ := hsymm i
  refine ⟨S, hS, fun a => ?_⟩
  have h := hi j (S a)
  rw [hν] at h
  rw [hν, integral_map hT.aemeasurable h.aestronglyMeasurable]
  simp only [hΘ]

end MeasureTheory
