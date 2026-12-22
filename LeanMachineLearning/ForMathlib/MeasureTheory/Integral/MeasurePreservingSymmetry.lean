/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi

/-!
# Integrals along measure preserving maps, and exchangeable families

* `MeasurePreserving.integral_comp_of_aestronglyMeasurable`: `∫ g (f x) dμ = ∫ g dν` for a
  measure preserving `f`, without a measurable embedding.
* `integral_comp_eq_of_perm_equivariant_of_stronglyMeasurable`,
  `integral_comp_eq_of_perm_equivariant`: if every permutation of the index set is implemented by
  a measure preserving map of the base space, `F_i ∘ φ = F_{π i}`, then `𝔼 G(F_i)` does not
  depend on `i` (the "symmetry between sites" step of Talagrand's Corollary 1.7.8).
* `integral_eq_integral_average_of_perm_equivariant`: then the integral of one term is the integral
  of the average of all terms.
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

/-- **Averaging over an exchangeable family.** If for every permutation `π` of the finite index
type there is a measure preserving `φ` with `F i (φ ω) = F (π i) ω`, then the integral of one term
`F j` is the integral of the average of all terms. A factor that does not change under the maps `φ`
can be part of `F`. -/
theorem integral_eq_integral_average_of_perm_equivariant {Ω ι E : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {F : ι → Ω → E}
    (hF : ∀ i, Integrable (F i) P)
    (hsymm : ∀ π : Equiv.Perm ι, ∃ φ : Ω → Ω, MeasurePreserving φ P P ∧
      ∀ i ω, F i (φ ω) = F (π i) ω) (j : ι) :
    ∫ ω, F j ω ∂P = ∫ ω, (Fintype.card ι : ℝ)⁻¹ • ∑ i, F i ω ∂P := by
  classical
  have h (i : ι) : ∫ ω, F i ω ∂P = ∫ ω, F j ω ∂P := by
    obtain ⟨φ, hφ, hφF⟩ := hsymm (Equiv.swap i j)
    rw [← hφ.integral_comp_of_aestronglyMeasurable (hF i).aestronglyMeasurable]
    simp only [hφF, Equiv.swap_apply_left]
  have : Nonempty ι := ⟨j⟩
  rw [integral_smul, integral_finsetSum _ fun i _ => hF i, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Two distinct coordinates of a product probability measure have the product law. The
measures and the state spaces can depend on the coordinate.  The index set can be infinite in
`ProbabilityTheory.measurePreserving_eval_pair_infinitePi`. -/
theorem measurePreserving_eval_pair {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun σ : ∀ k, X k => (σ i, σ j)) (Measure.pi μ) ((μ i).prod (μ j)) :=
  Measure.infinitePi_eq_pi μ ▸ ProbabilityTheory.measurePreserving_eval_pair_infinitePi μ hij

/-- The integral of an almost everywhere strongly measurable function of two distinct
replicas, valued in any real normed space, agrees with its integral under the product law. -/
theorem integral_pi_pair_eq_prod_of_aestronglyMeasurable {α J E : Type*}
    [MeasurableSpace α] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) [IsProbabilityMeasure ν] {x y : J} (hxy : x ≠ y)
    (φ : α → α → E) (hφ : AEStronglyMeasurable (fun p : α × α => φ p.1 p.2) (ν.prod ν)) :
    ∫ σ : J → α, φ (σ x) (σ y) ∂(Measure.pi fun _ : J => ν) =
      ∫ p : α × α, φ p.1 p.2 ∂(ν.prod ν) := by
  exact (measurePreserving_eval_pair (fun _ : J => ν) hxy).integral_comp_of_aestronglyMeasurable hφ

end MeasureTheory
