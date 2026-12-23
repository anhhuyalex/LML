/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul

/-!
# Tilted measures on products, and two replicas in Euclidean space

* `MeasureTheory.Measure.tilted_prod_tilted`: `μ^f ⊗ ν^g = (μ ⊗ ν)^{f ∘ fst + g ∘ snd}`, for
  s-finite `μ, ν` and any `f, g` (no measurability needed).
* `MeasureTheory.map_pi_fin_two_tilted`: two replicas of a Gibbs measure as a pair.
* `MeasureTheory.count_tilted_prod_uniformOn_tilted`: a Gibbs measure on a finite set with uniform
  marks, tilted by a function of the point and the mark.
* `MeasureTheory.Measure.cond_prod`: `(μ ⊗ ν)[|s × t] = μ[|s] ⊗ ν[|t]`.
* `EuclideanSpace.finTwoProdMeasurableEquiv`: `ℝ^{2 × κ} ≃ ℝ^κ × ℝ^κ`, volume preserving
  (`EuclideanSpace.volume_preserving_finTwoProdMeasurableEquiv`).

Together with `MeasureTheory.MeasurePreserving.integral_tilted_comp` (in `TiltedSmul.lean`) they
identify a two-replica Gibbs measure written on `EuclideanSpace ℝ (Fin 2 × κ)` (an inner product
space, as the Gaussian-concentration arguments need) with the product of two
one-replica Gibbs measures (Talagrand, *Spin Glasses*, Section 4.5, (4.156)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- If `p ↦ exp (f p.1 + g p.2)` is integrable for `μ.prod ν` and `ν ≠ 0`, then `exp f` is
integrable for `μ` (evaluate at one good second coordinate). -/
theorem integrable_exp_fst_of_integrable_exp_add_prod {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] [NeZero ν] {f : α → ℝ} {g : β → ℝ}
    (h : Integrable (fun p : α × β => Real.exp (f p.1 + g p.2)) (μ.prod ν)) :
    Integrable (fun x => Real.exp (f x)) μ := by
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  refine (hy.mul_const (Real.exp (-g y))).congr (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add, add_neg_cancel_right]

/-- **The product of tilted measures is the tilt of the product** by the sum of the tilts. No
measurability or integrability is needed: when one exponential is not integrable, both sides
are `0`. -/
theorem Measure.tilted_prod_tilted {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} :
    (μ.tilted f).prod (ν.tilted g) = (μ.prod ν).tilted fun p => f p.1 + g p.2 := by
  by_cases hf : Integrable (fun x => Real.exp (f x)) μ
  · by_cases hg : Integrable (fun y => Real.exp (g y)) ν
    · have hZ : ∫ p : α × β, Real.exp (f p.1 + g p.2) ∂μ.prod ν =
          (∫ x, Real.exp (f x) ∂μ) * ∫ y, Real.exp (g y) ∂ν := by
        simp_rw [Real.exp_add]
        exact integral_prod_mul (fun x => Real.exp (f x)) fun y => Real.exp (g y)
      rw [Measure.tilted, Measure.tilted, Measure.tilted, hZ,
        prod_withDensity₀ (hf.aemeasurable.div_const _).ennreal_ofReal
          (hg.aemeasurable.div_const _).ennreal_ofReal]
      congr 1
      funext p
      rw [← ENNReal.ofReal_mul (by positivity), Real.exp_add, mul_div_mul_comm]
    · rw [tilted_of_not_integrable hg, Measure.prod_zero]
      rcases eq_zero_or_neZero μ with rfl | _
      · simp
      refine (tilted_of_not_integrable fun h => hg ?_).symm
      exact integrable_exp_fst_of_integrable_exp_add_prod (f := g) (g := f)
        (h.swap.congr (ae_of_all _ fun p => by
          simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, add_comm]))
  · rw [tilted_of_not_integrable hf, Measure.zero_prod]
    rcases eq_zero_or_neZero ν with rfl | _
    · simp
    exact (tilted_of_not_integrable fun h => hf
      (integrable_exp_fst_of_integrable_exp_add_prod h)).symm

/-- The uniform law is the counting measure with a constant density. On an infinite set both
sides are zero. -/
theorem uniformOn_univ_eq_count_tilted {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) :
    uniformOn (Set.univ : Set Ω) = Measure.count.tilted fun _ => c := by
  rw [tilted_const', uniformOn, ProbabilityTheory.cond, Measure.restrict_univ]

/-- **Attaching uniform marks to a Gibbs measure** on a finite set and tilting by a function of the
point and the mark gives the Gibbs measure on the product with the sum of the energies. -/
theorem count_tilted_prod_uniformOn_tilted {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : α → ℝ) (g : α × β → ℝ) :
    ((Measure.count.tilted f).prod (uniformOn (Set.univ : Set β))).tilted g =
      Measure.count.tilted fun x => f x.1 + g x := by
  rw [uniformOn_univ_eq_count_tilted 0, Measure.tilted_prod_tilted, Measure.count_prod_count,
    tilted_tilted .of_finite]
  simp only [add_zero]
  rfl

/-- **Conditioning a product on a rectangle** conditions each factor. -/
theorem Measure.cond_prod {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set α} {t : Set β} :
    (μ.prod ν)[|s ×ˢ t] = μ[|s].prod ν[|t] := by
  simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, smul_smul]
  rw [Measure.prod_prod, ENNReal.mul_inv (Or.inr (measure_ne_top _ _))
    (Or.inl (measure_ne_top _ _)), mul_comm]

/-- **Two replicas as a pair.** The two coordinates of a sample of two replicas of the Gibbs measure
`μ.tilted E` have the law `μ ⊗ μ`, tilted by the sum of the two energies. -/
theorem map_pi_fin_two_tilted {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    (E : S → ℝ) :
    (Measure.pi fun _ : Fin 2 => μ.tilted E).map (fun σ => (σ 0, σ 1)) =
      (μ.prod μ).tilted fun p => E p.1 + E p.2 :=
  (measurePreserving_finTwoArrow (μ.tilted E)).map_eq.trans Measure.tilted_prod_tilted

end MeasureTheory

namespace EuclideanSpace

/-- The measurable equivalence `ℝ^{2 × κ} ≃ ℝ^κ × ℝ^κ`, `z ↦ ((z (0, k))ₖ, (z (1, k))ₖ)`. -/
noncomputable def finTwoProdMeasurableEquiv (κ : Type*) :
    EuclideanSpace ℝ (Fin 2 × κ) ≃ᵐ EuclideanSpace ℝ κ × EuclideanSpace ℝ κ :=
  ((MeasurableEquiv.toLp 2 (Fin 2 × κ → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      ((finTwoEquiv.prodCongr (Equiv.refl κ)).trans (Equiv.boolProdEquivSum κ)))).trans
    ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ κ => ℝ).trans
      ((MeasurableEquiv.toLp 2 (κ → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (κ → ℝ))))

theorem finTwoProdMeasurableEquiv_apply {κ : Type*} (z : EuclideanSpace ℝ (Fin 2 × κ)) :
    finTwoProdMeasurableEquiv κ z =
      (WithLp.toLp 2 fun k => z (0, k), WithLp.toLp 2 fun k => z (1, k)) := by
  ext k
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ)
      ((finTwoEquiv.prodCongr (Equiv.refl κ)).trans (Equiv.boolProdEquivSum κ)) z.ofLp (0, k)
  · exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ)
      ((finTwoEquiv.prodCongr (Equiv.refl κ)).trans (Equiv.boolProdEquivSum κ)) z.ofLp (1, k)

theorem volume_preserving_finTwoProdMeasurableEquiv (κ : Type*) [Fintype κ] :
    MeasurePreserving (finTwoProdMeasurableEquiv κ) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2 × κ)
  have h2 := measurePreserving_piCongrLeft (fun _ : κ ⊕ κ => (volume : Measure ℝ))
    ((finTwoEquiv.prodCongr (Equiv.refl κ)).trans (Equiv.boolProdEquivSum κ))
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ κ => ℝ)
  have h4 := (PiLp.volume_preserving_toLp κ).prod (PiLp.volume_preserving_toLp κ)
  exact ((h4.comp h3).comp h2).comp h1

end EuclideanSpace
