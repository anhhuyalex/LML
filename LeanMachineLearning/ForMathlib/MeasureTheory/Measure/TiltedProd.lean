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

/-!
# Tilted measures on products, and two replicas in Euclidean space

* `MeasureTheory.Measure.tilted_prod_tilted`: `μ^f ⊗ ν^g = (μ ⊗ ν)^{f ∘ fst + g ∘ snd}`.
* `MeasureTheory.Measure.cond_prod`: `(μ ⊗ ν)[|s × t] = μ[|s] ⊗ ν[|t]`.
* `MeasureTheory.MeasurePreserving.integral_tilted_comp`: integrals against tilted measures are
  transported along measure-preserving equivalences.
* `EuclideanSpace.finTwoProdMeasurableEquiv`: `ℝ^{2 × κ} ≃ ℝ^κ × ℝ^κ`, volume preserving
  (`EuclideanSpace.volume_preserving_finTwoProdMeasurableEquiv`).

Together they identify a two-replica Gibbs measure written on `EuclideanSpace ℝ (Fin 2 × κ)` (an
inner product space, as the Gaussian-concentration arguments need) with the product of two
one-replica Gibbs measures (Talagrand, *Spin Glasses*, Section 4.5, (4.156)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- **The product of tilted measures is the tilt of the product** by the sum of the tilts. -/
theorem Measure.tilted_prod_tilted {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (μ.tilted f).prod (ν.tilted g) = (μ.prod ν).tilted fun p => f p.1 + g p.2 := by
  simp only [Measure.tilted]
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  have hZ : ∫ p : α × β, Real.exp (f p.1 + g p.2) ∂μ.prod ν =
      (∫ x, Real.exp (f x) ∂μ) * ∫ y, Real.exp (g y) ∂ν := by
    simp_rw [Real.exp_add]
    exact integral_prod_mul (fun x => Real.exp (f x)) fun y => Real.exp (g y)
  rw [hZ]
  congr 1
  funext p
  rw [← ENNReal.ofReal_mul (by positivity), Real.exp_add]
  congr 1
  ring

/-- **Conditioning a product on a rectangle** conditions each factor. -/
theorem Measure.cond_prod {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set α} {t : Set β} :
    (μ.prod ν)[|s ×ˢ t] = μ[|s].prod ν[|t] := by
  simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, smul_smul]
  rw [Measure.prod_prod, ENNReal.mul_inv (Or.inr (measure_ne_top _ _))
    (Or.inl (measure_ne_top _ _)), mul_comm]

/-- **Integrals against a tilted measure along a measure-preserving equivalence.** -/
theorem MeasurePreserving.integral_tilted_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (F : β → ℝ)
    (Φ : β → E) : ∫ x, Φ (e x) ∂μ.tilted (fun x => F (e x)) = ∫ y, Φ y ∂ν.tilted F := by
  rw [integral_tilted, integral_tilted]
  have hZ : ∫ x, Real.exp (F (e x)) ∂μ = ∫ y, Real.exp (F y) ∂ν :=
    he.integral_comp' (fun y => Real.exp (F y))
  rw [hZ]
  exact he.integral_comp' (fun y => (Real.exp (F y) / ∫ y, Real.exp (F y) ∂ν) • Φ y)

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
