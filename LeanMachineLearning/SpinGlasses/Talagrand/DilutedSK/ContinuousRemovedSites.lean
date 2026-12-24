/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductAverageMeasurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpMarginalDensity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiUpdateNormalizedAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdInfinitePiComp
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling

/-!
# The density of one removed spin under independent cavity densities (continuous spins)

For continuous spins (a probability measure `η` on a measurable space `α`), the cavity densities
`x i ∈ L¹(η)` replace the cavity means of the Ising case. `removedSitesDensity` is Talagrand's `w_ℓ`
of (6.82): the density, with respect to `η`, of the removed spin `ℓ ∈ A` under the product of the
cavity densities `x i`, a probability density in `L¹(η)`. It is the marginal at `ℓ` of the density
(6.154) of all removed spins (`cavityDensity`), and a normalized average of the weight of `ℓ`
(`removedSitesDensity_eq_normalizedProductAverage`), hence measurable in the clause data and the
densities, and a probability density. Off the rare event it is the normalized average of the weight
`ℰ_ℓ` of the terms at `ℓ` (`removedSitesDensity_eq_labelled`, (6.162)), and Lemma 6.6.2 gives the
estimate before (6.91):
`∑_ℓ ‖w_ℓ(x) - w_ℓ(x')‖₁ ≤ ∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} ‖x_i - x'_i‖₁`
(`sum_norm_removedSitesDensity_sub_le`, `sum_edist_removedSitesDensity_le`).

## Main declarations

* `SpinGlasses.removedSiteWeight`, `SpinGlasses.labelledSiteWeight`: the weights.
* `SpinGlasses.removedSitesDensity`: `w_ℓ`.
* `SpinGlasses.measurable_removedSitesDensity`, `SpinGlasses.removedSitesDensity_mem`.
* `SpinGlasses.removedSitesDensity_eq_labelled`: off `Ω`, `w_ℓ = ⟨ℰ_ℓ⟩ / ⟨Av ℰ_ℓ⟩`.
* `SpinGlasses.sum_norm_removedSitesDensity_sub_le`, `SpinGlasses.sum_edist_removedSitesDensity_le`.
* `SpinGlasses.map_removedSitesDensity_comp_marks`: the law of `w` depends on the law of the marks
  only through the law of the functions `θ t`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4 (6.82)-(6.91) and
  Section 6.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped ENNReal NNReal

namespace SpinGlasses



section Removed

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] {α : Type*} [MeasurableSpace α] {p : ℕ}
  {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]

/-- **The weight of the removed site `ℓ`.** The exponential of the energy of the clauses meeting
`A`, evaluated at the configuration glued from the spins `ρ` outside `A` and the spins `ε'` of the
removed sites, with the spin of `ℓ` set to `y` and the other removed spins averaged over `η`. The
density of `σ_ℓ` under the product measure with densities `x` is the normalized average of this
weight (`marginalDensity_cavityDensity_pi_eq`). -/
noncomputable def removedSiteWeight (p : ℕ) (θ : T → (Fin p → α) → ℝ) (A : Finset ι)
    (η : Measure α) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (ℓ : {j // ¬ j ∉ A}) (ρ : {j // j ∉ A} → α)
    (y : α) : ℝ :=
  ∫ ε', exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
      (ρ, Function.update ε' ℓ y))) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)

variable (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
  (A : Finset ι) (ℓ : {j // ¬ j ∉ A})

/-- The weight of a removed site is measurable in `(ρ, y)`. -/
theorem measurable_removedSiteWeight (hθm : ∀ t, Measurable (θ t)) :
    Measurable fun z : ({j // j ∉ A} → α) × α => removedSiteWeight p θ A η r t ℓ z.1 z.2 := by
  have hE : Measurable fun z : (({j // j ∉ A} → α) × α) × ({j // ¬ j ∉ A} → α) =>
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (z.1.1, Function.update z.2 ℓ z.1.2))) :=
    measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
      ((MeasurableEquiv.measurable _).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_update'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
  exact (hE.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : {j // ¬ j ∉ A} => η)).measurable

/-- The weight of a removed site lies between `exp (-C)` and `exp C`, where `C` is the sum of the
bounds of the terms of the clauses meeting `A`. -/
theorem removedSiteWeight_bounds (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ρ : {j // j ∉ A} → α) (y : α) :
    exp (-∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)) ≤
        removedSiteWeight p θ A η r t ℓ ρ y ∧
      removedSiteWeight p θ A η r t ℓ ρ y ≤
        exp (∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)) := by
  have hb : ∀ ε', exp (-∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)) ≤
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (ρ, Function.update ε' ℓ y))) ∧
      exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (ρ, Function.update ε' ℓ y))) ≤
        exp (∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)) := fun ε' => by
    have h := abs_dilutedEnergy_le p θ (fun I => if Disjoint I.val A then 0 else r I) t hθ univ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
        (ρ, Function.update ε' ℓ y))
    rw [abs_le] at h
    exact ⟨exp_le_exp.2 h.1, exp_le_exp.2 h.2⟩
  have hint : Integrable (fun ε' => exp (dilutedEnergy p θ
      (fun I => if Disjoint I.val A then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (ρ, Function.update ε' ℓ y)))) (Measure.pi fun _ : {j // ¬ j ∉ A} => η) :=
    Integrable.of_bound (measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp
      ((MeasurableEquiv.measurable _).comp (measurable_const.prodMk
        (measurable_update'.comp (measurable_id.prodMk measurable_const)))))).aestronglyMeasurable
      (exp (∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k)))
      (ae_of_all _ fun ε' => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact (hb ε').2)
  constructor
  · calc _ = ∫ _ : {j // ¬ j ∉ A} → α, exp (-∑ I, ∑ k ∈ range
          (if Disjoint I.val A then 0 else r I), Sθ (t I k)) ∂(Measure.pi fun _ => η) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun ε' => (hb ε').1
  · calc _ ≤ ∫ _ : {j // ¬ j ∉ A} → α, exp (∑ I, ∑ k ∈ range
          (if Disjoint I.val A then 0 else r I), Sθ (t I k)) ∂(Measure.pi fun _ => η) :=
        integral_mono hint (integrable_const _) fun ε' => (hb ε').2
      _ = _ := by simp

/-- **The marginal of the cavity density under a product of densities is a normalized average.**
Under the product measure with densities `X i` on the sites outside `A`, the density of the removed
spin `ℓ` (the marginal at `ℓ` of the density (6.154) of all removed spins) is the normalized
average, over the densities `X`, of the weight of the removed site `ℓ`. -/
theorem marginalDensity_cavityDensity_pi_eq (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {X : {j // j ∉ A} → Lp ℝ 1 η} (hX0 : ∀ i, 0 ≤ᵐ[η] X i)
    (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    marginalDensity η (cavityDensity p θ A η r t
        (Measure.pi fun k : {j // j ∉ A} => η.withDensity fun y => ENNReal.ofReal (X k y))) ℓ =
      normalizedProductAverage η (removedSiteWeight p θ A η r t ℓ) X := by
  have hμ : IsProbabilityMeasure (Measure.pi fun k : {j // j ∉ A} =>
      η.withDensity fun y => ENNReal.ofReal (X k y)) :=
    isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  set C : ℝ := ∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), Sθ (t I k) with hC
  have hWb := removedSiteWeight_bounds η r t A ℓ hθm hθ
  have hWm : Measurable fun z : ({j // j ∉ A} → α) × α => removedSiteWeight p θ A η r t ℓ z.1 z.2 :=
    measurable_removedSiteWeight η r t A ℓ hθm
  refine Lp.ext ?_
  filter_upwards [coeFn_marginalDensity (integrable_cavityDensity hθm hθ A η r t
      (Measure.pi fun k : {j // j ∉ A} => η.withDensity fun y => ENNReal.ofReal (X k y))) ℓ,
    coeFn_normalizedProductAverage (η := η) hWm (fun ρ y => lt_of_lt_of_le (exp_pos _)
      (hWb ρ y).1) (fun ρ y => (hWb ρ y).2) hX0 hX1] with y h1 h2
  rw [h1, h2]
  set E : ({j // j ∉ A} → α) → ({j // ¬ j ∉ A} → α) → ℝ := fun ρ ε =>
    exp (dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm (ρ, ε))) with hE
  have hEm : Measurable (Function.uncurry E) :=
    measurable_exp.comp ((measurable_dilutedEnergy p hθm _ t).comp (MeasurableEquiv.measurable _))
  have hEb : ∀ ρ ε, exp (-C) ≤ E ρ ε ∧ E ρ ε ≤ exp C := fun ρ ε => by
    have h := abs_dilutedEnergy_le p θ (fun I => if Disjoint I.val A then 0 else r I) t hθ univ
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm (ρ, ε))
    rw [abs_le] at h
    exact ⟨exp_le_exp.2 h.1, exp_le_exp.2 h.2⟩
  have key := integral_update_div_integral_integral_eq η
    (Measure.pi fun k : {j // j ∉ A} => η.withDensity fun y => ENNReal.ofReal (X k y)) hEm
    (exp_pos (-C)) hEb ℓ y
  simp only [cavityDensity]
  exact key

/-- The weight of a removed site is measurable in `(ρ, y)` and jointly in the counts and
parameters of the clauses. -/
theorem measurable_removedSiteWeight_param {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) {r : Ω → {I : Finset ι // I.card = p} → ℕ}
    {t : Ω → {I : Finset ι // I.card = p} → ℕ → T} (hr : Measurable r) (ht : Measurable t) :
    Measurable fun z : Ω × (({j // j ∉ A} → α) × α) =>
      removedSiteWeight p θ A η (r z.1) (t z.1) ℓ z.2.1 z.2.2 := by
  have hcnt : Measurable fun z : (Ω × (({j // j ∉ A} → α) × α)) × ({j // ¬ j ∉ A} → α) =>
      (fun I : {I : Finset ι // I.card = p} => if Disjoint I.val A then 0 else r z.1.1 I) :=
    measurable_pi_iff.2 fun I => by
      by_cases h : Disjoint I.val A
      · simp only [h, ↓reduceIte]; exact measurable_const
      · simp only [h, ↓reduceIte]
        exact (measurable_pi_apply I).comp (hr.comp (measurable_fst.comp measurable_fst))
  have hmk : Measurable fun z : (Ω × (({j // j ∉ A} → α) × α)) × ({j // ¬ j ∉ A} → α) =>
      t z.1.1 := ht.comp (measurable_fst.comp measurable_fst)
  have hcfg : Measurable fun z : (Ω × (({j // j ∉ A} → α) × α)) × ({j // ¬ j ∉ A} → α) =>
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
        (z.1.2.1, Function.update z.2 ℓ z.1.2.2) :=
    (MeasurableEquiv.measurable _).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_update'.comp (measurable_snd.prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hdu := measurable_dilutedEnergy_uncurry (ι := ι) p hθm
  have hen := hdu.comp (hcnt.prodMk (hmk.prodMk hcfg))
  have hE := measurable_exp.comp hen
  exact (hE.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : {j // ¬ j ∉ A} => η)).measurable

end Removed

section Density

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] {α : Type*} [MeasurableSpace α]

/-- **The density `w_ℓ` of the removed spin `ℓ ∈ A` under independent cavity densities `x`
(Talagrand (6.82), continuous spins).** For the clause data `ω₁` of the clauses meeting `A` (the
other clauses are filled with the default `d` and do not enter) and densities `x i ∈ L¹(η)` of the
spins outside `A` (clipped to probability densities, which changes nothing for densities and makes
the function total): the marginal at `ℓ` of the density (6.154) of the removed spins under the
product measure of the densities `x i`. -/
noncomputable def removedSitesDensity (p : ℕ) (θ : T → (Fin p → α) → ℝ) (η : Measure α)
    [IsProbabilityMeasure η] (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (x : {j // j ∉ A} → Lp ℝ 1 η) (ℓ : {j // ¬ j ∉ A}) : Lp ℝ 1 η :=
  marginalDensity η (cavityDensity p θ A η (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2)
    (Measure.pi fun k : {j // j ∉ A} =>
      η.withDensity fun y => ENNReal.ofReal (clipDensity η (x k) y))) ℓ

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  (A : Finset ι) (d : ℕ × (ℕ → T))
  (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
  (x : {j // j ∉ A} → Lp ℝ 1 η) (ℓ : {j // ¬ j ∉ A})

/-- The density `w_ℓ` is the normalized average of the weight of the removed site `ℓ` over the
clipped densities `x`. -/
theorem removedSitesDensity_eq_normalizedProductAverage (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) :
    removedSitesDensity p θ η A d ω₁ x ℓ = normalizedProductAverage η
      (removedSiteWeight p θ A η (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
        (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2) ℓ)
      (fun k => clipDensity η (x k)) :=
  marginalDensity_cavityDensity_pi_eq η _ _ A ℓ hθm hθ
    (X := fun k => clipDensity η (x k)) (fun k => (clipDensity_mem η (x k)).1)
    fun k => (clipDensity_mem η (x k)).2

/-- The density `w_ℓ` is a probability density. -/
theorem removedSitesDensity_mem (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) :
    0 ≤ᵐ[η] removedSitesDensity p θ η A d ω₁ x ℓ ∧
      ∫ y, removedSitesDensity p θ η A d ω₁ x ℓ y ∂η = 1 := by
  rw [removedSitesDensity_eq_normalizedProductAverage η A d ω₁ x ℓ hθm hθ]
  have hWb := removedSiteWeight_bounds η (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2) A ℓ hθm hθ
  have hWm := measurable_removedSiteWeight η (fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (fun I => (glueDisorder p A (fun _ => d) ω₁ I).2) A ℓ hθm
  exact ⟨normalizedProductAverage_nonneg hWm (fun ρ y => lt_of_lt_of_le (exp_pos _) (hWb ρ y).1)
      (fun ρ y => (hWb ρ y).2) (fun k => (clipDensity_mem η (x k)).1)
      fun k => (clipDensity_mem η (x k)).2,
    integral_normalizedProductAverage hWm (fun ρ y => lt_of_lt_of_le (exp_pos _) (hWb ρ y).1)
      (fun ρ y => (hWb ρ y).2) (fun k => (clipDensity_mem η (x k)).1)
      fun k => (clipDensity_mem η (x k)).2⟩

section Measurability

variable [MeasurableSpace T] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **The density `w_ℓ` is measurable** in the clause data and the cavity densities. -/
theorem measurable_removedSitesDensity (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) {Ω : Type*} [MeasurableSpace Ω]
    {ω₁ : Ω → {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)}
    (hω₁ : Measurable ω₁) {X : Ω → {j // j ∉ A} → Lp ℝ 1 η} (hX : Measurable X)
    (ℓ : {j // ¬ j ∉ A}) :
    Measurable fun z => removedSitesDensity p θ η A d (ω₁ z) (X z) ℓ := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hg : Measurable fun z => glueDisorder p A (fun _ => d) (ω₁ z) :=
    (measurable_glueDisorder_const p A d).comp hω₁
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : Ω → {I : Finset ι // I.card = p} → ℕ,
      ∀ z I, cnt z I = (glueDisorder p A (fun _ => d) (ω₁ z) I).1 := ⟨fun z I => _, fun _ _ => rfl⟩
  obtain ⟨mk, hmk⟩ : ∃ mk : Ω → {I : Finset ι // I.card = p} → ℕ → T,
      ∀ z I, mk z I = (glueDisorder p A (fun _ => d) (ω₁ z) I).2 := ⟨fun z I => _, fun _ _ => rfl⟩
  have hr : Measurable cnt := measurable_pi_iff.2 fun I => by
    have : (fun z => cnt z I) = fun z => (glueDisorder p A (fun _ => d) (ω₁ z) I).1 :=
      funext fun z => hcnt z I
    rw [this]
    exact measurable_fst.comp ((measurable_pi_apply I).comp hg)
  have ht : Measurable mk := measurable_pi_iff.2 fun I => by
    have : (fun z => mk z I) = fun z => (glueDisorder p A (fun _ => d) (ω₁ z) I).2 :=
      funext fun z => hmk z I
    rw [this]
    exact measurable_snd.comp ((measurable_pi_apply I).comp hg)
  have hWm := measurable_removedSiteWeight_param η A ℓ hθm hr ht
  obtain ⟨W, hW⟩ : ∃ W : Ω → ({j // j ∉ A} → α) → α → ℝ, ∀ z ρ y,
      W z ρ y = removedSiteWeight p θ A η (cnt z) (mk z) ℓ ρ y := ⟨fun z ρ y => _, fun _ _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Ω → ℝ, ∀ z, C z = ∑ I, ∑ k ∈ range
      (if Disjoint I.val A then 0 else cnt z I), Sθ (mk z I k) := ⟨fun z => _, fun _ => rfl⟩
  have hWm' : Measurable fun q : Ω × (({j // j ∉ A} → α) × α) => W q.1 q.2.1 q.2.2 := by
    have : (fun q : Ω × (({j // j ∉ A} → α) × α) => W q.1 q.2.1 q.2.2) =
        fun q => removedSiteWeight p θ A η (cnt q.1) (mk q.1) ℓ q.2.1 q.2.2 :=
      funext fun q => hW _ _ _
    rw [this]; exact hWm
  have hb : ∀ z ρ y, exp (-C z) ≤ W z ρ y ∧ W z ρ y ≤ exp (C z) := fun z ρ y => by
    rw [hW, hC]
    exact removedSiteWeight_bounds η (cnt z) (mk z) A ℓ hθm' hθ ρ y
  have key := measurable_normalizedProductAverage_clipDensity (η := η) (Θ := Ω) (W := W)
    (M := fun z => exp (C z)) hWm' (fun z ρ y => (exp_pos _).trans_le (hb z ρ y).1)
    fun z ρ y => (hb z ρ y).2
  have hfun : (fun z => removedSitesDensity p θ η A d (ω₁ z) (X z) ℓ) =
      fun z => normalizedProductAverage η (W z) (fun k => clipDensity η (X z k)) := by
    funext z
    rw [removedSitesDensity_eq_normalizedProductAverage η A d (ω₁ z) (X z) ℓ hθm' hθ]
    have h1 : cnt z = fun I => (glueDisorder p A (fun _ => d) (ω₁ z) I).1 := funext (hcnt z)
    have h2 : mk z = fun I => (glueDisorder p A (fun _ => d) (ω₁ z) I).2 := funext (hmk z)
    have h3 : W z = removedSiteWeight p θ A η (cnt z) (mk z) ℓ := funext fun ρ => funext (hW z ρ)
    rw [h3, h1, h2]
  have hpair : Measurable fun z : Ω => (z, X z) := measurable_id.prodMk hX
  have hcomp0 := key.comp hpair
  have hcomp : Measurable fun z : Ω =>
      normalizedProductAverage η (W z) (fun k => clipDensity η (X z k)) := hcomp0
  rw [hfun]
  exact hcomp

end Measurability

section Labelled

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  (A : Finset ι) (r : {I : Finset ι // I.card = p} → ℕ)
  (t : {I : Finset ι // I.card = p} → ℕ → T)
  (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)) →
    {j // ¬ j ∉ A})

/-- **The weight of the terms of the clauses reading the removed site `ℓ`** (Talagrand's `ℰ_ℓ`):
`ℰ_ℓ(ρ, y) = exp ∑_{lab j = ℓ} θ_j (ρ, y)`, where the removed spin of the clause is set to `y`. -/
noncomputable def labelledSiteWeight (θ : T → (Fin p → α) → ℝ) (ℓ : {j // ¬ j ∉ A})
    (ρ : {j // j ∉ A} → α) (y : α) : ℝ :=
  exp (∑ j ∈ univ.filter (lab · = ℓ),
    θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
      (ρ, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))

/-- The glued configuration with the removed spins all set to `y`. -/
theorem measurable_labelledSiteWeight (hθm : ∀ t, Measurable (θ t)) (ℓ : {j // ¬ j ∉ A}) :
    Measurable fun z : ({j // j ∉ A} → α) × α => labelledSiteWeight A r t lab θ ℓ z.1 z.2 := by
  refine measurable_exp.comp (Finset.measurable_sum _ fun j _ => (hθm _).comp ?_)
  exact measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp
    ((MeasurableEquiv.measurable _).comp (measurable_fst.prodMk
      (measurable_pi_iff.2 fun _ => measurable_snd)))

/-- The weight `ℰ_ℓ` lies between `exp (-C)` and `exp C`, `C` the sum of the bounds of all
the terms. -/
theorem labelledSiteWeight_bounds [Nonempty α] (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ℓ : {j // ¬ j ∉ A})
    (ρ : {j // j ∉ A} → α) (y : α) :
    exp (-∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
        Sθ (t j.1.val j.2)) ≤ labelledSiteWeight A r t lab θ ℓ ρ y ∧
      labelledSiteWeight A r t lab θ ℓ ρ y ≤
        exp (∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
          Sθ (t j.1.val j.2)) := by
  have h : |∑ j ∈ univ.filter (lab · = ℓ),
      θ (t j.1.val j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
        (ρ, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property)| ≤
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (r I.val)),
        Sθ (t j.1.val j.2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hθ _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        (abs_nonneg _).trans (hθ _ fun _ => Classical.arbitrary α)))
  exact ⟨exp_le_exp.2 (neg_le_of_abs_le h), exp_le_exp.2 (le_of_abs_le h)⟩

/-- **The density `w_ℓ` is the normalized average of `ℰ_ℓ` off the rare event (6.162).** If every
term of the clauses meeting `A` reads exactly one removed site (the labelling `lab`) and terms
with different labels have disjoint blocks, then for cavity densities `x` the density `w_ℓ` is
the normalized average, over `x`, of the weight of the terms at `ℓ`. -/
theorem removedSitesDensity_eq_labelled [Nonempty α] (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (hr : r = fun I => (glueDisorder p A (fun _ => d) ω₁ I).1)
    (ht : t = fun I => (glueDisorder p A (fun _ => d) ω₁ I).2)
    (hlab : ∀ j a, j.1.val.val.orderEmbOfFin j.1.val.property a ∈ A →
        j.1.val.val.orderEmbOfFin j.1.val.property a = lab j)
    (hdisj : ∀ j j', lab j ≠ lab j' →
      Disjoint (j.1.val.val.subtype (· ∉ A)) (j'.1.val.val.subtype (· ∉ A)))
    (x : {j // j ∉ A} → Lp ℝ 1 η) (hx0 : ∀ i, 0 ≤ᵐ[η] x i) (hx1 : ∀ i, ∫ y, x i y ∂η = 1)
    (ℓ : {j // ¬ j ∉ A}) :
    removedSitesDensity p θ η A d ω₁ x ℓ =
      normalizedProductAverage η (labelledSiteWeight A r t lab θ ℓ) x := by
  have hx' : ∀ k, clipDensity η (x k) = x k := fun k => clipDensity_of_mem ⟨hx0 k, hx1 k⟩
  have hmp : ∀ k, IsProbabilityMeasure (η.withDensity fun y => ENNReal.ofReal (x k y)) :=
    fun k => isProbabilityMeasure_withDensity_ofReal_lp (hx0 k) (hx1 k)
  obtain ⟨m, hm⟩ : ∃ m : {j // j ∉ A} → Measure α, ∀ k,
      m k = η.withDensity fun y => ENNReal.ofReal (x k y) := ⟨fun k => _, fun _ => rfl⟩
  have hmp' : ∀ k, IsProbabilityMeasure (m k) := fun k => by rw [hm]; exact hmp k
  have hmeq : (Measure.pi fun k : {j // j ∉ A} => η.withDensity fun y => ENNReal.ofReal (x k y)) =
      Measure.pi m := by congr 1; funext k; rw [hm]
  have hμ : IsProbabilityMeasure (Measure.pi m) := inferInstance
  have hWm := measurable_labelledSiteWeight A r t lab hθm
  have hWm' := hWm ℓ
  have hWb := labelledSiteWeight_bounds A r t lab hθ
  set Cb : ℝ := ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
    Fin (r I.val)), Sθ (t j.1.val j.2) with hCb
  -- the product structure (6.162)
  have hprod := cavityDensity_pi_eq_prod p A η hθm
    r t lab hlab hdisj m
  obtain ⟨U, hU⟩ : ∃ U : {j // ¬ j ∉ A} → α → ℝ, ∀ ℓ' y, U ℓ' y =
      (∫ ρ, labelledSiteWeight A r t lab θ ℓ' ρ y ∂Measure.pi m) /
        ∫ ρ, ∫ y', labelledSiteWeight A r t lab θ ℓ' ρ y' ∂η ∂Measure.pi m :=
    ⟨fun ℓ' y => _, fun _ _ => rfl⟩
  have hU1 : ∀ ℓ', ∫ y, U ℓ' y ∂η = 1 := fun ℓ' => by
    have h := integral_div_integral_integral_eq_one (Measure.pi m) η
      (F := labelledSiteWeight A r t lab θ ℓ') (by exact hWm ℓ')
      (exp_pos (-Cb)) (fun ρ y => hWb ℓ' ρ y)
    have : U ℓ' = fun y => (∫ ρ, labelledSiteWeight A r t lab θ ℓ' ρ y ∂Measure.pi m) /
        ∫ ρ, ∫ y', labelledSiteWeight A r t lab θ ℓ' ρ y' ∂η ∂Measure.pi m := funext (hU ℓ')
    rw [this]
    exact h.2
  have hcd : ∀ ε, cavityDensity p θ A η r t (Measure.pi m) ε =
      ∏ ℓ', U ℓ' (ε ℓ') := fun ε => by
    rw [hprod ε]
    exact Finset.prod_congr rfl fun ℓ' _ => (hU ℓ' (ε ℓ')).symm
  simp only [removedSitesDensity, hx', hmeq]
  rw [← hr, ← ht]
  refine Lp.ext ?_
  have hmarg := coeFn_marginalDensity (integrable_cavityDensity hθm hθ A η
    r t (Measure.pi m)) ℓ
  have hnpa := coeFn_normalizedProductAverage (η := η) (X := x)
    (W := labelledSiteWeight A r t lab θ ℓ) (hWm ℓ)
    (fun ρ y => lt_of_lt_of_le (exp_pos _) (hWb ℓ ρ y).1) (fun ρ y => (hWb ℓ ρ y).2) hx0 hx1
  filter_upwards [hmarg, hnpa] with y h1 h2
  rw [h1, h2]
  have hfun : (fun ε' : {j // ¬ j ∉ A} → α => cavityDensity p θ A η
      r t (Measure.pi m)
      (Function.update ε' ℓ y)) = fun ε' => ∏ ℓ', U ℓ' (Function.update ε' ℓ y ℓ') :=
    funext fun ε' => hcd _
  rw [hfun, integral_prod_update_eq η U hU1 ℓ y, hU, ← hmeq]
  refine congrArg₂ (· / ·) rfl ?_
  have hFint : Integrable (Function.uncurry fun (ρ : {j // j ∉ A} → α) (y' : α) =>
      labelledSiteWeight A r t lab θ ℓ ρ y') ((Measure.pi m).prod η) :=
    Integrable.of_bound hWm'.aestronglyMeasurable (exp Cb) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      change |labelledSiteWeight A r t lab θ ℓ z.1 z.2| ≤ exp Cb
      rw [abs_of_pos (lt_of_lt_of_le (exp_pos _) (hWb ℓ z.1 z.2).1)]
      exact (hWb ℓ z.1 z.2).2)
  have hsw := integral_integral_swap hFint
  rw [← hmeq] at hsw
  exact hsw

/-- **The oscillation of the weight `ℰ_ℓ` in one cavity spin.** Changing the spin `ρ i` multiplies
`ℰ_ℓ` by at most `exp (o i)`, `o i = ∑_{j at ℓ, i ∈ I_j ∖ A} 2 S_j`. -/
theorem labelledSiteWeight_update_le (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ℓ : {j // ¬ j ∉ A})
    (i : {j // j ∉ A}) (ρ : {j // j ∉ A} → α) (a b y : α) :
    labelledSiteWeight A r t lab θ ℓ (Function.update ρ i a) y ≤
      exp (∑ j ∈ univ.filter (lab · = ℓ),
        if i ∈ j.1.val.val.subtype (· ∉ A) then 2 * Sθ (t j.1.val j.2) else 0) *
        labelledSiteWeight A r t lab θ ℓ (Function.update ρ i b) y := by
  simp only [labelledSiteWeight]
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h : ∑ j ∈ univ.filter (lab · = ℓ), θ (t j.1.val j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (Function.update ρ i a, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property) -
      ∑ j ∈ univ.filter (lab · = ℓ), θ (t j.1.val j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (Function.update ρ i b, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property) ≤
      ∑ j ∈ univ.filter (lab · = ℓ),
        if i ∈ j.1.val.val.subtype (· ∉ A) then 2 * Sθ (t j.1.val j.2) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hi : i ∈ j.1.val.val.subtype (· ∉ A)
    · simp only [hi, ↓reduceIte]
      have h1 := abs_le.1 (hθ (t j.1.val j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (Function.update ρ i a, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
      have h2 := abs_le.1 (hθ (t j.1.val j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (· ∉ A)).symm
          (Function.update ρ i b, fun _ => y) ∘ j.1.val.val.orderEmbOfFin j.1.val.property))
      linarith [h1.1, h1.2, h2.1, h2.2]
    · simp only [hi, ↓reduceIte]
      rw [piEquivPiSubtypeProd_symm_comp_orderEmbOfFin_congr A _ j.1.val.property
        (ρ' := Function.update ρ i b) _ (fun i' hi' => by
          have : i' ≠ i := fun h => hi (h ▸ hi')
          rw [Function.update_of_ne this, Function.update_of_ne this]), sub_self]
  linarith

end Labelled

section Lipschitz

variable {p : ℕ} {θ : T → (Fin p → α) → ℝ} {Sθ : T → ℝ} (η : Measure α) [IsProbabilityMeasure η]
  (A : Finset ι) (d : ℕ × (ℕ → T))

/-- **The estimate before (6.91) for continuous spins.** Off the rare event, for cavity densities
`x, x'`, `∑_ℓ ‖w_ℓ(x) - w_ℓ(x')‖₁` is at most `∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} ‖x_i - x'_i‖₁`
over the terms `j = (I, a)`, `a < r_I`, of the clauses meeting `A`. -/
theorem sum_norm_removedSitesDensity_sub_le [Nonempty α] (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (hω : glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A)
    {x x' : {j // j ∉ A} → Lp ℝ 1 η} (hx0 : ∀ i, 0 ≤ᵐ[η] x i) (hx1 : ∀ i, ∫ y, x i y ∂η = 1)
    (hx0' : ∀ i, 0 ≤ᵐ[η] x' i) (hx1' : ∀ i, ∫ y, x' i y ∂η = 1) :
    ∑ ℓ, ‖removedSitesDensity p θ η A d ω₁ x ℓ - removedSitesDensity p θ η A d ω₁ x' ℓ‖ ≤
      ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, ∑ a ∈ range (ω₁ I).1,
        2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) *
          ∑ i ∈ I.val.val.subtype (· ∉ A), ‖x i - x' i‖ := by
  set ωx := glueDisorder p A (fun _ => d) ω₁ with hωx
  have hωx' : ∀ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, ωx I.val = ω₁ I :=
    fun I => glueDisorder_of_not_disjoint p A _ ω₁ I.val I.property
  obtain ⟨hdisjP, -⟩ := removedSitesBad_blocks p A hω
  obtain ⟨lab, hlab⟩ := exists_label_of_not_mem_removedSitesBad p A hω
  have hdisj : ∀ j j', lab j ≠ lab j' →
      Disjoint (j.1.val.val.subtype (· ∉ A)) (j'.1.val.val.subtype (· ∉ A)) := fun j j' h =>
    hdisjP fun hjj' => h (by rw [hjj'])
  have hWm := measurable_labelledSiteWeight A (fun I => (ωx I).1) (fun I => (ωx I).2) lab hθm
  have hWb := labelledSiteWeight_bounds A (fun I => (ωx I).1) (fun I => (ωx I).2) lab hθ
  set B : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ωx I.val).1) →
      Finset {j // j ∉ A} := fun j => j.1.val.val.subtype (· ∉ A) with hB
  set o : {j // ¬ j ∉ A} → {j // j ∉ A} → ℝ := fun ℓ i =>
    ∑ j ∈ univ.filter (lab · = ℓ), if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) else 0 with ho
  have hℓ : ∀ ℓ : {j // ¬ j ∉ A},
      ‖removedSitesDensity p θ η A d ω₁ x ℓ - removedSitesDensity p θ η A d ω₁ x' ℓ‖ ≤
        ∑ i, (exp (o ℓ i) - 1) * ‖x i - x' i‖ := by
    intro ℓ
    rw [removedSitesDensity_eq_labelled η A (fun I => (ωx I).1) (fun I => (ωx I).2) lab hθm hθ
        d ω₁ rfl rfl hlab hdisj x hx0 hx1 ℓ,
      removedSitesDensity_eq_labelled η A (fun I => (ωx I).1) (fun I => (ωx I).2) lab hθm hθ
        d ω₁ rfl rfl hlab hdisj x' hx0' hx1' ℓ]
    refine norm_normalizedProductAverage_sub_le (η := η) (M := exp (∑ j : (Σ I :
      {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ωx I.val).1),
        Sθ ((ωx j.1.val).2 j.2))) (hWm ℓ) (fun ρ y => lt_of_lt_of_le (exp_pos _) (hWb ℓ ρ y).1)
      (fun ρ y => (hWb ℓ ρ y).2) (o := o ℓ) ?_ hx0 hx1 hx0' hx1'
    intro i σ a b y
    exact labelledSiteWeight_update_le A (fun I => (ωx I).1) (fun I => (ωx I).2) lab hθ ℓ i σ a b y
  have hoi : ∀ ℓ i, o ℓ i * exp (o ℓ i) = ∑ j ∈ univ.filter (lab · = ℓ),
      if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2)) else 0 := by
    intro ℓ i
    by_cases h : ∃ j ∈ univ.filter (lab · = ℓ), i ∈ B j
    · obtain ⟨j₀, hj₀, hij₀⟩ := h
      have hone : ∀ j ∈ univ.filter (lab · = ℓ), j ≠ j₀ → i ∉ B j := fun j _ hne hi =>
        Finset.disjoint_left.1 (hdisjP hne) hi hij₀
      simp only [ho]
      rw [Finset.sum_eq_single_of_mem j₀ hj₀ (fun j hj hne => by simp [hone j hj hne]),
        Finset.sum_eq_single_of_mem j₀ hj₀ (fun j hj hne => by simp [hone j hj hne])]
      simp [hij₀]
    · push Not at h
      simp only [ho]
      rw [Finset.sum_eq_zero (fun j hj => by simp [h j hj]),
        Finset.sum_eq_zero (fun j hj => by simp [h j hj])]
      simp
  have hexp : ∀ ℓ i, exp (o ℓ i) - 1 ≤ o ℓ i * exp (o ℓ i) := fun ℓ i => by
    have h1 := Real.add_one_le_exp (-(o ℓ i))
    have h2 : exp (o ℓ i) * exp (-(o ℓ i)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (o ℓ i)]
  calc ∑ ℓ, ‖removedSitesDensity p θ η A d ω₁ x ℓ - removedSitesDensity p θ η A d ω₁ x' ℓ‖
      ≤ ∑ ℓ, ∑ i, (exp (o ℓ i) - 1) * ‖x i - x' i‖ := Finset.sum_le_sum fun ℓ _ => hℓ ℓ
    _ ≤ ∑ ℓ, ∑ i, (∑ j ∈ univ.filter (lab · = ℓ),
          if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2)) else 0) *
          ‖x i - x' i‖ := Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i _ => by
        rw [← hoi ℓ i]
        exact mul_le_mul_of_nonneg_right (hexp ℓ i) (norm_nonneg _)
    _ = ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, Fin (ωx I.val).1),
          2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2)) *
            ∑ i ∈ B j, ‖x i - x' i‖ := by
        have h1 : ∀ ℓ : {j // ¬ j ∉ A}, ∑ i, (∑ j ∈ univ.filter (lab · = ℓ),
            if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2))
              else 0) *
              ‖x i - x' i‖ = ∑ j ∈ univ.filter (lab · = ℓ), ∑ i,
            (if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2))
              else 0) *
              ‖x i - x' i‖ := fun ℓ => by
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
        rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ]
        rw [Finset.sum_fiberwise univ lab (fun j => ∑ i,
          (if i ∈ B j then 2 * Sθ ((ωx j.1.val).2 j.2) * exp (2 * Sθ ((ωx j.1.val).2 j.2)) else 0) *
            ‖x i - x' i‖)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ = _ := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Fin.sum_univ_eq_sum_range (fun a => 2 * Sθ ((ωx I.val).2 a) *
          exp (2 * Sθ ((ωx I.val).2 a)) * ∑ i ∈ I.val.val.subtype (· ∉ A), ‖x i - x' i‖), hωx' I]

/-- **The trivial bound.** `∑_ℓ ‖w_ℓ(x) - w_ℓ(x')‖₁ ≤ 2 k`: two probability densities per removed
site. -/
theorem sum_edist_removedSitesDensity_le_two (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (x x' : {j // j ∉ A} → Lp ℝ 1 η) :
    ∑ ℓ, edist (removedSitesDensity p θ η A d ω₁ x ℓ) (removedSitesDensity p θ η A d ω₁ x' ℓ) ≤
      2 * Fintype.card {j // ¬ j ∉ A} := by
  calc _ ≤ ∑ _ℓ : {j // ¬ j ∉ A}, (2 : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ =>
        edist_le_two_of_ae_nonneg_of_integral_eq_one
          (removedSitesDensity_mem η A d ω₁ x ℓ hθm hθ).1
          (removedSitesDensity_mem η A d ω₁ x ℓ hθm hθ).2
          (removedSitesDensity_mem η A d ω₁ x' ℓ hθm hθ).1
          (removedSitesDensity_mem η A d ω₁ x' ℓ hθm hθ).2
    _ = _ := by simp [mul_comm]

/-- **The estimate before (6.91), in `ℝ≥0∞`.** Off the rare event, for cavity densities, the
`ℓ¹(L¹(η))` distance of the vectors `w(x)` and `w(x')` is at most
`∑_{i ∈ J} (∑_{j : i ∈ I_j} 2 S_j e^{2 S_j}) ‖x_i - x'_i‖₁`. -/
theorem sum_edist_removedSitesDensity_le [Nonempty α] (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (hω : glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A)
    {x x' : {j // j ∉ A} → Lp ℝ 1 η} (hx0 : ∀ i, 0 ≤ᵐ[η] x i) (hx1 : ∀ i, ∫ y, x i y ∂η = 1)
    (hx0' : ∀ i, 0 ≤ᵐ[η] x' i) (hx1' : ∀ i, ∫ y, x' i y ∂η = 1) :
    ∑ ℓ, edist (removedSitesDensity p θ η A d ω₁ x ℓ) (removedSitesDensity p θ η A d ω₁ x' ℓ) ≤
      ∑ i ∈ removedSitesBlocks p A ω₁, ENNReal.ofReal (∑ I, ∑ a ∈ range (ω₁ I).1,
        if i ∈ I.val.val.subtype (· ∉ A) then
          2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) else 0) * edist (x i) (x' i) := by
  have hS0 : ∀ I a, 0 ≤ Sθ ((ω₁ I).2 a) := fun I a =>
    (abs_nonneg _).trans (hθ _ fun _ => Classical.arbitrary α)
  have hc : ∀ I a, 0 ≤ 2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) := fun I a =>
    mul_nonneg (mul_nonneg zero_le_two (hS0 I a)) (exp_pos _).le
  set w : {j // j ∉ A} → ℝ := fun i => ∑ I, ∑ a ∈ range (ω₁ I).1,
    if i ∈ I.val.val.subtype (· ∉ A) then 2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) else 0
    with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact hc I a
    · exact le_rfl
  have hsupp : ∀ i ∉ removedSitesBlocks p A ω₁, w i = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun a ha => ?_
    refine ite_eq_right_iff.2 fun hiI =>
      (hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, I, ?_, hiI⟩)).elim
    have := Finset.mem_range.1 ha
    omega
  have h1 := sum_norm_removedSitesDensity_sub_le η A d hθm hθ ω₁ hω hx0 hx1 hx0' hx1'
  have h2 : ∑ I, ∑ a ∈ range (ω₁ I).1, 2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) *
      ∑ i ∈ I.val.val.subtype (· ∉ A), ‖x i - x' i‖ = ∑ i, w i * ‖x i - x' i‖ := by
    simp only [hw, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  calc ∑ ℓ, edist (removedSitesDensity p θ η A d ω₁ x ℓ) (removedSitesDensity p θ η A d ω₁ x' ℓ)
      = ENNReal.ofReal (∑ ℓ, ‖removedSitesDensity p θ η A d ω₁ x ℓ -
          removedSitesDensity p θ η A d ω₁ x' ℓ‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ => norm_nonneg _]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (∑ i, w i * ‖x i - x' i‖) := ENNReal.ofReal_le_ofReal (h1.trans_eq h2)
    _ = ∑ i, ENNReal.ofReal (w i) * edist (x i) (x' i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw0 i) (norm_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hw0 i), edist_dist, dist_eq_norm]
    _ = _ := (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        rw [hsupp i hi]; simp).symm

end Lipschitz

end Density

section MarkLaw

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- The law of the densities `w` depends on the marks only through the functions `θ t`. -/
theorem map_removedSitesDensity_comp_marks {T' α : Type*} [MeasurableSpace T'] [MeasurableSpace α]
    {p : ℕ} (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
    [BorelSpace (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    {θ' : T' → (Fin p → α) → ℝ} (hθ'm : Measurable (Function.uncurry θ')) {Sθ' : T' → ℝ}
    (hθ' : ∀ t x, |θ' t x| ≤ Sθ' t) {f : T → T'} (hf : Measurable f) (ν : Measure T)
    [IsProbabilityMeasure ν] (lam : ℝ≥0) (A : Finset ι) (d : ℕ × (ℕ → T))
    (μ : Measure ({j // j ∉ A} → Lp ℝ 1 η)) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod μ).map
        (fun z ℓ => removedSitesDensity p (fun t => θ' (f t)) η A d z.1 z.2 ℓ) =
    ((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν.map f)).prod μ).map
        (fun z ℓ => removedSitesDensity p θ' η A (d.1, f ∘ d.2) z.1 z.2 ℓ) := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hg : Measurable (Prod.map id (f ∘ ·) : ℕ × (ℕ → T) → ℕ × (ℕ → T')) := by fun_prop
  have hG : Measurable fun (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      ℕ × (ℕ → T)) I => Prod.map id (f ∘ ·) (ω₁ I) :=
    measurable_pi_iff.2 fun I => hg.comp (measurable_pi_apply I)
  have hP := Measure.pi_map_pi (μ := fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.val A} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (f := fun _ => Prod.map id (f ∘ ·)) fun _ => hg.aemeasurable
  rw [Measure.map_prod_infinitePi_comp _ _ hf] at hP
  have hF : Measurable fun (z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} →
      ℕ × (ℕ → T')) × ({j // j ∉ A} → Lp ℝ 1 η)) ℓ =>
        removedSitesDensity p θ' η A (d.1, f ∘ d.2) z.1 z.2 ℓ :=
    measurable_pi_iff.2 fun ℓ =>
      measurable_removedSitesDensity η A _ hθ'm hθ' measurable_fst measurable_snd ℓ
  have hprod := Measure.map_prod_map (Measure.pi fun _ : {I : {I : Finset ι // I.card = p} //
    ¬ Disjoint I.val A} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) μ hG
    measurable_id
  rw [Measure.map_id] at hprod
  rw [← hP, hprod, Measure.map_map hF (hG.prodMap measurable_id)]
  refine congrArg (fun F => Measure.map F _) (funext fun z => funext fun ℓ => ?_)
  have hglue : ∀ I, glueDisorder p A (fun _ => (d.1, f ∘ d.2))
      (fun I => Prod.map id (f ∘ ·) (z.1 I)) I =
        Prod.map id (f ∘ ·) (glueDisorder p A (fun _ => d) z.1 I) := fun I => by
    simp only [glueDisorder]; split <;> rfl
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, removedSitesDensity, hglue]
  rfl

end MarkLaw

end SpinGlasses
