/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.BlockwiseProductRatio
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiDisjointSupports

/-!
# The product structure of the density of removed spins

For a product measure on `ρ` and weights whose dependence on `ρ` is through pairwise disjoint
blocks, the density `⟨∏_l F_l(·, ε_l)⟩ / ⟨∫ ∏_l F_l⟩` of the removed spins is the product of the
one-site densities (`MeasureTheory.integral_prod_div_integral_integral_prod_eq_prod`, and for an
exponential of a sum over terms grouped by label,
`MeasureTheory.integral_exp_sum_div_integral_integral_exp_sum_eq_prod`): Talagrand's (6.162).
`MeasureTheory.integral_div_integral_integral_eq_one` shows that each one-site factor of a bounded
positive weight is a probability density.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι X Y L : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [Fintype L]

/-- **The product structure (6.162).** For a product measure `Measure.pi μ` on `ρ`, a probability
`η` on the spin `y` and factors `F l ρ y` of which `F l` depends on `ρ` only through the block `J l`
(blocks pairwise disjoint), the density `∫ ∏_l F_l(ρ, ε_l) dρ / ∫∫ ∏_l F_l(ρ, ε'_l) dρ dη^{⊗ L}(ε')`
of the removed spins `ε` is the product over `l` of the one-site densities
`∫ F_l(ρ, ε_l) dρ / ∫∫ F_l(ρ, y) dρ dη(y)`. Only measurability is needed. -/
theorem integral_prod_div_integral_integral_prod_eq_prod (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (η : Measure Y) [IsProbabilityMeasure η]
    (J : L → Finset ι) (hJ : Pairwise (Function.onFun Disjoint J)) (F : L → (ι → X) → Y → ℝ)
    (hF : ∀ l, Measurable (Function.uncurry (F l)))
    (hFJ : ∀ l ρ ρ' y, (∀ i ∈ J l, ρ i = ρ' i) → F l ρ y = F l ρ' y) (ε : L → Y) :
    (∫ ρ, ∏ l, F l ρ (ε l) ∂Measure.pi μ) /
        (∫ ρ, ∫ ε', ∏ l, F l ρ (ε' l) ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ) =
      ∏ l, (∫ ρ, F l ρ (ε l) ∂Measure.pi μ) / ∫ ρ, ∫ y, F l ρ y ∂η ∂Measure.pi μ := by
  have hnum := integral_pi_prod_of_disjoint_supports μ J (fun l ρ => F l ρ (ε l)) Finset.univ
    (fun _ _ _ _ h => hJ h) (fun l _ => (hF l).comp (measurable_id.prodMk measurable_const))
    (fun l _ ρ ρ' h => hFJ l ρ ρ' _ h)
  have hden := integral_integral_prod_pi_eq_prod_integral μ η J hJ (fun _ _ => 1) F
    (fun l => (measurable_const.mul (hF l)).comp
      (show Measurable fun p : (ι → X) × Y => (p.1, p.2) from measurable_id)) hFJ
  simp only [one_mul] at hden
  rw [hnum, hden, Finset.prod_div_distrib]

section GroupedTerms

variable {T : Type*} [Fintype T] [DecidableEq L]

/-- **The product structure (6.162) for an exponential of a sum over terms grouped by label.** The
same for `F l = exp ∑_{lab j = l} W j`, the terms `j` carrying a label `lab j` (the removed site
whose spin `ε (lab j)` it reads), a block `B j`, and a measurable weight `W j ρ y` depending on `ρ`
only through `B j`; terms with different labels have disjoint blocks. -/
theorem integral_exp_sum_div_integral_integral_exp_sum_eq_prod (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (η : Measure Y) [IsProbabilityMeasure η]
    (lab : T → L) (B : T → Finset ι) (hB : ∀ j j', lab j ≠ lab j' → Disjoint (B j) (B j'))
    (W : T → (ι → X) → Y → ℝ) (hW : ∀ j, Measurable (Function.uncurry (W j)))
    (hWB : ∀ j ρ ρ' y, (∀ i ∈ B j, ρ i = ρ' i) → W j ρ y = W j ρ' y) (ε : L → Y) :
    (∫ ρ, Real.exp (∑ j, W j ρ (ε (lab j))) ∂Measure.pi μ) /
        (∫ ρ, ∫ ε', Real.exp (∑ j, W j ρ (ε' (lab j))) ∂(Measure.pi fun _ : L => η)
          ∂Measure.pi μ) =
      ∏ l, (∫ ρ, Real.exp (∑ j ∈ Finset.univ.filter (lab · = l), W j ρ (ε l)) ∂Measure.pi μ) /
        ∫ ρ, ∫ y, Real.exp (∑ j ∈ Finset.univ.filter (lab · = l), W j ρ y) ∂η ∂Measure.pi μ := by
  classical
  set F : L → (ι → X) → Y → ℝ := fun l ρ y =>
    Real.exp (∑ j ∈ Finset.univ.filter (lab · = l), W j ρ y) with hF
  have hprod : ∀ (ρ : ι → X) (ε : L → Y),
      ∏ l, F l ρ (ε l) = Real.exp (∑ j, W j ρ (ε (lab j))) := by
    intro ρ ε
    simp only [hF, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ lab (fun j => W j ρ (ε (lab j)))]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hFm : ∀ l, Measurable (Function.uncurry (F l)) := fun l =>
    Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hW j)
  have key := integral_prod_div_integral_integral_prod_eq_prod μ η
    (fun l => Finset.univ.filter fun i => ∃ j, lab j = l ∧ i ∈ B j) (fun l l' hll' => by
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, hij⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨j', hj', hij'⟩ := (Finset.mem_filter.1 hi').2
      exact Finset.disjoint_left.1 (hB j j' (by rw [hj, hj']; exact hll')) hij hij') F hFm
    (fun l ρ ρ' y h => by
      simp only [hF]
      congr 1
      refine Finset.sum_congr rfl fun j hj => hWB j ρ ρ' y fun i hi => h i ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, (Finset.mem_filter.1 hj).2, hi⟩) ε
  simp only [hprod] at key
  exact key

end GroupedTerms

section Density

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
  (η : Measure Y) [IsProbabilityMeasure η]

/-- **A normalized average of a bounded positive weight is a probability density.** For a jointly
measurable `F` with `0 < c ≤ F ≤ C`, the function `y ↦ ∫ F z y dμ / ∫∫ F z y' dη dμ` is nonnegative,
integrable and has integral `1` against `η`. -/
theorem integral_div_integral_integral_eq_one {F : Z → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) {c C : ℝ} (hc : 0 < c)
    (hFb : ∀ z y, c ≤ F z y ∧ F z y ≤ C) :
    Integrable (fun y => (∫ z, F z y ∂μ) / ∫ z, ∫ y', F z y' ∂η ∂μ) η ∧
    ∫ y, (∫ z, F z y ∂μ) / ∫ z, ∫ y', F z y' ∂η ∂μ ∂η = 1 := by
  have hint : Integrable (Function.uncurry F) (μ.prod η) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      change |F p.1 p.2| ≤ C
      rw [abs_of_pos (hc.trans_le (hFb p.1 p.2).1)]; exact (hFb _ _).2)
  have hZ : ∫ z, ∫ y', F z y' ∂η ∂μ = ∫ y, ∫ z, F z y ∂μ ∂η :=
    integral_integral_swap hint
  have hZpos : 0 < ∫ z, ∫ y', F z y' ∂η ∂μ := by
    have h1 : c ≤ ∫ z, ∫ y', F z y' ∂η ∂μ := by
      calc c = ∫ _ : Z, c ∂μ := by simp
        _ ≤ _ := integral_mono (integrable_const _) hint.integral_prod_left (fun z => by
          calc c = ∫ _ : Y, c ∂η := by simp
            _ ≤ _ := integral_mono (integrable_const _)
              (Integrable.of_bound
                (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
                (ae_of_all _ fun y' => by
                  rw [Real.norm_eq_abs]
                  change |F z y'| ≤ C
                  rw [abs_of_pos (hc.trans_le (hFb z y').1)]
                  exact (hFb _ _).2))
              fun y' => (hFb z y').1)
    exact hc.trans_le h1
  refine ⟨hint.integral_prod_right.div_const _, ?_⟩
  rw [integral_div, ← hZ, div_self hZpos.ne']

end Density

end MeasureTheory
