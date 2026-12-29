/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetizationLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMixture
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiArraySums
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# Proposition 6.4.4: replacing the magnetizations of the smaller system by i.i.d. variables

Talagrand's Proposition 6.4.4 compares the law of `v` (the ratio (6.77) under the product of the
marginals of the Gibbs measure of the smaller system, Lemma 6.4.3) with the law of `w` (6.82), the
same ratio under the product measure with independent means `X_i ~ μ_-`. Off the rare event `Ω`
such a function is Lipschitz in the means (or in the densities, for a general spin law) with the
weights `2 S_j e^{2 S_j}` on the blocks `I_j` of the terms, so the mixture coupling
(`transportCost_map_prod_le_of_prod_weights`) bounds the transport cost by
`2 E S e^{2S} · E D(J) + 2k P(Ω)`, where `J = ⋃_j I_j` (`removedSitesBlocks`) and `D(s)` bounds the
`ℓ¹` transport cost between the means `Y = (⟨σ_i⟩_-)` of the smaller system and `μ_-^{⊗ι}` on the
coordinates in `s`. The independence of the marks from the counts (`E_θ`) is the product form
`Pi(Po) ⊗ Pi(ν^ℕ)` of the disorder of the meeting clauses
(`Measure.measurePreserving_pi_prod_infinitePi_curry`).

## Main declarations

* `SpinGlasses.removedSitesBlocks`: the set `J = ⋃_j I_j` of the sites in the blocks of the terms.
* `SpinGlasses.transportCost_map_removedSites_le`: the mixture-coupling bound for a general spin
  space and a general function of the clause data and the means.

Proposition 6.4.4 itself is `transportCost_removedSitesDensity_le` for a general spin law and
`transportCost_cavityRatio_le` for Ising spins.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.5 and
  Proposition 6.4.4, (6.82)–(6.91).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The set `J = ⋃_j I_j`** of the sites outside `A` that lie in the block `I ∖ A` of a clause
`I` meeting `A` that carries a term. -/
def removedSitesBlocks (p : ℕ) (A : Finset ι)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :
    Finset {j // j ∉ A} :=
  univ.filter fun i => ∃ I, (ω₁ I).1 ≠ 0 ∧ i ∈ I.val.val.subtype (· ∉ A)

omit [Fintype ι] in
/-- Membership in the rare event only depends on the counts. -/
theorem mem_removedSitesBad_iff_of_fst_eq (p : ℕ) (A : Finset ι)
    {ω ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)} (h : ∀ I, (ω I).1 = (ω' I).1) :
    ω ∈ removedSitesBad p A ↔ ω' ∈ removedSitesBad p A := by
  simp only [removedSitesBad, Set.mem_ofPred_eq, h]

/-- Off the rare event, a site outside `A` lies in the block of at most one term. -/
theorem sum_ite_mem_blocks_le_one (p : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (hω : glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A) (i : {j // j ∉ A}) :
    ∑ I, (if i ∈ I.val.val.subtype (· ∉ A) then (ω₁ I).1 else 0) ≤ 1 := by
  set ωx := glueDisorder p A (fun _ => d) ω₁ with hωx
  have hωx' : ∀ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}, ωx I.val = ω₁ I :=
    fun I => glueDisorder_of_not_disjoint p A _ ω₁ I.val I.property
  simp only [removedSitesBad, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not,
    not_le] at hω
  obtain ⟨-, hb, hc⟩ := hω
  set S := univ.filter fun I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
    i ∈ I.val.val.subtype (· ∉ A) ∧ (ω₁ I).1 ≠ 0 with hS
  have hone : ∀ I ∈ S, (ω₁ I).1 ≤ 1 := fun I hI => by
    have := hb I.val
    rw [hωx' I] at this
    by_contra h
    exact I.property (this (by omega))
  have hcard : S.card ≤ 1 := by
    refine Finset.card_le_one.2 fun I hI I' hI' => ?_
    by_contra hne
    obtain ⟨hI1, hI2⟩ := Finset.mem_filter.1 hI
    obtain ⟨hI1', hI2'⟩ := Finset.mem_filter.1 hI'
    have hne' : I.val ≠ I'.val := fun h => hne (Subtype.ext h)
    have h0 : (ωx I.val).1 ≠ 0 := by rw [hωx' I]; exact hI2.2
    have h0' : (ωx I'.val).1 ≠ 0 := by rw [hωx' I']; exact hI2'.2
    have hd := hc I.val I'.val hne' h0 h0' I.property I'.property
    rw [Finset.disjoint_left] at hd
    exact hd (Finset.mem_sdiff.2 ⟨Finset.mem_subtype.1 hI2.1, i.property⟩)
      (Finset.mem_sdiff.2 ⟨Finset.mem_subtype.1 hI2'.1, i.property⟩)
  calc ∑ I, (if i ∈ I.val.val.subtype (· ∉ A) then (ω₁ I).1 else 0)
      = ∑ I ∈ S, (ω₁ I).1 := by
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases h1 : i ∈ I.val.val.subtype (· ∉ A) <;> by_cases h2 : (ω₁ I).1 = 0 <;> simp [h1, h2]
    _ ≤ ∑ _I ∈ S, 1 := Finset.sum_le_sum hone
    _ ≤ 1 := by simpa using hcard

omit [Fintype ι] in
/-- Gluing with a constant only reads the counts of the clauses meeting `A`. -/
theorem fst_glueDisorder_congr (p : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T))
    {ω₁ ω₁' : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)}
    (h : ∀ I, (ω₁ I).1 = (ω₁' I).1) (I : {I : Finset ι // I.card = p}) :
    (glueDisorder p A (fun _ => d) ω₁ I).1 = (glueDisorder p A (fun _ => d) ω₁' I).1 := by
  by_cases hI : Disjoint I.val A
  · simp [glueDisorder, hI]
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact h _

section Coupling

variable [MeasurableSpace T]

/-- **The mean weight of a site off the rare event.** Let the counts `n` of the clauses meeting `A`
be outside the rare event. For a nonnegative function `g` of a mark, the mean over i.i.d. marks of
the sum of `g` over the terms whose block contains the site `i` is at most the mean of `g`: at most
one term contributes. -/
theorem lintegral_ofReal_sum_sum_ite_mem_blocks_le (p : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T))
    (ν : Measure T) [IsProbabilityMeasure ν] {g : T → ℝ} (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (n : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder p A (fun _ => d) (fun I => (n I, d.2)) ∉ removedSitesBad p A)
    (i : {j // j ∉ A}) :
    ∫⁻ τ, ENNReal.ofReal (∑ I, ∑ a ∈ range (n I),
        if i ∈ I.val.val.subtype (· ∉ A) then g (τ (I, a)) else 0)
        ∂Measure.infinitePi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} × ℕ =>
          ν) ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂ν := by
  have h0 (I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) (t : T) :
      0 ≤ if i ∈ I.val.val.subtype (· ∉ A) then g t else 0 := by split_ifs <;> simp [hg0]
  simp only [ENNReal.ofReal_sum_of_nonneg fun I _ => Finset.sum_nonneg fun a _ => h0 I _,
    ENNReal.ofReal_sum_of_nonneg fun a _ => h0 _ _, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  rw [Measure.lintegral_sum_sum_range_ite_infinitePi ν hg.ennreal_ofReal n]
  exact mul_le_of_le_one_left' (by exact_mod_cast sum_ite_mem_blocks_le_one p A d _ hn i)

/-- The sum of a measurable function of the marks over the terms whose block contains the site `i`
is measurable in the counts and the marks. -/
theorem measurable_sum_sum_ite_mem_blocks (p : ℕ) (A : Finset ι) {g : T → ℝ} (hg : Measurable g)
    (i : {j // j ∉ A}) :
    Measurable fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ) ×
        ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} × ℕ → T) =>
      ∑ I, ∑ a ∈ range (z.1 I), if i ∈ I.val.val.subtype (· ∉ A) then g (z.2 (I, a)) else 0 := by
  have h := Measure.measurable_sum_sum_range
    (g := fun (I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}) t =>
      if i ∈ I.val.val.subtype (· ∉ A) then g t else 0)
    fun I => Measurable.ite (.const _) hg measurable_const
  exact h

/-- **The mixture coupling for the removed sites, for a general spin space.** Let `F ω₁ x` be a
function of the clause data `ω₁ ~ ⊗_{I meeting A} (Po(lam) ⊗ ν^ℕ)` of the clauses meeting `A` and
of the variables `x` of the sites outside `A`, with values in a metric space `X`. Two values of `F`
are at `ℓ¹` distance at most `2 k`, and off the rare event `F ω₁` is Lipschitz with the weights
`2 S e^{2S}` on the blocks of the terms, for variables in a set `C`. If `D s` bounds the `ℓ¹`
transport cost between two laws `νY` and `μ'^{⊗}` of the variables on the coordinates in `s`, then
the two laws of `F` are at transport cost at most `2 E[S e^{2S}] E D(J) + 2 k P(Ω)`, with `J` the
union of the blocks. -/
theorem transportCost_map_removedSites_le (p : ℕ) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hS0 : ∀ t, 0 ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {F : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) →
      ({j // j ∉ A} → X) → {j // ¬ j ∉ A} → X} (hFm : Measurable (Function.uncurry F))
    (htwo : ∀ ω₁ x y, ∑ ℓ, edist (F ω₁ x ℓ) (F ω₁ y ℓ) ≤
      2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞)) {C : Set X}
    (hlip : ∀ ω₁, glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A →
      ∀ x y, (∀ i, x i ∈ C) → (∀ i, y i ∈ C) → ∑ ℓ, edist (F ω₁ x ℓ) (F ω₁ y ℓ) ≤
        ∑ i ∈ removedSitesBlocks p A ω₁, ENNReal.ofReal (∑ I, ∑ a ∈ range (ω₁ I).1,
          if i ∈ I.val.val.subtype (· ∉ A) then 2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a))
          else 0) * edist (x i) (y i))
    (νY : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure νY] (hνY : ∀ᵐ x ∂νY, ∀ i, x i ∈ C)
    (μ' : Measure X) [IsProbabilityMeasure μ'] (hμ' : ∀ᵐ x ∂μ', x ∈ C)
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → X) × ({j // j ∉ A} → X) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i)) νY
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod νY).map
        (Function.uncurry F))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map (Function.uncurry F)) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  set P₁ : Measure ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ) :=
    Measure.pi fun _ => poissonMeasure lam
  set P₂ : Measure ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} × ℕ → T) :=
    Measure.infinitePi fun _ => ν
  set Pp : Measure ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :=
    Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hPp
  -- the counts and the marks are independent
  have hmap : MeasurePreserving (fun z I => (z.1 I, fun j => z.2 (I, j))) (P₁.prod P₂) Pp :=
    Measure.measurePreserving_pi_prod_infinitePi_curry (K := ℕ) (poissonMeasure lam) ν
  have hcnt : MeasurePreserving (fun ω₁ I => (ω₁ I).1) Pp P₁ :=
    measurePreserving_pi _ _ fun _ => measurePreserving_fst
  have hrelaw (R : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure R] :
      (Pp.prod R).map (Function.uncurry F) = ((P₁.prod P₂).prod R).map
        (Function.uncurry fun z x => F (fun I => (z.1 I, fun j => z.2 (I, j))) x) := by
    have h1 := hmap.prod (MeasurePreserving.id R)
    rw [← h1.map_eq, Measure.map_map hFm h1.measurable]
    rfl
  -- the rare event depends only on the counts
  set S : Set ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ) :=
    {n | glueDisorder p A (fun _ => d) (fun I => (n I, d.2)) ∈ removedSitesBad p A}
  have hS (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) :
      glueDisorder p A (fun _ => d) ω₁ ∈ removedSitesBad p A ↔ (fun I => (ω₁ I).1) ∈ S :=
    mem_removedSitesBad_iff_of_fst_eq p A (fst_glueDisorder_congr p A d fun _ => rfl)
  have hSm' : MeasurableSet S := .of_discrete
  have hg : Measurable fun t => 2 * Sθ t * exp (2 * Sθ t) := by fun_prop
  have hW := lintegral_ofReal_two_mul_exp_eq hS0 ν hint
  rw [hrelaw νY, hrelaw]
  refine (transportCost_map_prod_le_of_prod_weights_off_set
    (F := fun z x => F (fun I => (z.1 I, fun j => z.2 (I, j))) x)
    (J := fun n => removedSitesBlocks p A fun I => (n I, d.2))
    (c := fun z => ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ)) (C := {x | ∀ i, x i ∈ C}) P₁ P₂
    (measurable_of_countable _)
    (hFm.comp ((hmap.measurable.comp measurable_fst).prodMk measurable_snd)) (by fun_prop)
    (w := fun n τ i => ENNReal.ofReal (∑ I, ∑ a ∈ range (n I),
      if i ∈ I.val.val.subtype (· ∉ A) then 2 * Sθ (τ (I, a)) * exp (2 * Sθ (τ (I, a))) else 0))
    (fun i => (measurable_sum_sum_ite_mem_blocks p A hg i).ennreal_ofReal) hSm'
    ENNReal.ofReal_ne_top (fun z _ x _ y _ => htwo _ x y)
    (fun z hz x hx y hy => hlip _ (by rwa [hS]) x y hx hy)
    (fun n hn i _ => (lintegral_ofReal_sum_sum_ite_mem_blocks_le p A d ν hg
      (fun t => mul_nonneg (mul_nonneg zero_le_two (hS0 t)) (exp_pos _).le) n hn i).trans_eq hW)
    νY _ hνY (Measure.ae_forall_pi_of_ae μ' hμ') hD).trans_eq ?_
  rw [← hcnt.lintegral_comp (measurable_of_countable _), ← hcnt.measure_preimage
    hSm'.nullMeasurableSet, dilutedDisorder,
    ← measure_glueDisorder_const_mem_removedSitesBad p A _ d]
  congr 3
  exact Set.ext fun ω₁ => (hS ω₁).symm

end Coupling

end SpinGlasses
