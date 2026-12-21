/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetizationLaw
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMixture
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiArraySums

/-!
# Proposition 6.4.4: replacing the magnetizations of the smaller system by i.i.d. variables

Talagrand's Proposition 6.4.4 compares the law of `v` (the ratio (6.77) under the product of the
marginals of the Gibbs measure of the smaller system, Lemma 6.4.3) with the law of `w` (6.82), the
same ratio under the product measure with independent means `X_i ~ μ_-`. Off the rare event `Ω`
the ratio is Lipschitz in the means with the weights `2 S_j e^{2 S_j}` on the blocks `I_j` of the
terms (`sum_abs_removedSitesField_sub_le`), so the mixture coupling
(`transportCost_map_prod_le_of_prod_weights`) bounds the transport cost by
`2 E S e^{2S} · E D(J) + 2k P(Ω)`, where `J = ⋃_j I_j` (`removedSitesBlocks`) and `D(s)` bounds the
`ℓ¹` transport cost between the means `Y = (⟨σ_i⟩_-)` of the smaller system and `μ_-^{⊗ι}` on the
coordinates in `s`. The independence of the marks from the counts (`E_θ`) is the product form
`Pi(Po) ⊗ Pi(ν^ℕ)` of the disorder of the meeting clauses
(`Measure.map_pi_prod_infinitePi_curry`).

## Main declarations

* `SpinGlasses.removedSitesBlocks`: the set `J = ⋃_j I_j` of the sites in the blocks of the terms.
* `SpinGlasses.transportCost_map_removedSites_le`: the mixture-coupling bound for a general spin
  space and a general function of the clause data and the means.
* `SpinGlasses.transportCost_removedSitesField_le`: the mixture-coupling bound for `w(ω₁, ·)`.
* `SpinGlasses.transportCost_cavityRatio_le`: Proposition 6.4.4 for the law of `v` over the
  disorder of all clauses.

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

/-- The trivial bound: `∑_ℓ |w_ℓ(x) - w_ℓ(y)| ≤ 2 k`. -/
theorem edist_removedSitesField_le_two (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (A : Finset ι)
    (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (x y : {j // j ∉ A} → ℝ) :
    ∑ ℓ, edist (removedSitesField p θ A d ω₁ x ℓ) (removedSitesField p θ A d ω₁ y ℓ) ≤
      2 * Fintype.card {j // ¬ j ∉ A} := by
  have hb : ∀ z : {j // j ∉ A} → ℝ, ∀ ℓ, |removedSitesField p θ A d ω₁ z ℓ| ≤ 1 := by
    intro z ℓ
    have := fun k => isProbabilityMeasure_spinLaw (abs_max_neg_min_left_le zero_le_one (z k))
    exact abs_cavityRatio_le_one p θ A (not_not.1 ℓ.property) _ _ _
  calc _ ≤ ∑ _ℓ : {j // ¬ j ∉ A}, (2 : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ => by
        rw [edist_dist, Real.dist_eq]
        have h1 := abs_le.1 (hb x ℓ)
        have h2 := abs_le.1 (hb y ℓ)
        have : |removedSitesField p θ A d ω₁ x ℓ - removedSitesField p θ A d ω₁ y ℓ| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        calc ENNReal.ofReal _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
          _ = 2 := by simp
    _ = _ := by simp [mul_comm]

/-- **The estimate before (6.91), in `ℝ≥0∞`.** Off the rare event, the `ℓ¹` distance of the
vectors `w(x)` and `w(y)` is at most `∑_{i ∈ J} (∑_{j : i ∈ I_j} 2 S_j e^{2 S_j}) |x_i - y_i|`. -/
theorem sum_edist_removedSitesField_le (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) (d : ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T))
    (hω : glueDisorder p A (fun _ => d) ω₁ ∉ removedSitesBad p A) (x y : {j // j ∉ A} → ℝ) :
    ∑ ℓ, edist (removedSitesField p θ A d ω₁ x ℓ) (removedSitesField p θ A d ω₁ y ℓ) ≤
      ∑ i ∈ removedSitesBlocks p A ω₁, ENNReal.ofReal (∑ I, ∑ a ∈ range (ω₁ I).1,
        if i ∈ I.val.val.subtype (· ∉ A) then
          2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) else 0) * edist (x i) (y i) := by
  have hS0 : ∀ I a, 0 ≤ Sθ ((ω₁ I).2 a) := fun I a => (abs_nonneg _).trans (hθ _ fun _ => 1)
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
  have h1 := sum_abs_removedSitesField_sub_le p θ hθ A d ω₁ hω x y
  have h2 : ∑ I, ∑ a ∈ range (ω₁ I).1, 2 * Sθ ((ω₁ I).2 a) * exp (2 * Sθ ((ω₁ I).2 a)) *
      ∑ i ∈ I.val.val.subtype (· ∉ A), |x i - y i| = ∑ i, w i * |x i - y i| := by
    simp only [hw, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  calc ∑ ℓ, edist (removedSitesField p θ A d ω₁ x ℓ) (removedSitesField p θ A d ω₁ y ℓ)
      = ENNReal.ofReal (∑ ℓ, |removedSitesField p θ A d ω₁ x ℓ -
          removedSitesField p θ A d ω₁ y ℓ|) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ => abs_nonneg _]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (∑ i, w i * |x i - y i|) := ENNReal.ofReal_le_ofReal (h1.trans_eq h2)
    _ = ∑ i, ENNReal.ofReal (w i) * edist (x i) (y i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw0 i) (abs_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hw0 i), edist_dist, Real.dist_eq]
    _ = _ := (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        rw [hsupp i hi]; simp).symm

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
  let Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A}
  set P₁ : Measure (Mm → ℕ) := Measure.pi fun _ : Mm => poissonMeasure lam with hP₁
  set P₂ : Measure (Mm × ℕ → T) := Measure.infinitePi fun _ : Mm × ℕ => ν with hP₂
  set Pp : Measure (Mm → ℕ × (ℕ → T)) := Measure.pi fun _ : Mm =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hPp
  set reg : (Mm → ℕ) × (Mm × ℕ → T) → Mm → ℕ × (ℕ → T) := fun z I => (z.1 I, fun j => z.2 (I, j))
    with hreg
  have hmap : MeasurePreserving reg (P₁.prod P₂) Pp :=
    Measure.measurePreserving_pi_prod_infinitePi_curry (K := ℕ) (poissonMeasure lam) ν
  have hregm : Measurable reg := hmap.measurable
  have hFm' : Measurable (Function.uncurry fun (z : (Mm → ℕ) × (Mm × ℕ → T))
      (x : {j // j ∉ A} → X) => F (reg z) x) :=
    hFm.comp ((hregm.comp measurable_fst).prodMk measurable_snd)
  have hrelaw (R : Measure ({j // j ∉ A} → X)) [IsProbabilityMeasure R] :
      ((P₁.prod P₂).prod R).map (Function.uncurry fun z x => F (reg z) x) =
        (Pp.prod R).map (Function.uncurry F) := by
    have h1 := hmap.prod (MeasurePreserving.id R)
    rw [← h1.map_eq, Measure.map_map hFm h1.measurable]
    rfl
  rw [← hrelaw νY, ← hrelaw (Measure.pi fun _ : {j // j ∉ A} => μ')]
  set badSet : Set (Mm → ℕ × (ℕ → T)) := glueDisorder p A (fun _ => d) ⁻¹' removedSitesBad p A
    with hbadSet
  have hbadm : MeasurableSet badSet :=
    measurable_glueDisorder_const p A d (measurableSet_removedSitesBad p A)
  set cc : T → ℝ := fun t => 2 * Sθ t * exp (2 * Sθ t) with hcc
  have hcc0 : ∀ t, 0 ≤ cc t := fun t =>
    mul_nonneg (mul_nonneg zero_le_two (hS0 t)) (exp_pos _).le
  have hccm : Measurable cc := (measurable_const.mul hSm).mul
    (Real.measurable_exp.comp (measurable_const.mul hSm))
  set wR : (Mm → ℕ × (ℕ → T)) → {j // j ∉ A} → ℝ := fun ω₁ i => ∑ I, ∑ a ∈ range (ω₁ I).1,
    if i ∈ I.val.val.subtype (· ∉ A) then cc ((ω₁ I).2 a) else 0 with hwR
  set w : (Mm → ℕ) → (Mm × ℕ → T) → {j // j ∉ A} → ℝ≥0∞ := fun n τ i =>
    (reg ⁻¹' badSetᶜ).indicator (fun z => ENNReal.ofReal (wR (reg z) i)) (n, τ) with hw
  set B : (Mm → ℕ) × (Mm × ℕ → T) → ℝ≥0∞ := fun z =>
    (reg ⁻¹' badSet).indicator (fun _ => 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞)) z with hB
  set J : (Mm → ℕ) → Finset {j // j ∉ A} := fun n =>
    removedSitesBlocks p A (fun I => (n I, d.2)) with hJ
  set W : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (cc t) ∂ν with hW
  have hWtop : W ≠ ⊤ := by
    have := (hint.const_mul 2).lintegral_lt_top
    refine this.ne_top |> fun h => ?_
    simpa [hW, hcc, mul_assoc] using h
  have hJm : Measurable J := measurable_of_countable J
  have hcm : Measurable fun z : ({j // ¬ j ∉ A} → X) × ({j // ¬ j ∉ A} → X) =>
      ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd))
  have hwRm : ∀ i, Measurable fun z : (Mm → ℕ) × (Mm × ℕ → T) => wR (reg z) i := by
    intro i
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun τ : Mm × ℕ → T => ∑ I, ∑ a ∈ range (n I),
      if i ∈ I.val.val.subtype (· ∉ A) then cc (τ (I, a)) else 0
    refine Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun a _ => ?_
    by_cases h : i ∈ I.val.val.subtype (· ∉ A)
    · simp only [h, ↓reduceIte]
      exact hccm.comp ((measurable_pi_apply (I, a)).comp measurable_id)
    · simp [h]
  have hwm : ∀ i, Measurable fun z : (Mm → ℕ) × (Mm × ℕ → T) => w z.1 z.2 i := fun i =>
    (ENNReal.measurable_ofReal.comp (hwRm i)).indicator (hregm hbadm.compl)
  have hBm : Measurable B := measurable_const.indicator (hregm hbadm)
  have hFG : ∀ (z : (Mm → ℕ) × (Mm × ℕ → T)), ∀ x ∈ {x | ∀ i, x i ∈ C}, ∀ y ∈ {x | ∀ i, x i ∈ C},
      ∑ ℓ, edist (F (reg z) x ℓ) (F (reg z) y ℓ) ≤
        ∑ i ∈ J z.1, w z.1 z.2 i * edist (x i) (y i) + B z := by
    intro z x hx y hy
    by_cases hz : reg z ∈ badSet
    · have hB' : B z = 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞) := by
        simp only [hB]
        exact Set.indicator_of_mem (by exact hz) _
      have hw0 : ∀ i, w z.1 z.2 i = 0 := fun i => by
        simp only [hw]
        exact Set.indicator_of_notMem (by simpa using hz) _
      simp only [hw0, zero_mul, Finset.sum_const_zero, zero_add, hB']
      exact htwo (reg z) x y
    · have hB' : B z = 0 := by
        simp only [hB]
        exact Set.indicator_of_notMem (by exact hz) _
      have hw' : ∀ i, w z.1 z.2 i = ENNReal.ofReal (wR (reg z) i) := fun i => by
        simp only [hw]
        exact Set.indicator_of_mem (by exact hz) _
      simp only [hw', hB', add_zero]
      exact hlip (reg z) hz x y hx hy
  have hwJ : ∀ n, ∀ i ∈ J n, ∫⁻ τ, w n τ i ∂P₂ ≤ W := by
    intro n i _
    set ω₀ : Mm → ℕ × (ℕ → T) := fun I => (n I, d.2) with hω₀
    have hiff : ∀ τ, reg (n, τ) ∈ badSet ↔ ω₀ ∈ badSet := fun τ =>
      mem_removedSitesBad_iff_of_fst_eq p A (fst_glueDisorder_congr p A d (fun I => rfl))
    by_cases hn : ω₀ ∈ badSet
    · have : ∀ τ, w n τ i = 0 := fun τ => by
        simp only [hw]
        exact Set.indicator_of_notMem (by simpa using (hiff τ).2 hn) _
      simp [this]
    · have hne : ∀ τ, w n τ i = ∑ I, ∑ a ∈ range (n I),
          if i ∈ I.val.val.subtype (· ∉ A) then ENNReal.ofReal (cc (τ (I, a))) else 0 := by
        intro τ
        have hmem : (n, τ) ∈ reg ⁻¹' badSetᶜ := by simpa using fun h => hn ((hiff τ).1 h)
        simp only [hw]
        rw [Set.indicator_of_mem hmem]
        simp only [hwR, reg]
        rw [ENNReal.ofReal_sum_of_nonneg fun I _ => Finset.sum_nonneg fun a _ => by
          split_ifs
          · exact hcc0 _
          · exact le_rfl]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => by
          split_ifs
          · exact hcc0 _
          · exact le_rfl]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      simp only [hne]
      rw [Measure.lintegral_sum_sum_range_ite_infinitePi ν (hccm.ennreal_ofReal) n]
      have hcount := sum_ite_mem_blocks_le_one p A d ω₀ hn i
      calc _ ≤ (1 : ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (cc t) ∂ν := by
            gcongr
            exact_mod_cast hcount
        _ = W := one_mul _
  have hμC : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ A} => μ'), ∀ i, y i ∈ C :=
    Measure.ae_forall_pi_of_ae μ' hμ'
  have key := transportCost_map_prod_le_of_prod_weights_of_ae_mem P₁ P₂ hJm hFm' hcm hwm hBm hWtop
    hFG hwJ νY (Measure.pi fun _ : {j // j ∉ A} => μ') hνY hμC hD
  refine key.trans ?_
  have hWeq : W = ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) :=
    lintegral_ofReal_two_mul_exp_eq hS0 ν hint
  have hDm : Measurable fun n => D (J n) := (measurable_of_finite D).comp hJm
  have hcnt : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => fun I => (ω₁ I).1 :=
    measurable_pi_iff.2 fun I => measurable_fst.comp (measurable_pi_apply I)
  have hDI : ∫⁻ n, D (J n) ∂P₁ = ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂Pp := by
    have hf : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => D (removedSitesBlocks p A ω₁) :=
      hDm.comp hcnt
    rw [← hmap.map_eq, lintegral_map hf hregm]
    exact ((measurePreserving_fst (μ := P₁) (ν := P₂)).lintegral_comp hDm).symm
  have hBI : ∫⁻ z, B z ∂P₁.prod P₂ = 2 * Fintype.card {j // ¬ j ∉ A} *
      dilutedDisorder ι p ν lam (removedSitesBad p A) := by
    rw [dilutedDisorder, ← measure_glueDisorder_const_mem_removedSitesBad p A _ d]
    simp only [hB]
    rw [lintegral_indicator_const (hregm hbadm)]
    congr 1
    rw [← Measure.map_apply hregm hbadm, hmap.map_eq]
  rw [hBI, hDI, hWeq]

/-- **Proposition 6.4.4, mixture coupling for `w(ω₁, ·)`.** Let `ν` be the law of the marks, with
`|θ_t| ≤ S(t)` and `S e^{2S}` integrable, `ω₁ ~ ⊗_{I meeting A} (Po(lam) ⊗ ν^ℕ)` the clause data
of the clauses meeting `A`, `νY` a probability measure on the means of the sites outside `A` (the
law of `Y = (⟨σ_i⟩_-)`) and `μ'` the law `μ_-`. If `D s` bounds the `ℓ¹` transport cost between
`νY` and `μ'^{⊗}` on the coordinates in `s`, the laws of `w(ω₁, Y)` and `w(ω₁, X)`,
`X ~ μ'^{⊗}`, are at `ℓ¹` transport cost at most `2 E[S e^{2S}] E D(J) + 2 k P(Ω)`, `J` the union
of the blocks. -/
theorem transportCost_removedSitesField_le (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (νY : Measure ({j // j ∉ A} → ℝ))
    [IsProbabilityMeasure νY] (μ' : Measure ℝ) [IsProbabilityMeasure μ']
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → ℝ) × ({j // j ∉ A} → ℝ) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i)) νY
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod νY).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ)
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  have hFm : Measurable (Function.uncurry fun (ω₁ : {I : {I : Finset ι // I.card = p} //
      ¬ Disjoint I.val A} → ℕ × (ℕ → T)) (x : {j // j ∉ A} → ℝ) (ℓ : {j // ¬ j ∉ A}) =>
        removedSitesField p θ A d ω₁ x ℓ) :=
    measurable_pi_iff.2 fun ℓ => measurable_removedSitesField p hθm A d (ω₁ := Prod.fst)
      (fun I => (measurable_pi_apply I).comp measurable_fst) (X := Prod.snd)
      (fun i => (measurable_pi_apply i).comp measurable_snd) ℓ
  exact transportCost_map_removedSites_le p hSm
    (fun t => (abs_nonneg _).trans (hθ t fun _ => 1)) ν hint lam A d hFm
    (edist_removedSitesField_le_two p θ A d) (C := Set.univ)
    (fun ω₁ hω₁ x y _ _ => sum_edist_removedSitesField_le p θ hθ A d ω₁ hω₁ x y)
    νY (ae_of_all _ fun _ _ => trivial) μ' (ae_of_all _ fun _ => trivial) hD

end Coupling

section Final

variable [MeasurableSpace T]

/-- **Proposition 6.4.4 (6.83), for the law of `v` over the disorder of all clauses.** Let the
clauses be i.i.d. `Po(lam) ⊗ ν^ℕ`, `v_ℓ` the ratio (6.77) under the product of the marginals of
the Gibbs measure of the smaller system (the vector `v` of Lemma 6.4.3) and `w` the same ratio under
the product measure with the independent means `X_i ~ μ'`. If `D s` bounds the `ℓ¹` transport cost
between the law of the magnetizations `Y = (⟨σ_i⟩_-)` of the smaller system and `μ'^{⊗}` on the
coordinates in `s`, then
`d(L(v), L(w)) ≤ 2 E[S e^{2S}] E D(J) + 2 k P(Ω)`, `J = ⋃_j I_j`. -/
theorem transportCost_cavityRatio_le (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (μ' : Measure ℝ) [IsProbabilityMeasure μ']
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun z : ({j // j ∉ A} → ℝ) × ({j // j ∉ A} → ℝ) =>
        ∑ i ∈ s, edist (z.1 i) (z.2 i))
      ((Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).map
        fun ω₀ k => ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)))
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ,
        edist (z.1 ℓ) (z.2 ℓ))
      ((dilutedDisorder ι p ν lam).map
        (fun ω ℓ => cavityRatio p θ A (not_not.1 ℓ.property) (fun I => (ω I).1) (fun I => (ω I).2)
          (Measure.pi fun k : {j // j ∉ A} =>
            ((Measure.pi fun _ : {j // j ∉ A} => uniformOn (Set.univ : Set ℤˣ)).tilted
              (dilutedEnergy p θ (fun I => (ω (restrictClause A I)).1)
                (fun I => (ω (restrictClause A I)).2))).map (fun σ => σ k))))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesField p θ A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι p ν lam (removedSitesBad p A) := by
  rw [dilutedDisorder, map_pi_clauses_cavityRatio_eq p hθm A d]
  have hYm : Measurable fun ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T) =>
      fun k : {j // j ∉ A} => ∫ σ, ((σ k : ℤ) : ℝ) ∂(Measure.pi fun _ : {j // j ∉ A} =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω₀ I).1) (fun I => (ω₀ I).2)) :=
    measurable_pi_iff.2 fun k => measurable_integral_tilted_dilutedEnergy (ι := {j // j ∉ A}) p hθm
      (f := fun σ => ((σ k : ℤ) : ℝ)) (measurable_of_finite _) _
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ :
    {J : Finset {j // j ∉ A} // J.card = p} => (poissonMeasure lam).prod
      (Measure.infinitePi fun _ : ℕ => ν)) hYm.aemeasurable).2 inferInstance
  exact transportCost_removedSitesField_le p hθm hSm hθ ν hint lam A d _ μ' hD

end Final

end SpinGlasses
