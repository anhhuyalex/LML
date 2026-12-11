/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousRemovedSites
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMixture
public import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiArraySums

/-!
# Replacing the densities of the smaller system by i.i.d. variables (continuous spins)

Talagrand's Proposition 6.4.4 for continuous spins: the laws of `w(ω₁, Y)` and `w(ω₁, X)`,
`w_ℓ = removedSitesDensity`, for the Gibbs densities `Y` of the smaller system and i.i.d. densities
`X ~ μ_-`, are at `ℓ¹(L¹(η))` transport cost at most `2 E[S e^{2S}] E D(J) + 2 k P(Ω)`
(`transportCost_removedSitesDensity_le`), by the mixture coupling over the counts of the clauses
meeting the removed sites; the Lipschitz estimate holds only for densities, which is why the mixture
coupling is used in its version for laws concentrated on a set.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Proposition 6.4.4,
  Section 6.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] [MeasurableSpace T]

/-- **Proposition 6.4.4, mixture coupling for `w(ω₁, ·)`, continuous spins.** -/
theorem transportCost_removedSitesDensity_le (p : ℕ) {θ : T → (Fin p → α) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hint : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν) (lam : ℝ≥0) (A : Finset ι)
    (d : ℕ × (ℕ → T)) [MeasurableSpace (Finset {j // j ∉ A})]
    [MeasurableSingletonClass (Finset {j // j ∉ A})] (η : Measure α) [IsProbabilityMeasure η]
    [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)] [SecondCountableTopology (Lp ℝ 1 η)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]
    (νY : Measure ({j // j ∉ A} → Lp ℝ 1 η)) [IsProbabilityMeasure νY]
    (hνY : ∀ᵐ x ∂νY, ∀ i, x i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1})
    (μ' : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ']
    (hμ' : μ' {f | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1)
    {D : Finset {j // j ∉ A} → ℝ≥0∞}
    (hD : ∀ s, transportCost (fun x y => ∑ i ∈ s, edist (x i) (y i)) νY
      (Measure.pi fun _ : {j // j ∉ A} => μ') ≤ D s) :
    transportCost (fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod νY).map
        fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ)
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ')).map
        fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ) ≤
      ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) *
        ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂(Measure.pi fun _ :
          {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      2 * Fintype.card {j // ¬ j ∉ A} * Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A) := by
  set Mm := {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} with hMm
  set P₁ : Measure (Mm → ℕ) := Measure.pi fun _ : Mm => poissonMeasure lam with hP₁
  set P₂ : Measure (Mm × ℕ → T) := Measure.infinitePi fun _ : Mm × ℕ => ν with hP₂
  set Pp : Measure (Mm → ℕ × (ℕ → T)) := Measure.pi fun _ : Mm =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hPp
  set reg : (Mm → ℕ) × (Mm × ℕ → T) → Mm → ℕ × (ℕ → T) := fun z I => (z.1 I, fun j => z.2 (I, j))
    with hreg
  have hmap : (P₁.prod P₂).map reg = Pp :=
    Measure.map_pi_prod_infinitePi_curry_general (K := ℕ) (poissonMeasure lam) ν
  have hregm : Measurable reg := by
    refine measurable_pi_iff.2 fun I => ?_
    exact ((measurable_pi_apply I).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun j => (measurable_pi_apply (I, j)).comp measurable_snd)
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure η
  have : Nonempty α := ⟨a₀⟩
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set F : (Mm → ℕ) × (Mm × ℕ → T) → ({j // j ∉ A} → Lp ℝ 1 η) → {j // ¬ j ∉ A} → Lp ℝ 1 η :=
    fun z x ℓ => removedSitesDensity p θ η A d (reg z) x ℓ with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine measurable_pi_iff.2 fun ℓ => ?_
    exact measurable_removedSitesDensity η A d hθm hθ (Ω := ((Mm → ℕ) × (Mm × ℕ → T)) ×
      ({j // j ∉ A} → Lp ℝ 1 η)) (ω₁ := fun z => reg z.1) (hregm.comp measurable_fst)
      (X := fun z => z.2) measurable_snd ℓ
  have hrelaw : ∀ (R : Measure ({j // j ∉ A} → Lp ℝ 1 η)) [IsProbabilityMeasure R],
      ((P₁.prod P₂).prod R).map (Function.uncurry F) =
        (Pp.prod R).map fun z ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ := by
    intro R _
    have hG : Measurable fun z : (Mm → ℕ × (ℕ → T)) × ({j // j ∉ A} → Lp ℝ 1 η) =>
        fun ℓ => removedSitesDensity p θ η A d z.1 z.2 ℓ := by
      refine measurable_pi_iff.2 fun ℓ => ?_
      exact measurable_removedSitesDensity η A d hθm hθ (Ω := (Mm → ℕ × (ℕ → T)) ×
        ({j // j ∉ A} → Lp ℝ 1 η)) (ω₁ := fun z => z.1) measurable_fst
        (X := fun z => z.2) measurable_snd ℓ
    have h1 : Pp.prod R = ((P₁.prod P₂).prod R).map (Prod.map reg id) := by
      rw [← Measure.map_prod_map _ _ hregm measurable_id, Measure.map_id, hmap]
    rw [h1, Measure.map_map hG (hregm.prodMap measurable_id)]
    rfl
  rw [← hrelaw νY, ← hrelaw (Measure.pi fun _ : {j // j ∉ A} => μ')]
  set badSet : Set (Mm → ℕ × (ℕ → T)) := glueDisorder p A (fun _ => d) ⁻¹' removedSitesBad p A
    with hbadSet
  have hbadm : MeasurableSet badSet :=
    measurable_glueDisorder_const p A d (measurableSet_removedSitesBad p A)
  set cc : T → ℝ := fun t => 2 * Sθ t * exp (2 * Sθ t) with hcc
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => a₀)
  have hcc0 : ∀ t, 0 ≤ cc t := fun t =>
    mul_nonneg (mul_nonneg zero_le_two (hS0 t)) (exp_pos _).le
  have hccm : Measurable cc := (measurable_const.mul hSm).mul
    (Real.measurable_exp.comp (measurable_const.mul hSm))
  set wR : (Mm → ℕ × (ℕ → T)) → {j // j ∉ A} → ℝ := fun ω₁ i => ∑ I, ∑ a ∈ range (ω₁ I).1,
    if i ∈ I.1.1.subtype (· ∉ A) then cc ((ω₁ I).2 a) else 0 with hwR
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
  have hcm : Measurable (Function.uncurry fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η =>
      ∑ ℓ, edist (u ℓ) (u' ℓ)) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_edist.comp
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply ℓ).comp measurable_snd))
  have hwRm : ∀ i, Measurable fun z : (Mm → ℕ) × (Mm × ℕ → T) => wR (reg z) i := by
    intro i
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun τ : Mm × ℕ → T => ∑ I, ∑ a ∈ range (n I),
      if i ∈ I.1.1.subtype (· ∉ A) then cc (τ (I, a)) else 0
    refine Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun a _ => ?_
    by_cases h : i ∈ I.1.1.subtype (· ∉ A)
    · simp only [h, ↓reduceIte]
      exact hccm.comp ((measurable_pi_apply (I, a)).comp measurable_id)
    · simp [h]
  have hwm : ∀ i, Measurable fun z : (Mm → ℕ) × (Mm × ℕ → T) => w z.1 z.2 i := fun i =>
    (ENNReal.measurable_ofReal.comp (hwRm i)).indicator (hregm hbadm.compl)
  have hBm : Measurable B := measurable_const.indicator (hregm hbadm)
  set C : Set ({j // j ∉ A} → Lp ℝ 1 η) :=
    {x | ∀ i, x i ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1}} with hC
  have hFG : ∀ (z : (Mm → ℕ) × (Mm × ℕ → T)), ∀ x ∈ C, ∀ y ∈ C,
      ∑ ℓ, edist (F z x ℓ) (F z y ℓ) ≤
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
      exact sum_edist_removedSitesDensity_le_two η A d hθm' hθ (reg z) x y
    · have hB' : B z = 0 := by
        simp only [hB]
        exact Set.indicator_of_notMem (by exact hz) _
      have hw' : ∀ i, w z.1 z.2 i = ENNReal.ofReal (wR (reg z) i) := fun i => by
        simp only [hw]
        exact Set.indicator_of_mem (by exact hz) _
      simp only [hw', hB', add_zero]
      exact sum_edist_removedSitesDensity_le η A d hθm' hθ (reg z) hz (fun i => (hx i).1)
        (fun i => (hx i).2) (fun i => (hy i).1) fun i => (hy i).2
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
          if i ∈ I.1.1.subtype (· ∉ A) then ENNReal.ofReal (cc (τ (I, a))) else 0 := by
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
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} :=
    (isClosed_setOf_ae_nonneg_integral_eq_one η).measurableSet
  have hμC : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ A} => μ'), y ∈ C := by
    have : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ A} => μ'), ∀ i, y i ∈ {f : Lp ℝ 1 η |
        0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} := by
      rw [ae_all_iff]
      intro i
      refine ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
      rw [(measurePreserving_eval (fun _ : {j // j ∉ A} => μ') i).map_eq]
      exact (ae_iff.2 ((prob_compl_eq_zero_iff hCm).2 hμ'))
    exact this
  have key := transportCost_map_prod_le_of_prod_weights_of_ae_mem P₁ P₂ hJm hFm hcm hwm hBm hWtop
    (C := C) (c := fun u u' : {j // ¬ j ∉ A} → Lp ℝ 1 η => ∑ ℓ, edist (u ℓ) (u' ℓ)) hFG hwJ
    νY (Measure.pi fun _ : {j // j ∉ A} => μ') hνY hμC hD
  refine key.trans ?_
  have hWeq : W = ENNReal.ofReal (2 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν) := by
    simp only [hW, hcc]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hint.const_mul 2))]
    · exact lintegral_congr fun t => by rw [mul_assoc]
    · exact ae_of_all _ fun t => mul_nonneg zero_le_two (mul_nonneg (hS0 t) (exp_pos _).le)
  have hDm : Measurable fun n => D (J n) := (measurable_of_finite D).comp hJm
  have hcnt : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => fun I => (ω₁ I).1 :=
    measurable_pi_iff.2 fun I => measurable_fst.comp (measurable_pi_apply I)
  have hDI : ∫⁻ n, D (J n) ∂P₁ = ∫⁻ ω₁, D (removedSitesBlocks p A ω₁) ∂Pp := by
    have hf : Measurable fun ω₁ : Mm → ℕ × (ℕ → T) => D (removedSitesBlocks p A ω₁) :=
      hDm.comp hcnt
    rw [← hmap, lintegral_map hf hregm]
    exact ((measurePreserving_fst (μ := P₁) (ν := P₂)).lintegral_comp hDm).symm
  have hBI : ∫⁻ z, B z ∂P₁.prod P₂ = 2 * Fintype.card {j // ¬ j ∉ A} *
      Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (removedSitesBad p A) := by
    rw [← measure_glueDisorder_const_mem_removedSitesBad p A _ d]
    simp only [hB]
    rw [lintegral_indicator_const (hregm hbadm)]
    congr 1
    rw [← Measure.map_apply hregm hbadm, hmap]
  rw [hBI, hDI, hWeq]


end SpinGlasses
