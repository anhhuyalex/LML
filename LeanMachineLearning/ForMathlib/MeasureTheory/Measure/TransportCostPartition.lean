/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction

/-!
# Transport cost along a finite partition

Let `Y` be a space with an extended distance and `μ, ν` measures on `Y`. If `Y` is cut into a finite
measurable partition `P i` with centers `c i` (every point of `P i` within `δ i` of `c i`), then
`μ` is at transport cost at most `∑ μ (P i) δ i` from the discrete measure `∑ μ (P i) δ_{c i}`
(`transportCost_edist_le_partition_dirac`), and two discrete measures on the same centers with
weights `a, b` are at transport cost at most `D ∑ (a i - min (a i) (b i))` when the distance is
bounded by `D` (`transportCost_edist_le_mixture_weights`): the common part is matched with itself,
and the rest has equal mass and is coupled by the product measure. Combined, they give the
transport cost between `μ` and `ν` in terms of the masses of the pieces
(`transportCost_edist_le_of_partition`), which is the step that turns weak convergence into
convergence of the transport cost on a bounded space (`TransportCostWeakLimit`).

## Main declarations

* `MeasureTheory.transportCost_self_of_diag`, `MeasureTheory.transportCost_self`: the transport
  cost of a measure to itself is zero (for every cost vanishing on the diagonal).
* `MeasureTheory.transportCost_edist_le_mul_of_mass_eq`: equal masses, cost bounded on the supports.
* `MeasureTheory.transportCost_edist_le_mixture_weights`, `…_partition_dirac`,
  `…_of_partition`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] [PseudoEMetricSpace Y]

/-- The transport cost of a measure to itself is zero for every cost vanishing on the diagonal:
the diagonal coupling. -/
theorem transportCost_self_of_diag {α : Type*} [MeasurableSpace α] (c : α → α → ℝ≥0∞)
    (hc : ∀ x, c x x = 0) (μ : Measure α) : transportCost c μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  have hm : Measurable fun x : α => (x, x) := measurable_id.prodMk measurable_id
  refine (transportCost_le (π := μ.map fun x => (x, x)) ?_ ?_).trans ?_
  · rw [Measure.fst, Measure.map_map measurable_fst hm]; exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd hm]; exact Measure.map_id
  · refine (lintegral_map_le _ hm.aemeasurable).trans_eq ?_
    simp [hc]

/-- The transport cost of a measure to itself is zero. -/
theorem transportCost_self (μ : Measure Y) :
    transportCost (fun x y : Y => edist x y) μ μ = 0 :=
  transportCost_self_of_diag _ (fun x => edist_self x) μ

/-- **Equal masses, bounded distance on the supports.** Two finite measures of the same mass `m`,
`μ` carried by `S` and `ν` by `T` with `edist x y ≤ δ` on `S × T`, are at transport cost at most
`δ m`: the product measure divided by `m` is a coupling. -/
theorem transportCost_edist_le_mul_of_mass_eq (μ ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hm : μ univ = ν univ) {S T : Set Y} (hS : μ Sᶜ = 0) (hT : ν Tᶜ = 0)
    {δ : ℝ≥0∞} (h : ∀ x ∈ S, ∀ y ∈ T, edist x y ≤ δ) :
    transportCost (fun x y : Y => edist x y) μ ν ≤ δ * μ univ := by
  by_cases h0 : μ univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    have hν : ν = 0 := Measure.measure_univ_eq_zero.1 (hm ▸ h0)
    subst hμ hν
    simpa using transportCost_self (0 : Measure Y)
  have hmt : μ univ ≠ ⊤ := measure_ne_top _ _
  set π : Measure (Y × Y) := (μ univ)⁻¹ • μ.prod ν with hπ
  have h1 : π.fst = μ := by
    rw [hπ, Measure.fst, Measure.map_smul, Measure.map_fst_prod, ← hm, smul_smul,
      ENNReal.inv_mul_cancel h0 hmt, one_smul]
    exact measurable_fst.aemeasurable
  have h2 : π.snd = ν := by
    rw [hπ, Measure.snd, Measure.map_smul, Measure.map_snd_prod, smul_smul,
      ENNReal.inv_mul_cancel h0 hmt, one_smul]
    exact measurable_snd.aemeasurable
  refine (transportCost_le h1 h2).trans ?_
  have hπST : ∀ᵐ p ∂π, p.1 ∈ S ∧ p.2 ∈ T := by
    have hnull : π ((S ×ˢ T)ᶜ) = 0 := by
      rw [hπ, smul_apply]
      have : (μ.prod ν) ((S ×ˢ T)ᶜ) = 0 := by
        refine measure_mono_null (t := (Sᶜ ×ˢ univ) ∪ (univ ×ˢ Tᶜ)) ?_ ?_
        · intro p hp
          simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
          rcases hp with h | h
          · exact Or.inl ⟨h, trivial⟩
          · exact Or.inr ⟨trivial, h⟩
        · refine measure_union_null ?_ ?_
          · rw [Measure.prod_prod, hS, zero_mul]
          · rw [Measure.prod_prod, hT, mul_zero]
      simp [this]
    exact measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun p hp => by simpa using hp
  calc ∫⁻ p, edist p.1 p.2 ∂π ≤ ∫⁻ _p, δ ∂π :=
        lintegral_mono_ae (hπST.mono fun p hp => h _ hp.1 _ hp.2)
    _ = δ * μ univ := by
      rw [lintegral_const, ← Measure.fst_univ (ρ := π), h1, mul_comm]

/-- The masses `a i` split into a part `c i ≤ a i` of finite sum and the rest. -/
private lemma sum_tsub_add_sum_eq {ι : Type*} [Fintype ι] {a c : ι → ℝ≥0∞}
    (h : ∀ i, c i ≤ a i) : ∑ i, (a i - c i) + ∑ i, c i = ∑ i, a i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => tsub_add_cancel_of_le (h i)

/-- **Mixtures of the same components with different weights, on a bounded set.** For probability
measures `m i` carried by `T` and weights `a, b` of the same finite total, with `edist ≤ D` on `T`,
the transport cost between `∑ a i • m i` and `∑ b i • m i` is at most
`D ∑ (a i - min (a i) (b i))`: the common part `∑ min (a i) (b i) • m i` is matched with itself and
the rest, of equal mass, is coupled by the product measure. -/
theorem transportCost_edist_le_mixture_weights_of_support {ι : Type*} [Fintype ι]
    (m : ι → Measure Y) [∀ i, IsProbabilityMeasure (m i)] (a b : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤)
    (hab : ∑ i, a i = ∑ i, b i) {T : Set Y} (hT : ∀ i, m i Tᶜ = 0) {D : ℝ≥0∞}
    (hD : ∀ x ∈ T, ∀ y ∈ T, edist x y ≤ D) :
    transportCost (fun x y : Y => edist x y) (∑ i, a i • m i) (∑ i, b i • m i) ≤
      D * ∑ i, (a i - min (a i) (b i)) := by
  set c : ι → ℝ≥0∞ := fun i => min (a i) (b i)
  have hca : ∀ i, c i ≤ a i := fun i => min_le_left _ _
  have hcb : ∀ i, c i ≤ b i := fun i => min_le_right _ _
  have hsplit : ∀ w : ι → ℝ≥0∞, (∀ i, c i ≤ w i) →
      ∑ i, w i • m i = ∑ i, c i • m i + ∑ i, (w i - c i) • m i := fun w hw => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, add_tsub_cancel_of_le (hw i)]
  have hcfin : ∑ i, c i ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top (ha i) (hca i)
  have hmass : ∑ i, (a i - c i) = ∑ i, (b i - c i) := (ENNReal.add_left_inj hcfin).1
    ((sum_tsub_add_sum_eq hca).trans (hab.trans (sum_tsub_add_sum_eq hcb).symm))
  have huniv : ∀ w : ι → ℝ≥0∞, (∑ i, w i • m i) univ = ∑ i, w i := fun w => by simp
  have hfin : ∑ i, (a i - c i) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top (ha i) tsub_le_self
  have : IsFiniteMeasure (∑ i, (a i - c i) • m i) := ⟨by rw [huniv]; exact hfin.lt_top⟩
  have : IsFiniteMeasure (∑ i, (b i - c i) • m i) := ⟨by rw [huniv, ← hmass]; exact hfin.lt_top⟩
  have hsum := transportCost_sum_le (fun x y : Y => edist x y)
    (fun k : Bool => cond k (∑ i, c i • m i) (∑ i, (a i - c i) • m i))
    (fun k : Bool => cond k (∑ i, c i • m i) (∑ i, (b i - c i) • m i))
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, transportCost_self,
    zero_add] at hsum
  have hrest := transportCost_edist_le_mul_of_mass_eq (∑ i, (a i - c i) • m i)
    (∑ i, (b i - c i) • m i) (by rw [huniv, huniv, hmass]) (S := T) (T := T)
    (by simp [hT]) (by simp [hT]) hD
  rw [huniv] at hrest
  rw [hsplit a hca, hsplit b hcb]
  exact hsum.trans hrest

/-- **Mixtures of the same components with different weights.** The bound
`transportCost_edist_le_mixture_weights_of_support` on a space where `edist ≤ D` everywhere. -/
theorem transportCost_edist_le_mixture_weights {ι : Type*} [Fintype ι] (m : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (m i)] (a b : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤)
    (hab : ∑ i, a i = ∑ i, b i) {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D) :
    transportCost (fun x y : Y => edist x y) (∑ i, a i • m i) (∑ i, b i • m i) ≤
      D * ∑ i, (a i - min (a i) (b i)) :=
  transportCost_edist_le_mixture_weights_of_support m a b ha hab (T := univ) (by simp)
    fun x _ y _ => hD x y

section Partition


variable {ι : Type*} [Fintype ι] (P : ι → Set Y)

omit [PseudoEMetricSpace Y] in
/-- A measure is the sum of its restrictions to the pieces of a finite measurable partition. -/
theorem sum_restrict_partition (hP : ∀ i, MeasurableSet (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : (⋃ i, P i) = univ) (μ : Measure Y) :
    ∑ i, μ.restrict (P i) = μ := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd hP, hc, Measure.restrict_univ]

omit [PseudoEMetricSpace Y] in
/-- The masses of the pieces of a finite measurable partition add up to the mass of the space. -/
theorem sum_measure_partition (hP : ∀ i, MeasurableSet (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : (⋃ i, P i) = univ) (μ : Measure Y) :
    ∑ i, μ (P i) = μ univ := by
  have := congrArg (fun ρ : Measure Y => ρ univ) (sum_restrict_partition P hP hd hc μ)
  rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at this
  simpa [Measure.restrict_apply MeasurableSet.univ] using this

/-- **Moving each piece to its center.** If every point of `P i` is within `δ i` of `c i`, a finite
measure `μ` is at transport cost at most `∑ μ (P i) δ i` from `∑ μ (P i) δ_{c i}`. -/
theorem transportCost_edist_le_partition_dirac [MeasurableSingletonClass Y]
    (hP : ∀ i, MeasurableSet (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : (⋃ i, P i) = univ) (c : ι → Y)
    (δ : ι → ℝ≥0∞) (h : ∀ i, ∀ y ∈ P i, edist y (c i) ≤ δ i) (μ : Measure Y) [IsFiniteMeasure μ] :
    transportCost (fun x y : Y => edist x y) μ (∑ i, μ (P i) • Measure.dirac (c i)) ≤
      ∑ i, δ i * μ (P i) := by
  have hμ := sum_restrict_partition P hP hd hc μ
  suffices H : transportCost (fun x y : Y => edist x y) (∑ i, μ.restrict (P i))
      (∑ i, μ (P i) • Measure.dirac (c i)) ≤ ∑ i, δ i * μ (P i) by rwa [hμ] at H
  refine (transportCost_sum_le (fun x y : Y => edist x y) (fun i => μ.restrict (P i))
    (fun i => μ (P i) • Measure.dirac (c i))).trans (Finset.sum_le_sum fun i _ => ?_)
  have : IsFiniteMeasure (μ (P i) • Measure.dirac (c i)) :=
    ⟨by simp [smul_apply]⟩
  have := transportCost_edist_le_mul_of_mass_eq (μ.restrict (P i)) (μ (P i) • Measure.dirac (c i))
    (by simp [Measure.restrict_apply MeasurableSet.univ]) (S := P i) (T := {c i})
    (by rw [Measure.restrict_apply (hP i).compl]; simp)
    (by rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
    (δ := δ i) (fun x hx y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h i x hx)
  simpa [Measure.restrict_apply MeasurableSet.univ] using this

variable [BorelSpace Y] [SecondCountableTopology Y] [StandardBorelSpace Y] [Nonempty Y]

/-- **The transport cost of two probability measures in terms of a partition.** If the pieces `P i`
of a finite measurable partition lie within `δ i` of their centers `c i` and `edist ≤ D`, then
`W (μ, ν) ≤ ∑ δ i (μ (P i) + ν (P i)) + D ∑ (μ (P i) - min (μ (P i)) (ν (P i)))`. -/
theorem transportCost_edist_le_of_partition (hP : ∀ i, MeasurableSet (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : (⋃ i, P i) = univ) (c : ι → Y)
    (δ : ι → ℝ≥0∞) (h : ∀ i, ∀ y ∈ P i, edist y (c i) ≤ δ i) {D : ℝ≥0∞}
    (hD : ∀ x y : Y, edist x y ≤ D) (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    transportCost (fun x y : Y => edist x y) μ ν ≤
      ∑ i, δ i * (μ (P i) + ν (P i)) + D * ∑ i, (μ (P i) - min (μ (P i)) (ν (P i))) := by
  set μ' : Measure Y := ∑ i, μ (P i) • Measure.dirac (c i) with hμ'
  set ν' : Measure Y := ∑ i, ν (P i) • Measure.dirac (c i) with hν'
  have hfin : ∀ ρ : Measure Y, IsProbabilityMeasure ρ →
      IsFiniteMeasure (∑ i, ρ (P i) • Measure.dirac (c i)) := fun ρ hρ => ⟨by
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    simp [smul_apply]⟩
  have h1 := transportCost_edist_le_partition_dirac P hP hd hc c δ h μ
  have h2 := transportCost_edist_le_partition_dirac P hP hd hc c δ h ν
  have hμν : ∑ i, μ (P i) = ∑ i, ν (P i) := by
    rw [sum_measure_partition P hP hd hc, sum_measure_partition P hP hd hc]; simp
  have h3 := transportCost_edist_le_mixture_weights (fun i => Measure.dirac (c i))
    (fun i => μ (P i)) (fun i => ν (P i)) (fun i => measure_ne_top _ _) hμν hD
  have : IsFiniteMeasure μ' := hfin μ inferInstance
  have : IsFiniteMeasure ν' := hfin ν inferInstance
  have t1 := transportCost_edist_triangle μ μ' ν
  have t2 := transportCost_edist_triangle μ' ν' ν
  rw [transportCost_edist_comm] at h2
  refine (t1.trans (add_le_add le_rfl t2)).trans ?_
  refine (add_le_add h1 (add_le_add h3 h2)).trans (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

end Partition

end MeasureTheory
