/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMarginal
public import Mathlib.Analysis.Convex.Birkhoff
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Transport between empirical measures: the assignment problem

The optimal transport cost between the empirical measures of two families of `n` points is the
minimal average cost of a matching of the points (Talagrand, Lemma 7.5.2). We prove it in two
general steps.

* On a finite type, couplings of the uniform measure with itself are, up to the factor `n`, the
  doubly stochastic matrices, so by Birkhoff's theorem the transport cost for any cost is a minimum
  over permutations (`transportCost_empiricalMeasure_self_eq_iInf_perm`).
* The empirical measure of `x : ι → X` is the image of the uniform measure on `ι` under `x`, and a
  coupling of two images lifts to a coupling of the uniform measures with the same cost
  (`transportCost_comp_eq`, from `transportCost_comp_le` and the pushforward bound
  `transportCost_map_le` of the core file).

## Main declarations

* `MeasureTheory.transportCost_comp_eq`: the transport cost of a cost that only sees images.
* `MeasureTheory.transportCost_empiricalMeasure_self_eq_iInf_perm`: the finite assignment problem.
* `MeasureTheory.transportCost_empiricalMeasure_eq_iInf_perm`: Talagrand's Lemma 7.5.2 for any
  measurable cost, repeated points allowed; `exists_perm_transportCost_empiricalMeasure_eq`: an
  optimal permutation exists; `measurable_transportCost_empiricalMeasure` and
  `measurable_prod_transportCost_empiricalMeasure`: measurability.
* `MeasureTheory.transportCost_empiricalMeasure_le_of_embedding`: an upper bound for families of
  different sizes, by matching the smaller family with a part of the larger one.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 7.5.2.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

section Pushforward

variable {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α']
  [MeasurableSpace β']

theorem transportCost_comp_eq [MeasurableEq α'] [MeasurableEq β'] [StandardBorelSpace β]
    [Nonempty β] {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g)
    {c : α' × β' → ℝ≥0∞} (hc : Measurable c) (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    transportCost (fun z : α × β => c (f z.1, g z.2)) μ ν = transportCost c (μ.map f) (ν.map g) :=
  (transportCost_comp_le hf hg hc μ ν).antisymm 
    (transportCost_map_le hf.aemeasurable hg.aemeasurable c)

end Pushforward

section Assignment

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The uniform measure on a finite type gives mass `1 / card ι` to each point. -/
theorem empiricalMeasure_id_singleton (i : ι) :
    (empiricalFiniteMeasure (fun k : ι => k) : Measure ι) {i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  classical
  rw [empiricalFiniteMeasure_apply (measurableSet_singleton i)]
  simp [Set.indicator_apply]

/-- A coupling of the uniform measure on a finite type with itself, scaled by the cardinality,
is a doubly stochastic matrix. -/
theorem mem_doublyStochastic_of_coupling [DecidableEq ι] [Nonempty ι] {π : Measure (ι × ι)}
    (h₁ : π.fst = empiricalFiniteMeasure (fun k : ι => k))
    (h₂ : π.snd = empiricalFiniteMeasure (fun k : ι => k)) :
    (fun i j => (Fintype.card ι : ℝ) * (π {(i, j)}).toReal) ∈ doublyStochastic ℝ ι := by
  have : IsFiniteMeasure π := IsCoupling.isFiniteMeasure ⟨h₁, h₂⟩
  have hfin : ∀ p, π {p} ≠ ∞ := fun p => measure_ne_top π _
  have hrow : ∀ i, ∑ j, π {(i, j)} = (Fintype.card ι : ℝ≥0∞)⁻¹ := fun i => by
    rw [← empiricalMeasure_id_singleton i, ← h₁, Measure.fst_apply (measurableSet_singleton _)]
    rw [← Set.prod_univ, ← Finset.coe_singleton, ← Finset.coe_univ, ← Finset.coe_product,
      ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]
  have hcol : ∀ j, ∑ i, π {(i, j)} = (Fintype.card ι : ℝ≥0∞)⁻¹ := fun j => by
    rw [← empiricalMeasure_id_singleton j, ← h₂, Measure.snd_apply (measurableSet_singleton _)]
    rw [← Set.univ_prod, ← Finset.coe_singleton, ← Finset.coe_univ, ← Finset.coe_product,
      ← sum_measure_singleton, Finset.sum_product, Finset.sum_comm, Finset.sum_singleton]
  refine ⟨fun i j => by positivity, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun j _ => hfin _, hrow]
    simp [ENNReal.toReal_inv]
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
    rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun i _ => hfin _, hcol]
    simp [ENNReal.toReal_inv]

/-- **The assignment problem is the transport problem between uniform measures.** For any cost
`C : ι × ι → ℝ≥0∞` on a finite type, the transport cost between the uniform measure and itself is
the minimal average cost `(card ι)⁻¹ ∑ i, C (i, σ i)` of a permutation `σ`. A coupling scaled by
`card ι` is a doubly stochastic matrix, hence a convex combination of permutation matrices
(Birkhoff), and its cost is the same convex combination of the costs of the permutations. -/
theorem transportCost_empiricalMeasure_self_eq_iInf_perm (C : ι × ι → ℝ≥0∞) :
    transportCost C (empiricalFiniteMeasure fun k : ι => k)
        (empiricalFiniteMeasure fun k : ι => k) =
      ⨅ σ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, C (i, σ i) := by
  classical
  refine le_antisymm (le_iInf fun σ => ?_) (le_transportCost fun π hπ => ?_)
  · refine (transportCost_le_lintegral (π := (empiricalFiniteMeasure fun k => (k, σ k) :
      Measure (ι × ι))) ⟨?_, ?_⟩ _).trans_eq ?_
    · rw [Measure.fst, map_coe_empiricalFiniteMeasure _ measurable_fst]; rfl
    · rw [Measure.snd, map_coe_empiricalFiniteMeasure _ measurable_snd]
      exact congrArg FiniteMeasure.toMeasure (empiricalFiniteMeasure_comp_equiv σ fun k => k)
    · rw [lintegral_empiricalFiniteMeasure_of_measurableSingletonClass]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact iInf_le_of_le 1 (by simp)
  obtain ⟨w, hw0, hw1, hP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (mem_doublyStochastic_of_coupling hπ.fst_eq hπ.snd_eq)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have hpt : ∀ i j, π {(i, j)} = (Fintype.card ι : ℝ≥0∞)⁻¹ *
      ∑ σ : Equiv.Perm ι, ENNReal.ofReal (w σ) * if σ i = j then 1 else 0 := fun i j => by
    have h := congrFun₂ hP i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some_inj, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    have := hπ.isFiniteMeasure
    have hs : ∑ σ : Equiv.Perm ι, ENNReal.ofReal (w σ) * (if σ i = j then 1 else 0) =
        ENNReal.ofReal (∑ σ : Equiv.Perm ι, if σ i = j then w σ else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => by split_ifs <;> simp [hw0]]
      exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    rw [hs, h, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top π _), ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]
  have hcost : ∫⁻ p, C p ∂π = ∑ σ : Equiv.Perm ι, ENNReal.ofReal (w σ) *
      ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, C (i, σ i)) := by
    rw [lintegral_fintype, Fintype.sum_prod_type]
    simp_rw [hpt, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (σ i) fun j => C (i, j) * _]
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [hcost]
  calc ⨅ σ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, C (i, σ i)
      = ∑ σ : Equiv.Perm ι, ENNReal.ofReal (w σ) *
          ⨅ τ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, C (i, τ i) := by
        simp [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => hw0 σ, hw1]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_right (iInf_le _ σ) _

end Assignment

section Empirical

variable {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
  [MeasurableEq Y] {c : X × Y → ℝ≥0∞}

/-- **Talagrand, Lemma 7.5.2 (7.63), general form.** The transport cost between the empirical
measures of two families `x`, `y` with the same finite index type is the minimal average cost
over the permutations matching the points. Repeated points are allowed, the two spaces may differ,
and the cost is any measurable `ℝ≥0∞`-valued function (the book takes distinct real points and
the quadratic cost). -/
theorem transportCost_empiricalMeasure_eq_iInf_perm (hc : Measurable c)
    (x : ι → X) (y : ι → Y) :
    transportCost c (empiricalFiniteMeasure x) (empiricalFiniteMeasure y) =
      ⨅ σ : Equiv.Perm ι, (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, c (x i, y (σ i)) := by
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine le_antisymm ?_ (iInf_le_of_le 1 (by simp))
    refine (transportCost_le_lintegral (π := 0) ⟨?_, ?_⟩ _).trans (by simp)
    · ext s; simp
    · ext s; simp
  have hx := map_coe_empiricalFiniteMeasure (fun k : ι => k) (Measurable.of_discrete (f := x))
  have hy := map_coe_empiricalFiniteMeasure (fun k : ι => k) (Measurable.of_discrete (f := y))
  rw [Function.comp_def] at hx hy
  rw [← hx, ← hy, ← transportCost_comp_eq .of_discrete .of_discrete hc,
    transportCost_empiricalMeasure_self_eq_iInf_perm]

/-- The infimum in `transportCost_empiricalMeasure_eq_iInf_perm` is attained: some permutation is an
optimal matching. -/
theorem exists_perm_transportCost_empiricalMeasure_eq (hc : Measurable c)
    (x : ι → X) (y : ι → Y) : ∃ σ : Equiv.Perm ι,
      transportCost c (empiricalFiniteMeasure x) (empiricalFiniteMeasure y) =
        (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, c (x i, y (σ i)) := by
  obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite (f := fun σ : Equiv.Perm ι =>
    (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, c (x i, y (σ i)))
  exact ⟨σ, by rw [transportCost_empiricalMeasure_eq_iInf_perm hc, hσ]⟩

/-- An empirical measure is carried by every measurable set that contains all its points. -/
theorem ae_empiricalMeasure_mem {ι α : Type*} [Fintype ι] [MeasurableSpace α] {x : ι → α}
    {s : Set α} (hs : MeasurableSet s) (h : ∀ i, x i ∈ s) :
    ∀ᵐ y ∂(empiricalFiniteMeasure x : Measure α), y ∈ s := by
  change (empiricalFiniteMeasure x : Measure α) sᶜ = 0
  rw [empiricalFiniteMeasure_apply hs.compl]
  simp [h]

/-- The transport cost between two empirical measures is a measurable function of the two
families (a finite infimum of measurable functions). -/
theorem measurable_transportCost_empiricalMeasure (hc : Measurable c) :
    Measurable fun p : (ι → X) × (ι → Y) =>
      transportCost c (empiricalFiniteMeasure p.1) (empiricalFiniteMeasure p.2) := by
  simp_rw [transportCost_empiricalMeasure_eq_iInf_perm hc]
  refine Measurable.iInf fun σ => measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact hc.comp (f := fun p : (ι → X) × (ι → Y) => (p.1 i, p.2 (σ i))) (by fun_prop)

/-- The transport cost between the empirical measures of two families that depend measurably on
parameters `ω` and `ω'` is a measurable function of `(ω, ω')`. -/
theorem measurable_prod_transportCost_empiricalMeasure {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (hc : Measurable c) {U : Ω → ι → X} {V : Ω' → ι → Y}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable fun p : Ω × Ω' =>
      transportCost c (empiricalFiniteMeasure (U p.1)) (empiricalFiniteMeasure (V p.2)) := by
  have h : Measurable fun p : Ω × Ω' => (U p.1, V p.2) :=
    (hU.comp measurable_fst).prodMk (hV.comp measurable_snd)
  simpa only [Function.comp_def] using (measurable_transportCost_empiricalMeasure hc).comp h

end Empirical

section Subfamily

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]
  {c : X × Y → ℝ≥0∞}

/-- **Empirical measures of families of different sizes.** Let `e : κ ↪ ι` match every point of the
smaller family `y` with a point of `x`, and let the cost from an unmatched `x i` to any `y k` be at
most `D`. Then the transport cost between the two empirical measures is at most
`(card ι)⁻¹ (∑ k, c (x (e k), y k) + (card ι - card κ) D)`. The coupling sends `x (e k)` to `y k`
and an unmatched point to the empirical measure of `y`. -/
theorem transportCost_empiricalMeasure_le_of_embedding [Nonempty κ]
    (hc : Measurable c) (x : ι → X) (y : κ → Y) (e : κ ↪ ι) {D : ℝ≥0∞}
    (hD : ∀ i ∉ Set.range e, ∀ k, c (x i, y k) ≤ D) :
    transportCost c (empiricalFiniteMeasure x) (empiricalFiniteMeasure y) ≤
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        (∑ k, c (x (e k), y k) + (Fintype.card ι - Fintype.card κ : ℕ) * D) := by
  classical
  have : Nonempty ι := Nonempty.map e inferInstance
  have hι : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by simp
  have hκ : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  set s : Finset ι := Finset.univ.map e with hs
  have hcard : sᶜ.card = Fintype.card ι - Fintype.card κ := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ]
  let π : Measure (X × Y) := (Fintype.card ι : ℝ≥0∞)⁻¹ •
    (∑ k, Measure.dirac (x (e k), y k) +
      ∑ i ∈ sᶜ, (Measure.dirac (x i)).prod (empiricalFiniteMeasure y))
  have hfst : π.fst = empiricalFiniteMeasure x := by
    have h := Finset.sum_add_sum_compl s fun i => Measure.dirac (x i)
    rw [Finset.sum_map] at h
    rw [Measure.fst, ← Measure.mapₗ_apply_of_measurable measurable_fst, map_smul, map_add, map_sum,
      map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, h]
    rw [empiricalFiniteMeasure_toMeasure, Finset.smul_sum]
  have hy : ∑ k, Measure.dirac (y k) =
      (Fintype.card κ : ℝ≥0∞) • (empiricalFiniteMeasure y : Measure Y) :=
    (card_smul_empiricalFiniteMeasure y).symm
  have hsnd : π.snd = empiricalFiniteMeasure y := by
    rw [Measure.snd, ← Measure.mapₗ_apply_of_measurable measurable_snd, map_smul, map_add, map_sum,
      map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_snd, Measure.map_dirac' measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, hy, Finset.sum_const, hcard]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← add_smul, smul_smul, ← Nat.cast_add,
      Nat.add_sub_cancel' (Fintype.card_le_of_embedding e),
      ENNReal.inv_mul_cancel hι (ENNReal.natCast_ne_top _), one_smul]
  refine (transportCost_le_lintegral (π := π) ⟨hfst, hsnd⟩ _).trans ?_
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_finsetSum_measure,
    lintegral_finsetSum_measure, smul_eq_mul]
  gcongr with k
  · rw [lintegral_dirac' _ hc]
  · rw [← hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    have hi' : i ∉ Set.range e := by simpa [hs] using hi
    rw [lintegral_prod _ hc.aemeasurable, lintegral_dirac' _ hc.lintegral_prod_right',
      empiricalFiniteMeasure_toMeasure, lintegral_finsetSum_measure]
    have hdirac : ∀ k, ∫⁻ z, c (x i, z) ∂Measure.dirac (y k) = c (x i, y k) := fun k =>
      lintegral_dirac' _ (hc.comp (measurable_prodMk_left (x := x i)))
    simp only [lintegral_smul_measure, hdirac, smul_eq_mul, ← Finset.mul_sum]
    calc _ ≤ (Fintype.card κ : ℝ≥0∞)⁻¹ * ∑ _k : κ, D := by gcongr with k; exact hD i hi' k
      _ = D := by
        simp [← mul_assoc, ENNReal.inv_mul_cancel hκ (ENNReal.natCast_ne_top _)]

end Subfamily

end MeasureTheory
