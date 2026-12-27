/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# The counting lemma for the cut norm

Let `F` be a function of two variables. Sample independent points `u r` with the law `μ` for the
rows `r` and independent points `v c` with the law `ν` for the columns `c` of an array, and look at
the array with the entries `F (u r, v c)`. The joint moments of such an array are averages of
products of functions of two variables, and they are Lipschitz in the cut norm: if one entry of the
product is changed, then all the other factors depend on at most one of the two variables of this
entry.

## Main results

* `abs_integral_mul_prod_le_cutNorm`: the average of one function of two variables times a product
  of functions with values in `[0, 1]` at other entries is at most the cut norm.
* `abs_integral_prod_sub_prod_le_sum_cutNorm`: **the counting lemma.** The averages of two products
  over the entries of an array differ by at most the sum over the entries of the distances in the
  cut norm.
* `tendsto_integral_prod_of_tendsto_cutNorm`: convergence in the cut norm after measure preserving
  changes of the variables implies the convergence of the joint moments of the sampled arrays.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], (A.9)–(A.11).
* [L. Lovász, *Large networks and graph limits*, AMS, 2012], Section 10.5.
-/

@[expose] public section

open Filter Finset Function
open scoped Topology

namespace MeasureTheory

variable {α β R C : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [Fintype R] [Fintype C]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [Fintype R] [Fintype C] in
/-- If the coordinates `x` of the row and `y` of the column of the entry `e` are varied, then a
product of functions with values in `[0, 1]` at other entries is a function of `x` times a function
of `y`, because no other entry has both the same row and the same column. -/
private theorem exists_prod_update_eq_mul [DecidableEq R] [DecidableEq C]
    {K : R × C → α × β → unitInterval} (hK : ∀ i, Measurable (K i)) {e : R × C}
    {s : Finset (R × C)} (he : e ∉ s) (u : R → α) (v : C → β) :
    ∃ (φ : α → unitInterval) (ψ : β → unitInterval), Measurable φ ∧ Measurable ψ ∧
      ∀ x y, ∏ i ∈ s, (K i (update u e.1 x i.1, update v e.2 y i.2) : ℝ) = φ x * ψ y := by
  have coe_prod (t : Finset (R × C)) (g : R × C → unitInterval) :
      ((∏ i ∈ t, g i : unitInterval) : ℝ) = ∏ i ∈ t, (g i : ℝ) :=
    map_prod (Set.Icc.coeMonoidWithZeroHom (R := ℝ)) g t
  refine ⟨fun x => ∏ i ∈ s with i.1 = e.1, K i (x, v i.2),
    fun y => ∏ i ∈ s with i.1 ≠ e.1, K i (u i.1, update v e.2 y i.2),
    Finset.measurable_fun_prod _ fun i _ => (hK i).comp (by fun_prop),
    Finset.measurable_fun_prod _ fun i _ => (hK i).comp
      (measurable_const.prodMk (Measurable.eval (measurable_update v))), fun x y => ?_⟩
  rw [coe_prod, coe_prod, ← prod_filter_mul_prod_filter_not s fun i => i.1 = e.1]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨hi, h4⟩ := mem_filter.1 hi
    have h5 : i.2 ≠ e.2 := fun h5 => he (Prod.ext h4 h5 ▸ hi)
    rw [h4, update_self, update_of_ne h5]
  · refine prod_congr rfl fun i hi => ?_
    rw [update_of_ne (mem_filter.1 hi).2]

/-- The average of a function at the entry `e` of a sampled array, times a product of functions with
values in `[0, 1]` at other entries, is at most the cut norm of the function. -/
theorem abs_integral_mul_prod_le_cutNorm {F : α × β → ℝ} (hF : Integrable F (μ.prod ν))
    {K : R × C → α × β → unitInterval} (hK : ∀ i, Measurable (K i)) {e : R × C}
    {s : Finset (R × C)} (he : e ∉ s) :
    |∫ p, F (p.1 e.1, p.2 e.2) * ∏ i ∈ s, (K i (p.1 i.1, p.2 i.2) : ℝ)
      ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν)| ≤ cutNorm μ ν F := by
  classical
  set P := Measure.pi fun _ : R => μ
  set Q := Measure.pi fun _ : C => ν
  let f : (R → α) × (C → β) → ℝ := fun p =>
    F (p.1 e.1, p.2 e.2) * ∏ i ∈ s, (K i (p.1 i.1, p.2 i.2) : ℝ)
  let Φ : ((R → α) × (C → β)) × (α × β) → (R → α) × (C → β) := fun q =>
    (update q.1.1 e.1 q.2.1, update q.1.2 e.2 q.2.2)
  have hΦ : MeasurePreserving Φ ((P.prod Q).prod (μ.prod ν)) (P.prod Q) :=
    ((TauCeti.measurePreserving_update_prod_pi (fun _ : R => μ) e.1).prod
      (TauCeti.measurePreserving_update_prod_pi (fun _ : C => ν) e.2)).comp
        (measurePreserving_prodProdProdComm P Q μ ν)
  have hKm : Measurable fun p : (R → α) × (C → β) =>
      ∏ i ∈ s, (K i (p.1 i.1, p.2 i.2) : ℝ) :=
    Finset.measurable_fun_prod s fun i _ => ((hK i).comp (by fun_prop)).subtypeVal
  have hf : Integrable f (P.prod Q) := by
    have h1 : MeasurePreserving (Prod.map (fun u : R → α => u e.1) fun v : C → β => v e.2)
        (P.prod Q) (μ.prod ν) := (measurePreserving_eval _ e.1).prod (measurePreserving_eval _ e.2)
    refine (h1.integrable_comp_of_integrable hF).mul_bdd (c := 1) hKm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => unitInterval.nonneg _)]
    exact prod_le_one₀ (fun i _ => unitInterval.nonneg _) fun i _ => unitInterval.le_one _
  have h2 : ∀ q : (R → α) × (C → β), |∫ z, f (Φ (q, z)) ∂μ.prod ν| ≤ cutNorm μ ν F := fun q => by
    obtain ⟨φ, ψ, hφ, hψ, h3⟩ := exists_prod_update_eq_mul hK he q.1 q.2
    have h4 (z) : f (Φ (q, z)) = ((φ z.1 : ℝ) * ψ z.2) • F z := by
      simp only [f, Φ, update_self, smul_eq_mul, h3]
      exact mul_comm _ _
    simp_rw [h4]
    exact norm_integral_smul_le_cutNorm hF hφ hψ
  calc |∫ p, f p ∂P.prod Q|
      = |∫ q, ∫ z, f (Φ (q, z)) ∂μ.prod ν ∂P.prod Q| := by
        rw [← integral_prod (fun q => f (Φ q)) (hΦ.integrable_comp_of_integrable hf)]
        conv_lhs => rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable
          (by rw [hΦ.map_eq]; exact hf.1)]
    _ ≤ cutNorm μ ν F := by
        simpa using norm_integral_le_of_norm_le_const (μ := P.prod Q)
          (f := fun q => ∫ z, f (Φ (q, z)) ∂μ.prod ν) (.of_forall h2)

/-- **The counting lemma** (Panchenko, (A.11)). Let `F r c` and `G r c` be functions of two
variables with values in `[0, 1]`. If the points `u r` and `v c` are independent with the laws `μ`
and `ν`, then the averages of the products `∏ F r c (u r, v c)` and `∏ G r c (u r, v c)` over all
the entries differ by at most the sum of the distances between `F r c` and `G r c` in the cut
norm. -/
theorem abs_integral_prod_sub_prod_le_sum_cutNorm {F G : R × C → α × β → ℝ}
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hF1 : ∀ i z, F i z ∈ Set.Icc 0 1) (hG1 : ∀ i z, G i z ∈ Set.Icc 0 1) :
    |(∫ p, ∏ i, F i (p.1 i.1, p.2 i.2)
        ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν)) -
      ∫ p, ∏ i, G i (p.1 i.1, p.2 i.2)
        ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν)| ≤
      ∑ i, cutNorm μ ν (F i - G i) := by
  classical
  let K : Finset (R × C) → R × C → α × β → unitInterval := fun s i z =>
    if i ∈ s then ⟨F i z, hF1 i z⟩ else ⟨G i z, hG1 i z⟩
  have hK : ∀ s i, Measurable (K s i) := fun s i => by
    by_cases h : i ∈ s
    · simpa only [K, ite_eq_left h] using (hF i).subtype_mk
    · simpa only [K, ite_eq_right h] using (hG i).subtype_mk
  let I : Finset (R × C) → ℝ := fun s => ∫ p, ∏ i, (K s i (p.1 i.1, p.2 i.2) : ℝ)
    ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν)
  have hI : ∀ s : Finset (R × C), Integrable (fun p : (R → α) × (C → β) =>
      ∏ i, (K s i (p.1 i.1, p.2 i.2) : ℝ))
        ((Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν)) := fun s =>
    .of_bound (Finset.measurable_fun_prod _ fun i _ =>
      ((hK s i).comp (by fun_prop)).subtypeVal).aestronglyMeasurable 1 (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => unitInterval.nonneg _)]
        exact prod_le_one₀ (fun i _ => unitInterval.nonneg _) fun i _ => unitInterval.le_one _)
  have key : ∀ s, |I s - I ∅| ≤ ∑ i ∈ s, cutNorm μ ν (F i - G i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have h1 : I (insert j s) - I s = ∫ p, (F j - G j) (p.1 j.1, p.2 j.2) *
          ∏ i ∈ univ.erase j, (K s i (p.1 i.1, p.2 i.2) : ℝ)
            ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν) := by
        simp only [I]
        rw [← integral_sub (hI _) (hI _)]
        refine integral_congr_ae (.of_forall fun p => ?_)
        have h2 : ∏ i ∈ univ.erase j, (K (insert j s) i (p.1 i.1, p.2 i.2) : ℝ) =
            ∏ i ∈ univ.erase j, (K s i (p.1 i.1, p.2 i.2) : ℝ) := prod_congr rfl fun i hi => by
          simp only [K, mem_insert, ne_of_mem_erase hi, false_or]
        simp only
        rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j), h2, ← sub_mul]
        simp [K, hj]
      have h3 := abs_integral_mul_prod_le_cutNorm (μ := μ) (ν := ν) (F := F j - G j)
        (.of_bound ((hF j).sub (hG j)).aestronglyMeasurable 1 (.of_forall fun z =>
          abs_sub_le_iff.2 ⟨by linarith [(hF1 j z).2, (hG1 j z).1],
            by linarith [(hF1 j z).1, (hG1 j z).2]⟩)) (hK s) (notMem_erase j univ)
      rw [← h1] at h3
      rw [sum_insert hj]
      calc |I (insert j s) - I ∅| ≤ |I (insert j s) - I s| + |I s - I ∅| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add h3 ih
  simpa [I, K] using key univ

/-- **The joint moments converge if the functions converge in the cut norm after a change of
variables.** Let `F i e` be functions with values in `[0, 1]` on spaces that depend on `i`. If
measure preserving maps of the two variables transform `F i e` into functions that converge to `G e`
in the cut norm for all entries `e`, then the averages of the products over the entries of the
sampled arrays converge. -/
theorem tendsto_integral_prod_of_tendsto_cutNorm {ι : Type*} {l : Filter ι} {A B : ι → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] {μ' : ∀ i, Measure (A i)}
    {ν' : ∀ i, Measure (B i)} [∀ i, IsProbabilityMeasure (μ' i)] [∀ i, IsProbabilityMeasure (ν' i)]
    {T : ∀ i, α → A i} {T' : ∀ i, β → B i} (hT : ∀ i, MeasurePreserving (T i) μ (μ' i))
    (hT' : ∀ i, MeasurePreserving (T' i) ν (ν' i)) {F : ∀ i, R × C → A i × B i → ℝ}
    {G : R × C → α × β → ℝ} (hF : ∀ i e, Measurable (F i e)) (hG : ∀ e, Measurable (G e))
    (hF1 : ∀ i e z, F i e z ∈ Set.Icc 0 1) (hG1 : ∀ e z, G e z ∈ Set.Icc 0 1)
    (h : ∀ e, Tendsto (fun i => cutNorm μ ν fun z => F i e (T i z.1, T' i z.2) - G e z) l (𝓝 0)) :
    Tendsto (fun i => ∫ p, ∏ e, F i e (p.1 e.1, p.2 e.2)
        ∂(Measure.pi fun _ : R => μ' i).prod (Measure.pi fun _ : C => ν' i)) l
      (𝓝 (∫ p, ∏ e, G e (p.1 e.1, p.2 e.2)
        ∂(Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
    (by simpa using tendsto_finsetSum univ fun e _ => h e))
  have hm : MeasurePreserving (Prod.map (fun u r => T i (u r)) fun v c => T' i (v c))
      ((Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : C => ν))
      ((Measure.pi fun _ : R => μ' i).prod (Measure.pi fun _ : C => ν' i)) :=
    (measurePreserving_pi _ _ fun _ => hT i).prod (measurePreserving_pi _ _ fun _ => hT' i)
  have hFm : Measurable fun p : (R → A i) × (C → B i) => ∏ e, F i e (p.1 e.1, p.2 e.2) :=
    Finset.measurable_fun_prod _ fun e _ => (hF i e).comp (by fun_prop)
  have h1 := abs_integral_prod_sub_prod_le_sum_cutNorm (μ := μ) (ν := ν)
    (F := fun e z => F i e (T i z.1, T' i z.2)) (G := G)
    (fun e => (hF i e).comp (((hT i).measurable.comp measurable_fst).prodMk
      ((hT' i).measurable.comp measurable_snd))) hG (fun e z => hF1 i e _) hG1
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hFm.aestronglyMeasurable]
  exact h1

end MeasureTheory
