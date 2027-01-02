/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The second moment method for pairs of independent samples

Some event of a family occurs with probability near `1` as soon as the number of events that occur
has a variance much smaller than its squared mean. This file states this for a finite family, for a
family indexed by pairs, and for the pairs of an i.i.d. sample.

* `ProbabilityTheory.measureReal_forall_notMem_le_sum_div_sq`: for a finite family of events `E z`,
  `P(no E z) ≤ (∑ z, ∑ w, P(E z ∩ E w) - (∑ z, P(E z))²) / (∑ z, P(E z))²`;
* `ProbabilityTheory.measureReal_forall_notMem_le`: for events `E i j` of probability `p` such that
  two events with no common index satisfy `P(E i j ∩ E i' j') ≤ p²`, and two events with one common
  index satisfy `P(E ∩ E') ≤ q`, the probability that no event occurs is at most
  `1 / (|s| |t| p) + (q / p²) (1 / |s| + 1 / |t|)`;
* `ProbabilityTheory.measureReal_pi_forall_notMem_le`: the same bound for the events
  `(ξ ν, ξ μ) ∈ S ν`, where the `ξ ν` are independent of law `Q`. Here `q` bounds the means of
  the products of two sections of the relations `S ν`;
* `ProbabilityTheory.tendsto_measureReal_pi_exists_pair_mem`: if `M` is the number of samples,
  `M² p → ∞` and `q / (M p²) → 0`, then some pair `ν ≠ μ` satisfies `(ξ ν, ξ μ) ∈ S ν` with
  probability tending to `1`.

The second moment method is standard (N. Alon and J. Spencer, *The Probabilistic Method*,
Section 4.3). The forms for pairs are not taken from a source.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace ProbabilityTheory

section Events

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The second moment method for a finite family of events**: the probability that none of the
events `E z` occurs is at most
`(∑ z, ∑ w, P(E z ∩ E w) - (∑ z, P(E z))²) / (∑ z, P(E z))²`, the variance of the number of events
that occur divided by its squared mean. -/
theorem measureReal_forall_notMem_le_sum_div_sq {s : Finset α} {E : α → Set Ω}
    (hE : ∀ z ∈ s, MeasurableSet (E z)) (h0 : ∑ z ∈ s, P.real (E z) ≠ 0) :
    P.real {ω | ∀ z ∈ s, ω ∉ E z} ≤
      (∑ z ∈ s, ∑ w ∈ s, P.real (E z ∩ E w) - (∑ z ∈ s, P.real (E z)) ^ 2) /
        (∑ z ∈ s, P.real (E z)) ^ 2 := by
  have hi (A : Set Ω) (hA : MeasurableSet A) : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hL : MemLp (fun ω => ∑ z ∈ s, (E z).indicator (1 : Ω → ℝ) ω) 2 P :=
    memLp_finsetSum _ fun z hz => (memLp_const (1 : ℝ)).indicator (hE z hz).nullMeasurableSet
  have hmean : ∫ ω, ∑ z ∈ s, (E z).indicator (1 : Ω → ℝ) ω ∂P = ∑ z ∈ s, P.real (E z) := by
    rw [integral_finsetSum _ fun z hz => hi _ (hE z hz)]
    exact sum_congr rfl fun z hz => integral_indicator_one (hE z hz)
  have hsq : ∫ ω, (∑ z ∈ s, (E z).indicator (1 : Ω → ℝ) ω) ^ 2 ∂P =
      ∑ z ∈ s, ∑ w ∈ s, P.real (E z ∩ E w) := by
    have h (ω) : (∑ z ∈ s, (E z).indicator (1 : Ω → ℝ) ω) ^ 2 =
        ∑ z ∈ s, ∑ w ∈ s, (E z ∩ E w).indicator (1 : Ω → ℝ) ω := by
      simp only [sq, sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
    simp_rw [h]
    rw [integral_finsetSum _ fun z hz =>
      integrable_finsetSum _ fun w hw => hi _ ((hE z hz).inter (hE w hw))]
    refine sum_congr rfl fun z hz => ?_
    rw [integral_finsetSum _ fun w hw => hi _ ((hE z hz).inter (hE w hw))]
    exact sum_congr rfl fun w hw => integral_indicator_one ((hE z hz).inter (hE w hw))
  have h := measureReal_eq_zero_le_variance_div_sq hL (by rwa [hmean])
  rw [variance_eq_sub hL, hmean] at h
  simp only [Pi.pow_apply, hsq] at h
  refine le_trans (measureReal_mono fun ω hω => ?_) h
  exact sum_eq_zero fun z hz => Set.indicator_of_notMem (hω z hz) _

/-- **The second moment method for events indexed by pairs.** Let the events `E i j` with `i ∈ s`,
`j ∈ t` have probability `p > 0`. Suppose that `P(E i j ∩ E i' j') ≤ p²` when `i ≠ i'` and
`j ≠ j'`, and that `P(E ∩ E') ≤ q` for two distinct events with one common index. Then none of
the events occurs with probability at most `1 / (|s| |t| p) + (q / p²) (1 / |s| + 1 / |t|)`. -/
theorem measureReal_forall_notMem_le {s : Finset α} {t : Finset β} (hs : s.Nonempty)
    (ht : t.Nonempty) {E : α → β → Set Ω} (hE : ∀ i ∈ s, ∀ j ∈ t, MeasurableSet (E i j)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hEp : ∀ i ∈ s, ∀ j ∈ t, P.real (E i j) = p)
    (hpair : ∀ i ∈ s, ∀ i' ∈ s, ∀ j ∈ t, ∀ j' ∈ t, i ≠ i' → j ≠ j' →
      P.real (E i j ∩ E i' j') ≤ p ^ 2)
    (hrow : ∀ i ∈ s, ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → P.real (E i j ∩ E i j') ≤ q)
    (hcol : ∀ i ∈ s, ∀ i' ∈ s, ∀ j ∈ t, i ≠ i' → P.real (E i j ∩ E i' j) ≤ q) :
    P.real {ω | ∀ i ∈ s, ∀ j ∈ t, ω ∉ E i j} ≤
      1 / (#s * #t * p) + q / p ^ 2 * (1 / #s + 1 / #t) := by
  classical
  have hs0 : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have ht0 : (0 : ℝ) < #t := by exact_mod_cast ht.card_pos
  have hmean : ∑ z ∈ s ×ˢ t, P.real (E z.1 z.2) = #s * #t * p := by
    rw [sum_congr rfl fun z hz => hEp _ (mem_product.1 hz).1 _ (mem_product.1 hz).2]
    simp [card_product]
  have hterm : ∀ i ∈ s, ∀ j ∈ t, ∀ i' ∈ s, ∀ j' ∈ t, P.real (E i j ∩ E i' j') ≤
      p ^ 2 + (if i = i' then if j = j' then p else 0 else 0) + (if i = i' then q else 0) +
        if j = j' then q else 0 := by
    intro i hi j hj i' hi' j' hj'
    have hp2 := sq_nonneg p
    by_cases h1 : i = i' <;> by_cases h2 : j = j'
    · subst h1 h2
      simp only [Set.inter_self, ite_true, hEp i hi j hj]
      linarith
    · subst h1
      simpa [h2] using (hrow i hi j hj j' hj' h2).trans (le_add_of_nonneg_left hp2)
    · subst h2
      simpa [h1] using (hcol i hi i' hi' j hj h1).trans (le_add_of_nonneg_left hp2)
    · simpa [h1, h2] using hpair i hi i' hi' j hj j' hj' h1 h2
  have hsq : ∑ z ∈ s ×ˢ t, ∑ w ∈ s ×ˢ t, P.real (E z.1 z.2 ∩ E w.1 w.2) ≤
      (#s * #t * p) ^ 2 + #s * #t * p + #s * #t ^ 2 * q + #s ^ 2 * #t * q := by
    simp_rw [sum_product]
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun i' hi' =>
      sum_le_sum fun j' hj' => hterm i hi j hj i' hi' j' hj').trans_eq ?_
    simp +contextual only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_irrel,
      mul_ite, mul_zero, sum_ite_eq, ite_true]
    ring
  have h := measureReal_forall_notMem_le_sum_div_sq (P := P) (s := s ×ˢ t)
    (E := fun z => E z.1 z.2) (fun z hz => hE _ (mem_product.1 hz).1 _ (mem_product.1 hz).2)
    (by rw [hmean]; positivity)
  simp only [hmean, mem_product, and_imp, Prod.forall] at h
  refine le_trans (measureReal_mono fun ω hω => ?_) (h.trans ?_)
  · exact fun i j hi hj => hω i hi j hj
  calc _ ≤ (#s * #t * p + #s * #t ^ 2 * q + #s ^ 2 * #t * q) / (#s * #t * p) ^ 2 := by
        gcongr
        linarith
    _ = _ := by field_simp; ring

end Events

section Pi

variable {κ X : Type*} [Fintype κ] [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]

/-- For independent `ξ ν`, `ξ μ`, `ξ μ'` of law `Q`, both pairs `(ξ ν, ξ μ)` and `(ξ ν, ξ μ')`
satisfy a relation with probability `∫ x, Q(S_x) Q(S'_x) dQ(x)`, where `S_x` and `S'_x` are the
sections at `x`. -/
theorem measureReal_pi_pair_mem_inter_pair_mem {S S' : Set (X × X)} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') {ν μ μ' : κ} (h1 : ν ≠ μ) (h2 : ν ≠ μ') (h3 : μ ≠ μ') :
    (Measure.pi fun _ : κ => Q).real ({ξ | (ξ ν, ξ μ) ∈ S} ∩ {ξ | (ξ ν, ξ μ') ∈ S'}) =
      ∫ x, Q.real (Prod.mk x ⁻¹' S) * Q.real (Prod.mk x ⁻¹' S') ∂Q := by
  have hm : MeasurableSet {z : X × X × X | (z.1, z.2.1) ∈ S ∧ (z.1, z.2.2) ∈ S'} :=
    (measurableSet_preimage (by fun_prop) hS).inter (measurableSet_preimage (by fun_prop) hS')
  calc _ = (Q.prod (Q.prod Q)).real {z : X × X × X | (z.1, z.2.1) ∈ S ∧ (z.1, z.2.2) ∈ S'} :=
        congrArg ENNReal.toReal ((measurePreserving_eval_triple (fun _ : κ => Q) h1 h2
          h3).measure_preimage hm.nullMeasurableSet)
    _ = _ := by
        rw [← integral_measureReal_prodMk_left hm (measure_ne_top _ _)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        exact measureReal_prod_prod (Prod.mk x ⁻¹' S) (Prod.mk x ⁻¹' S')

/-- **The second moment method for the pairs of an i.i.d. sample.** Let the `ξ ν` be independent
of law `Q` and let the relations `S ν` have probability `p > 0` under `Q ⊗ Q`. Suppose that
`∫ Q(S ν at first coordinate x)² dQ(x) ≤ q` and, for `ν ≠ ν'`, that
`∫ Q(S ν at second coordinate y) Q(S ν' at second coordinate y) dQ(y) ≤ q`. For disjoint `s`, `t`,
no pair `(ν, μ) ∈ s × t` satisfies `(ξ ν, ξ μ) ∈ S ν` with probability at most
`1 / (|s| |t| p) + (q / p²) (1 / |s| + 1 / |t|)`. -/
theorem measureReal_pi_forall_notMem_le {S : κ → Set (X × X)} (hS : ∀ ν, MeasurableSet (S ν))
    {p q : ℝ} (hp : 0 < p) (hpS : ∀ ν, (Q.prod Q).real (S ν) = p)
    (hrow : ∀ ν, ∫ x, Q.real (Prod.mk x ⁻¹' S ν) ^ 2 ∂Q ≤ q)
    (hcol : ∀ ν ν', ν ≠ ν' →
      ∫ y, Q.real ((·, y) ⁻¹' S ν) * Q.real ((·, y) ⁻¹' S ν') ∂Q ≤ q)
    {s t : Finset κ} (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t) :
    (Measure.pi fun _ : κ => Q).real {ξ | ∀ ν ∈ s, ∀ μ ∈ t, (ξ ν, ξ μ) ∉ S ν} ≤
      1 / (#s * #t * p) + q / p ^ 2 * (1 / #s + 1 / #t) := by
  have hne {ν μ : κ} (hν : ν ∈ s) (hμ : μ ∈ t) : ν ≠ μ := fun h => disjoint_left.1 hst hν (h ▸ hμ)
  have hval {ν μ : κ} (hν : ν ∈ s) (hμ : μ ∈ t) :
      (Measure.pi fun _ : κ => Q).real {ξ | (ξ ν, ξ μ) ∈ S ν} = p :=
    (congrArg ENNReal.toReal ((TauCeti.measurePreserving_eval_pair (fun _ : κ => Q)
      (hne hν hμ)).measure_preimage (hS ν).nullMeasurableSet)).trans (hpS ν)
  have hq : 0 ≤ q := (integral_nonneg fun _ => sq_nonneg _).trans (hrow hs.choose)
  refine measureReal_forall_notMem_le hs ht (E := fun ν μ => {ξ : κ → X | (ξ ν, ξ μ) ∈ S ν})
    (fun ν _ μ _ => measurableSet_preimage (by fun_prop) (hS ν)) hp hq
    (fun ν hν μ hμ => hval hν hμ) ?_ ?_ ?_
  · intro ν hν ν' hν' μ hμ μ' hμ' h1 h2
    have hind : iIndepFun (fun (μ : κ) (ξ : κ → X) => ξ μ) (Measure.pi fun _ : κ => Q) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    have h := congrArg ENNReal.toReal ((hind.indepFun_prodMk_prodMk
      (fun _ => measurable_pi_apply _) ν μ ν' μ' h1 (hne hν hμ') (hne hν' hμ).symm
      h2).measure_inter_preimage_eq_mul _ _ (hS ν) (hS ν'))
    rw [ENNReal.toReal_mul] at h
    exact (h.trans (by rw [sq]; exact congrArg₂ _ (hval hν hμ) (hval hν' hμ'))).le
  · intro ν hν μ hμ μ' hμ' h
    rw [measureReal_pi_pair_mem_inter_pair_mem Q (hS ν) (hS ν) (hne hν hμ) (hne hν hμ') h]
    simpa only [sq] using hrow ν
  · intro ν hν ν' hν' μ hμ h
    exact (measureReal_pi_pair_mem_inter_pair_mem Q (S := Prod.swap ⁻¹' S ν)
      (S' := Prod.swap ⁻¹' S ν') (measurable_swap (hS ν)) (measurable_swap (hS ν'))
      (hne hν hμ).symm (hne hν' hμ).symm h).trans_le (hcol ν ν' h)

/-- **Some pair of an i.i.d. sample satisfies a relation**, explicit bound. In the setting of
`measureReal_pi_forall_notMem_le`, for a sample of size `M ≥ 2`, no pair `ν ≠ μ` satisfies
`(ξ ν, ξ μ) ∈ S ν` with probability at most `9 / (M² p) + 6 q / (M p²)`. -/
theorem measureReal_pi_forall_ne_notMem_le {S : κ → Set (X × X)}
    (hS : ∀ ν, MeasurableSet (S ν)) {p q : ℝ} (hp : 0 < p)
    (hpS : ∀ ν, (Q.prod Q).real (S ν) = p)
    (hrow : ∀ ν, ∫ x, Q.real (Prod.mk x ⁻¹' S ν) ^ 2 ∂Q ≤ q)
    (hcol : ∀ ν ν', ν ≠ ν' →
      ∫ y, Q.real ((·, y) ⁻¹' S ν) * Q.real ((·, y) ⁻¹' S ν') ∂Q ≤ q)
    (hκ : 2 ≤ Fintype.card κ) :
    (Measure.pi fun _ : κ => Q).real {ξ | ∀ ν μ, ν ≠ μ → (ξ ν, ξ μ) ∉ S ν} ≤
      9 / (Fintype.card κ ^ 2 * p) + 6 * (q / (Fintype.card κ * p ^ 2)) := by
  classical
  set m := Fintype.card κ / 2
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset κ)) (n := m)
    (by rw [card_univ]; omega)
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := sᶜ) (n := m) (by rw [card_compl, hs]; omega)
  have hm : (Fintype.card κ : ℝ) / 3 ≤ m := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : Fintype.card κ ≤ m * 3)
  have hκ0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hst : Disjoint s t := disjoint_left.2 fun ν h1 h2 => mem_compl.1 (hts h2) h1
  have hsne : s.Nonempty := card_pos.1 (by omega)
  have hq : 0 ≤ q := (integral_nonneg fun _ => sq_nonneg _).trans (hrow hsne.choose)
  refine le_trans (measureReal_mono fun ξ hξ => ?_) ((measureReal_pi_forall_notMem_le Q hS hp hpS
    hrow hcol hsne (card_pos.1 (by omega)) hst).trans ?_)
  · exact fun ν hν μ hμ => hξ ν μ fun h => disjoint_left.1 hst hν (h ▸ hμ)
  rw [hs, ht]
  calc 1 / (m * m * p) + q / p ^ 2 * (1 / m + 1 / m)
      ≤ 1 / (Fintype.card κ / 3 * (Fintype.card κ / 3) * p) +
          q / p ^ 2 * (1 / (Fintype.card κ / 3) + 1 / (Fintype.card κ / 3)) := by gcongr
    _ = _ := by field_simp; ring

end Pi

/-- **Some pair of a large i.i.d. sample satisfies a relation.** For each `n` let the `ξ ν`,
`ν ∈ κ n`, be independent of law `Q n` and let the relations `S n ν` have probability `p n`. Let
`q n` bound the means `∫ Q(S ν at first coordinate x)² dQ(x)` and, for `ν ≠ ν'`, the means
`∫ Q(S ν at second coordinate y) Q(S ν' at second coordinate y) dQ(y)`. If `|κ n|² p n → ∞` and
`q n / (|κ n| (p n)²) → 0`, then with probability tending to `1` there are `ν ≠ μ` with
`(ξ ν, ξ μ) ∈ S n ν`. -/
theorem tendsto_measureReal_pi_exists_pair_mem {γ : Type*} {l : Filter γ} {κ X : γ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, MeasurableSpace (X n)] {Q : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (Q n)] {S : ∀ n, κ n → Set (X n × X n)}
    (hS : ∀ n ν, MeasurableSet (S n ν)) {p q : γ → ℝ}
    (hpS : ∀ n ν, ((Q n).prod (Q n)).real (S n ν) = p n)
    (hrow : ∀ n ν, ∫ x, (Q n).real (Prod.mk x ⁻¹' S n ν) ^ 2 ∂(Q n) ≤ q n)
    (hcol : ∀ n ν ν', ν ≠ ν' →
      ∫ y, (Q n).real ((·, y) ⁻¹' S n ν) * (Q n).real ((·, y) ⁻¹' S n ν') ∂(Q n) ≤ q n)
    (hp : Tendsto (fun n => (Fintype.card (κ n) : ℝ) ^ 2 * p n) l atTop)
    (hq : Tendsto (fun n => q n / (Fintype.card (κ n) * p n ^ 2)) l (𝓝 0)) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Q n).real
      {ξ | ∃ ν μ, ν ≠ μ ∧ (ξ ν, ξ μ) ∈ S n ν}) l (𝓝 1) := by
  have hcompl (n) : (Measure.pi fun _ : κ n => Q n).real {ξ | ∃ ν μ, ν ≠ μ ∧ (ξ ν, ξ μ) ∈ S n ν} =
      1 - (Measure.pi fun _ : κ n => Q n).real {ξ | ∀ ν μ, ν ≠ μ → (ξ ν, ξ μ) ∉ S n ν} := by
    rw [← probReal_compl_eq_one_sub]
    · congr 1
      ext ξ
      simp
    · simp only [Set.ofPred_forall]
      exact .iInter fun ν => .iInter fun μ => .iInter fun _ =>
        (measurableSet_preimage (by fun_prop) (hS n ν)).compl
  simp_rw [hcompl]
  have hbound : Tendsto (fun n => 9 / ((Fintype.card (κ n) : ℝ) ^ 2 * p n) +
      6 * (q n / (Fintype.card (κ n) * p n ^ 2))) l (𝓝 0) := by
    simpa using (hp.const_div_atTop 9).add (hq.const_mul 6)
  have h0 := squeeze_zero' (.of_forall fun n => measureReal_nonneg) (?_ : ∀ᶠ n in l,
    (Measure.pi fun _ : κ n => Q n).real {ξ | ∀ ν μ, ν ≠ μ → (ξ ν, ξ μ) ∉ S n ν} ≤ _) hbound
  · simpa using h0.const_sub 1
  filter_upwards [hp.eventually_gt_atTop 1] with n hn
  have hne : Nonempty (κ n) := by
    by_contra h
    simp only [not_nonempty_iff] at h
    norm_num [Fintype.card_eq_zero] at hn
  have hp1 : p n ≤ 1 := (hpS n hne.some).symm.trans_le measureReal_le_one
  have hM : (1 : ℝ) < Fintype.card (κ n) := by
    by_contra! h
    have h2 : (Fintype.card (κ n) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h
    nlinarith [sq_nonneg (Fintype.card (κ n) : ℝ)]
  exact measureReal_pi_forall_ne_notMem_le (Q n) (hS n)
    (pos_of_mul_pos_right (one_pos.trans hn) (sq_nonneg _)) (hpS n) (hrow n) (hcol n)
    (by exact_mod_cast hM)

end ProbabilityTheory
