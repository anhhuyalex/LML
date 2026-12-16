/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiExtIci
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Ultrametricity

/-!
# The law of one overlap determines the law of the array

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.measure_forall_le_eq`,
  `ProbabilityTheory.GhirlandaGuerra.map_offDiag_eq`: for exchangeable, symmetric and ultrametric
  arrays that satisfy the Ghirlanda–Guerra identities, the law of `R 0 1` determines the law of the
  entries off the diagonal.
* `ProbabilityTheory.GhirlandaGuerra.eq_of_map_apply_zero_one_eq`,
  `ProbabilityTheory.GhirlandaGuerra.eq_of_map_inner_eq`: Theorem 2.13, for the arrays of samples
  from two random measures.

## Proof

It is enough to compute the probability that `R l l' ≥ t l l'` for all `l ≠ l' < n`.  Use induction
on `n`.  After a permutation of the replicas, the largest threshold is `t i n`.  On the event
`R i n ≥ t i n`, ultrametricity turns the conditions on the row of replica `n` into conditions on
the row of replica `i`.  So only one condition on replica `n` is left, and the Ghirlanda–Guerra
identities express its probability by probabilities for `n` replicas.  The diagonal is constant by
Theorem 2.15, and the constant is determined by the law of `R 0 1`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, Theorem 2.13.
-/

@[expose] public section

open MeasureTheory Function Finset Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [LinearOrder E]

/-- Let `R` be symmetric and ultrametric, and let `t` be symmetric thresholds for the first `n + 1`
replicas, of which `t i n` is the largest.  If `R i n ≥ t i n`, then the lower bounds for the row of
replica `n` can be replaced by the same lower bounds for the row of replica `i`. -/
theorem forall_le_succ_iff_of_min_le {R t : ℕ → ℕ → E} {n i : ℕ}
    (hi : i < n) (hR : ∀ l l', R l l' = R l' l)
    (hu : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (ht : ∀ l l', t l l' = t l' l) (hM : ∀ l ≤ n, ∀ l' ≤ n, l ≠ l' → t l l' ≤ t i n) :
    (∀ l < n + 1, ∀ l' < n + 1, l ≠ l' → t l l' ≤ R l l') ↔
      (∀ l < n, ∀ l' < n, l ≠ l' → (if l = i then max (t i l') (t l' n) else
        if l' = i then max (t i l) (t l n) else t l l') ≤ R l l') ∧ t i n ≤ R i n := by
  have key : ∀ l < n, l ≠ i → t i n ≤ R i n →
      (t l n ≤ R l n ↔ t l n ≤ R i l) := fun l hl hli h => by
    have h1 := hM l hl.le n le_rfl hl.ne
    have h2 := hu i l n hli.symm hi.ne hl.ne
    have h3 := hu l n i hl.ne hli hi.ne'
    rw [hR l i, hR n i] at h3
    exact ⟨fun h4 => (le_min (h1.trans h) h4).trans h2, fun h4 => (le_min h4 (h1.trans h)).trans h3⟩
  constructor
  · intro h
    have h0 := h i (by omega) n (by omega) hi.ne
    refine ⟨fun l hl l' hl' hne => ?_, h0⟩
    split_ifs with h1 h2
    · subst h1
      exact max_le (h l (by omega) l' (by omega) hne)
        ((key l' hl' hne.symm h0).1 (h l' (by omega) n (by omega) hl'.ne))
    · subst h2
      rw [hR l l']
      exact max_le (h l' (by omega) l (by omega) hne.symm)
        ((key l hl hne h0).1 (h l (by omega) n (by omega) hl.ne))
    · exact h l (by omega) l' (by omega) hne
  · rintro ⟨h, h0⟩
    have h1 : ∀ l < n, t l n ≤ R l n := fun l hl => by
      by_cases hli : l = i
      · rwa [hli]
      · have := h i hi l hl (Ne.symm hli)
        rw [ite_eq_left rfl] at this
        exact (key l hl hli h0).2 ((le_max_right _ _).trans this)
    intro l hl l' hl' hne
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hl' | rfl
    · refine le_trans ?_ (h l hl l' hl' hne)
      split_ifs with h2 h3
      · rw [h2]; exact le_max_left _ _
      · rw [h3, ht]; exact le_max_left _ _
      · exact le_rfl
    · exact h1 l hl
    · rw [ht, hR]; exact h1 l' hl'
    · exact absurd rfl hne

variable [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- The event that the overlaps of the first `n` replicas are above given thresholds is
measurable. -/
theorem measurableSet_forall_le_overlap (n : ℕ) (t : ℕ → ℕ → E) :
    MeasurableSet {R : ℕ → ℕ → E | ∀ l < n, ∀ l' < n, l ≠ l' → t l l' ≤ R l l'} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun l => .iInter fun _ => .iInter fun l' => .iInter fun _ => .iInter fun _ =>
    measurableSet_le measurable_const (by fun_prop)

/-- **The probability of lower bounds for `n + 1` replicas.**  Let the largest threshold be `t i n`,
and let `u` be the thresholds of `forall_le_succ_iff_of_min_le`.  Then the Ghirlanda–Guerra
identities express the probability that `R` is above the thresholds `t` by the law of `R 0 1` and by
probabilities of the same form for `n` replicas. -/
theorem GhirlandaGuerra.mul_measure_forall_le_eq {μ : Measure (ℕ → ℕ → E)} [IsProbabilityMeasure μ]
    (h : GhirlandaGuerra μ) (hs : ∀ᵐ R ∂μ, ∀ l l', R l l' = R l' l)
    (hu : ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    {t u : ℕ → ℕ → E} {n : ℕ} (i : Fin n) (ht : ∀ l l', t l l' = t l' l)
    (hM : ∀ l ≤ n, ∀ l' ≤ n, l ≠ l' → t l l' ≤ t i n)
    (hut : ∀ l l', u l l' = if l = i then max (t i l') (t l' n) else
      if l' = i then max (t i l) (t l n) else t l l') :
    (n : ℝ≥0∞) * μ {R | ∀ l < n + 1, ∀ l' < n + 1, l ≠ l' → t l l' ≤ R l l'} =
      μ {R | ∀ l < n, ∀ l' < n, l ≠ l' → u l l' ≤ R l l'} * μ {R | R 0 1 ∈ Set.Ici (t i n)} +
        ∑ j ∈ univ.erase i, μ {R | ∀ l < n, ∀ l' < n, l ≠ l' →
          (if l = i ∧ l' = j then max (u l l') (t i n) else u l l') ≤ R l l'} := by
  let D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E) := {x | ∀ p, u p.1.1 p.1.2 ≤ x p}
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    exact .iInter fun p => measurableSet_le measurable_const (measurable_pi_apply p)
  have hDiff : ∀ R : ℕ → ℕ → E, offDiag[n, R] ∈ D ↔
      ∀ l < n, ∀ l' < n, l ≠ l' → u l l' ≤ R l l' := fun R =>
    ⟨fun hR l hl l' hl' hne => hR ⟨(⟨l, hl⟩, ⟨l', hl'⟩), fun h => hne (congrArg Fin.val h)⟩,
      fun hR p => hR _ p.1.1.2 _ p.1.2.2 fun h => p.2 (Fin.ext h)⟩
  have h1 := h.measure_eq i hD (measurableSet_Ici (a := t i n))
  simp only [hDiff] at h1
  refine Eq.trans (congrArg _ (measure_congr ?_)) (h1.trans (congrArg _ (sum_congr rfl
    fun j hj => congrArg _ (Set.ext fun R => ?_))))
  · filter_upwards [hs, hu] with R hR hRu
    refine propext ((forall_le_succ_iff_of_min_le i.2 hR hRu ht hM).trans ?_)
    simp only [← hut]
    rfl
  · have hij : (i : ℕ) ≠ j := fun h => (ne_of_mem_erase hj) (Fin.ext h.symm)
    constructor
    · rintro ⟨h2, h3⟩ l hl l' hl' hne
      split_ifs with h4
      · exact max_le (h2 l hl l' hl' hne) (by rw [h4.1, h4.2]; exact h3)
      · exact h2 l hl l' hl' hne
    · intro h2
      refine ⟨fun l hl l' hl' hne => le_trans ?_ (h2 l hl l' hl' hne), ?_⟩
      · split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      · have := h2 i i.2 j j.2 hij
        rw [ite_eq_left ⟨rfl, rfl⟩] at this
        exact (le_max_right _ _).trans this

/-- For an exchangeable array, the thresholds can be exchanged along a transposition of the
replicas. -/
theorem measure_forall_le_comp_swap {μ : Measure (ℕ → ℕ → E)}
    (he : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (t : ℕ → ℕ → E) {n a b : ℕ} (ha : a < n) (hb : b < n) :
    μ {R | ∀ l < n, ∀ l' < n, l ≠ l' → t l l' ≤ R l l'} =
      μ {R | ∀ l < n, ∀ l' < n, l ≠ l' → t (Equiv.swap a b l) (Equiv.swap a b l') ≤ R l l'} := by
  have hlt : ∀ l < n, Equiv.swap a b l < n := fun l hl => by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  have hfin : {l | Equiv.swap a b l ≠ l}.Finite := ({a, b} : Set ℕ).toFinite.subset fun l hl => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hl (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  conv_lhs => rw [← he _ hfin]
  refine (Measure.map_apply (by fun_prop) (measurableSet_forall_le_overlap n t)).trans
    (congrArg _ (Set.ext fun R => ⟨fun h l hl l' hl' hne => ?_, fun h l hl l' hl' hne => ?_⟩))
  · simpa using h _ (hlt l hl) _ (hlt l' hl') fun h => hne ((Equiv.swap a b).injective h)
  · simpa using h _ (hlt l hl) _ (hlt l' hl') fun h => hne ((Equiv.swap a b).injective h)

/-- The probability that the overlaps of the first `n` replicas are above given thresholds depends
only on the law of `R 0 1`. -/
theorem GhirlandaGuerra.measure_forall_le_eq {μ ν : Measure (ℕ → ℕ → E)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : GhirlandaGuerra μ) (hν : GhirlandaGuerra ν)
    (heμ : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (heν : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → ν.map (fun R l l' => R (e l) (e l')) = ν)
    (hsμ : ∀ᵐ R ∂μ, ∀ l l', R l l' = R l' l) (hsν : ∀ᵐ R ∂ν, ∀ l l', R l l' = R l' l)
    (huμ : ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (huν : ∀ᵐ R ∂ν, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (h01 : μ.map (fun R => R 0 1) = ν.map fun R => R 0 1) (n : ℕ) (t : ℕ → ℕ → E) :
    μ {R | ∀ l < n, ∀ l' < n, l ≠ l' → t l l' ≤ R l l'} =
      ν {R | ∀ l < n, ∀ l' < n, l ≠ l' → t l l' ≤ R l l'} := by
  have h01' : ∀ M : E, μ {R | R 0 1 ∈ Set.Ici M} = ν {R | R 0 1 ∈ Set.Ici M} := fun M => by
    have := congrArg (· (Set.Ici M)) h01
    exact (Measure.map_apply (by fun_prop) measurableSet_Ici).symm.trans
      (this.trans (Measure.map_apply (by fun_prop) measurableSet_Ici))
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    -- symmetric thresholds
    have hsym : ∀ {ρ : Measure (ℕ → ℕ → E)}, (∀ᵐ R ∂ρ, ∀ l l', R l l' = R l' l) →
        ρ {R | ∀ l < n + 1, ∀ l' < n + 1, l ≠ l' → t l l' ≤ R l l'} =
          ρ {R | ∀ l < n + 1, ∀ l' < n + 1, l ≠ l' → max (t l l') (t l' l) ≤ R l l'} :=
      fun hρ => measure_congr (by
        filter_upwards [hρ] with R hR
        exact propext ⟨fun h l hl l' hl' hne => max_le (h l hl l' hl' hne)
          (by rw [hR]; exact h l' hl' l hl hne.symm), fun h l hl l' hl' hne =>
            (le_max_left _ _).trans (h l hl l' hl' hne)⟩)
    rw [hsym hsμ, hsym hsν]
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ → E, ∀ l l', s l l' = max (t l l') (t l' l) := ⟨_, fun _ _ => rfl⟩
    simp only [← hs]
    have hss : ∀ l l', s l l' = s l' l := fun l l' => by rw [hs, hs, max_comm]
    -- the largest threshold
    obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_max_image (range (n + 1)).offDiag
      (fun p => s p.1 p.2) ⟨(0, n), by simp [hn.ne]⟩
    simp only [mem_offDiag, mem_range] at hij hmax
    obtain ⟨hi, hj, hne⟩ := hij
    rw [measure_forall_le_comp_swap heμ s (Nat.lt_succ_self n) hj,
      measure_forall_le_comp_swap heν s (Nat.lt_succ_self n) hj]
    have hlt : ∀ l ≤ n, Equiv.swap n j l < n + 1 := fun l hl => by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    have hi' : Equiv.swap n j i < n := by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    have hM : ∀ l ≤ n, ∀ l' ≤ n, l ≠ l' → s (Equiv.swap n j l) (Equiv.swap n j l') ≤
        s (Equiv.swap n j (Equiv.swap n j i)) (Equiv.swap n j n) := fun l hl l' hl' h => by
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
      exact hmax (_, _) ⟨hlt l hl, hlt l' hl', fun h' => h ((Equiv.swap n j).injective h')⟩
    have h1 := hμ.mul_measure_forall_le_eq hsμ huμ ⟨_, hi'⟩ (fun l l' => hss _ _) hM fun _ _ => rfl
    have h2 := hν.mul_measure_forall_le_eq hsν huν ⟨_, hi'⟩ (fun l l' => hss _ _) hM fun _ _ => rfl
    simp only [ih, h01'] at h1
    exact (ENNReal.mul_right_inj (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)).1
      (h1.trans h2.symm)

/-- **Theorem 2.13 (Panchenko) for laws of arrays.**  Let `μ` and `ν` be laws of exchangeable,
symmetric and ultrametric arrays with entries in a linear order, for which the Ghirlanda–Guerra
identities hold.  If `R 0 1` has the same law under `μ` and under `ν`, then so does the family of
all entries off the diagonal. -/
theorem GhirlandaGuerra.map_offDiag_eq {μ ν : Measure (ℕ → ℕ → E)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : GhirlandaGuerra μ) (hν : GhirlandaGuerra ν)
    (heμ : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (heν : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → ν.map (fun R l l' => R (e l) (e l')) = ν)
    (hsμ : ∀ᵐ R ∂μ, ∀ l l', R l l' = R l' l) (hsν : ∀ᵐ R ∂ν, ∀ l l', R l l' = R l' l)
    (huμ : ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (huν : ∀ᵐ R ∂ν, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (h01 : μ.map (fun R => R 0 1) = ν.map fun R => R 0 1) :
    μ.map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2) =
      ν.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2 := by
  refine (identDistrib_of_forall_finset (P := μ) (P' := ν)
    (X := fun (p : {p : ℕ × ℕ // p.1 ≠ p.2}) (R : ℕ → ℕ → E) => R p.1.1 p.1.2)
    (Y := fun (p : {p : ℕ × ℕ // p.1 ≠ p.2}) (R : ℕ → ℕ → E) => R p.1.1 p.1.2)
    (fun p => by fun_prop) (fun p => by fun_prop) fun J => ?_).map_eq
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ J, p.1.1 < n ∧ p.1.2 < n :=
    ⟨J.sup (fun p => p.1.1 + p.1.2) + 1, fun p hp => by
      have := Finset.le_sup (f := fun p : {p : ℕ × ℕ // p.1 ≠ p.2} => p.1.1 + p.1.2) hp
      omega⟩
  -- the entries of the first `n` replicas
  have hm : Measurable fun R : ℕ → ℕ → E => offDiag[n, R] := by fun_prop
  have hid : IdentDistrib (fun R : ℕ → ℕ → E => offDiag[n, R]) (fun R => offDiag[n, R]) μ ν := by
    refine ⟨hm.aemeasurable, hm.aemeasurable, ?_⟩
    refine Measure.pi_ext_Ici (fun t => ?_)
      (by simp [Measure.map_apply hm MeasurableSet.univ])
    obtain ⟨R₀⟩ := nonempty_of_isProbabilityMeasure μ
    let t' : ℕ → ℕ → E := fun l l' => if h : l < n ∧ l' < n ∧ l ≠ l' then
      t ⟨(⟨l, h.1⟩, ⟨l', h.2.1⟩), fun h' => h.2.2 (congrArg Fin.val h')⟩ else R₀ 0 0
    have ht : (fun R : ℕ → ℕ → E => offDiag[n, R]) ⁻¹' Set.Ici t =
        {R | ∀ l < n, ∀ l' < n, l ≠ l' → t' l l' ≤ R l l'} := Set.ext fun R => by
      constructor
      · intro h l hl l' hl' hne
        simp only [t', hl, hl', hne, ne_eq, not_false_eq_true, and_self, dite_true]
        exact h ⟨(⟨l, hl⟩, ⟨l', hl'⟩), _⟩
      · intro h p
        have hp : (p.1.1 : ℕ) ≠ p.1.2 := fun h' => p.2 (Fin.ext h')
        have := h _ p.1.1.2 _ p.1.2.2 hp
        simp only [t', Fin.is_lt, hp, ne_eq, not_false_eq_true, and_self, dite_true] at this
        exact this
    rw [Measure.map_apply hm measurableSet_Ici, Measure.map_apply hm measurableSet_Ici, ht]
    exact hμ.measure_forall_le_eq hν heμ heν hsμ hsν huμ huν h01 n t'
  exact hid.comp (u := fun (x : {p : Fin n × Fin n // p.1 ≠ p.2} → E) (p : J) =>
    x ⟨(⟨p.1.1.1, (hn p p.2).1⟩, ⟨p.1.1.2, (hn p p.2).2⟩), fun h => p.1.2 (congrArg Fin.val h)⟩)
      (by fun_prop)

/-- If the entries on the diagonal have a constant value, then the law of the array is determined by
the law of the entries off the diagonal. -/
theorem map_offDiag_map_eq_of_ae_apply_self_eq {E : Type*} [MeasurableSpace E]
    {μ : Measure (ℕ → ℕ → E)} {q : E} (hq : ∀ᵐ R ∂μ, ∀ l, R l l = q) :
    (μ.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2).map
      (fun x l l' => if h : l ≠ l' then x ⟨(l, l'), h⟩ else q) = μ := by
  have hm : Measurable fun (x : {p : ℕ × ℕ // p.1 ≠ p.2} → E) l l' =>
      if h : l ≠ l' then x ⟨(l, l'), h⟩ else q := measurable_pi_iff.2 fun l =>
    measurable_pi_iff.2 fun l' => by
      by_cases h : l = l'
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, dite_true]
        exact measurable_pi_apply _
  rw [Measure.map_map hm (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ := μ)]
  refine Measure.map_congr ?_
  filter_upwards [hq] with R hR
  funext l l'
  by_cases h : l = l'
  · simp [h, hR]
  · simp [h]

section RandomMeasure

variable {Ω Ω' X X' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace X'] [SecondCountableTopology X'] [MeasurableSpace X'] [OpensMeasurableSpace X']
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {G' : Ω' → Measure X'}
  [∀ ω, IsProbabilityMeasure (G' ω)] {K : X → X → ℝ} {K' : X' → X' → ℝ} {Λ Λ' : Measure (ℕ → ℕ → ℝ)}

omit [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
  [IsProbabilityMeasure P] in
/-- If the kernel is constant on the diagonal, then so is the array of a sample. -/
theorem ae_forall_apply_self_eq_of_ae_ae (hG : Measurable G) (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) {q : ℝ} (hq : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x = q) :
    ∀ᵐ R ∂Λ, ∀ l, R l l = q := by
  rw [hΛ, ae_map_iff (measurable_array_of_uncurry hK).aemeasurable]
  · exact Measure.ae_bind_infinitePi_forall_mem (ι := ℕ) hG (A := {x | K x x = q})
      ((hK.comp (measurable_id.prodMk measurable_id)) (measurableSet_singleton q)) hq
  · simp only [Set.ofPred_forall]
    exact .iInter fun l => (show Measurable fun R : ℕ → ℕ → ℝ => R l l by fun_prop)
      (measurableSet_singleton q)

/-- **Theorem 2.13 (Panchenko) for positive semidefinite kernels.**  Let `σ`, `σ'` be i.i.d. samples
from random measures `G`, `G'`, not necessarily on the same space, and let `K`, `K'` be continuous
positive semidefinite kernels.  Suppose that the laws `Λ`, `Λ'` of the arrays `K (σ l) (σ l')` and
`K' (σ' l) (σ' l')` satisfy the Ghirlanda–Guerra identities.  If `R 0 1` is bounded above and has
the same law under `Λ` and `Λ'`, then `Λ = Λ'`. -/
theorem GhirlandaGuerra.eq_of_map_apply_zero_one_eq (hG : Measurable G) (hG' : Measurable G')
    (hK : Continuous (uncurry K)) (hK' : Continuous (uncurry K'))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hpsd' : ∀ (k : ℕ) (x : Fin k → X'), (Matrix.of fun i j => K' (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l'))
    (hΛ' : Λ' = (P'.bind fun ω => Measure.infinitePi fun _ : ℕ => G' ω).map
      fun σ l l' => K' (σ l) (σ l')) (h : GhirlandaGuerra Λ) (h' : GhirlandaGuerra Λ') {C : ℝ}
    (hC : ∀ᵐ R ∂Λ, R 0 1 ≤ C) (h01 : Λ.map (fun R => R 0 1) = Λ'.map fun R => R 0 1) :
    Λ = Λ' := by
  have hp := isProbabilityMeasure_of_eq_map_bind hG hΛ
  have hp' := isProbabilityMeasure_of_eq_map_bind hG' hΛ'
  have hC' : ∀ᵐ R ∂Λ', R 0 1 ≤ C := by
    have hm : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
    refine (ae_map_iff hm.aemeasurable measurableSet_Iic).1 ?_
    rw [← h01]
    exact (ae_map_iff hm.aemeasurable measurableSet_Iic).2 hC
  obtain ⟨q, hq, hKq⟩ := h.exists_isGreatest_support_and_ae_ae_apply_self_eq hG hK hpsd hΛ hC
  obtain ⟨q', hq', hKq'⟩ :=
    h'.exists_isGreatest_support_and_ae_ae_apply_self_eq hG' hK' hpsd' hΛ' hC'
  have hqq : q' = q := (h01 ▸ hq').unique hq
  subst hqq
  have hoff := h.map_offDiag_eq h' (fun e _ => map_comp_injective_of_eq_map_bind hG hK.measurable hΛ
      e.injective) (fun e _ => map_comp_injective_of_eq_map_bind hG' hK'.measurable hΛ' e.injective)
    (ae_symm_of_eq_map_bind hK.measurable (fun x y => by
      simpa using (hpsd 2 ![x, y]).isHermitian.apply 1 0) hΛ)
    (ae_symm_of_eq_map_bind hK'.measurable (fun x y => by
      simpa using (hpsd' 2 ![x, y]).isHermitian.apply 1 0) hΛ')
    (h.ae_min_le hG hK.measurable hpsd hΛ (hKq.mono fun ω hω => hω.mono fun x hx => hx.le))
    (h'.ae_min_le hG' hK'.measurable hpsd' hΛ' (hKq'.mono fun ω hω => hω.mono fun x hx => hx.le))
    h01
  rw [← map_offDiag_map_eq_of_ae_apply_self_eq
      (ae_forall_apply_self_eq_of_ae_ae hG hK.measurable hΛ hKq), hoff,
    map_offDiag_map_eq_of_ae_apply_self_eq
      (ae_forall_apply_self_eq_of_ae_ae hG' hK'.measurable hΛ' hKq')]

end RandomMeasure

section Hilbert

open scoped RealInnerProductSpace

variable {Ω Ω' H H' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [SecondCountableTopology H'] [MeasurableSpace H']
  [BorelSpace H'] {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure H}
  [∀ ω, IsProbabilityMeasure (G ω)] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {G' : Ω' → Measure H'}
  [∀ ω, IsProbabilityMeasure (G' ω)] {Λ Λ' : Measure (ℕ → ℕ → ℝ)}

/-- **Theorem 2.13 (Panchenko).**  Let `G` and `G'` be random probability measures on separable
Hilbert spaces, not necessarily on the same one, and let `G` be carried by a ball.  If the Gram
matrices of i.i.d. samples from `G` and from `G'` both satisfy the Ghirlanda–Guerra identities, and
the laws of their entries `R 0 1` agree, then the Gram matrices have the same law. -/
theorem GhirlandaGuerra.eq_of_map_inner_eq (hG : Measurable G) (hG' : Measurable G')
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪σ l, σ l'⟫)
    (hΛ' : Λ' = (P'.bind fun ω => Measure.infinitePi fun _ : ℕ => G' ω).map
      fun σ l l' => ⟪σ l, σ l'⟫) (h : GhirlandaGuerra Λ) (h' : GhirlandaGuerra Λ') {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ≤ C)
    (h01 : Λ.map (fun R => R 0 1) = Λ'.map fun R => R 0 1) : Λ = Λ' :=
  h.eq_of_map_apply_zero_one_eq (K := fun x y => ⟪x, y⟫) (K' := fun x y => ⟪x, y⟫) hG hG'
    (by fun_prop) (by fun_prop) (fun k x => Matrix.posSemidef_gram ℝ x)
    (fun k x => Matrix.posSemidef_gram ℝ x) hΛ hΛ' h'
    ((ae_forall_abs_le_sq_of_ae_ae_norm_le hG hΛ hC).mono fun R hR => (abs_le.1 (hR 0 1)).2) h01

end Hilbert

end ProbabilityTheory
