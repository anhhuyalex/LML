/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenOldChoices
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingSurvival
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.RelationFibers
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionPairing
import LeanMachineLearning.ForMathlib.Data.Finset.PairwiseDisjointPigeonhole
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus

/-!
# Removing fresh replicas from the critical derivative sum

Critical survival forces every derivative endpoint into an original spin-difference pair.
The exact canonical weights are therefore one, and the recursive choice sum reduces to
the sum over ordered tuples of original replica pairs. The old-spin observable can depend
on the choice, as it does for products of truncated overlaps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

/-- A nonzero critical term whose spin-difference pairs are original has only original
derivative endpoints. No assumptions on the old-spin observable or on the parameters are needed. -/
theorem skCavityPathMean_zero_choice_support (N m n : ℕ) (β q h : ℝ)
    (pairMap : Fin (2 * m) →
      Fin (skCavityIterReplicaCount m n) × Fin (skCavityIterReplicaCount m n))
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (hold : ∀ v, 2 * m ≤ (pairMap v).1.val ∧ 2 * m ≤ (pairMap v).2.val)
    (c : SKCavityDerivativeChoices m n)
    (F : (Fin (skCavityIterReplicaCount m n) → Fin N → ℤˣ) → ℝ)
    (fhat : (Fin (skCavityIterReplicaCount m n) → ℤˣ) → ℝ)
    (hfhat : ∀ ε i t,
      i ∈ (univ : Finset (Fin (2 * m))).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε)
    (hnonzero : skCavityPathMean N (skCavityIterReplicaCount m n) β q h 0 (fun σ =>
      F (fun r i => σ r i.castSucc) *
        (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
          (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        (∏ r : Fin m,
          (σ (skCavityChoiceEndpoints m n c r).1 (Fin.last N) : ℝ) *
          (σ (skCavityChoiceEndpoints m n c r).2 (Fin.last N) : ℝ)) *
        fhat (fun r => σ r (Fin.last N))) ≠ 0) :
    ∀ r : Fin m,
      2 * m ≤ (skCavityChoiceEndpoints m n c r).1.val ∧
      2 * m ≤ (skCavityChoiceEndpoints m n c r).2.val := by
  obtain ⟨e, he, _⟩ := skCavityPathMean_zero_critical_survival N m
    (skCavityIterReplicaCount m n) β q h pairMap hdisj
    (skCavityChoiceEndpoints m n c) F fhat hfhat hnonzero
  have hpos (j : Fin m × Bool) :
      2 * m ≤ (if j.2 then (skCavityChoiceEndpoints m n c j.1).1
        else (skCavityChoiceEndpoints m n c j.1).2).val := by
    have hm := (he (e.symm j) j).2 (e.apply_symm_apply j)
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · rw [hm]
      exact (hold _).1
    · rw [hm]
      exact (hold _).2
  exact fun r => ⟨hpos (r, true), hpos (r, false)⟩

/-- Exact removal of fresh-replica choices and their signed coefficients at the critical
order. Products of overlaps may be included in the choice-dependent old-spin observable. -/
theorem skCavityPathMean_zero_choice_sum (N m n : ℕ) (β q h : ℝ)
    (pairMap : Fin (2 * m) →
      Fin (skCavityIterReplicaCount m n) × Fin (skCavityIterReplicaCount m n))
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (hold : ∀ v, 2 * m ≤ (pairMap v).1.val ∧ 2 * m ≤ (pairMap v).2.val)
    (F : SKCavityDerivativeChoices m n →
      (Fin (skCavityIterReplicaCount m n) → Fin N → ℤˣ) → ℝ)
    (fhat : (Fin (skCavityIterReplicaCount m n) → ℤˣ) → ℝ)
    (hfhat : ∀ ε i t,
      i ∈ (univ : Finset (Fin (2 * m))).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    ∑ c, skCavityChoiceWeight m n c * skCavityPathMean N
      (skCavityIterReplicaCount m n) β q h 0 (fun σ =>
      F c (fun r i => σ r i.castSucc) *
        (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
          (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        (∏ r : Fin m,
          (σ (skCavityChoiceEndpoints m n c r).1 (Fin.last N) : ℝ) *
          (σ (skCavityChoiceEndpoints m n c r).2 (Fin.last N) : ℝ)) *
        fhat (fun r => σ r (Fin.last N))) =
      ∑ p : Fin m → FinPairs n,
        skCavityPathMean N (skCavityIterReplicaCount m n) β q h 0 (fun σ =>
        F (skCavityOldChoices m n p) (fun r i => σ r i.castSucc) *
          (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
            (σ (pairMap v).2 (Fin.last N) : ℝ))) *
          (∏ r : Fin m,
            (σ (skCavityChoiceEndpoints m n (skCavityOldChoices m n p) r).1 (Fin.last N) : ℝ) *
            (σ (skCavityChoiceEndpoints m n (skCavityOldChoices m n p) r).2 (Fin.last N) : ℝ)) *
          fhat (fun r => σ r (Fin.last N))) := by
  let G := fun c => skCavityPathMean N (skCavityIterReplicaCount m n) β q h 0 (fun σ =>
    F c (fun r i => σ r i.castSucc) *
      (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
        (σ (pairMap v).2 (Fin.last N) : ℝ))) *
      (∏ r : Fin m,
        (σ (skCavityChoiceEndpoints m n c r).1 (Fin.last N) : ℝ) *
        (σ (skCavityChoiceEndpoints m n c r).2 (Fin.last N) : ℝ)) *
      fhat (fun r => σ r (Fin.last N)))
  have hs (c) (hc : G c ≠ 0) :=
    skCavityPathMean_zero_choice_support N m n β q h pairMap hdisj hold c (F c) fhat hfhat hc
  have hw (c) : skCavityChoiceWeight m n c * G c = G c := by
    by_cases hc : G c = 0
    · simp only [hc, mul_zero]
    · rw [skCavityChoiceWeight_eq_one_of_old m n c (hs c hc), one_mul]
  exact (sum_congr rfl fun c _ => hw c).trans (sum_skCavityOldChoices m n G hs)

/-- At the critical order, the derivative is a sum over ordered original-replica pairs.
Fresh replicas, their negative coefficients, and the growing replica count have all disappeared.
The remaining task for Theorem 1.11.9 is grouping these tuples into pairings of the differences. -/
theorem iteratedDerivWithin_skCavityPathMean_zero_old_pairs (N m n : ℕ) (β q h : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (pairMap : Fin (2 * m) → Fin n × Fin n)
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ ε i t,
      i ∈ (univ : Finset (Fin (2 * m))).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t (fun σ =>
      F (fun r i => σ r i.castSucc) *
        (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
          (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        fhat (fun r => σ r (Fin.last N)))) (Set.Icc 0 1) 0 =
      (β ^ 2) ^ m * ∑ p : Fin m → FinPairs n, skCavityPathMean N n β q h 0 (fun σ =>
        F (fun r i => σ r i.castSucc) *
          (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
            (σ (pairMap v).2 (Fin.last N) : ℝ))) *
          (∏ r : Fin m, (σ (p r).val.1 (Fin.last N) : ℝ) *
            (σ (p r).val.2 (Fin.last N) : ℝ)) * fhat (fun r => σ r (Fin.last N)) *
          ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
            (∑ i : Fin N, (σ (p r).val.1 i.castSucc : ℝ) *
              (σ (p r).val.2 i.castSucc : ℝ)) - q)) := by
  let ι := skCavityIterOldEmbedding m n
  have hold (v) : 2 * m ≤ (ι (pairMap v).1).val ∧ 2 * m ≤ (ι (pairMap v).2).val := by
    simp only [ι, skCavityIterOldEmbedding_val]
    omega
  have key := skCavityPathMean_zero_choice_sum N m n β q h
    (fun v => (ι (pairMap v).1, ι (pairMap v).2))
    (fun u v huv => (hdisj u v huv).imp ι.injective.ne
      (.imp ι.injective.ne (.imp ι.injective.ne ι.injective.ne))) hold
    (fun c ρ => F (fun r => ρ (ι r)) * ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
      (∑ i : Fin N, (ρ (skCavityChoiceEndpoints m n c r).1 i : ℝ) *
        (ρ (skCavityChoiceEndpoints m n c r).2 i : ℝ)) - q))
    (fun ε => fhat (fun r => ε (ι r)))
    (Finset.apply_update_comp_eq_of_mem_biUnion_pairs ι.injective univ pairMap fhat hfhat)
  have hder := iteratedDerivWithin_skCavityPathMean_eq_choice_sum N m n β q h hq F
    (fun ε => (∏ v : Fin (2 * m), ((ε (pairMap v).1 : ℝ) - (ε (pairMap v).2 : ℝ))) * fhat ε)
    0 ⟨le_rfl, zero_le_one⟩
  simp only [← mul_assoc] at hder
  refine hder.trans (congrArg ((β ^ 2) ^ m * ·) ?_)
  refine Eq.trans (sum_congr rfl fun c _ => ?_) (key.trans (sum_congr rfl fun p _ => ?_))
  · refine congrArg (skCavityChoiceWeight m n c * ·)
      (congrArg (skCavityPathMean N _ β q h 0) (funext fun σ => ?_))
    simp only [ι]
    ring
  · simp only [skCavityChoiceEndpoints_old]
    rw [← skCavityPathMean_comp_injective N β q h 0 ι.injective]
    refine congrArg (skCavityPathMean N _ β q h 0) (funext fun σ => ?_)
    simp only [ι]
    ring

/-- Group the original-pair sum by its unique pairing and derivative ordering. Membership
in a group is an explicit incidence relation; zero terms require no arbitrary classification. -/
theorem skCavityPathMean_zero_old_pairs_sum_fibers (N m n : ℕ) (β q h : ℝ)
    (pairMap : Fin (2 * m) → Fin n × Fin n)
    (hdisj : ∀ u v : Fin (2 * m), u ≠ v →
      (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
      (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) (fhat : (Fin n → ℤˣ) → ℝ)
    (hfhat : ∀ ε i t,
      i ∈ (univ : Finset (Fin (2 * m))).biUnion
        (fun v => {(pairMap v).1, (pairMap v).2}) →
      fhat (Function.update ε i t) = fhat ε) :
    (∑ p : Fin m → FinPairs n, skCavityPathMean N n β q h 0 (fun σ =>
      F (fun r i => σ r i.castSucc) *
        (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
          (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        (∏ r : Fin m, (σ (p r).val.1 (Fin.last N) : ℝ) *
          (σ (p r).val.2 (Fin.last N) : ℝ)) * fhat (fun r => σ r (Fin.last N)) *
        ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
          (∑ i : Fin N, (σ (p r).val.1 i.castSucc : ℝ) *
            (σ (p r).val.2 i.castSucc : ℝ)) - q))) =
      ∑ Pe : (Σ P : Finpartition.Pairing (univ : Finset (Fin (2 * m))),
          Fin m ≃ P.val.parts),
        ∑ p : Fin m → FinPairs n with (∀ i v, v ∈ (Pe.2 i).val ↔
          (p i).val.1 ∈ ({(pairMap v).1, (pairMap v).2} : Finset (Fin n)) ∨
          (p i).val.2 ∈ ({(pairMap v).1, (pairMap v).2} : Finset (Fin n))),
          skCavityPathMean N n β q h 0 (fun σ =>
          F (fun r i => σ r i.castSucc) *
            (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
              (σ (pairMap v).2 (Fin.last N) : ℝ))) *
            (∏ r : Fin m, (σ (p r).val.1 (Fin.last N) : ℝ) *
              (σ (p r).val.2 (Fin.last N) : ℝ)) * fhat (fun r => σ r (Fin.last N)) *
            ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
              (∑ i : Fin N, (σ (p r).val.1 i.castSucc : ℝ) *
                (σ (p r).val.2 i.castSucc : ℝ)) - q)) := by
  let A := fun p : Fin m → FinPairs n => skCavityPathMean N n β q h 0 (fun σ =>
    F (fun r i => σ r i.castSucc) *
      (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
        (σ (pairMap v).2 (Fin.last N) : ℝ))) *
      (∏ r : Fin m, (σ (p r).val.1 (Fin.last N) : ℝ) *
        (σ (p r).val.2 (Fin.last N) : ℝ)) * fhat (fun r => σ r (Fin.last N)) *
      ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
        (∑ i : Fin N, (σ (p r).val.1 i.castSucc : ℝ) *
          (σ (p r).val.2 i.castSucc : ℝ)) - q))
  apply sum_eq_sum_filter_of_existsUnique
  intro p _ hp
  let Fp : (Fin n → Fin N → ℤˣ) → ℝ := fun ρ => F ρ *
    ∏ r : Fin m, ((N + 1 : ℝ)⁻¹ *
      (∑ i : Fin N, (ρ (p r).val.1 i : ℝ) * (ρ (p r).val.2 i : ℝ)) - q)
  have he : A p = skCavityPathMean N n β q h 0 (fun σ =>
      Fp (fun r i => σ r i.castSucc) *
        (∏ v : Fin (2 * m), ((σ (pairMap v).1 (Fin.last N) : ℝ) -
          (σ (pairMap v).2 (Fin.last N) : ℝ))) *
        (∏ r : Fin m, (σ (p r).val.1 (Fin.last N) : ℝ) *
          (σ (p r).val.2 (Fin.last N) : ℝ)) * fhat (fun r => σ r (Fin.last N))) := by
    dsimp only [A]
    congr 1
    funext σ
    dsimp only [Fp]
    ring
  simpa only [mem_univ, true_and] using skCavityPathMean_zero_critical_pairing N m n β q h
    pairMap hdisj (fun r => (p r).val) Fp fhat hfhat (he.symm.trans_ne hp)

end SpinGlasses
