/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import Mathlib.Data.Fin.Embedding

/-!
# Canonical choices in the iterated cavity derivative

The recursive choice type records the actual three-family index selected at every derivative.
Its weights and endpoint positions retain the data needed for exact pairing identities,
where an existential expansion and a total absolute-weight bound are insufficient.
-/

@[expose] public section

open Finset
open scoped BigOperators
namespace SpinGlasses

/-- A sequence of actual replica-pair choices in the iterated derivative.
Each step adds two replicas before the subsequent choices are made. -/
def SKCavityDerivativeChoices : ℕ → ℕ → Type
  | 0, _ => Unit
  | m + 1, n => SKCavityReplicaPair n × SKCavityDerivativeChoices m (n + 2)

instance (m n : ℕ) : Fintype (SKCavityDerivativeChoices m n) := by
  induction m generalizing n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih =>
    letI := ih (n + 2)
    exact inferInstanceAs (Fintype (SKCavityReplicaPair n × SKCavityDerivativeChoices m (n + 2)))

/-- With no derivative there is one choice sequence. -/
theorem sum_skCavityDerivativeChoices_zero (n : ℕ) (F : SKCavityDerivativeChoices 0 n → ℝ) :
    ∑ c, F c = F () :=
  Fintype.sum_unique (ι := Unit) F

/-- A sum over choice sequences splits into the first choice and the later ones. -/
theorem sum_skCavityDerivativeChoices_succ (m n : ℕ)
    (F : SKCavityDerivativeChoices (m + 1) n → ℝ) :
    ∑ c, F c = ∑ j : SKCavityReplicaPair n, ∑ c : SKCavityDerivativeChoices m (n + 2), F (j, c) :=
  Fintype.sum_prod_type F

/-- Positions of the original replicas after all fresh replicas have been introduced. -/
def skCavityIterOldEmbedding : (m n : ℕ) → Fin n ↪ Fin (skCavityIterReplicaCount m n)
  | 0, _ => Function.Embedding.refl _
  | m + 1, n => ((Fin.succEmb n).trans (Fin.succEmb (n + 1))).trans
      (skCavityIterOldEmbedding m (n + 2))

/-- The exact signed weight of a derivative choice sequence. -/
noncomputable def skCavityChoiceWeight : (m n : ℕ) → SKCavityDerivativeChoices m n → ℝ
  | 0, _, _ => 1
  | m + 1, n, c => skCavityReplicaPairWeight n c.1 * skCavityChoiceWeight m (n + 2) c.2

/-- The derivative endpoints, expressed in the final common replica family. -/
def skCavityChoiceEndpoints : (m n : ℕ) → SKCavityDerivativeChoices m n →
    Fin m → Fin (skCavityIterReplicaCount m n) × Fin (skCavityIterReplicaCount m n)
  | 0, _, _ => fun r => r.elim0
  | m + 1, n, c => Fin.cons
      (skCavityIterOldEmbedding m (n + 2)
          (skCavityReplicaEquiv n (skCavityReplicaPairMap c.1).1),
        skCavityIterOldEmbedding m (n + 2)
          (skCavityReplicaEquiv n (skCavityReplicaPairMap c.1).2))
      (skCavityChoiceEndpoints m (n + 2) c.2)

/-- The two endpoints chosen at any derivative step are distinct. -/
theorem skCavityChoiceEndpoints_ne (m n : ℕ) (c : SKCavityDerivativeChoices m n) (r : Fin m) :
    (skCavityChoiceEndpoints m n c r).1 ≠ (skCavityChoiceEndpoints m n c r).2 := by
  induction m generalizing n with
  | zero => exact r.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun r => ?_) r
    · simp only [skCavityChoiceEndpoints]
      exact (skCavityIterOldEmbedding m (n + 2)).injective.ne
        ((skCavityReplicaEquiv n).injective.ne (skCavityReplicaPair_ne c.1))
    · exact ih (n + 2) c.2 r

/-- The original replicas occupy the final interval starting at position `2*m`. -/
@[simp] theorem skCavityIterOldEmbedding_val (m n : ℕ) (r : Fin n) :
    (skCavityIterOldEmbedding m n r).val = r.val + 2 * m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [skCavityIterOldEmbedding, Function.Embedding.trans_apply, Fin.coe_succEmb, ih,
      Fin.val_succ]
    omega

/-- Exact canonical expansion of the iterated cavity kernel.
All weights and endpoint positions are the recursively defined data above. -/
theorem skCavityIterKernel_eq_choice_sum (N m n : ℕ) (β q : ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (τ : Fin (skCavityIterReplicaCount m n) → Fin (N + 1) → ℤˣ) :
    skCavityIterKernel N β q m n f τ =
      f (fun r => τ (skCavityIterOldEmbedding m n r)) *
        ∑ c : SKCavityDerivativeChoices m n, skCavityChoiceWeight m n c *
          ∏ r : Fin m, skCavityPathKernel N β q
            (τ (skCavityChoiceEndpoints m n c r).1) (τ (skCavityChoiceEndpoints m n c r).2) := by
  induction m generalizing n with
  | zero =>
    rw [sum_skCavityDerivativeChoices_zero]
    simp only [skCavityIterKernel, skCavityChoiceWeight, Fin.prod_univ_zero, mul_one]
    rfl
  | succ m ih =>
    rw [skCavityIterKernel, ih]
    simp only [skCavityPathStep_def]
    rw [skCavityPathDerivKernel_eq_pair_sum]
    simp only [sum_skCavityDerivativeChoices_succ, skCavityChoiceWeight, skCavityChoiceEndpoints,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc, Finset.sum_mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
    ring

/-- If the second endpoint of the first choice is original, that choice belongs to the
old-old family. Both fresh-replica families have a second endpoint below `2*(m+1)`. -/
theorem skCavityChoiceHead_old (m n : ℕ) (c : SKCavityDerivativeChoices (m + 1) n)
    (hsupport : 2 * (m + 1) ≤ (skCavityChoiceEndpoints (m + 1) n c 0).2.val) :
    ∃ p : FinPairs n, c.1 = .inl p := by
  rcases c with ⟨j, c⟩
  simp only [skCavityChoiceEndpoints, Fin.cons_zero, skCavityIterOldEmbedding_val] at hsupport
  rcases j with j | j | j
  · exact ⟨j, rfl⟩
  · simp only [skCavityReplicaPairMap, skCavityReplicaEquiv_some_none, Fin.val_one] at hsupport
    omega
  · simp only [skCavityReplicaPairMap, skCavityReplicaEquiv_none, Fin.val_zero] at hsupport
    omega

/-- A choice sequence whose endpoints are all original has signed weight exactly one.
Every fresh-replica family is excluded by its endpoint position, rather than by a bound. -/
theorem skCavityChoiceWeight_eq_one_of_old (m n : ℕ) (c : SKCavityDerivativeChoices m n)
    (hsupport : ∀ r : Fin m,
      2 * m ≤ (skCavityChoiceEndpoints m n c r).1.val ∧
      2 * m ≤ (skCavityChoiceEndpoints m n c r).2.val) :
    skCavityChoiceWeight m n c = 1 := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rcases c with ⟨j, c⟩
    obtain ⟨p, rfl⟩ := skCavityChoiceHead_old m n (j, c) (hsupport 0).2
    simp only [skCavityChoiceWeight, skCavityReplicaPairWeight, one_mul]
    apply ih
    intro r
    have hs := hsupport r.succ
    simp only [skCavityChoiceEndpoints, Fin.cons_succ] at hs
    omega

end SpinGlasses
