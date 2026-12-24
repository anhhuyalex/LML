/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import Mathlib.Order.WithBot


/-!
# The cavity decomposition of the spike-Wigner model

This file formalizes the exact algebra of the cavity method of Krzakala--Zdeborová, Sections 9.1
and 9.2: the energy of the spike-Wigner model on `N + 1` spins is the energy of the system of `N`
spins at the reduced signal strength `lam N / (N + 1)` plus the terms involving the new spin
(Eqs. (9.2)--(9.4) and (9.14)--(9.15)). The new spin is the least element `⊥` of `WithBot ι`.

The book then replaces the empirical overlaps of the `N`-system by their limits (concentration of
measure) to get the self-consistent equation (9.13) and the free entropy (9.28). Those limits are
not proved here; the resulting free entropy is the Chapter 8 theorem
`tendsto_integral_log_spikeWignerZ`. The exact Gaussian identity behind (9.11) is
`integral_sq_wickExp_sub_wickExp_stdGaussian`.

## Main results

* `ProbabilityTheory.sum_symPairs_withBot`: splitting a sum over the pairs `i ≤ j` at a new least
  index.
* `ProbabilityTheory.sum_spikeWignerEnergy_withBot`: the cavity decomposition of the energy.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 9, Sections 9.1--9.2.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped BigOperators

namespace ProbabilityTheory

variable {ι : Type*} [LinearOrder ι]

/-- The pairs `i ≤ j` of `WithBot ι` are the pair `(⊥, ⊥)`, the pairs `(⊥, j)` and the pairs of
`ι`. -/
def symPairsWithBotEquiv : SymPairs (WithBot ι) ≃ Unit ⊕ ι ⊕ SymPairs ι where
  toFun p := match h : p.val with
    | (⊥, ⊥) => Sum.inl ()
    | (⊥, (j : ι)) => Sum.inr (Sum.inl j)
    | ((i : ι), (j : ι)) => Sum.inr (Sum.inr ⟨(i, j), by
        have := p.property; rw [h] at this; exact WithBot.coe_le_coe.1 this⟩)
    | ((i : ι), ⊥) => absurd (show (i : WithBot ι) ≤ ⊥ by
        have := p.property; rw [h] at this; exact this) (WithBot.not_coe_le_bot i)
  invFun
    | Sum.inl _ => ⟨(⊥, ⊥), le_rfl⟩
    | Sum.inr (Sum.inl j) => ⟨(⊥, j), bot_le⟩
    | Sum.inr (Sum.inr q) => ⟨(q.val.1, q.val.2), WithBot.coe_le_coe.2 q.property⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hab⟩
    induction a with
    | bot => induction b <;> rfl
    | coe i =>
      induction b with
      | bot => exact absurd hab (WithBot.not_coe_le_bot i)
      | coe j => rfl
  right_inv := by
    rintro (_ | j | ⟨⟨i, j⟩, h⟩) <;> rfl

/-- **Splitting a pair sum at a new least index:** `∑_{i ≤ j}` over `WithBot ι` is the term
`(⊥, ⊥)`, the terms `(⊥, j)` and the sum over the pairs of `ι`. -/
theorem sum_symPairs_withBot [Fintype ι] [Fintype (WithBot ι)] {M : Type*} [AddCommMonoid M]
    (f : WithBot ι → WithBot ι → M) :
    ∑ p : SymPairs (WithBot ι), f p.val.1 p.val.2 =
      f ⊥ ⊥ + ∑ j : ι, f ⊥ j + ∑ q : SymPairs ι, f q.val.1 q.val.2 := by
  rw [← symPairsWithBotEquiv.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp [symPairsWithBotEquiv]

/-- **The cavity decomposition of the spike-Wigner energy** (Eqs. (9.2)--(9.4)): adding a new spin
`⊥` to `ι` at signal strength `lam` gives the energy of the system `ι` at the reduced strength
`lam |ι| / (|ι| + 1)`, plus the terms involving the new spin. The identity is exact. The `o(1)`
terms of the book are the self-coupling `(⊥, ⊥)` and the replacement of `N + 1` by `N` in the
terms with the new spin. -/
theorem sum_spikeWignerEnergy_withBot [Fintype ι] [Fintype (WithBot ι)] [Nonempty ι] {lam : ℝ}
    (y : SymPairs (WithBot ι) → ℝ) (x : WithBot ι → ℝ) :
    ∑ p : SymPairs (WithBot ι),
        (y p * spikeWignerSignal lam x p - spikeWignerSignal lam x p ^ 2 / 2) =
      (∑ q : SymPairs ι, (y ⟨(q.val.1, q.val.2), WithBot.coe_le_coe.2 q.property⟩ *
          spikeWignerSignal (lam * Fintype.card ι / (Fintype.card ι + 1)) (fun i : ι => x i) q -
        spikeWignerSignal (lam * Fintype.card ι / (Fintype.card ι + 1)) (fun i : ι => x i) q ^ 2 /
          2)) +
      (y ⟨(⊥, ⊥), le_rfl⟩ * (√(lam / (Fintype.card ι + 1)) * x ⊥ * x ⊥) -
        (√(lam / (Fintype.card ι + 1)) * x ⊥ * x ⊥) ^ 2 / 2) +
      ∑ j : ι, (y ⟨(⊥, j), bot_le⟩ * (√(lam / (Fintype.card ι + 1)) * x ⊥ * x j) -
        (√(lam / (Fintype.card ι + 1)) * x ⊥ * x j) ^ 2 / 2) := by
  let a := √(lam / (Fintype.card ι + 1 : ℝ))
  let e := fun t s : ℝ => t * s - s ^ 2 / 2
  change ∑ p : SymPairs (WithBot ι), e (y p) (spikeWignerSignal lam x p) =
      (∑ q : SymPairs ι, e (y ⟨(q.val.1, q.val.2), WithBot.coe_le_coe.2 q.property⟩)
        (spikeWignerSignal (lam * Fintype.card ι / (Fintype.card ι + 1))
          (fun i : ι => x i) q)) +
      e (y ⟨(⊥, ⊥), le_rfl⟩) (a * x ⊥ * x ⊥) +
      ∑ j : ι, e (y ⟨(⊥, j), bot_le⟩) (a * x ⊥ * x j)
  have hcard : Fintype.card (WithBot ι) = Fintype.card ι + 1 := by
    rw [Fintype.card_congr (show WithBot ι ≃ Option ι from Equiv.refl _), Fintype.card_option]
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hred : lam * Fintype.card ι / (Fintype.card ι + 1) / Fintype.card ι =
      lam / (Fintype.card ι + 1 : ℝ) := by field_simp
  have hf (p : SymPairs (WithBot ι)) : e (y p) (spikeWignerSignal lam x p) =
      (fun u v : WithBot ι => if h : u ≤ v then e (y ⟨(u, v), h⟩) (a * x u * x v) else 0)
        p.val.1 p.val.2 := by
    simp only [p.property, dite_eq_left, spikeWignerSignal_def, hcard, Nat.cast_add, Nat.cast_one,
      a]
  simp_rw [hf]
  rw [sum_symPairs_withBot (fun u v : WithBot ι =>
    if h : u ≤ v then e (y ⟨(u, v), h⟩) (a * x u * x v) else 0)]
  simp only [le_refl, bot_le, dite_eq_left, WithBot.coe_le_coe, spikeWignerSignal_def, hred]
  have hq (q : SymPairs ι) : q.val.1 ≤ q.val.2 := q.property
  simp only [hq, dite_eq_left, a]
  ring

end ProbabilityTheory
