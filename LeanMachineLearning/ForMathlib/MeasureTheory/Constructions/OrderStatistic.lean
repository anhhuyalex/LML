/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Measurability of order statistics

If `x ω` is a decreasing family and the number of its members above any level `t` is a measurable
function of `ω`, then every member is measurable: the `k`-th largest exceeds `t` exactly when more
than `k` members do. The counts depend only on the unordered family, so this gives the
measurability of sorted quantities, such as the eigenvalues of a random Hermitian matrix, from that
of symmetric statistics.
-/

@[expose] public section

open Set

/-- **An antitone family with measurable counting functions is measurable.** -/
theorem measurable_apply_of_antitone_of_measurable_card {Ω α : Type*} [MeasurableSpace Ω]
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] {N : ℕ} {x : Ω → Fin N → α} (hx : ∀ ω, Antitone (x ω))
    (h : ∀ t, Measurable fun ω => (Finset.univ.filter fun j => t < x ω j).card) (k : Fin N) :
    Measurable fun ω => x ω k := by
  refine measurable_of_Ioi fun t => ?_
  have hset : (fun ω => x ω k) ⁻¹' Ioi t =
      (fun ω => (Finset.univ.filter fun j => t < x ω j).card) ⁻¹' Ioi (k : ℕ) := by
    ext ω
    simp only [mem_preimage, mem_Ioi]
    constructor
    · intro hk
      have hsub : Finset.Iic k ⊆ Finset.univ.filter fun j => t < x ω j := fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.trans_le (hx ω (Finset.mem_Iic.1 hj))⟩
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hcard
      by_contra hk
      have hsub : (Finset.univ.filter fun j => t < x ω j) ⊆ Finset.Iio k := fun j hj => by
        refine Finset.mem_Iio.2 (lt_of_not_ge fun hjk => hk ?_)
        exact (Finset.mem_filter.1 hj).2.trans_le (hx ω hjk)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  rw [hset]
  exact h t .of_discrete
