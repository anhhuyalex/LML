/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Restriction
import TauCeti.InformationTheory.LabelEntropy.Shearer

/-!
# The Loomis–Whitney inequality for finite sets

Let `S` be a finite set in a product of `d` sets, and let `S_j` be its projection that forgets the
coordinate `j`. Then `|S| ^ (d - 1) ≤ ∏ j, |S_j|`. This is Shearer's lemma for the sets of all
coordinates but one. In logarithmic form, the losses `log |S| - log |S_j|` have at most the sum
`log |S|`.

## Main results

* `Finset.card_pow_pred_le_prod_card_image_restrict_erase`: the inequality.
* `Finset.card_le_card_mul_card_image_restrict_erase`: a projection is not much smaller than the
  set.
* `Finset.sum_log_card_sub_log_card_image_restrict_erase_le`: the logarithmic form.

## References

* L. H. Loomis, H. Whitney, *An inequality related to the isoperimetric inequality*, Bull. Amer.
  Math. Soc. 55 (1949), 961–962.
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- **The Loomis–Whitney inequality for finite sets.** A nonempty finite set `S` in a product of `d`
sets satisfies `|S| ^ (d - 1) ≤ ∏ j, |S_j|`, where `S_j` is the projection of `S` that forgets the
coordinate `j`. -/
theorem card_pow_pred_le_prod_card_image_restrict_erase {S : Finset (∀ i, β i)}
    (hS : S.Nonempty) :
    #S ^ (Fintype.card ι - 1) ≤ ∏ j, #(S.image (univ.erase j).restrict) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι - 1) with h | h
  · rw [h, pow_zero]
    exact one_le_prod fun j _ ↦ (hS.image _).card_pos
  refine card_pow_le_prod_card_image_restrict S univ (fun j ↦ univ.erase j) h.ne' fun i ↦ ?_
  have hi : (univ.filter fun j ↦ i ∈ univ.erase j) = univ.erase i := by
    ext j
    simp [eq_comm]
  rw [hi, card_erase_of_mem (mem_univ i), card_univ]

/-- A projection that forgets a coordinate with `k` values makes a set smaller by at most the
factor `k`. -/
theorem card_le_card_mul_card_image_restrict_erase (S : Finset (∀ i, β i)) (j : ι)
    [Fintype (β j)] : #S ≤ Fintype.card (β j) * #(S.image (univ.erase j).restrict) := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun x ↦ (x j, (univ.erase j).restrict x))
    (fun x hx ↦ mem_product.2 ⟨mem_univ _, mem_image_of_mem _ hx⟩) fun x _ y _ h ↦ funext fun i ↦ ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  by_cases hi : i = j
  · subst hi
    exact h1
  · exact congrFun h2 ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩⟩

/-- **The Loomis–Whitney inequality in logarithmic form.** The losses `log |S| - log |S_j|` under
the projections that forget one coordinate have at most the sum `log |S|`. -/
theorem sum_log_card_sub_log_card_image_restrict_erase_le (S : Finset (∀ i, β i)) :
    ∑ j, (Real.log #S - Real.log #(S.image (univ.erase j).restrict)) ≤ Real.log #S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using Real.log_natCast_nonneg _
  have h : (#S : ℝ) ^ (Fintype.card ι - 1) ≤ ∏ j, (#(S.image (univ.erase j).restrict) : ℝ) := by
    exact_mod_cast card_pow_pred_le_prod_card_image_restrict_erase hS
  have h' := Real.log_le_log (pow_pos (Nat.cast_pos.2 hS.card_pos) _) h
  rw [Real.log_pow, Nat.cast_pred Fintype.card_pos,
    Real.log_prod fun j _ ↦ Nat.cast_ne_zero.2 (hS.image _).card_pos.ne'] at h'
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

end Finset
