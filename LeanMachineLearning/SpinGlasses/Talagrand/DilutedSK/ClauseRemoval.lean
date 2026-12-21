/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model

/-!
# Removing one clause from the diluted model

The energy of the diluted model is the energy with the terms of a clause `I` deleted (its count set
to `0`) plus the terms of `I` (`dilutedEnergy_eq_update_zero_add`). This is the decomposition
`H_N = H^~ + H'_{m+1}` of Talagrand's proof of Lemma 6.7.7, (6.187)-(6.189), with the clause as the
independent coordinate of the disorder.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι X T : Type*} [LinearOrder ι] [Fintype ι] (p : ℕ)
  [DecidableEq {I : Finset ι // I.card = p}]

/-- **Removing one clause.** The energy is the energy with the terms of the clause `I` deleted plus
the terms of `I`. -/
theorem dilutedEnergy_eq_update_zero_add (θ : T → (Fin p → X) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (I : {I : Finset ι // I.card = p}) (σ : ι → X) :
    dilutedEnergy p θ r t σ = dilutedEnergy p θ (Function.update r I 0) t σ +
      ∑ k ∈ range (r I), θ (t I k) (σ ∘ I.val.orderEmbOfFin I.property) := by
  simp only [dilutedEnergy]
  rw [← Finset.add_sum_erase univ _ (mem_univ I), ← Finset.add_sum_erase univ _ (mem_univ I)]
  simp only [Function.update_self, range_zero, sum_empty, zero_add]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hJ)]

end SpinGlasses
