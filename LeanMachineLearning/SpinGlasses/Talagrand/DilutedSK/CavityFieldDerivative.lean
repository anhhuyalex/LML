/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.HypercubeAverageDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units

/-!
# The derivative of the cavity field in a cavity mean: Talagrand's Lemma 6.3.3

The random variable `dilutedCavityField θ r t X` of (6.51) depends on the cavity means
`X (j, k)`, `j < r`, `k < q`. Lemma 6.3.3 states that its partial derivative in the mean `X i` of
the clause `j` has absolute value at most `2 S_j exp 2 S_j`, and is `0` for the other means. The
integrated form (6.57) is `abs_dilutedCavityField_sub_le`, used in the proof of the contraction;
here is the derivative form, from `exists_hasDerivAt_div_sum_prod_sum_mul_exp`.

## Main declaration

* `SpinGlasses.exists_hasDerivAt_dilutedCavityField`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.3.3.
-/

@[expose] public section

namespace SpinGlasses

variable {T : Type*} {q : ℕ}

/-- The field depends on the cavity means only through `X (j, k)`, `j < r`, `k < q`. -/
theorem dilutedCavityField_congr {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (r : ℕ) (t : ℕ → T)
    {X Y : ℕ × ℕ → ℝ} (h : ∀ p : Fin r × Fin q, X (p.1, p.2) = Y (p.1, p.2)) :
    dilutedCavityField θ r t X = dilutedCavityField θ r t Y := by
  simp only [dilutedCavityField, h]

/-- **Lemma 6.3.3.** For cavity means in `[-1, 1]` the field `dilutedCavityField θ r t X` is
differentiable in each mean `X i`, with a derivative of absolute value at most
`2 S_j exp 2 S_j` if `i = (j, k)` with `j < r` and `k < q`, and `0` otherwise. -/
theorem exists_hasDerivAt_dilutedCavityField {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (r : ℕ) (t : ℕ → T) {X : ℕ × ℕ → ℝ}
    (hX : ∀ i, |X i| ≤ 1) (i : ℕ × ℕ) :
    ∃ d : ℝ, HasDerivAt (fun a => dilutedCavityField θ r t (Function.update X i a)) d (X i) ∧
      |d| ≤ if i.1 < r ∧ i.2 < q then 2 * Sθ (t i.1) * Real.exp (2 * Sθ (t i.1)) else 0 := by
  by_cases hi : i.1 < r ∧ i.2 < q
  · simp only [hi.1, hi.2, and_self, ↓reduceIte]
    set i' : Fin r × Fin q := (⟨i.1, hi.1⟩, ⟨i.2, hi.2⟩) with hi'
    have hfun : (fun a => dilutedCavityField θ r t (Function.update X i a)) = fun a =>
        (∑ σ : Fin r × Fin q → ℤˣ, (∏ j, (1 + Function.update (fun p : Fin r × Fin q =>
          X (p.1, p.2)) i' a j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) *
            Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))) /
        ∑ σ : Fin r × Fin q → ℤˣ, (∏ j, (1 + Function.update (fun p : Fin r × Fin q =>
          X (p.1, p.2)) i' a j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε : ℤˣ,
            Real.exp (∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε)) := by
      funext a
      rw [dilutedCavityField]
      have hu : ∀ p : Fin r × Fin q, Function.update X i a (p.1, p.2) =
          Function.update (fun p : Fin r × Fin q => X (p.1, p.2)) i' a p := by
        intro p
        by_cases hp : p = i'
        · subst hp; simp [hi']
        · have : ((p.1 : ℕ), (p.2 : ℕ)) ≠ i := fun h => hp (by
            ext <;> simp [hi', ← h])
          rw [Function.update_of_ne this, Function.update_of_ne hp]
      simp only [hu]
    rw [hfun]
    exact exists_hasDerivAt_div_sum_prod_sum_mul_exp (κ := ℤˣ) (w := fun ε => ((ε : ℤ) : ℝ))
      Int.abs_units_cast_le_one
      (E := fun σ ε => ∑ j : Fin r, θ (t j) (Fin.snoc (fun k => σ (j, k)) ε))
      (o := fun p : Fin r × Fin q => 2 * Sθ (t p.1))
      (fun p η a b ε => abs_sum_theta_update_sub_le hθ t p η a b ε)
      (x := fun p : Fin r × Fin q => X (p.1, p.2)) (fun p => hX _) i' |>.imp fun d hd => by
        simpa [hi'] using hd
  · simp only [hi, ↓reduceIte]
    refine ⟨0, ?_, by simp⟩
    have hc : ∀ a, dilutedCavityField θ r t (Function.update X i a) =
        dilutedCavityField θ r t X := fun a => dilutedCavityField_congr r t fun p => by
      refine Function.update_of_ne (fun h => hi ?_) _ _
      rw [← h]; exact ⟨p.1.isLt, p.2.isLt⟩
    simp only [hc]
    exact hasDerivAt_const _ _

end SpinGlasses
