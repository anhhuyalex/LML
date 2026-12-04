/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.SpinCounts

/-!
# Upper and lower bounds for the partition function grouped by magnetization

With `k_j = 2 j - N`, the Curie--Weiss partition function is `∑_j C(N, j) exp (c k_j² + h k_j)`
(`sum_exp_sq_add_eq_sum_choose`). The entropy bounds on `C(N, j)` give (Talagrand, Section 4.1,
(4.5) and the display after (4.6)):

* `sum_exp_sq_add_le_card_add_one_mul_exp`: if every exponent
  `c k_j² + h k_j + N binEntropy (j / N)` is at most `b`, then `Z_N ≤ (N + 1) exp b`;
* `exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add`: for every `j`,
  `exp (c k_j² + h k_j + N binEntropy (j / N)) ≤ L √N Z_N`.
-/

@[expose] public section

open Finset

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Upper bound for the grouped partition function restricted to an event on the
magnetization** (Talagrand, Section 4.1, (4.14)): for any predicate `P` on the magnetization
`k = ∑ i, σ i`, if `c (2 j - N)² + h (2 j - N) + N binEntropy (j / N) ≤ b` for all `j ≤ N` with
`P (2 j - N)`, then `∑_σ 1_{P (∑ σ)} exp (c k² + h k) ≤ (N + 1) exp b`. -/
theorem sum_ite_exp_sq_add_le_card_add_one_mul_exp {c h b : ℝ} (P : ℤ → Prop) [DecidablePred P]
    (hb : ∀ j ≤ Fintype.card ι, P (2 * (j : ℤ) - Fintype.card ι) →
      c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (j : ℝ) - Fintype.card ι) +
        Fintype.card ι * Real.binEntropy (j / Fintype.card ι) ≤ b) :
    ∑ σ : ι → ℤˣ, (if P (∑ i, ((σ i : ℤ))) then
        Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) else 0) ≤
      (Fintype.card ι + 1) * Real.exp b := by
  have := sum_apply_sum_spins (ι := ι) fun k : ℤ =>
    if P k then Real.exp (c * (k : ℝ) ^ 2 + h * (k : ℝ)) else 0
  simp only [Int.cast_sum] at this
  rw [this]
  calc _ ≤ ∑ j ∈ range (Fintype.card ι + 1), Real.exp b := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ Fintype.card ι := Nat.lt_succ_iff.1 (mem_range.1 hj)
        by_cases hP : P (2 * (j : ℤ) - Fintype.card ι)
        · simp only [hP, ↓reduceIte, nsmul_eq_mul]
          push_cast
          calc ((Fintype.card ι).choose j : ℝ) * Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
                h * (2 * (j : ℝ) - Fintype.card ι))
              ≤ Real.exp (Fintype.card ι * Real.binEntropy (j / Fintype.card ι)) *
                Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
                  h * (2 * (j : ℝ) - Fintype.card ι)) := by
                gcongr
                exact Nat.cast_choose_le_exp_mul_binEntropy hj'
            _ = Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
                h * (2 * (j : ℝ) - Fintype.card ι) +
                Fintype.card ι * Real.binEntropy (j / Fintype.card ι)) := by
                rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp b := Real.exp_le_exp.2 (hb j hj' hP)
        · simp only [hP, ↓reduceIte, smul_zero]
          exact (Real.exp_pos b).le
    _ = _ := by simp

/-- **Upper bound for the grouped partition function** (4.5): if
`c (2 j - N)² + h (2 j - N) + N binEntropy (j / N) ≤ b` for all `j ≤ N`, then
`Z_N ≤ (N + 1) exp b`. -/
theorem sum_exp_sq_add_le_card_add_one_mul_exp {c h b : ℝ}
    (hb : ∀ j ≤ Fintype.card ι,
      c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (j : ℝ) - Fintype.card ι) +
        Fintype.card ι * Real.binEntropy (j / Fintype.card ι) ≤ b) :
    ∑ σ : ι → ℤˣ, Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) ≤
      (Fintype.card ι + 1) * Real.exp b := by
  simpa using sum_ite_exp_sq_add_le_card_add_one_mul_exp (ι := ι) (c := c) (h := h) (b := b)
    (fun _ => True) fun j hj _ => hb j hj

/-- **Lower bound for the grouped partition function** (display after (4.6)): for every `j ≤ N`,
`exp (c (2 j - N)² + h (2 j - N) + N binEntropy (j / N)) ≤ L √N Z_N` with
`L = exp 2 / (2 √(2π))`. -/
theorem exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add {c h : ℝ} {j : ℕ}
    (hN : 0 < Fintype.card ι) (hj : j ≤ Fintype.card ι) :
    Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (j : ℝ) - Fintype.card ι) +
        Fintype.card ι * Real.binEntropy (j / Fintype.card ι)) ≤
      (Real.exp 2 / (2 * √(2 * Real.pi))) * √(Fintype.card ι : ℝ) *
        ∑ σ : ι → ℤˣ, Real.exp (c * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) := by
  rw [sum_exp_sq_add_eq_sum_choose]
  have hterm : ((Fintype.card ι).choose j : ℝ) * Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
      h * (2 * (j : ℝ) - Fintype.card ι)) ≤ ∑ i ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose i : ℝ) * Real.exp (c * (2 * (i : ℝ) - Fintype.card ι) ^ 2 +
          h * (2 * (i : ℝ) - Fintype.card ι)) :=
    single_le_sum (f := fun i : ℕ => ((Fintype.card ι).choose i : ℝ) *
      Real.exp (c * (2 * (i : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (i : ℝ) - Fintype.card ι)))
      (fun i _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hj))
  have hentropy := Nat.exp_mul_binEntropy_le_mul_sqrt_mul_choose hN hj
  have hL : 0 ≤ Real.exp 2 / (2 * √(2 * Real.pi)) * √(Fintype.card ι : ℝ) := by positivity
  calc _ = Real.exp (Fintype.card ι * Real.binEntropy (j / Fintype.card ι)) *
        Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (j : ℝ) - Fintype.card ι)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (Real.exp 2 / (2 * √(2 * Real.pi)) * √(Fintype.card ι : ℝ) *
          ((Fintype.card ι).choose j : ℝ)) *
        Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 + h * (2 * (j : ℝ) - Fintype.card ι)) := by
        gcongr
    _ = Real.exp 2 / (2 * √(2 * Real.pi)) * √(Fintype.card ι : ℝ) *
        (((Fintype.card ι).choose j : ℝ) * Real.exp (c * (2 * (j : ℝ) - Fintype.card ι) ^ 2 +
          h * (2 * (j : ℝ) - Fintype.card ι))) := by ring
    _ ≤ _ := by gcongr

end SpinGlasses
