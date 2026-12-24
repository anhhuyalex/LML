/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Comparison of averaged replica differences

Let `ν ω` be random measures and let `F` be a function of the replicas. The averages over `ω` of
`replicaDiff (ν ω) F (h ω)` and of `replicaPairAverage (ν ω) F (U ω)` are finite combinations of
the averages of `F` times one term. So if `a T - b T'` is small for each pair of corresponding
terms of two such combinations, then `a I - b I'` is small for the averages `I, I'` themselves.

## Main statements

* `MeasureTheory.integral_replicaDiff_eq`: the average of `replicaDiff` as a sum of terms. The
  corresponding statement for `replicaPairAverage` is `integral_replicaPairAverage_eq_combination`.
* `MeasureTheory.abs_mul_integral_replicaDiff_sub_le`: the comparison for `replicaDiff`.
* `MeasureTheory.abs_mul_integral_replicaPairAverage_sub_le`: the comparison for
  `replicaPairAverage`.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] {P : Measure Ω}
  {ν : Ω → Measure α} {F : (R → α) → ℝ}

/-- The average of `replicaDiff` over an environment is the combination of the averaged terms. -/
theorem integral_replicaDiff_eq {h : Ω → α → ℝ}
    (hh : ∀ o : Option R, Integrable (fun ω => ∫ σ : Option R → α,
      F (fun j => σ (some j)) * h ω (σ o) ∂(Measure.pi fun _ => ν ω)) P) :
    ∫ ω, replicaDiff (ν ω) F (h ω) ∂P =
      (∑ i : R, ∫ ω, ∫ σ : Option R → α,
          F (fun j => σ (some j)) * h ω (σ (some i)) ∂(Measure.pi fun _ => ν ω) ∂P) -
        (Fintype.card R : ℝ) * ∫ ω, ∫ σ : Option R → α,
          F (fun j => σ (some j)) * h ω (σ none) ∂(Measure.pi fun _ => ν ω) ∂P := by
  simp only [replicaDiff_eq]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hh (some i)) ((hh none).const_mul _),
    integral_finsetSum _ fun i _ => hh (some i), integral_const_mul]

/-- **Comparison of two averaged replica differences.** If `|a T o - b T' o| ≤ c` for the averages
`T o`, `T' o` of `F` times `h`, `h'` at each of the replicas `o`, then the averages of the two
replica differences satisfy the same bound with `2 |R| c`. -/
theorem abs_mul_integral_replicaDiff_sub_le {h h' : Ω → α → ℝ} (a b : ℝ) {c : ℝ}
    (hh : ∀ o : Option R, Integrable (fun ω => ∫ σ : Option R → α,
      F (fun j => σ (some j)) * h ω (σ o) ∂(Measure.pi fun _ => ν ω)) P)
    (hh' : ∀ o : Option R, Integrable (fun ω => ∫ σ : Option R → α,
      F (fun j => σ (some j)) * h' ω (σ o) ∂(Measure.pi fun _ => ν ω)) P)
    (hc : ∀ o : Option R,
      |a * (∫ ω, ∫ σ : Option R → α,
          F (fun j => σ (some j)) * h ω (σ o) ∂(Measure.pi fun _ => ν ω) ∂P) -
        b * ∫ ω, ∫ σ : Option R → α,
          F (fun j => σ (some j)) * h' ω (σ o) ∂(Measure.pi fun _ => ν ω) ∂P| ≤ c) :
    |a * (∫ ω, replicaDiff (ν ω) F (h ω) ∂P) - b * ∫ ω, replicaDiff (ν ω) F (h' ω) ∂P| ≤
      2 * Fintype.card R * c := by
  rw [integral_replicaDiff_eq hh, integral_replicaDiff_eq hh']
  set T : Option R → ℝ := fun o => ∫ ω, ∫ σ : Option R → α,
    F (fun j => σ (some j)) * h ω (σ o) ∂(Measure.pi fun _ => ν ω) ∂P
  set T' : Option R → ℝ := fun o => ∫ ω, ∫ σ : Option R → α,
    F (fun j => σ (some j)) * h' ω (σ o) ∂(Measure.pi fun _ => ν ω) ∂P
  have e : a * ((∑ i, T (some i)) - Fintype.card R * T none) -
      b * ((∑ i, T' (some i)) - Fintype.card R * T' none) =
      (∑ i, (a * T (some i) - b * T' (some i))) -
        Fintype.card R * (a * T none - b * T' none) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have h1 := Finset.abs_sum_le_card_mul_of_abs_le (fun i => a * T (some i) - b * T' (some i))
    fun i => hc (some i)
  have h2 := mul_le_mul_of_nonneg_left (hc none) (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  refine (congrArg abs e).trans_le ((abs_sub _ _).trans ?_)
  rw [abs_mul (Fintype.card R : ℝ), Nat.abs_cast]
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- **Comparison of two averaged pair averages.** If `|a T i j - b T' i j| ≤ c` for the averages
`T i j`, `T' i j` of `F` times `U`, `U'` at two distinct replicas `i, j`, then the averages of the
two pair averages satisfy the same bound with `2 |R|² c`. -/
theorem abs_mul_integral_replicaPairAverage_sub_le [LinearOrder R] {U U' : Ω → α → α → ℝ}
    (a b : ℝ) {c : ℝ}
    (hU : ∀ (i j : Option (Option R)) ω, Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * U ω (τ i) (τ j)) (Measure.pi fun _ => ν ω))
    (hUP : ∀ i j : Option (Option R), Integrable (fun ω => ∫ τ : Option (Option R) → α,
      F (fun r => τ (some (some r))) * U ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω)) P)
    (hU' : ∀ (i j : Option (Option R)) ω, Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * U' ω (τ i) (τ j)) (Measure.pi fun _ => ν ω))
    (hUP' : ∀ i j : Option (Option R), Integrable (fun ω => ∫ τ : Option (Option R) → α,
      F (fun r => τ (some (some r))) * U' ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω)) P)
    (hc : ∀ i j : Option (Option R), i ≠ j →
      |a * (∫ ω, ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω) ∂P) -
        b * ∫ ω, ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U' ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω) ∂P| ≤ c) :
    |a * (∫ ω, replicaPairAverage (ν ω) F (U ω) ∂P) -
      b * ∫ ω, replicaPairAverage (ν ω) F (U' ω) ∂P| ≤ 2 * (Fintype.card R : ℝ) ^ 2 * c := by
  rw [integral_replicaPairAverage_eq_combination P ν F U hU hUP,
    integral_replicaPairAverage_eq_combination P ν F U' hU' hUP']
  set T : Option (Option R) → Option (Option R) → ℝ := fun i j => ∫ ω, ∫ τ, F (fun r =>
    τ (some (some r))) * U ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω) ∂P
  set T' : Option (Option R) → Option (Option R) → ℝ := fun i j => ∫ ω, ∫ τ, F (fun r =>
    τ (some (some r))) * U' ω (τ i) (τ j) ∂(Measure.pi fun _ => ν ω) ∂P
  -- the difference is the pair combination of the kernel `a T - b T'` on the set of replicas
  refine (congrArg abs ?_).trans_le (abs_replicaPairCombination_le_of_ne
    (U := fun i j => a * T i j - b * T' i j) id hc)
  simp only [replicaPairCombination_eq, id, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end MeasureTheory
