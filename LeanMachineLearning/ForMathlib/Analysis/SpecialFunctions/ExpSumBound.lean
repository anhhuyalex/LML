/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# Exponential tails are dominated by one

Bounds of the form `K exp (-N / K)`, valid for one `K > 0` and every `N ≥ 0`, are the rare-event
rates of Talagrand's Chapter 4. They absorb linear prefactors and finite sums:

* `Real.exists_add_le_mul_exp_neg_div`: the sum of two such bounds is again one (take
  `K = K₁ + K₂`).
* `Real.exists_add_mul_mul_exp_neg_le`: a linear prefactor is absorbed,
  `(A + B N) exp (-(θ N)) ≤ K exp (-(N / K))` for `A, B ≥ 0` and `θ > 0`.
* `Real.exists_sum_add_mul_mul_exp_neg_le`: the same for a finite sum of such terms.
* `Real.exists_mul_exp_neg_div_ge_add`: the case of two terms without linear prefactor.
-/

@[expose] public section

namespace Real

/-- **Two exponential rates combine:** if `f N ≤ K₁ exp (-(N / K₁))` and
`g N ≤ K₂ exp (-(N / K₂))` for `N ≥ 0`, then `f N + g N ≤ K exp (-(N / K))` with `K = K₁ + K₂`. -/
theorem exists_add_le_mul_exp_neg_div {f g : ℝ → ℝ}
    (hf : ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → f N ≤ K * exp (-(N / K)))
    (hg : ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → g N ≤ K * exp (-(N / K))) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → f N + g N ≤ K * exp (-(N / K)) := by
  obtain ⟨K₁, hK₁, hf⟩ := hf
  obtain ⟨K₂, hK₂, hg⟩ := hg
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, fun N hN => ?_⟩
  have e : ∀ K, 0 < K → K ≤ K₁ + K₂ → exp (-(N / K)) ≤ exp (-(N / (K₁ + K₂))) := fun K hK hle =>
    exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hN hK hle))
  have e₁ := e K₁ hK₁ (le_add_of_nonneg_right hK₂.le)
  have e₂ := e K₂ hK₂ (le_add_of_nonneg_left hK₁.le)
  calc f N + g N ≤ K₁ * exp (-(N / K₁)) + K₂ * exp (-(N / K₂)) := add_le_add (hf N hN) (hg N hN)
    _ ≤ K₁ * exp (-(N / (K₁ + K₂))) + K₂ * exp (-(N / (K₁ + K₂))) := by gcongr
    _ = (K₁ + K₂) * exp (-(N / (K₁ + K₂))) := by ring

/-- **A linear prefactor is absorbed by an exponential.** For `θ > 0` and `A, B ≥ 0` there is
`K > 0` with `(A + B N) exp (-(θ N)) ≤ K exp (-(N / K))` for every `N ≥ 0`. -/
theorem exists_add_mul_mul_exp_neg_le {θ A B : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N → (A + B * N) * exp (-(θ * N)) ≤ K * exp (-(N / K)) := by
  refine ⟨max (A + 2 * B / θ) (2 / θ), lt_max_of_lt_right (by positivity), fun N hN => ?_⟩
  set K := max (A + 2 * B / θ) (2 / θ) with hK
  have hK1 : A + 2 * B / θ ≤ K := le_max_left _ _
  have hK2 : 2 / θ ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK2
  -- `N ≤ (2 / θ) exp (θ N / 2)` and `exp (-(θ N)) = exp (-(θ N / 2))²`
  have hn : N ≤ 2 / θ * exp (θ * N / 2) := by
    have := add_one_le_exp (θ * N / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    nlinarith [exp_pos (θ * N / 2)]
  have hexp : exp (-(θ * N)) = exp (-(θ * N / 2)) * exp (-(θ * N / 2)) := by
    rw [← exp_add]; ring_nf
  have hmono : exp (-(θ * N / 2)) ≤ exp (-(N / K)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hKpos]
    have h2 : 2 / θ * θ = 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hK2 hN]
  have hE1 : exp (θ * N / 2) * exp (-(θ * N / 2)) = 1 := by rw [← exp_add]; simp
  have hle1 : exp (-(θ * N / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  calc (A + B * N) * exp (-(θ * N))
      ≤ (A + B * (2 / θ * exp (θ * N / 2))) * exp (-(θ * N)) := by gcongr
    _ = (A * exp (-(θ * N / 2)) + B * (2 / θ)) * exp (-(θ * N / 2)) := by
        rw [hexp]; linear_combination (B * (2 / θ) * exp (-(θ * N / 2))) * hE1
    _ ≤ (A + B * (2 / θ)) * exp (-(θ * N / 2)) := by
        gcongr
        exact mul_le_of_le_one_right hA hle1
    _ = (A + 2 * B / θ) * exp (-(θ * N / 2)) := by ring
    _ ≤ K * exp (-(N / K)) := by gcongr

/-- **Finitely many exponential tails with linear prefactors are dominated by one:** for
`A i, B i ≥ 0` and `θ i > 0` there is `K > 0` with
`∑ i ∈ s, (A i + B i N) exp (-(θ i N)) ≤ K exp (-(N / K))` for every `N ≥ 0`. -/
theorem exists_sum_add_mul_mul_exp_neg_le {ι : Type*} (s : Finset ι) {θ A B : ι → ℝ}
    (hθ : ∀ i ∈ s, 0 < θ i) (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i) :
    ∃ K, 0 < K ∧ ∀ N, 0 ≤ N →
      ∑ i ∈ s, (A i + B i * N) * exp (-(θ i * N)) ≤ K * exp (-(N / K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun N _ => by simpa using (exp_pos _).le⟩
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hθ hA hB
    simp only [Finset.sum_insert hi]
    exact exists_add_le_mul_exp_neg_div (f := fun N => (A i + B i * N) * exp (-(θ i * N)))
      (exists_add_mul_mul_exp_neg_le hθ.1 hA.1 hB.1) (ih hθ.2 hA.2 hB.2)

/-- Two exponential tails `C₁ exp (-N θ₁) + C₂ exp (-N θ₂)` are bounded by `K exp (-N / K)` for one
`K > 0` and all `N ≥ 0`. -/
theorem exists_mul_exp_neg_div_ge_add {C₁ C₂ θ₁ θ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℝ, 0 ≤ N →
      C₁ * Real.exp (-(N * θ₁)) + C₂ * Real.exp (-(N * θ₂)) ≤ K * Real.exp (-(N / K)) := by
  obtain ⟨K, hK, h⟩ := exists_add_le_mul_exp_neg_div
    (exists_add_mul_mul_exp_neg_le hθ₁ hC₁ le_rfl) (exists_add_mul_mul_exp_neg_le hθ₂ hC₂ le_rfl)
  refine ⟨K, hK, fun N hN => ?_⟩
  simpa only [zero_mul, add_zero, mul_comm θ₁ N, mul_comm θ₂ N] using h N hN

end Real
