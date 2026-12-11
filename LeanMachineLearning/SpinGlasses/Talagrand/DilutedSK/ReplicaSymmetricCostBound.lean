/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricSolution

/-!
# Theorem 6.4.1 in the form `K / N` under (6.66)

Under the condition (6.66) `40 p³ (γ₀ + γ₀³) B ≤ 1/2`, `B = 4 E S e^{2S}`, the sequence
`A(n + 1) = A₀ + 40 p³ (γ₀ + γ₀³) B A(n)` of `exists_replicaSymmetricCost_le_of_slot_invariant`
is bounded by `2 A₀`, and letting `n → ∞` the cost for `k` sites is at most `2 k³ A₀ / N` (the
book's (6.67)). The only hypothesis beyond the book's is the invariance of the law of the clause
parameters under permutations of the slots (`hperm`), used in Proposition 6.4.6.

## Main declarations

* `SpinGlasses.exists_replicaSymmetricCost_le_div`: `replicaSymmetricCost ≤ K₁ k³ / N`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

universe w₂

/-- **Theorem 6.4.1 in the form `K k³ / N`.** Under (6.62) and (6.66)
(`40 p³ (γ₀ + γ₀³) · 4 E S e^{2S} ≤ 1/2`), and a law of the clause parameters invariant under
permutations of the slots (`hperm`), there is `K₁` with
`replicaSymmetricCost θ ν γ N k ≤ K₁ k³ / N` for all `γ ≤ γ₀`, `N ≥ p` and `k`. -/
theorem exists_replicaSymmetricCost_le_div (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∀ {T : Type w₂} [MeasurableSpace T] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ},
      Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * Real.exp (4 * Sθ t)) ν →
      16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * Real.exp (4 * Sθ t) ∂ν ≤ 1 →
      40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) ≤ 1 / 2 →
      ∃ K₁ : ℝ, ∀ (N k : ℕ) (γ : ℝ≥0), γ ≤ γ₀ → q + 1 ≤ N →
        replicaSymmetricCost θ ν γ N k ≤ K₁ * (k : ℝ) ^ 3 / N := by
  obtain ⟨K, hK0, hK⟩ := exists_replicaSymmetricCost_le_of_slot_invariant.{w₂} q hq γ₀
  intro T _ θ hθm Sθ hSm hθ ν _ hperm hU h610 hsmall
  set E2 : ℝ := ∫ t, Real.exp (2 * Sθ t) ∂ν with hE2
  set A₀ : ℝ := max (4 * ((q : ℝ) + 1)) (2 * K * E2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
    12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
    2 * (q + 1) * (γ₀ : ℝ)) with hA₀def
  have hA₀ : 4 * ((q : ℝ) + 1) ≤ A₀ := le_max_left _ _
  have hA₀' : 2 * K * E2 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 2) +
    12 * (q * (γ₀ : ℝ) + (γ₀ : ℝ) ^ 2 + q ^ 2 * (γ₀ : ℝ) ^ 2) + 4 * q * (γ₀ : ℝ) +
    2 * (q + 1) * (γ₀ : ℝ) ≤ A₀ := le_max_right _ _
  set r : ℝ := 40 * ((q + 1 : ℕ) : ℝ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
    (4 * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν) with hr
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hr0 : 0 ≤ r := by
    have : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
      integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
    have hγ : (0 : ℝ) ≤ γ₀ := γ₀.2
    positivity
  have hA₀0 : 0 ≤ A₀ := (by positivity : (0 : ℝ) ≤ 4 * ((q : ℝ) + 1)).trans hA₀
  -- the recursion
  let A : ℕ → ℝ := fun n => Nat.rec A₀ (fun _ a => A₀ + r * a) n
  have hA0 : A 0 = A₀ := rfl
  have hAsucc : ∀ n, A (n + 1) = A₀ + r * A n := fun n => rfl
  have hAbd : ∀ n, 0 ≤ A n ∧ A n ≤ 2 * A₀ := fun n => by
    induction n with
    | zero => exact ⟨hA₀0, by linarith⟩
    | succ n ih =>
      rw [hAsucc]
      exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩
  refine ⟨2 * A₀, fun N k γ hγ hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have key : ∀ n : ℕ, replicaSymmetricCost θ ν γ N k ≤
      2 * (1 / 2) ^ n * (k : ℝ) + (k : ℝ) ^ 3 * (2 * A₀) / N := fun n =>
    (hK hθm hSm hθ ν hperm hU h610 A₀ (by exact_mod_cast hA₀) hA₀' A hA0 hAsucc n N k γ hγ
      hN).trans (by
      gcongr
      exact (hAbd n).2)
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * (k : ℝ) +
      (k : ℝ) ^ 3 * (2 * A₀) / N) Filter.atTop
      (nhds (2 * 0 * (k : ℝ) + (k : ℝ) ^ 3 * (2 * A₀) / N)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2).mul_const
      _).add tendsto_const_nhds
  have := ge_of_tendsto' hlim key
  simp only [mul_zero, zero_mul, zero_add] at this
  refine this.trans (le_of_eq ?_)
  ring

end SpinGlasses
