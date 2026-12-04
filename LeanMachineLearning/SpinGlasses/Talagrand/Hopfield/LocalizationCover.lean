/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Dyadic covering by annuli, and absorbing a linear prefactor into an exponential

Generic helpers for Talagrand, Section 4.3, proof of Theorem 4.3.2.

* `SpinGlasses.exists_nat_dyadic_scale`: for `0 < ρ₀ ≤ m` there is `l : ℕ` with
  `ρ₀ ≤ m / 2 ^ l` and `m / 2 ^ (l + 1) < ρ₀`.
* `SpinGlasses.dyadic_cover`: in a pseudo-metric space, let `c : P → E` have centers at distance at
  least `m` from each other. A point `z` at distance `> ρ₀` from every center is either at distance
  `≥ m / 2` from every center, or lies in a dyadic annulus
  `m / 2 ^ (j + 1) ≤ dist z (c p) ≤ m / 2 ^ j` with `1 ≤ j ≤ l`, and then it is at distance
  `≥ m / 2 ^ (j + 1)` from *every* center.
* `SpinGlasses.exists_mul_exp_neg_le`: `(A + B n) exp (-c n) ≤ K exp (-n / K)` for all `n : ℕ`.
-/

@[expose] public section

namespace SpinGlasses

/-- A dyadic scale for a radius `0 < ρ₀ ≤ m`: `ρ₀ ≤ m / 2 ^ l` and `m / 2 ^ (l + 1) < ρ₀`. -/
theorem exists_nat_dyadic_scale {m ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρm : ρ₀ ≤ m) :
    ∃ l : ℕ, ρ₀ ≤ m / 2 ^ l ∧ m / 2 ^ (l + 1) < ρ₀ := by
  obtain ⟨l, h1, h2⟩ := exists_nat_pow_near (x := m / ρ₀) (y := (2 : ℝ))
    ((one_le_div hρ₀).2 hρm) one_lt_two
  refine ⟨l, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hρ₀] at h1
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ₀] at h2
    linarith

/-- **Dyadic cover of the region far from a separated family of centers.** Let the centers
`c p` be at distance `≥ m` from each other, `m / 2 ^ (l + 1) < ρ₀`, and let `z` be at distance
`> ρ₀` from every center. Then either `z` is at distance `≥ m / 2` from every center, or there are
a center `p` and `1 ≤ j ≤ l` with `m / 2 ^ (j + 1) ≤ dist z (c p) ≤ m / 2 ^ j`, and then `z` is at
distance `≥ m / 2 ^ (j + 1)` from every center. -/
theorem dyadic_cover {E P : Type*} [PseudoMetricSpace E] {c : P → E} {m ρ₀ : ℝ} {l : ℕ}
    (hm : 0 < m) (hsep : ∀ p q, p ≠ q → m ≤ dist (c p) (c q)) (hl : m / 2 ^ (l + 1) < ρ₀)
    {z : E} (hz : ∀ p, ρ₀ < dist z (c p)) :
    (∀ p, m / 2 ≤ dist z (c p)) ∨ ∃ p, ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧
      m / 2 ^ (j + 1) ≤ dist z (c p) ∧ dist z (c p) ≤ m / 2 ^ j ∧
      ∀ q, m / 2 ^ (j + 1) ≤ dist z (c q) := by
  by_cases hfar : ∀ p, m / 2 ≤ dist z (c p)
  · exact Or.inl hfar
  right
  simp only [not_forall, not_le] at hfar
  obtain ⟨p, hp⟩ := hfar
  -- the dyadic index of `dist z (c p) ∈ (m / 2 ^ (l + 1), m / 2)`
  have hd0 : m / 2 ^ (l + 1) < dist z (c p) := lt_trans hl (hz p)
  have hex : ∃ j : ℕ, 1 ≤ j ∧ m / 2 ^ (j + 1) ≤ dist z (c p) ∧ dist z (c p) ≤ m / 2 ^ j := by
    -- take the least `j` with `dist z (c p) > m / 2 ^ (j + 1)`... use `Nat.find`
    have hP : ∃ j : ℕ, m / 2 ^ (j + 1) ≤ dist z (c p) := ⟨l + 1, by
      have : m / 2 ^ (l + 1 + 1) ≤ m / 2 ^ (l + 1) :=
        div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith⟩
    classical
    refine ⟨Nat.find hP, ?_, Nat.find_spec hP, ?_⟩
    · by_contra hj
      have h0 : Nat.find hP = 0 := by omega
      have := Nat.find_spec hP
      rw [h0] at this
      norm_num at this
      linarith
    · have hpos : 0 < Nat.find hP := by
        by_contra hj
        have h0 : Nat.find hP = 0 := by omega
        have := Nat.find_spec hP
        rw [h0] at this
        norm_num at this
        linarith
      have hmin := Nat.find_min hP (m := Nat.find hP - 1) (by omega)
      have : Nat.find hP - 1 + 1 = Nat.find hP := by omega
      rw [this] at hmin
      exact (not_le.1 hmin).le
  obtain ⟨j, hj1, hj2, hj3⟩ := hex
  refine ⟨p, j, hj1, ?_, hj2, hj3, ?_⟩
  · by_contra hjl
    have : m / 2 ^ (l + 1) ≥ m / 2 ^ j :=
      div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith
  · intro q
    by_cases hqp : q = p
    · exact hqp ▸ hj2
    · have h1 := hsep q p hqp
      have h2 : dist (c q) (c p) ≤ dist z (c q) + dist z (c p) := by
        have := dist_triangle (c q) z (c p)
        rwa [dist_comm (c q) z] at this
      have h3 : m / 2 ^ j ≤ m / 2 := div_le_div_of_nonneg_left hm.le (by positivity)
        (by calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1)
      have h4 : m / 2 ^ (j + 1) ≤ m / 2 ^ j :=
        div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith

/-- **A linear prefactor is absorbed by an exponential.** For `c > 0` and `A, B ≥ 0` there is
`K > 0` with `(A + B n) exp (-c n) ≤ K exp (-n / K)` for every `n : ℕ`. -/
theorem exists_mul_exp_neg_le {c A B : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (A + B * n) * Real.exp (-(c * n)) ≤ K * Real.exp (-(n / K)) := by
  refine ⟨max (A + 2 * B / c) (2 / c), lt_max_of_lt_right (by positivity), fun n => ?_⟩
  set K := max (A + 2 * B / c) (2 / c) with hK
  have hK1 : A + 2 * B / c ≤ K := le_max_left _ _
  have hK2 : 2 / c ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK2
  have hn : (n : ℝ) ≤ 2 / c * Real.exp (c * n / 2) := by
    have := Real.add_one_le_exp (c * n / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [Real.exp_pos (c * n / 2)]
  have hexp : Real.exp (-(c * n)) = Real.exp (-(c * n / 2)) * Real.exp (-(c * n / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hmono : Real.exp (-(c * n / 2)) ≤ Real.exp (-(n / K)) := by
    apply Real.exp_le_exp.2
    have : (n : ℝ) / K ≤ c * n / 2 := by
      rw [div_le_iff₀ hKpos]
      have := mul_le_mul_of_nonneg_left hK2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h2 : (2 / c) * c = 2 := by field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hE0 := Real.exp_pos (c * n / 2)
  have hE1 : Real.exp (c * n / 2) * Real.exp (-(c * n / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc (A + B * n) * Real.exp (-(c * n))
      ≤ (A + B * (2 / c * Real.exp (c * n / 2))) * Real.exp (-(c * n)) := by
        gcongr
    _ = (A * Real.exp (-(c * n / 2)) + B * (2 / c)) * Real.exp (-(c * n / 2)) := by
        rw [hexp]; linear_combination (B * (2 / c) * Real.exp (-(c * n / 2))) * hE1
    _ ≤ (A + 2 * B / c) * Real.exp (-(c * n / 2)) := by
        have : Real.exp (-(c * n / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
        have h5 : 0 ≤ B * (2 / c) := by positivity
        have h6 := Real.exp_pos (-(c * n / 2))
        calc _ ≤ (A + B * (2 / c)) * Real.exp (-(c * n / 2)) := by
              gcongr; nlinarith
          _ = _ := by ring_nf
    _ ≤ K * Real.exp (-(n / K)) := by gcongr

end SpinGlasses
