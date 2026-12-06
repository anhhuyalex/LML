/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.OrderClosed

/-!
# Dyadic covering of the region far from a separated family of centers

Generic helpers, first written for Talagrand, Section 4.3, proof of Theorem 4.3.2
(`SpinGlasses/Talagrand/Hopfield/LocalizationTheorem.lean`).

* `exists_nat_dyadic_scale`: for `0 < ρ₀ ≤ m` there is `l : ℕ` with
  `ρ₀ ≤ m / 2 ^ l` and `m / 2 ^ (l + 1) < ρ₀`.
* `Metric.dyadic_cover`: in a pseudo-metric space, let `c : P → E` have centers at distance at
  least `m` from each other (any real `m`; for `m ≤ 0` the first alternative holds trivially).
  A point `z` at distance `> ρ₀` from every center is either at distance `≥ m / 2` from every
  center, or lies in a dyadic annulus
  `m / 2 ^ (j + 1) ≤ dist z (c p) ≤ m / 2 ^ j` with `1 ≤ j ≤ l`, and then it is at distance
  `≥ m / 2 ^ (j + 1)` from *every* center.
* `Metric.isClosed_closedBall_inter_far`: a closed ball intersected with the points at distance
  `≥ a` from every center is closed.
-/

@[expose] public section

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

namespace Metric

/-- **Dyadic cover of the region far from a separated family of centers.** Let the centers
`c p` be at distance `≥ m` from each other, `m / 2 ^ (l + 1) < ρ₀`, and let `z` be at distance
`> ρ₀` from every center. Then either `z` is at distance `≥ m / 2` from every center, or there are
a center `p` and `1 ≤ j ≤ l` with `m / 2 ^ (j + 1) ≤ dist z (c p) ≤ m / 2 ^ j`, and then `z` is at
distance `≥ m / 2 ^ (j + 1)` from every center. No sign condition on `m` is needed: for `m ≤ 0`
the first alternative holds. -/
theorem dyadic_cover {E P : Type*} [PseudoMetricSpace E] {c : P → E} {m ρ₀ : ℝ} {l : ℕ}
    (hsep : ∀ p q, p ≠ q → m ≤ dist (c p) (c q)) (hl : m / 2 ^ (l + 1) < ρ₀)
    {z : E} (hz : ∀ p, ρ₀ < dist z (c p)) :
    (∀ p, m / 2 ≤ dist z (c p)) ∨ ∃ p, ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧
      m / 2 ^ (j + 1) ≤ dist z (c p) ∧ dist z (c p) ≤ m / 2 ^ j ∧
      ∀ q, m / 2 ^ (j + 1) ≤ dist z (c q) := by
  by_cases hfar : ∀ p, m / 2 ≤ dist z (c p)
  · exact Or.inl hfar
  have hm : 0 < m := by
    by_contra hm
    exact hfar fun p => by linarith [dist_nonneg (x := z) (y := c p)]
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

/-- A closed ball intersected with the set of points at distance `≥ a` from every center is
closed. -/
theorem isClosed_closedBall_inter_far {E P : Type*} [PseudoMetricSpace E] (c : P → E)
    (x : E) (r a : ℝ) : IsClosed (closedBall x r ∩ {z | ∀ q, a ≤ dist z (c q)}) := by
  refine isClosed_closedBall.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun q => isClosed_le continuous_const (continuous_id.dist continuous_const)

end Metric
