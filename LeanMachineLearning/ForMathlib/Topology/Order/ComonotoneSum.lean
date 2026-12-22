/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Monotone.Monovary
public import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Tactic.Linarith

/-!
# Comonotone functions are functions of their sum

Two real functions `X` and `Y` are comonotone if they order the points in the same way; this is
Mathlib's `MonovaryOn X Y s`. Then `X` and `Y` are nondecreasing `1`-Lipschitz functions of the sum
`X + Y`. So a statement about the pair `(X, Y)` becomes a statement about one real function.

If `Y = a ∘ X` for a nondecreasing function `a`, then `X = φ (X + a ∘ X)` with the resolvent
`φ = (id + a)⁻¹` of `a`, and the lemma extends this resolvent from the range of `id + a` to `ℝ`.

## Main results

* `MonovaryOn.exists_monotone_comp_add_eq`: the representation.

## References

* D. Denneberg, *Non-additive measure and integral*, Kluwer, 1994, Proposition 4.5.
-/

@[expose] public section

/-- **Comonotone functions are functions of their sum.** If `X` and `Y` order the points of `s` in
the same way, then there is a nondecreasing `1`-Lipschitz function `φ` such that `t ↦ t - φ t` is
also nondecreasing and `X = φ (X + Y)` on `s`. So `Y = (X + Y) - φ (X + Y)` is a nondecreasing
function of the sum as well. -/
theorem MonovaryOn.exists_monotone_comp_add_eq {ι : Type*} {X Y : ι → ℝ} {s : Set ι}
    (h : MonovaryOn X Y s) : ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ Monotone φ ∧
      Monotone (fun t => t - φ t) ∧ ∀ i ∈ s, φ (X i + Y i) = X i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨fun _ => 0, .const' 0, monotone_const, fun a b hab => by simpa using hab,
      fun i => isEmptyElim i⟩
  have key : ∀ i ∈ s, ∀ j ∈ s, |X i - Y i - (X j - Y j)| ≤ |X i + Y i - (X j + Y j)| := by
    intro i hi j hj
    refine sq_le_sq.1 ?_
    have : 0 ≤ (X i - X j) * (Y i - Y j) := by
      rcases lt_trichotomy (Y i) (Y j) with hY | hY | hY
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h hi hj hY)) (sub_nonpos.2 hY.le)
      · simp [hY]
      · exact mul_nonneg (sub_nonneg.2 (h hj hi hY)) (sub_nonneg.2 hY.le)
    linarith [this, show (X i + Y i - (X j + Y j)) ^ 2 - (X i - Y i - (X j - Y j)) ^ 2 =
      4 * ((X i - X j) * (Y i - Y j)) by ring]
  choose! e hes he using fun t (ht : t ∈ (fun i => X i + Y i) '' s) => ht
  have hg : LipschitzOnWith 1 (fun t => X (e t) - Y (e t)) ((fun i => X i + Y i) '' s) :=
    .of_dist_le_mul fun t ht u hu => by
      have := key _ (hes t ht) _ (hes u hu)
      simp only at he
      rwa [he t ht, he u hu, ← Real.dist_eq, ← Real.dist_eq, ← one_mul (dist t u)] at this
  obtain ⟨g, hgl, hgs⟩ := hg.extend_real
  have hgd (a b : ℝ) (hab : a ≤ b) : |g b - g a| ≤ b - a := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] using hgl.dist_le_mul b a
  refine ⟨fun t => (t + g t) / 2, .of_dist_le_mul fun a b => ?_, fun a b hab => ?_, fun a b hab => ?_, fun i hi => ?_⟩
  · have h1 := hgl.dist_le_mul a b
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1 ⊢
    rw [show (a + g a) / 2 - (b + g b) / 2 = ((a - b) + (g a - g b)) / 2 by ring, abs_div, abs_two]
    linarith [abs_add_le (a - b) (g a - g b)]
  · have := (abs_le.1 (hgd a b hab)).1
    dsimp only
    linarith
  · have := (abs_le.1 (hgd a b hab)).2
    dsimp only
    linarith
  · have hm : X i + Y i ∈ (fun i => X i + Y i) '' s := ⟨i, hi, rfl⟩
    have := key _ (hes _ hm) i hi
    have h2 := he _ hm
    simp only at h2
    rw [h2, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
    dsimp only
    rw [← hgs hm]
    linarith
