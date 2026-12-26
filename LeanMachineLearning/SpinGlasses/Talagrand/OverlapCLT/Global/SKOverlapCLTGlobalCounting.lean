/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityReplicaPairs
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance

/-!
# The coefficient count behind Eq. (1.328)

The signed three-family sum of Eq. (1.152) weighs the pairs of replicas `ℓ < ℓ'`, `(ℓ, n+1)` and
`(n+1, n+2)` by `1`, `-n` and `n(n+1)/2`. For a leading pair `{x, y}` the coefficient of a pair is
`b(c)`, where `c` is the number of coincidences with `{x, y}`. This file evaluates three such sums
with `sk_cavity_coincidence_sum`:

* the plain sum is `b(2) - 4 b(1) + 3 b(0)`;
* the sum weighted by the number of replicas of the pair lying outside `{x, y}` is
  `(n - 2) (2 b(1) - 3 b(0))`;
* the sum over the pairs `{r, pt r}` of an involution on the replicas outside `{x, y}` is
  `(n - 2)/2 · b(0)`.

For `b(c) = β² b_unscaled(c)` these are, combined in `sk_count_feedback`, the coefficients of the
end of the proof of Theorem 1.10.1.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace SpinGlasses

/-- The indicator of `{x, y}` sums to `2`. -/
private theorem sum_indicator_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) :
    ∑ r : ι, (if r = x ∨ r = y then (1 : ℝ) else 0) = 2 := by
  have : (Finset.univ.filter fun r : ι => r = x ∨ r = y) = {x, y} := by
    ext r
    simp
  rw [Finset.sum_boole, this, Finset.card_pair hxy]
  norm_num

/-- **The plain coefficient (Eq. (1.328), coefficient of `ν(T^k)`).** -/
theorem sk_count_plain {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (b : ℕ → ℝ) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
      (b (skCavityReplicaPairCoincidences x y j) * 1) = b 2 - 4 * b 1 + 3 * b 0 := by
  rw [sk_cavity_coincidence_sum b hxy (fun _ _ => 1) fun _ _ => rfl,
    sk_cavity_replica_pair_sum_eq (fun _ _ => 1) fun _ _ => rfl]
  simp
  ring

/-- **The coefficient weighted by the number of replicas outside `{x, y}`** (Eq. (1.328), the
coefficient of the single squares `ν(T_x² T^{k-2})`). -/
theorem sk_count_touched {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (b : ℕ → ℝ)
    (tch : Option (Option (Fin n)) → ℝ)
    (htch : ∀ r, tch (some (some r)) = 1 - (if r = x ∨ r = y then 1 else 0))
    (htch1 : tch (some none) = 0) (htch0 : tch none = 0) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
      (b (skCavityReplicaPairCoincidences x y j) *
        (tch (skCavityReplicaPairMap j).1 + tch (skCavityReplicaPairMap j).2)) =
      ((n : ℝ) - 2) * (2 * b 1 - 3 * b 0) := by
  have hs : ∑ r : Fin n, tch (some (some r)) = n - 2 := by
    simp only [htch, Finset.sum_sub_distrib, sum_indicator_pair hxy]
    simp
  have hx : tch (some (some x)) = 0 := by simp [htch]
  have hy : tch (some (some y)) = 0 := by simp [htch]
  rw [sk_cavity_coincidence_sum b hxy (fun α β => tch α + tch β) fun _ _ => add_comm _ _,
    sk_cavity_replica_pair_sum_eq (fun α β => tch α + tch β) fun _ _ => add_comm _ _]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hx, hy, htch1, htch0]
  ring

/-- **The coefficient of the pairs `{r, pt r}`** (Eq. (1.328), the coefficient of the squared pair
`ν(T_{xy}² T^{k-2})`): an involution `pt` on the replicas outside `{x, y}` pairs them into
`(n - 2)/2` blocks, each with coefficient `b(0)`. -/
theorem sk_count_blocks {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (b : ℕ → ℝ) (pt : Fin n → Fin n)
    (hpt : ∀ r, r ≠ x → r ≠ y → pt r ≠ r ∧ pt r ≠ x ∧ pt r ≠ y ∧ pt (pt r) = r)
    (blk : Option (Option (Fin n)) → Option (Option (Fin n)) → ℝ)
    (hblk : ∀ r s, blk (some (some r)) (some (some s)) =
      if r ≠ x ∧ r ≠ y ∧ s = pt r then 1 else 0)
    (hblk1 : ∀ r, blk (some (some r)) (some none) = 0) (hblk0 : blk (some none) none = 0) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
      (b (skCavityReplicaPairCoincidences x y j) *
        blk (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2) =
      ((n : ℝ) - 2) / 2 * b 0 := by
  have hsymm (r s : Fin n) : blk (some (some r)) (some (some s)) =
      blk (some (some s)) (some (some r)) := by
    have h (r s : Fin n) : (r ≠ x ∧ r ≠ y ∧ s = pt r) → s ≠ x ∧ s ≠ y ∧ r = pt s := by
      rintro ⟨hr1, hr2, rfl⟩
      obtain ⟨-, h2, h3, h4⟩ := hpt r hr1 hr2
      exact ⟨h2, h3, h4.symm⟩
    simp only [hblk, propext ⟨h r s, h s r⟩]
  have hdiag (r : Fin n) : blk (some (some r)) (some (some r)) = 0 := by
    rw [hblk, ite_eq_right fun h => (hpt r h.1 h.2.1).1 h.2.2.symm]
  have hrow (r : Fin n) : ∑ s, blk (some (some r)) (some (some s)) =
      1 - if r = x ∨ r = y then 1 else 0 := by
    by_cases hr1 : r = x <;> by_cases hr2 : r = y <;> simp [hblk, hr1, hr2]
  have hxy' : blk (some (some x)) (some (some y)) = 0 := by simp [hblk]
  rw [sk_cavity_coincidence_sum b hxy blk hsymm, sk_cavity_replica_pair_sum_eq blk hsymm]
  simp only [hrow, hdiag, hxy', hblk1, hblk0, sum_sub_distrib, sum_indicator_pair hxy]
  simp
  ring

/-- **The feedback coefficients of Eq. (1.328).** Let `n = 2 k` replicas consist of the leading pair
`{x, y}` and `k - 1` pairs `{r, pt r}`. Let `t` be the indicator of the replicas outside `{x, y}`
and `s` the indicator of the pairs `{r, pt r}`, both zero on the two extra replicas. For
`b(c) = β² b_unscaled(c)`, the signed sum of `b(c) (X + ((t + t') B + s A) Y)` is
`β² (1 - 4 q + 3 q̂) X + (k - 1) (β² (q̂ - q²) A + 2 β² (2 q + q² - 3 q̂) B) Y`. -/
theorem sk_count_feedback {n k : ℕ} (hn : n = 2 * k) {x y : Fin n} (hxy : x ≠ y)
    (β q qhat : ℝ) (pt : Fin n → Fin n)
    (hpt : ∀ r, r ≠ x → r ≠ y → pt r ≠ r ∧ pt r ≠ x ∧ pt r ≠ y ∧ pt (pt r) = r)
    (t : Option (Option (Fin n)) → ℝ)
    (ht : ∀ r, t (some (some r)) = 1 - (if r = x ∨ r = y then 1 else 0))
    (ht1 : t (some none) = 0) (ht0 : t none = 0)
    (s : Option (Option (Fin n)) → Option (Option (Fin n)) → ℝ)
    (hs : ∀ r r', s (some (some r)) (some (some r')) = if r ≠ x ∧ r ≠ y ∧ r' = pt r then 1 else 0)
    (hs1 : ∀ r, s (some (some r)) (some none) = 0) (hs0 : s (some none) none = 0)
    (X Y A B : ℝ) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
      (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
        (X + ((t (skCavityReplicaPairMap j).1 + t (skCavityReplicaPairMap j).2) * B +
          s (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 * A) * Y)) =
      β ^ 2 * (1 - 4 * q + 3 * qhat) * X + ((k - 1 : ℕ) : ℝ) * (β ^ 2 * (qhat - q ^ 2) * A +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B) * Y := by
  have hk : 0 < k := by have := x.isLt; omega
  let b : ℕ → ℝ := skCavityBCoef β q qhat
  calc
    _ = X * (∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
          (b (skCavityReplicaPairCoincidences x y j) * 1)) +
        B * Y * (∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
          (b (skCavityReplicaPairCoincidences x y j) *
            (t (skCavityReplicaPairMap j).1 + t (skCavityReplicaPairMap j).2))) +
        A * Y * ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
          (b (skCavityReplicaPairCoincidences x y j) *
            s (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sk_count_plain hxy, sk_count_touched hxy b t ht ht1 ht0,
        sk_count_blocks hxy b pt hpt s hs hs1 hs0]
      simp only [hn, Nat.cast_sub hk, b, skCavityBCoef_def, skCavityBUnscaled_def]
      norm_num
      ring

end SpinGlasses
