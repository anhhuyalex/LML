/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Orders of growth of nonnegative functions and of powers

`f =Θ[l] g` for nonnegative `g` follows from two-sided bounds by positive multiples of `g`, and
is preserved by sums and minima of nonnegative functions. Along `ℕ`, orders which are powers of `n`
are closed under products, real powers and sums.

## Main results

* `Asymptotics.isTheta_of_eventually_le_mul`, `Asymptotics.IsTheta.exists_eventually_le_mul`.
* `Asymptotics.IsTheta.add_of_nonneg`, `Asymptotics.IsTheta.min_of_nonneg`.
* `Asymptotics.isTheta_natCast_rpow_add`, `Asymptotics.IsTheta.natCast_rpow_mul`,
  `Asymptotics.IsTheta.natCast_rpow`.
* `Asymptotics.isLittleO_rpow_rpow_atTop`: of two real powers, the one with the smaller exponent is
  of smaller order at infinity.
-/

@[expose] public section

open Filter Real

namespace Asymptotics

variable {β : Type*} {l : Filter β} {f g f' g' : β → ℝ}

/-- A function between two positive multiples of a nonnegative function has the same order. -/
theorem isTheta_of_eventually_le_mul {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in l, 0 ≤ g x ∧ c * g x ≤ f x ∧ f x ≤ C * g x) : f =Θ[l] g := by
  refine ⟨.of_bound C ?_, .of_bound c⁻¹ ?_⟩ <;>
    filter_upwards [h] with x ⟨h0, h1, h2⟩ <;>
    have hf : 0 ≤ f x := (mul_nonneg hc.le h0).trans h1
  · rwa [norm_of_nonneg hf, norm_of_nonneg h0]
  · rw [norm_of_nonneg h0, norm_of_nonneg hf, inv_mul_eq_div, le_div_iff₀' hc]
    exact h1

/-- Two nonnegative functions of the same order bound each other up to positive constants. -/
theorem IsTheta.exists_eventually_le_mul (h : f =Θ[l] g) (hf : ∀ᶠ x in l, 0 ≤ f x)
    (hg : ∀ᶠ x in l, 0 ≤ g x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in l, c * g x ≤ f x ∧ f x ≤ C * g x := by
  obtain ⟨C, hC, h1⟩ := h.1.exists_pos
  obtain ⟨D, hD, h2⟩ := h.2.exists_pos
  refine ⟨D⁻¹, C, inv_pos.2 hD, hC, ?_⟩
  filter_upwards [h1.bound, h2.bound, hf, hg] with x h1 h2 hf hg
  rw [norm_of_nonneg hf, norm_of_nonneg hg] at h1 h2
  exact ⟨(inv_mul_le_iff₀ hD).2 h2, h1⟩

/-- Orders of nonnegative functions add. -/
theorem IsTheta.add_of_nonneg (h : f =Θ[l] g) (h' : f' =Θ[l] g') (hf : ∀ᶠ x in l, 0 ≤ f x)
    (hg : ∀ᶠ x in l, 0 ≤ g x) (hf' : ∀ᶠ x in l, 0 ≤ f' x) (hg' : ∀ᶠ x in l, 0 ≤ g' x) :
    (fun x => f x + f' x) =Θ[l] fun x => g x + g' x := by
  obtain ⟨c, C, hc, -, h1⟩ := h.exists_eventually_le_mul hf hg
  obtain ⟨c', C', hc', -, h2⟩ := h'.exists_eventually_le_mul hf' hg'
  refine isTheta_of_eventually_le_mul (c := min c c') (C := max C C') (lt_min hc hc') ?_
  filter_upwards [h1, h2, hg, hg'] with x h1 h2 hg hg'
  refine ⟨add_nonneg hg hg', ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hg).trans h1.1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hg').trans h2.1)
  · rw [mul_add]
    exact add_le_add (h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg))
      (h2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg'))

/-- Orders of nonnegative functions pass to minima. -/
theorem IsTheta.min_of_nonneg (h : f =Θ[l] g) (h' : f' =Θ[l] g') (hf : ∀ᶠ x in l, 0 ≤ f x)
    (hg : ∀ᶠ x in l, 0 ≤ g x) (hf' : ∀ᶠ x in l, 0 ≤ f' x) (hg' : ∀ᶠ x in l, 0 ≤ g' x) :
    (fun x => min (f x) (f' x)) =Θ[l] fun x => min (g x) (g' x) := by
  obtain ⟨c, C, hc, hC, h1⟩ := h.exists_eventually_le_mul hf hg
  obtain ⟨c', C', hc', -, h2⟩ := h'.exists_eventually_le_mul hf' hg'
  have hm : 0 < min c c' := lt_min hc hc'
  have hM : 0 ≤ max C C' := le_max_of_le_left hC.le
  refine isTheta_of_eventually_le_mul (c := min c c') (C := max C C') hm ?_
  filter_upwards [h1, h2, hg, hg'] with x h1 h2 hg hg'
  refine ⟨le_min hg hg', ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hm.le]
    exact min_le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hg).trans h1.1)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hg').trans h2.1)
  · rw [mul_min_of_nonneg _ _ hM]
    exact min_le_min (h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg))
      (h2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg'))

/-- Of two real powers, the one with the smaller exponent is of smaller order at infinity. -/
theorem isLittleO_rpow_rpow_atTop {a b : ℝ} (h : a < b) :
    (fun x : ℝ => x ^ a) =o[atTop] fun x => x ^ b := by
  refine isLittleO_of_tendsto' ?_ ((tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx h0
    exact absurd h0 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_sub, rpow_sub hx]

variable {u v : ℕ → ℝ} {a b : ℝ}

/-- A sum of two powers of `n` has the order of the larger one. -/
theorem isTheta_natCast_rpow_add (a b : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ a + (n : ℝ) ^ b) =Θ[atTop] fun n => (n : ℝ) ^ max a b := by
  refine isTheta_of_eventually_le_mul (c := 1) (C := 2) one_pos ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := rpow_le_rpow_of_exponent_le h1 (le_max_left a b)
  have hb := rpow_le_rpow_of_exponent_le h1 (le_max_right a b)
  have h0a := rpow_nonneg n.cast_nonneg a
  have h0b := rpow_nonneg n.cast_nonneg b
  refine ⟨rpow_nonneg n.cast_nonneg _, ?_, by linarith⟩
  rcases max_cases a b with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- A real power of a sequence of order `n ^ a` has order `n ^ (a * b)`. -/
theorem IsTheta.natCast_rpow (h : u =Θ[atTop] fun n : ℕ => (n : ℝ) ^ a)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) (b : ℝ) :
    (fun n => u n ^ b) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (a * b) := by
  have hg : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ (n : ℝ) ^ a :=
    .of_forall fun n => rpow_nonneg n.cast_nonneg _
  refine (h.rpow (r := b) hu hg).trans_eventuallyEq ?_
  exact .of_forall fun n => (rpow_mul n.cast_nonneg a b).symm

/-- Orders which are powers of `n` multiply by adding the exponents. -/
theorem IsTheta.natCast_rpow_mul (h : u =Θ[atTop] fun n : ℕ => (n : ℝ) ^ a)
    (h' : v =Θ[atTop] fun n : ℕ => (n : ℝ) ^ b) :
    (fun n => u n * v n) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (a + b) := by
  refine (h.mul h').trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rpow_add (by exact_mod_cast hn) a b).symm

end Asymptotics
