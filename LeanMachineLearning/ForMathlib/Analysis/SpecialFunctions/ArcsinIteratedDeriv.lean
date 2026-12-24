/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The derivatives of the arcsine are positive on `(0, 1)`

## Main results

* `Real.iteratedDeriv_arcsin_pos`: every derivative of `arcsin` is positive on `(0, 1)`.
* `Real.iteratedDeriv_mul_arcsin_pos`: the same for `x ↦ x * arcsin x`.
-/

public section

open Set

namespace Real

/-- The sums of the functions `c x ^ a (1 - x ^ 2) ^ (-(b + 1) / 2)`, `c > 0`, have a derivative of
the same form on `(0, 1)`. -/
private lemma exists_hasDerivAt_of_mem_closure {F : ℝ → ℝ}
    (hF : F ∈ AddSubsemigroup.closure
      {F : ℝ → ℝ | ∃ (a b : ℕ) (c : ℝ), 0 < c ∧
        F = fun x => c * x ^ a * (√(1 - x ^ 2))⁻¹ ^ (b + 1)}) :
    ∃ F' ∈ AddSubsemigroup.closure
      {F : ℝ → ℝ | ∃ (a b : ℕ) (c : ℝ), 0 < c ∧
        F = fun x => c * x ^ a * (√(1 - x ^ 2))⁻¹ ^ (b + 1)},
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := by
  induction hF using AddSubsemigroup.closure_induction with
  | mem F h =>
    obtain ⟨a, b, c, hc, rfl⟩ := h
    have hs {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun x => (√(1 - x ^ 2))⁻¹) (x * (√(1 - x ^ 2))⁻¹ ^ 3) x := by
      have h0 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      refine ((((hasDerivAt_pow 2 x).const_sub 1).sqrt h0.ne').inv
        (sqrt_pos.2 h0).ne').congr_deriv ?_
      have := (sqrt_pos.2 h0).ne'
      field_simp
      simp
    have hd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) := (((hasDerivAt_pow a x).const_mul c).mul
      ((hs hx).pow (b + 1)))
    have hmem2 : (fun x : ℝ => c * (b + 1) * x ^ (a + 1) * (√(1 - x ^ 2))⁻¹ ^ (b + 2 + 1)) ∈
        AddSubsemigroup.closure {F : ℝ → ℝ | ∃ (a b : ℕ) (c : ℝ), 0 < c ∧
          F = fun x => c * x ^ a * (√(1 - x ^ 2))⁻¹ ^ (b + 1)} :=
      AddSubsemigroup.subset_closure ⟨a + 1, b + 2, c * (b + 1), by positivity, rfl⟩
    rcases a with _ | a
    · refine ⟨_, hmem2, fun x hx => (hd hx).congr_deriv ?_⟩
      simp
      ring
    · refine ⟨_, add_mem (AddSubsemigroup.subset_closure
        ⟨a, b, c * (a + 1), by positivity, rfl⟩) hmem2, fun x hx => (hd hx).congr_deriv ?_⟩
      simp
      ring
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', h1⟩ := hF
    obtain ⟨G', hG', h2⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', fun x hx => (h1 x hx).add (h2 x hx)⟩

private lemma iteratedDeriv_pos_of_mem_closure (n : ℕ) {F : ℝ → ℝ}
    (hF : F ∈ AddSubsemigroup.closure
      {F : ℝ → ℝ | ∃ (a b : ℕ) (c : ℝ), 0 < c ∧
        F = fun x => c * x ^ a * (√(1 - x ^ 2))⁻¹ ^ (b + 1)})
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < iteratedDeriv n F x := by
  induction n generalizing F with
  | zero =>
    rw [iteratedDeriv_zero]
    induction hF using AddSubsemigroup.closure_induction with
    | mem F h =>
      obtain ⟨a, b, c, hc, rfl⟩ := h
      have h0 : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith [hx.1, hx.2])
      have := hx.1
      positivity
    | add F G _ _ hF hG => exact add_pos hF hG
  | succ n ih =>
    obtain ⟨F', hF', h⟩ := exists_hasDerivAt_of_mem_closure hF
    have he : deriv F =ᶠ[nhds x] F' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (h y hy).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq]
    exact ih hF'

/-- Every derivative of the arcsine, including the zeroth, is positive on `(0, 1)`. -/
theorem iteratedDeriv_arcsin_pos (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv n arcsin x := by
  rcases n with _ | n
  · rw [iteratedDeriv_zero]
    exact arcsin_pos.2 hx.1
  · rw [iteratedDeriv_succ', deriv_arcsin]
    exact iteratedDeriv_pos_of_mem_closure n
      (AddSubsemigroup.subset_closure ⟨0, 0, 1, one_pos, by simp⟩) hx

/-- Every derivative of `x ↦ x * arcsin x`, including the zeroth, is positive on `(0, 1)`. -/
theorem iteratedDeriv_mul_arcsin_pos (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv n (fun x => x * arcsin x) x := by
  rw [iteratedDeriv_fun_mul (f := fun x => x) contDiffAt_id
    (contDiffAt_arcsin (by linarith [hx.1]) hx.2.ne)]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨0, by simp, ?_⟩
  · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (iteratedDeriv_arcsin_pos _ hx).le
    rw [iteratedDeriv_fun_id]
    split_ifs <;> linarith [hx.1]
  · simpa using mul_pos hx.1 (iteratedDeriv_arcsin_pos n hx)

end Real

end
