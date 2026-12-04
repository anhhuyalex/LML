/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The log of a sum of exponentials of squared norms of affine maps

For a finite family of affine maps `M s : V →ᵃ[ℝ] E` between real normed spaces and `γ ≥ 0`, the
function `X ↦ log ∑ s, exp (γ ‖M s X‖²)` (the restricted pressure of the Hopfield model) has

* convex sublevel sets (`convex_setOf_log_sum_exp_norm_sq_le`), and
* Lipschitz dependence on the vectors `M s X` on the set where they are bounded by `R`
  (`abs_log_sum_exp_norm_sq_sub_le`): the constant is `2 γ R δ` when the vectors move by `δ`.

* `norm_add_smul_sq_le`: convexity of the squared norm along a segment, in any real normed space.
-/

@[expose] public section

open Finset

variable {V E α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Convexity of the squared norm along a segment, in any real normed space. -/
theorem norm_add_smul_sq_le (a b : E) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ‖l • a + (1 - l) • b‖ ^ 2 ≤ l * ‖a‖ ^ 2 + (1 - l) * ‖b‖ ^ 2 := by
  simpa using ((convexOn_univ_norm (E := E)).pow (fun _ _ => norm_nonneg _) 2).2
    (Set.mem_univ a) (Set.mem_univ b) h0 (sub_nonneg.2 h1) (by ring)

/-- `exp (γ ‖·‖²)` is convex along segments. -/
theorem exp_mul_norm_sq_add_smul_le (a b : E) {γ l : ℝ} (hγ : 0 ≤ γ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Real.exp (γ * ‖l • a + (1 - l) • b‖ ^ 2) ≤
      l * Real.exp (γ * ‖a‖ ^ 2) + (1 - l) * Real.exp (γ * ‖b‖ ^ 2) := by
  calc Real.exp (γ * ‖l • a + (1 - l) • b‖ ^ 2)
      ≤ Real.exp (l * (γ * ‖a‖ ^ 2) + (1 - l) * (γ * ‖b‖ ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (norm_add_smul_sq_le a b h0 h1) hγ
        linarith
    _ ≤ l * Real.exp (γ * ‖a‖ ^ 2) + (1 - l) * Real.exp (γ * ‖b‖ ^ 2) := by
        simpa using convexOn_exp.2 (Set.mem_univ (γ * ‖a‖ ^ 2)) (Set.mem_univ (γ * ‖b‖ ^ 2)) h0
          (sub_nonneg.2 h1) (by ring)

/-- **Convex sublevel sets of the restricted pressure.** For affine maps `M s` and `γ ≥ 0`, each
sublevel set of `X ↦ log ∑ s, exp (γ ‖M s X‖²)` is convex. -/
theorem convex_setOf_log_sum_exp_norm_sq_le [Fintype α] [Nonempty α] (M : α → V →ᵃ[ℝ] E)
    {γ : ℝ} (hγ : 0 ≤ γ) (a : ℝ) :
    Convex ℝ {X : V | Real.log (∑ s, Real.exp (γ * ‖M s X‖ ^ 2)) ≤ a} := by
  have hpos : ∀ X : V, 0 < ∑ s, Real.exp (γ * ‖M s X‖ ^ 2) := fun X =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hset : {X : V | Real.log (∑ s, Real.exp (γ * ‖M s X‖ ^ 2)) ≤ a} =
      {X : V | ∑ s, Real.exp (γ * ‖M s X‖ ^ 2) ≤ Real.exp a} := by
    ext X
    exact Real.log_le_iff_le_exp (hpos X)
  rw [hset]
  intro X hX Y hY p q hp hq hpq
  have hq' : q = 1 - p := by linarith
  subst hq'
  simp only [Set.mem_ofPred_eq] at hX hY ⊢
  calc ∑ s, Real.exp (γ * ‖M s (p • X + (1 - p) • Y)‖ ^ 2)
      ≤ ∑ s, (p * Real.exp (γ * ‖M s X‖ ^ 2) + (1 - p) * Real.exp (γ * ‖M s Y‖ ^ 2)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 : M s (p • X + (1 - p) • Y) = p • M s X + (1 - p) • M s Y := by
          have e : p • X + (1 - p) • Y = AffineMap.lineMap Y X p := by
            rw [AffineMap.lineMap_apply_module, add_comm]
          rw [e, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, add_comm]
        rw [h1]
        exact exp_mul_norm_sq_add_smul_le _ _ hγ hp (by linarith)
    _ = p * ∑ s, Real.exp (γ * ‖M s X‖ ^ 2) + (1 - p) * ∑ s, Real.exp (γ * ‖M s Y‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ p * Real.exp a + (1 - p) * Real.exp a := by gcongr
    _ = Real.exp a := by ring

omit [NormedSpace ℝ E] in
/-- **The restricted pressure is Lipschitz where the vectors are bounded.** If the vectors
`x s, y s` have norm at most `R` and `‖x s - y s‖ ≤ δ`, then
`|log ∑ s, exp (γ ‖x s‖²) - log ∑ s, exp (γ ‖y s‖²)| ≤ 2 γ R δ`. -/
theorem abs_log_sum_exp_norm_sq_sub_le [Fintype α] [Nonempty α] (x y : α → E) {γ R δ : ℝ}
    (hγ : 0 ≤ γ) (hx : ∀ s, ‖x s‖ ≤ R) (hy : ∀ s, ‖y s‖ ≤ R) (hxy : ∀ s, ‖x s - y s‖ ≤ δ) :
    |Real.log (∑ s, Real.exp (γ * ‖x s‖ ^ 2)) - Real.log (∑ s, Real.exp (γ * ‖y s‖ ^ 2))| ≤
      2 * γ * R * δ := by
  have := abs_log_sum_exp_sub_le_of_forall (fun _ => (0 : ℝ)) (fun s => γ * ‖x s‖ ^ 2)
    (fun s => γ * ‖y s‖ ^ 2) (M := 2 * γ * R * δ) fun s => by
      have h1 : |‖x s‖ - ‖y s‖| ≤ δ := (abs_norm_sub_norm_le _ _).trans (hxy s)
      have h2 : ‖x s‖ + ‖y s‖ ≤ 2 * R := by linarith [hx s, hy s]
      have h3 : 0 ≤ ‖x s‖ + ‖y s‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
      calc |γ * ‖x s‖ ^ 2 - γ * ‖y s‖ ^ 2|
          = γ * (|‖x s‖ - ‖y s‖| * (‖x s‖ + ‖y s‖)) := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hγ, sq_sub_sq, abs_mul,
              abs_of_nonneg h3]
            ring
        _ ≤ γ * (δ * (2 * R)) := by gcongr
        _ = 2 * γ * R * δ := by ring
  simpa using this
