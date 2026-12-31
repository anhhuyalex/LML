/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultivariateTaylor
import Mathlib.LinearAlgebra.Lagrange

/-!
# Growth of functions with a bounded derivative of order `m`

A function of a real variable with a bounded derivative of order `m` grows at most like `|y| ^ m`.
The constant is controlled by the bound of the derivative and by the values of the function at the
`m` nodes `0, …, m - 1`, through Lagrange interpolation. Because only the values at finitely many
points enter, the bound can be iterated over the coordinates of a function of several variables:
if each pure partial derivative of order `m` is bounded, the function is at most a multiple of
`∏ᵢ (1 + |x i|) ^ m`. Nothing is assumed about the mixed derivatives, or about the derivatives of
lower order.

## Main results

* `Polynomial.abs_eval_le_sum_abs_coeff_mul`: a polynomial of degree at most `m` is at most a
  multiple of `(1 + |y|) ^ m`.
* `exists_forall_norm_le_mul_one_add_abs_pow`: the bound for functions of one variable.
* `exists_forall_norm_le_mul_prod_one_add_abs_pow`: the bound for functions of several variables.
-/

public section

open Finset Function
open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real polynomial of degree at most `m` is at most a multiple of `(1 + |y|) ^ m`. -/
theorem Polynomial.abs_eval_le_sum_abs_coeff_mul {q : Polynomial ℝ} {m : ℕ}
    (hq : q.natDegree ≤ m) (y : ℝ) :
    |q.eval y| ≤ (∑ j ∈ range (m + 1), |q.coeff j|) * (1 + |y|) ^ m := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_pow]
  gcongr
  calc |y| ^ j ≤ (1 + |y|) ^ j := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg y]) (mem_range_succ_iff.1 hj)

/-- A polynomial of degree less than `m` with coefficients in a real vector space, as the
combination of its values at the nodes `0, …, m - 1` with the Lagrange basis polynomials. -/
private lemma sum_pow_smul_eq_sum_basis_smul {m : ℕ} (c : ℕ → E) (y : ℝ) :
    ∑ j ∈ range m, y ^ j • c j = ∑ a ∈ range m,
      (Lagrange.basis (range m) (fun a : ℕ => (a : ℝ)) a).eval y •
        ∑ j ∈ range m, (a : ℝ) ^ j • c j := by
  have hinj : Set.InjOn (fun a : ℕ => (a : ℝ)) (range m) := Nat.cast_injective.injOn
  have key : ∀ j ∈ range m, y ^ j = ∑ a ∈ range m,
      (Lagrange.basis (range m) (fun a : ℕ => (a : ℝ)) a).eval y * (a : ℝ) ^ j := fun j hj => by
    have h := Lagrange.eq_interpolate (f := (Polynomial.X : Polynomial ℝ) ^ j) hinj
      (by simpa using hj)
    have := congrArg (Polynomial.eval y) h
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm] using this
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => by rw [← sum_smul, ← key j hj]

/-- **Growth of a function with a bounded derivative of order `m`.** There is a constant which
depends only on `m`, such that every function `g` on `ℝ` with `‖g⁽ᵐ⁾‖ ≤ L` is at most this constant
times `(L + ∑_{a < m} ‖g a‖) (1 + |y|) ^ m`. -/
theorem exists_forall_norm_le_mul_one_add_abs_pow (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {L : ℝ}, ContDiff ℝ m g →
      (∀ y, ‖iteratedDeriv m g y‖ ≤ L) → ∀ y,
        ‖g y‖ ≤ c * (L + ∑ a ∈ range m, ‖g a‖) * (1 + |y|) ^ m := by
  let ℓ : ℕ → Polynomial ℝ := Lagrange.basis (range m) (fun a : ℕ => (a : ℝ))
  let b : ℝ := ∑ a ∈ range m, ∑ j ∈ range (m + 1), |(ℓ a).coeff j|
  have hb : 0 ≤ b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + b * (1 + (m : ℝ) ^ m), by positivity, fun {E _ _ g L} hg hL y => ?_⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let P : ℝ → E := fun y => ∑ j ∈ range m, y ^ j • ((j ! : ℝ)⁻¹ • iteratedDeriv j g 0)
  have hgP : ∀ y, ‖g y - P y‖ ≤ L * |y| ^ m := fun y => by
    have h := hg.norm_sub_sum_iteratedFDeriv_le (M := L) 0 y fun t _ => by
      simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hL _
    refine (le_trans (le_of_eq ?_) h).trans ?_
    · simp [P, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_smul, mul_comm]
    · exact mul_le_mul_of_nonneg_right (div_le_self hL0 (by exact_mod_cast m.factorial_pos))
        (by positivity)
  have hℓ : ∀ a ∈ range m, |(ℓ a).eval y| ≤
      (∑ j ∈ range (m + 1), |(ℓ a).coeff j|) * (1 + |y|) ^ m := fun a ha => by
    refine Polynomial.abs_eval_le_sum_abs_coeff_mul ?_ y
    rw [Lagrange.natDegree_basis Nat.cast_injective.injOn ha, card_range]
    exact Nat.sub_le _ _
  have hPa : ∀ a ∈ range m, ‖P a‖ ≤ (1 + (m : ℝ) ^ m) * (L + ∑ a ∈ range m, ‖g a‖) :=
      fun a ha => by
    have h1 : ‖g a‖ ≤ ∑ a ∈ range m, ‖g a‖ :=
      single_le_sum (f := fun a : ℕ => ‖g a‖) (fun _ _ => norm_nonneg _) ha
    have h2 : |(a : ℝ)| ^ m ≤ (m : ℝ) ^ m := by
      rw [Nat.abs_cast]; gcongr; exact (mem_range.1 ha).le
    have h3 := norm_sub_norm_le (P a) (g a)
    rw [norm_sub_rev] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hL0
    have h5 : 0 ≤ (m : ℝ) ^ m * ∑ a ∈ range m, ‖g a‖ := by positivity
    linarith [hgP a]
  have hPy : ‖P y‖ ≤ b * (1 + (m : ℝ) ^ m) * (L + ∑ a ∈ range m, ‖g a‖) * (1 + |y|) ^ m := by
    simp only [P]
    rw [sum_pow_smul_eq_sum_basis_smul]
    refine (norm_sum_le_of_le _ fun a ha => ?_).trans_eq (b := ∑ a ∈ range m,
      ((∑ j ∈ range (m + 1), |(ℓ a).coeff j|) * (1 + |y|) ^ m) *
        ((1 + (m : ℝ) ^ m) * (L + ∑ a ∈ range m, ‖g a‖))) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hℓ a ha) (hPa a ha) (norm_nonneg _) (by positivity)
    · rw [← sum_mul, ← sum_mul]; ring
  have h6 : L * |y| ^ m ≤ (L + ∑ a ∈ range m, ‖g a‖) * (1 + |y|) ^ m := by
    gcongr
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
    · linarith
  have h7 := norm_le_norm_add_norm_sub' (g y) (P y)
  linarith [hgP y]

/-- **Growth of a function whose pure partial derivatives of order `m` are bounded.** Let `f` be a
function on `ℝ ^ ι`. If, for each `k`, the function `f` is `m` times continuously differentiable in
the coordinate `k`, with a derivative of order `m` at most `L k`, then `f` is at most a multiple of
`∏ᵢ (1 + |x i|) ^ m`. -/
theorem exists_forall_norm_le_mul_prod_one_add_abs_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → E} {m : ℕ} {L : ι → ℝ}
    (hf : ∀ k x, ContDiff ℝ m fun y => f (update x k y))
    (hL : ∀ k x y, ‖iteratedDeriv m (fun y => f (update x k y)) y‖ ≤ L k) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + |x i|) ^ m := by
  obtain ⟨c, hc, hcg⟩ := exists_forall_norm_le_mul_one_add_abs_pow m
  let A : Set ℝ := insert 0 ((fun a : ℕ => (a : ℝ)) '' (range m : Set ℕ))
  suffices key : ∀ s : Finset ι, ∃ C, 0 ≤ C ∧ ∀ x : ι → ℝ, (∀ i ∉ s, x i ∈ A) →
      ‖f x‖ ≤ C * ∏ i ∈ s, (1 + |x i|) ^ m by simpa using key univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hA : {x : ι → ℝ | ∀ i, x i ∈ A}.Finite :=
      Set.Finite.pi' fun _ => ((range m).finite_toSet.image _).insert 0
    obtain ⟨C, hC⟩ := (hA.image fun x => ‖f x‖).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    simpa using Or.inl (hC ⟨x, fun i => hx i (notMem_empty i), rfl⟩)
  | insert k s hk ih =>
    obtain ⟨C, hC, hfC⟩ := ih
    have hLk : 0 ≤ L k := (norm_nonneg _).trans (hL k 0 0)
    refine ⟨c * (L k + m * C), by positivity, fun x hx => ?_⟩
    have hp : 1 ≤ ∏ i ∈ s, (1 + |x i|) ^ m := one_le_prod₀ fun i _ =>
      one_le_pow₀ (by linarith [abs_nonneg (x i)])
    have hn : ∀ a ∈ range m, ‖f (update x k a)‖ ≤ C * ∏ i ∈ s, (1 + |x i|) ^ m := fun a ha => by
      refine (hfC (update x k a) fun i hi => ?_).trans_eq ?_
      · by_cases hik : i = k
        · subst hik
          rw [update_self]
          exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (mem_coe.2 ha))
        · simpa [hik] using hx i (by simp [hik, hi])
      · congr 1
        exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi hk)]
    have h := hcg (hf k x) (hL k x) (x k)
    rw [update_eq_self] at h
    rw [prod_insert hk]
    calc _ ≤ _ := h
      _ ≤ c * (L k * ∏ i ∈ s, (1 + |x i|) ^ m + m * (C * ∏ i ∈ s, (1 + |x i|) ^ m)) *
          (1 + |x k|) ^ m := by
        gcongr
        · exact le_mul_of_one_le_right hLk hp
        · simpa using sum_le_card_nsmul _ _ _ hn
      _ = _ := by ring
