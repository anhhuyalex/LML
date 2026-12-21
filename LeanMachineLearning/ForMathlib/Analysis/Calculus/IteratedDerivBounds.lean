/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Lipschitz bounds from bounded iterated derivatives

The differentiability assumptions express existence of the derivatives, separately from bounds
on Lean's total `iteratedDeriv`. Continuity of the highest derivative is not required.
For `n = 3` these are the regularity assumptions in Talagrand's perceptron hypothesis (2.7).

Compactly supported `C^j` functions have bounded `j`-th derivatives
(`HasCompactSupport.exists_norm_iteratedDeriv_le`), and subtracting a constant changes only the
derivative of order zero (`iterate_deriv_sub_const`, `abs_iterate_deriv_sub_const_le_add`).
-/

@[expose] public section

/-- A function which agrees near `x` with a function of `a * y` is twice differentiable at `x`
if the latter function is twice differentiable at `a * x`. -/
theorem differentiableAt_and_differentiableAt_deriv_of_eventuallyEq_comp_mul_left
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : 𝕜 → F} {a x : 𝕜} (h : f =ᶠ[nhds x] fun y => g (a * y))
    (hg : DifferentiableAt 𝕜 g (a * x)) (hg' : DifferentiableAt 𝕜 (deriv g) (a * x)) :
    DifferentiableAt 𝕜 f x ∧ DifferentiableAt 𝕜 (deriv f) x := by
  have hm : DifferentiableAt 𝕜 (fun y => a * y) x := differentiableAt_id.const_mul a
  have hd : deriv f =ᶠ[nhds x] fun y => a • deriv g (a * y) :=
    h.deriv.trans (.of_eq (funext fun y => deriv_comp_mul_left a g y))
  exact ⟨(hg.comp x hm).congr_of_eventuallyEq h,
    ((hg'.comp x hm).const_smul a).congr_of_eventuallyEq hd⟩

/-- Iterated derivatives under a scalar change of the argument, including zero scaling.
The identity for total derivatives requires no differentiability hypothesis. -/
theorem iteratedDeriv_comp_mul_left {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ) (c : 𝕜) (f : 𝕜 → F) :
    iteratedDeriv n (fun y => f (c * y)) = fun y => c ^ n • iteratedDeriv n f (c * y) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_smul]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_fun_const_smul_field, deriv_comp_mul_left, smul_smul, pow_succ, iteratedDeriv_succ]

/-- If derivatives through order `n` exist and have norm at most `D`, then `D` is nonnegative
and every derivative of order less than `n` is `D`-Lipschitz. Here `u : 𝕜 → F` with `𝕜` an
`RCLike` field and `F` a normed space over it. The order-zero bound is included; the statement
also covers `n = 0`, when there is no differentiability assumption. -/
theorem lipschitzWith_iteratedDeriv_of_forall_norm_le {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : 𝕜 → F} {n : ℕ} {D : ℝ}
    (hd : ∀ j < n, Differentiable 𝕜 (iteratedDeriv j u))
    (hb : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j u x‖ ≤ D) :
    0 ≤ D ∧ ∀ j < n, LipschitzWith D.toNNReal (iteratedDeriv j u) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 0 (Nat.zero_le n) 0)
  refine ⟨hD, fun j hj => lipschitzWith_of_nnNorm_deriv_le (hd j hj) fun x => ?_⟩
  change ‖deriv (iteratedDeriv j u) x‖ ≤ (D.toNNReal : ℝ)
  rw [Real.coe_toNNReal D hD, ← iteratedDeriv_succ]
  exact hb (j + 1) (by omega) x

/-- If derivatives through order `n` exist and have modulus at most `D`, then `D` is nonnegative
and every derivative of order less than `n` is `D`-Lipschitz. The order-zero bound is included;
the statement also covers `n = 0`, when there is no differentiability assumption. Real case of
`lipschitzWith_iteratedDeriv_of_forall_norm_le`. -/
theorem lipschitzWith_iteratedDeriv_of_forall_abs_le {u : ℝ → ℝ} {n : ℕ} {D : ℝ}
    (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (hb : ∀ j ≤ n, ∀ x, |iteratedDeriv j u x| ≤ D) :
    0 ≤ D ∧ ∀ j < n, LipschitzWith D.toNNReal (iteratedDeriv j u) :=
  lipschitzWith_iteratedDeriv_of_forall_norm_le hd hb

/-- Select a function or the constant one using a predicate on a separate index. -/
theorem differentiable_and_abs_deriv_le_ite_one {R : Type*} {p : R → Prop} [DecidablePred p]
    {g : ℝ → ℝ} {B₀ B₁ B₂ : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hb₀ : ∀ x, |g x| ≤ B₀) (hb₁ : ∀ x, |deriv g x| ≤ B₁)
    (hb₂ : ∀ x, |deriv (deriv g) x| ≤ B₂)
    (h₀ : 1 ≤ B₀) :
    let ψ (r : R) := fun x => if p r then g x else 1
    (∀ r, Differentiable ℝ (ψ r)) ∧ (∀ r, Differentiable ℝ (deriv (ψ r))) ∧
      (∀ r x, |ψ r x| ≤ B₀) ∧ (∀ r x, |deriv (ψ r) x| ≤ B₁) ∧
      (∀ r x, |deriv (deriv (ψ r)) x| ≤ B₂) := by
  dsimp only
  simp only [← forall_and]
  intro r
  by_cases hp : p r
  · simp only [hp, ite_true]
    exact ⟨hg, hg', fun x => ⟨hb₀ x, hb₁ x, hb₂ x⟩⟩
  · simp [hp, h₀, (abs_nonneg _).trans (hb₁ 0), (abs_nonneg _).trans (hb₂ 0)]

/-- If the derivative of `f` has compact support, every derivative of `f` of positive order
that is continuous is bounded. -/
theorem exists_norm_iteratedDeriv_le_of_hasCompactSupport_deriv {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {j : ℕ}
    (hf : ContDiff 𝕜 j f) (hs : HasCompactSupport (deriv f)) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ x, ‖iteratedDeriv j f x‖ ≤ C := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hcs : ∀ n, HasCompactSupport (iteratedDeriv n (deriv f)) := fun n => by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  exact (iteratedDeriv_succ' (n := k) (f := f) ▸ hcs k).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv (k + 1) le_rfl)

/-- A compactly supported function that is `C^j` has a bounded `j`-th derivative. -/
theorem HasCompactSupport.exists_norm_iteratedDeriv_le {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {j : ℕ}
    (hc : HasCompactSupport f) (hf : ContDiff 𝕜 j f) :
    ∃ C : ℝ, ∀ x, ‖iteratedDeriv j f x‖ ≤ C := by
  have hcs : ∀ n, HasCompactSupport (iteratedDeriv n f) := fun n => by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  exact (hcs j).exists_bound_of_continuous (hf.continuous_iteratedDeriv j le_rfl)

/-- Subtracting a constant does not change the derivatives of positive order. -/
theorem iterate_deriv_sub_const {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {j : ℕ} (hj : 0 < j) (V : 𝕜 → F) (c : F) :
    deriv^[j] (fun y => V y - c) = deriv^[j] V := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have hd : deriv (fun y => V y - c) = deriv V := funext fun y => deriv_sub_const c
  rw [zero_add, Function.iterate_succ]
  simp only [Function.comp_apply, hd]

/-- `|(V - c)^{(j)}| ≤ |V^{(j)}| + |c|` for every order `j`. -/
theorem abs_iterate_deriv_sub_const_le_add (V : ℝ → ℝ) (c : ℝ) (j : ℕ) (x : ℝ) :
    |deriv^[j] (fun y => V y - c) x| ≤ |deriv^[j] V x| + |c| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact abs_sub _ _
  · rw [iterate_deriv_sub_const hj]
    exact le_add_of_nonneg_right (abs_nonneg c)
