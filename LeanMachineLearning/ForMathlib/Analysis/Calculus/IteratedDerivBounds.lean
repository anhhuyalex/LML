/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Order.FiniteCommonBound
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Lipschitz bounds from bounded iterated derivatives

The differentiability assumptions express existence of the derivatives, separately from bounds
on Lean's total `iteratedDeriv`. Continuity of the highest derivative is not required.
For `n = 3` these are the regularity assumptions in Talagrand's perceptron hypothesis (2.7).

Compactly supported `C^j` functions have bounded `j`-th derivatives
(`HasCompactSupport.exists_norm_iteratedDeriv_le`), and subtracting a constant changes only the
derivative of order zero (`iterate_deriv_sub_const`, `abs_iterate_deriv_sub_const_le_add`).

For functions that vanish outside a ball of radius `R`, a bound for the `n`-th derivative bounds all
derivatives of lower order, with a constant that depends only on `R` and on the orders
(`norm_iteratedDeriv_le_of_forall_lt_norm`). So a common `R` and a common bound for the `n`-th
derivatives are enough for uniform estimates in a family of functions. A finite family of `C^n`
functions with compact support has them
(`HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le`).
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

/-- A weighted bound on the `n`-th derivative of `g` at `a * x` gives a bound on the `n`-th
derivative at `x` of a function which agrees near `x` with `y ↦ g (a * y)`: the derivative is
multiplied by `a ^ n`. -/
theorem mul_norm_iteratedDeriv_le_of_eventuallyEq_comp_mul_left
    {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : 𝕜 → F} {a x : 𝕜} {n : ℕ} {w T : ℝ} (hg : w * ‖iteratedDeriv n g (a * x)‖ ≤ T)
    (h : f =ᶠ[nhds x] fun y => g (a * y)) :
    w * ‖iteratedDeriv n f x‖ ≤ ‖a‖ ^ n * T := by
  have e : ‖iteratedDeriv n f x‖ = ‖a‖ ^ n * ‖iteratedDeriv n g (a * x)‖ := by
    rw [h.iteratedDeriv_eq n, TauCeti.iteratedDeriv_comp_mul_left, norm_smul, norm_pow]
  rw [e, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- A function `f` which agrees on `[0, A]` with `y ↦ g (A⁻¹ y)` has a right derivative at zero that
is the limit of its derivatives, if `g` has these properties. -/
theorem hasDerivWithinAt_zero_and_tendsto_deriv_of_eq_comp_mul_left {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {A : ℝ} {d d₀ : F} (hA : 0 < A)
    (h : ∀ y ∈ Set.Icc 0 A, f y = g (A⁻¹ * y)) (hd : A • d₀ = d)
    (hg : HasDerivWithinAt g d (Set.Ici 0) 0)
    (hg' : Filter.Tendsto (deriv g) (nhdsWithin 0 (Set.Ioi 0)) (nhds d)) :
    HasDerivWithinAt f d₀ (Set.Ici 0) 0 ∧
      Filter.Tendsto (deriv f) (nhdsWithin 0 (Set.Ioi 0)) (nhds d₀) := by
  have hd₀ : A⁻¹ • d = d₀ := by rw [← hd, inv_smul_smul₀ hA.ne']
  have hm : HasDerivAt (fun y => A⁻¹ * y) A⁻¹ 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul A⁻¹
  constructor
  · have hr := hg.scomp_of_eq 0 (hm.hasDerivWithinAt (s := Set.Ici 0))
      (fun y hy => mul_nonneg (inv_nonneg.2 hA.le) hy) (mul_zero _).symm
    refine hd₀ ▸ hr.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
    filter_upwards [Ico_mem_nhdsGE hA] with y hy using h y ⟨hy.1, hy.2.le⟩
  · have hl : Filter.Tendsto (fun y => A⁻¹ * y) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      simpa only [mul_zero] using
        (continuous_const_mul A⁻¹).continuousWithinAt.tendsto_nhdsWithin (s := Set.Ioi (0 : ℝ))
          (t := Set.Ioi 0) (x := 0) fun y hy => mul_pos (inv_pos.2 hA) hy
    rw [← hd₀]
    refine ((hg'.comp hl).const_smul A⁻¹).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hA] with y hy
    have he : f =ᶠ[nhds y] fun x => g (A⁻¹ * x) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx using h x ⟨hx.1.le, hx.2.le⟩
    rw [he.deriv_eq]
    exact (deriv_comp_mul_left A⁻¹ g y).symm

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

/-- Four bounded iterated derivatives, written with `deriv`: the function and its first three
derivatives are differentiable, and the first four derivatives are bounded by `D`. -/
theorem differentiable_and_norm_deriv_le_of_iteratedDeriv_four {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : 𝕜 → F} {D : ℝ}
    (hd : ∀ k < 4, Differentiable 𝕜 (iteratedDeriv k u))
    (hb : ∀ k, 1 ≤ k → k ≤ 4 → ∀ x, ‖iteratedDeriv k u x‖ ≤ D) :
    (Differentiable 𝕜 u ∧ Differentiable 𝕜 (deriv u) ∧ Differentiable 𝕜 (deriv (deriv u)) ∧
      Differentiable 𝕜 (deriv (deriv (deriv u)))) ∧
    (∀ x, ‖deriv u x‖ ≤ D) ∧ (∀ x, ‖deriv (deriv u) x‖ ≤ D) ∧
      (∀ x, ‖deriv (deriv (deriv u)) x‖ ≤ D) ∧
        ∀ x, ‖deriv (deriv (deriv (deriv u))) x‖ ≤ D := by
  have h0 := hd 0 (by omega)
  have h1 := hd 1 (by omega)
  have h2 := hd 2 (by omega)
  have h3 := hd 3 (by omega)
  have b1 := hb 1 le_rfl (by omega)
  have b2 := hb 2 (by omega) (by omega)
  have b3 := hb 3 (by omega) (by omega)
  have b4 := hb 4 (by omega) le_rfl
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h0 h1 h2 h3 b1 b2 b3 b4
  exact ⟨⟨h0, h1, h2, h3⟩, b1, b2, b3, b4⟩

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

section Vanishing

variable {𝕜 F Θ : Type*} [NormedAddCommGroup F]

/-- The derivatives of a function vanish outside a closed ball if the function does. -/
theorem iteratedDeriv_eq_zero_of_forall_lt_norm [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (j : ℕ) {x : 𝕜} (hx : R < ‖x‖) :
    iteratedDeriv j f x = 0 := by
  have h : f =ᶠ[nhds x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono hR
  rw [h.iteratedDeriv_eq j, iteratedDeriv_const, ite_self]

/-- If `f` vanishes outside the closed ball of radius `R` and its derivative is at most `D`, then
`x f' x` is at most `|R| D`. -/
theorem norm_smul_deriv_le_of_forall_lt_norm [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {R D : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (hD : ∀ x, ‖deriv f x‖ ≤ D) (x : 𝕜) :
    ‖x • deriv f x‖ ≤ |R| * D := by
  rw [norm_smul]
  by_cases hx : R < ‖x‖
  · have h := iteratedDeriv_eq_zero_of_forall_lt_norm hR 1 hx
    rw [iteratedDeriv_one] at h
    rw [h, norm_zero, mul_zero]
    exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hD x))
  · exact mul_le_mul ((not_lt.1 hx).trans (le_abs_self R)) (hD x) (norm_nonneg _) (abs_nonneg _)

/-- A differentiable function that vanishes outside the closed ball of radius `R` and has a
derivative bounded by `D` is bounded by `D * (2 * |R| + 1)`. -/
theorem norm_le_mul_of_forall_lt_norm_of_norm_deriv_le [RCLike 𝕜] [NormedSpace 𝕜 F] {g : 𝕜 → F}
    {R D : ℝ} (hg : Differentiable 𝕜 g) (hR : ∀ x, R < ‖x‖ → g x = 0) (hD : ∀ x, ‖deriv g x‖ ≤ D)
    (x : 𝕜) : ‖g x‖ ≤ D * (2 * |R| + 1) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  by_cases hx : R < ‖x‖
  · rw [hR x hx, norm_zero]; positivity
  have hy : ‖((|R| + 1 : ℝ) : 𝕜)‖ = |R| + 1 := RCLike.norm_of_nonneg (by positivity)
  have h0 := hR ((|R| + 1 : ℝ) : 𝕜) (by rw [hy]; linarith [le_abs_self R])
  have h := norm_sub_le_mul_norm_sub_of_norm_deriv_le hg hD x ((|R| + 1 : ℝ) : 𝕜)
  rw [h0, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hD0)
  rw [hy]
  linarith [le_abs_self R, not_lt.1 hx]

/-- For a function of class `C ^ n` that vanishes outside the closed ball of radius `R`, a bound
for the `n`-th derivative gives a bound for every derivative of lower order. The bound depends only
on `R`, on the orders and on the bound for the `n`-th derivative. -/
theorem norm_iteratedDeriv_le_of_forall_lt_norm [RCLike 𝕜] [NormedSpace 𝕜 F] {f : 𝕜 → F}
    {R D : ℝ} {n : ℕ} (hf : ContDiff 𝕜 n f) (hR : ∀ x, R < ‖x‖ → f x = 0)
    (hD : ∀ x, ‖iteratedDeriv n f x‖ ≤ D) {j : ℕ} (hj : j ≤ n) (x : 𝕜) :
    ‖iteratedDeriv j f x‖ ≤ D * (2 * |R| + 1) ^ (n - j) := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simpa using hD x
  | of_succ k hk ih =>
    have h := norm_le_mul_of_forall_lt_norm_of_norm_deriv_le
      (hf.differentiable_iteratedDeriv k (mod_cast hk))
      (fun x hx => iteratedDeriv_eq_zero_of_forall_lt_norm hR k hx)
      (fun x => by rw [← iteratedDeriv_succ]; exact ih x) x
    rwa [mul_assoc, ← pow_succ, show n - (k + 1) + 1 = n - k by omega] at h

/-- Finitely many functions of class `C ^ n` with compact support vanish outside a common ball, and
their `n`-th derivatives have a common bound. -/
theorem HasCompactSupport.exists_forall_lt_norm_and_norm_iteratedDeriv_le [Finite Θ]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] {f : Θ → 𝕜 → F} {n : ℕ}
    (hfc : ∀ θ, HasCompactSupport (f θ)) (hf : ∀ θ, ContDiff 𝕜 n (f θ)) :
    ∃ R D : ℝ, (∀ θ x, R < ‖x‖ → f θ x = 0) ∧ ∀ θ x, ‖iteratedDeriv n (f θ) x‖ ≤ D := by
  obtain ⟨R, -, hR⟩ := Finite.exists_ge_forall_of_monotone (c := (0 : ℝ))
    (Q := fun θ R => ∀ x, R < ‖x‖ → f θ x = 0) (fun θ R R' h hR x hx => hR x (h.trans_lt hx))
      fun θ => by
        obtain ⟨R, hR⟩ := (hfc θ).isCompact.isBounded.subset_closedBall (0 : 𝕜)
        exact ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
          hx.not_ge (mem_closedBall_zero_iff.1 (hR h))⟩
  obtain ⟨D, hD⟩ := Finite.exists_forall_forall_le fun θ =>
    (hfc θ).exists_norm_iteratedDeriv_le (hf θ)
  exact ⟨R, D, hR, hD⟩

end Vanishing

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
