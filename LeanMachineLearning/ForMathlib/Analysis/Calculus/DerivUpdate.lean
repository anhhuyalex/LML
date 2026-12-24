/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Matrix.Mul

/-!
# Derivatives along an affine path in one coordinate

For a function `W` of a vector `S : K → ℝ` with a partial derivative `W'` in the coordinate `k`
(stated along the coordinate lines `r ↦ update S k r`), the chain rule along the affine path
`r ↦ update S k (S₀ + c r)` gives the derivative `c · W'`. Smart-path and cavity interpolations
move one field at a time along such paths. `hasDerivAt_comp_of_eq_update` is the form for a
path `F τ = update S₀ k (A + b τ)` given by a pointwise identity; it is how the interpolated
fields of Talagrand's Chapter 5 move along the Gaussian coordinates of the disorder.
`hasDerivAt_comp_mul_update_add` is its case of a field `c j * S j + Θ j`, when `S k` moves.
`hasDerivAt_comp_add_mul_ite` is the derivative of one entry `L (y a)` when one coordinate of `y`
moves. `hasDerivAt_dotProduct_update` is the case of a linear form `v ⬝ᵥ x`.
-/

@[expose] public section

open Function

/-- Chain rule along an affine path in one coordinate, for a function with a partial
derivative `W'` in that coordinate. -/
theorem hasDerivAt_comp_update_const_add_mul {K : Type*} [DecidableEq K] {W W' : (K → ℝ) → ℝ}
    {k : K} (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r)
    (S : K → ℝ) (S₀ c z : ℝ) :
    HasDerivAt (fun r => W (update S k (S₀ + c * r))) (c * W' (update S k (S₀ + c * z))) z := by
  have hl : HasDerivAt (fun r : ℝ => S₀ + c * r) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).const_add S₀
  exact ((hW S (S₀ + c * z)).comp z hl).congr_deriv (mul_comm _ _)

/-- **Chain rule along a path that is affine in one coordinate.** If `F τ = update S₀ k (A + b τ)`
for all `τ` and `W` has the partial derivative `W'` in the coordinate `k`, then
`τ ↦ W (F τ)` has derivative `b W' (F r)` at `r`. -/
theorem hasDerivAt_comp_of_eq_update {K : Type*} [DecidableEq K] {W W' : (K → ℝ) → ℝ} {k : K}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r)
    {F : ℝ → K → ℝ} {S₀ : K → ℝ} {A b : ℝ} (hF : ∀ τ, F τ = update S₀ k (A + b * τ)) (r : ℝ) :
    HasDerivAt (fun τ => W (F τ)) (b * W' (F r)) r := by
  simp only [hF]
  exact hasDerivAt_comp_update_const_add_mul hW S₀ A b r

/-- **Chain rule along a coordinate line in an affine field.** If `W` has the partial derivative
`W'` in the coordinate `k`, and the field is `c j * S j + Θ j`, then `W` of the field has the
derivative `c k * W'` when the coordinate `k` of `S` moves. -/
theorem hasDerivAt_comp_mul_update_add {K : Type*} [DecidableEq K] {W W' : (K → ℝ) → ℝ} {k : K}
    (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (c S Θ : K → ℝ)
    (r : ℝ) :
    HasDerivAt (fun τ => W fun j => c j * update S k τ j + Θ j)
      (c k * W' fun j => c j * update S k r j + Θ j) r := by
  refine hasDerivAt_comp_of_eq_update hW (S₀ := fun j => c j * S j + Θ j) (A := Θ k)
    (fun τ => funext fun j => ?_) r
  obtain rfl | hj := eq_or_ne j k
  · simp [add_comm]
  · simp [update_of_ne hj]

/-- If the coordinate `c` of a vector `y` moves with unit speed, then `L (y a)` has the derivative
`L'` for `a = c`, and `0` for the other coordinates. -/
theorem hasDerivAt_comp_add_mul_ite {α 𝕜 E : Type*} [DecidableEq α] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {L : 𝕜 → E} {L' : E} {y : α → 𝕜} {c : α}
    (hL : HasDerivAt L L' (y c)) (a : α) :
    HasDerivAt (fun ε : 𝕜 => L (y a + ε * if a = c then 1 else 0)) (if a = c then L' else 0) 0 := by
  by_cases hac : a = c
  · subst hac
    simpa using HasDerivAt.comp_const_add (y a) 0 (by simpa using hL)
  · simpa [hac] using hasDerivAt_const (0 : 𝕜) (L (y a))

/-- Chain rule along affine paths in one coordinate of several vectors, for a function `W` of a
family `S : R → K → ℝ` of vectors whose derivative along every such path through every point is
linear in the slopes, with partials `W' r`. -/
theorem hasDerivAt_comp_pi_update_const_add_mul {R K : Type*} [Fintype R] [DecidableEq K]
    {W : (R → K → ℝ) → ℝ} {W' : R → (R → K → ℝ) → ℝ} {k : K}
    (hW : ∀ S (c : R → ℝ), HasDerivAt (fun τ => W fun r => update (S r) k (S r k + c r * τ))
      (∑ r, c r * W' r S) 0)
    (S : R → K → ℝ) (S₀ c : R → ℝ) (z : ℝ) :
    HasDerivAt (fun τ => W fun r => update (S r) k (S₀ r + c r * τ))
      (∑ r, c r * W' r fun r => update (S r) k (S₀ r + c r * z)) z := by
  set T : R → K → ℝ := fun r => update (S r) k (S₀ r + c r * z) with hT
  have e : (fun τ => W fun r => update (S r) k (S₀ r + c r * τ)) =
      fun τ => (fun h => W fun r => update (T r) k (T r k + c r * h)) (τ - z) := by
    funext τ
    congr 1
    funext r
    simp only [hT, update_idem, update_self]
    congr 1
    ring
  rw [e]
  have h := hW T c
  rw [← sub_self z] at h
  exact h.comp_sub_const z z

/-- **Derivative of a weighted sum with a predicate-selected variable entry**: terms where
`p a` holds take `x` in the middle factor, the others take `c a`, and each term has weights
`w a` and `P a`. -/
theorem hasDerivAt_sum_mul_ite_pred_mul {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (w c P : α → ℝ) (z : ℝ) :
    HasDerivAt (fun x => ∑ a, w a * ((if p a then x else c a) * P a))
      (∑ a, if p a then w a * P a else 0) z := by
  refine HasDerivAt.fun_sum (u := Finset.univ) fun a _ => ?_
  by_cases ha : p a
  · simp only [ha, ite_true]
    exact (((hasDerivAt_id z).mul_const _).const_mul _).congr_deriv (by simp)
  · simp only [ha, ite_false]
    exact (hasDerivAt_const _ _).congr_deriv (by simp)

/-- **Derivative of a weighted sum in one entry of the summand**: the entry `a = s` of the
summand is replaced by the variable `x`, the others are the constants `c a`, and each term has
the weights `w a` and `P a`. -/
theorem hasDerivAt_sum_mul_ite_mul {α : Type*} [Fintype α] [DecidableEq α] (w c P : α → ℝ)
    (s : α) (z : ℝ) :
    HasDerivAt (fun x => ∑ a, w a * ((if a = s then x else c a) * P a)) (w s * P s) z := by
  simpa [Finset.sum_ite_eq'] using hasDerivAt_sum_mul_ite_pred_mul (· = s) w c P z

/-- Moving one coordinate `i` of `x` moves the linear form `v ⬝ᵥ x` with slope `v i`. -/
theorem hasDerivAt_dotProduct_update {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] (v x : ι → 𝕜) (i : ι) (q : 𝕜) :
    HasDerivAt (fun q => v ⬝ᵥ update x i q) (v i) q := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_pi.1 (hasDerivAt_update x i q)) j).const_mul (v j)
  simpa [Pi.single_apply, dotProduct] using h
