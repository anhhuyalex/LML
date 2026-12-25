/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Convex.Strong
public import TauCeti.Analysis.Optimization.FISTA.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Convex
public import TauCeti.Analysis.Optimization.ProximalMap.Basic

/-!
# Rates of the proximal gradient method and of FISTA

For `F = f + g`, with `f` convex and `K`-smooth and `g` closed proper convex, the proximal gradient
step is `T y = prox g η (gradientStep f η y)`. It satisfies the descent inequality
`2η (F (T y) - F x) ≤ ‖y - x‖² - ‖T y - x‖²` when `η K ≤ 1`, which gives the `O(1/k)` rate of
ISTA and, through Tau Ceti's `fista_rate_of_descent`, the `O(1/k²)` rate of FISTA.

Current Tau Ceti has these rates, but the version this library pins does not: replace this file by
Tau Ceti's theorems when the dependency is updated.

## Main results

* `TauCeti.apply_iterate_sub_le_of_descent`: the `O(1/k)` rate of the iterates of any step map with
  the descent inequality.
* `TauCeti.ClosedProperConvex.mul_prox_gradientStep_sub_le`: the descent inequality of the proximal
  gradient step (A. Beck and M. Teboulle 2009, Lemma 2.3).
* `TauCeti.ClosedProperConvex.ista_convex_rate`: ISTA (Beck–Teboulle, Theorem 3.1).
* `TauCeti.ClosedProperConvex.fista_convex_rate`: FISTA (Beck–Teboulle, Theorem 4.4).

## References

* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), 183–202.
* S. Mei, STAT 260, Lecture 19.
-/

public section

open scoped NNReal RealInnerProductSpace Gradient

namespace TauCeti

section Iterate

variable {E : Type*} [SeminormedAddCommGroup E] {F : E → ℝ} {T : E → E} {S : Set E} {η : ℝ}

/-- **The `O(1/k)` rate from the descent inequality**: if
`2η (F (T y) - F x) ≤ ‖y - x‖² - ‖T y - x‖²` for all `x` in a set containing the values of `T`,
then `F (T^k x₀) - F u ≤ ‖x₀ - u‖² / (2ηk)`. -/
theorem apply_iterate_sub_le_of_descent (hη : 0 < η)
    (hT : ∀ y, ∀ x ∈ S, 2 * η * (F (T y) - F x) ≤ ‖y - x‖ ^ 2 - ‖T y - x‖ ^ 2)
    (hTS : ∀ y, T y ∈ S) {u : E} (hu : u ∈ S) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    F (T^[k] x₀) - F u ≤ ‖x₀ - u‖ ^ 2 / (2 * η * k) := by
  have hanti : AntitoneOn (fun i => F (T^[i] x₀)) (Set.Ici 1) := by
    refine antitoneOn_of_succ_le Set.ordConnected_Ici fun i _ hi _ => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Set.mem_Ici.1 hi)
    simp only [Nat.succ_eq_succ, Function.iterate_succ_apply' T]
    have h := hT (T (T^[j] x₀)) _ (hTS (T^[j] x₀))
    rw [sub_self, norm_zero] at h
    refine sub_nonpos.1 (nonpos_of_mul_nonpos_right (h.trans ?_) (by positivity : 0 < 2 * η))
    nlinarith [sq_nonneg ‖T (T (T^[j] x₀)) - T (T^[j] x₀)‖]
  have hsum : ∑ i ∈ Finset.range k, 2 * η * (F (T^[k] x₀) - F u) ≤
      ∑ i ∈ Finset.range k, (‖T^[i] x₀ - u‖ ^ 2 - ‖T^[i + 1] x₀ - u‖ ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : F (T^[k] x₀) ≤ F (T^[i + 1] x₀) :=
      hanti (Set.mem_Ici.2 (Nat.le_add_left 1 i)) (Set.mem_Ici.2 hk) (Finset.mem_range.1 hi)
    rw [Function.iterate_succ_apply'] at hik ⊢
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hT _ u hu)
  rw [Finset.sum_range_sub' (fun i => ‖T^[i] x₀ - u‖ ^ 2), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Function.iterate_zero_apply] at hsum
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖T^[k] x₀ - u‖]

end Iterate

namespace ClosedProperConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → EReal} {K : ℝ≥0} {η : ℝ}

/-- **The descent inequality of the proximal gradient step** (Beck–Teboulle, Lemma 2.3). -/
theorem mul_prox_gradientStep_sub_le (hg : ClosedProperConvex g) (hc : ConvexOn ℝ Set.univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 < η) (hηK : η * K ≤ 1) (y : E) {x : E}
    (hx : g x ≠ ⊤) :
    2 * η * ((f (prox g η (gradientStep f η y)) +
        (g (prox g η (gradientStep f η y))).toReal) - (f x + (g x).toReal)) ≤
      ‖y - x‖ ^ 2 - ‖prox g η (gradientStep f η y) - x‖ ^ 2 := by
  set p := prox g η (gradientStep f η y) with hp
  have hprox := apply_prox_add_le hg hη (gradientStep f η y) x
  rw [← hp] at hprox
  have hpt : g p ≠ ⊤ := apply_prox_ne_top hg hη _
  rw [← EReal.coe_toReal hpt (hg.ne_bot p), ← EReal.coe_toReal hx (hg.ne_bot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hsq (z : E) : ‖z - gradientStep f η y‖ ^ 2 =
      ‖z - y‖ ^ 2 + 2 * η * ⟪∇ f y, z - y⟫ + ‖η • ∇ f y‖ ^ 2 := by
    rw [gradientStep_def, show z - (y - η • ∇ f y) = (z - y) + η • ∇ f y by abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm, mul_assoc]
  rw [hsq p, norm_sub_rev x p, hsq x, ← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
    at hprox
  have hdescent := hf.le_add_inner_gradient_add y p
  have hconv := (strongConvexOn_zero.2 hc).add_add_le_of_hasFDerivWithinAt (Set.mem_univ y)
    (Set.mem_univ x) (hf.differentiable y).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left, zero_div, zero_mul, add_zero] at hconv
  have hK : η * K * ‖p - y‖ ^ 2 ≤ ‖p - y‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hηK
  have h1 := mul_le_mul_of_nonneg_left hdescent (by positivity : (0 : ℝ) ≤ 2 * η)
  have h2 := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 * η)
  have h3 : 2 * η * ((‖p - y‖ ^ 2 + 2 * η * ⟪∇ f y, p - y⟫ + ‖η • ∇ f y‖ ^ 2 +
      ‖p - x‖ ^ 2) / (2 * η)) = ‖p - y‖ ^ 2 + 2 * η * ⟪∇ f y, p - y⟫ + ‖η • ∇ f y‖ ^ 2 +
      ‖p - x‖ ^ 2 := mul_div_cancel₀ _ (by positivity)
  rw [norm_sub_rev y x]
  nlinarith

/-- **The rate of ISTA** (Beck–Teboulle, Theorem 3.1): `k` proximal gradient steps with
`η K ≤ 1` satisfy `F (x_k) - F u ≤ ‖x₀ - u‖² / (2ηk)` for `F = f + g`. -/
theorem ista_convex_rate (hg : ClosedProperConvex g) (hc : ConvexOn ℝ Set.univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ : E) {u : E}
    (hu : g u ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (f ((fun y => prox g η (gradientStep f η y))^[k] x₀) +
        (g ((fun y => prox g η (gradientStep f η y))^[k] x₀)).toReal) - (f u + (g u).toReal) ≤
      ‖x₀ - u‖ ^ 2 / (2 * η * k) :=
  apply_iterate_sub_le_of_descent (F := fun z => f z + (g z).toReal) (S := {x | g x ≠ ⊤}) hη
    (fun y _ hx => mul_prox_gradientStep_sub_le hg hc hf hη hηK y hx)
    (fun _ => apply_prox_ne_top hg hη _) hu x₀ hk

/-- **The rate of FISTA** (Beck–Teboulle, Theorem 4.4): with `η K ≤ 1`,
`F (x_k) - F u ≤ 2 ‖x₀ - u‖² / (η (k + 1)²)` for `F = f + g`. -/
theorem fista_convex_rate (hg : ClosedProperConvex g) (hc : ConvexOn ℝ Set.univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ : E) {u : E}
    (hu : g u ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (f (fista (fun y => prox g η (gradientStep f η y)) x₀ k).1 +
        (g (fista (fun y => prox g η (gradientStep f η y)) x₀ k).1).toReal) -
          (f u + (g u).toReal) ≤
      2 * ‖x₀ - u‖ ^ 2 / (η * (k + 1) ^ 2) :=
  fista_rate_of_descent (F := fun z => f z + (g z).toReal) (S := {x | g x ≠ ⊤}) hη
    (fun y _ hx => mul_prox_gradientStep_sub_le hg hc hf hη hηK y hx)
    (fun _ => apply_prox_ne_top hg hη _) hu x₀ hk

end ClosedProperConvex

end TauCeti
