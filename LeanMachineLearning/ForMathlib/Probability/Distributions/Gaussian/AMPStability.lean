/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPIteration
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Stability of approximate message passing in the denoisers

Two iterations of approximate message passing with the same signal and the same noise map, but
different denoisers, stay close in normalised norm `‖x‖ / √N` as long as the denoisers and their
partial derivatives are close along one of the two iterations. The bound is deterministic: it holds
for any noise map which is Lipschitz in the latest denoised iterate.

## Main results

* `ProbabilityTheory.norm_ampMemField_sub_le`: the distance of the two iterations.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- A vector dominated entrywise by a sum of vectors has at most the sum of their norms. -/
private theorem norm_toLp_le_mul_sum_norm {κ : Type*} [Fintype κ] {u : ι → ℝ}
    {w : κ → EuclideanSpace ℝ ι} {L : ℝ} (hL : 0 ≤ L) (h : ∀ i, |u i| ≤ L * ∑ a, |w a i|) :
    ‖WithLp.toLp 2 u‖ ≤ L * ∑ a, ‖w a‖ := by
  set z : κ → EuclideanSpace ℝ ι := fun a => WithLp.toLp 2 fun i => |w a i| with hz
  have hnz (a : κ) : ‖z a‖ = ‖w a‖ := by
    simp [hz, EuclideanSpace.norm_eq]
  have h1 : ‖WithLp.toLp 2 u‖ ≤ ‖L • ∑ a, z a‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have h2 : (L • ∑ a, z a) i = L * ∑ a, |w a i| := by
      simp [hz, WithLp.ofLp_sum]
    rw [h2, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hL (sum_nonneg fun _ _ => abs_nonneg _))]
    exact h i
  refine h1.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
    (sum_congr rfl fun a _ => hnz a)) hL

/-- The average of a function dominated by a sum of absolute entries. -/
private theorem average_le_mul_sum_norm {κ : Type*} [Fintype κ] {u : ι → ℝ}
    {w : κ → EuclideanSpace ℝ ι} {L : ℝ} (hL : 0 ≤ L) (h : ∀ i, u i ≤ L * ∑ a, |w a i|) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i ≤ L * ∑ a, ‖w a‖ / √(Fintype.card ι) := by
  have h1 (a : κ) : ∑ i, |w a i| ≤ √(Fintype.card ι) * ‖w a‖ := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |w a i|)).trans_eq ?_
    simp
  have h2 : (Fintype.card ι : ℝ)⁻¹ * √(Fintype.card ι) = (√(Fintype.card ι))⁻¹ := by
    rw [inv_mul_eq_div, Real.sqrt_div_self]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i
      ≤ (Fintype.card ι : ℝ)⁻¹ * (L * ∑ a, √(Fintype.card ι) * ‖w a‖) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => h i).trans ?_) (by positivity)
        rw [← mul_sum, sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h1 a) hL
    _ = L * ∑ a, ‖w a‖ / √(Fintype.card ι) := by
        simp only [div_eq_inv_mul, ← mul_sum, ← h2]
        ring

private theorem pi_norm_sub_le_sum {κ : Type*} [Fintype κ] (x y : κ → ℝ) :
    ‖x - y‖ ≤ ∑ a, |x a - y a| :=
  (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).2 fun a =>
    single_le_sum (f := fun a => |x a - y a|) (fun _ _ => abs_nonneg _) (mem_univ a)

/-- One step of the recursion of the distances. -/
private theorem ampMem_step_bound {K : ℕ} {Λ S e : ℝ} (hΛ : 0 ≤ Λ) (hS : 0 ≤ S) (he : 0 ≤ e)
    {δm δb A : ℝ} (hm : δm ≤ Λ * K * S + e) (hb : δb ≤ Λ * K * S + e)
    (hA : A ≤ (Λ + Λ ^ 3) * δm + K * (Λ * δm + Λ * δb)) :
    A ≤ (Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1) * (S + e) := by
  set μ := Λ * K * S + e with hμ
  have h1 : μ ≤ (Λ * K + 1) * (S + e) := by
    have h2 : 0 ≤ Λ * K * e := by positivity
    rw [hμ]
    nlinarith
  refine hA.trans ?_
  have h3 : (Λ + Λ ^ 3) * δm + K * (Λ * δm + Λ * δb) ≤ (Λ + Λ ^ 3 + 2 * K * Λ) * μ := by
    have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ Λ + Λ ^ 3 by positivity)
    have h5 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (K : ℝ) * Λ by positivity)
    have h6 := mul_le_mul_of_nonneg_left hb (show 0 ≤ (K : ℝ) * Λ by positivity)
    nlinarith
  exact h3.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))

/-- A recursion `S (k+1) ≤ max (S k) (Γ (S k + e))` from `S 0 = 0` grows at most
geometrically. -/
private theorem le_pow_mul_of_recursion {S : ℕ → ℝ} {Γ e : ℝ} (hΓ : 0 ≤ Γ) (he : 0 ≤ e) {K : ℕ}
    (h0 : S 0 ≤ 0) (hnn : ∀ k, 0 ≤ S k) (hS : ∀ k < K, S (k + 1) ≤ max (S k) (Γ * (S k + e))) :
    ∀ k ≤ K, S k ≤ ((2 + 2 * Γ) ^ k - 1) * e := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have hk' := ih (Nat.le_of_succ_le hk)
    have h1 : (1 : ℝ) ≤ (2 + 2 * Γ) ^ k := one_le_pow₀ (by linarith)
    have h2 : S k + e ≤ (2 + 2 * Γ) ^ k * e := by linarith
    have h3 : (1 + Γ) * ((2 + 2 * Γ) ^ k * e) ≤ ((2 + 2 * Γ) ^ (k + 1) - 1) * e := by
      have h4 : 1 ≤ (1 + Γ) * (2 + 2 * Γ) ^ k := one_le_mul_of_one_le_of_one_le (by linarith) h1
      have h5 := mul_le_mul_of_nonneg_right h4 he
      rw [pow_succ]
      nlinarith
    refine (hS k hk).trans (max_le ?_ ?_)
    · refine le_trans (le_add_of_nonneg_right he) (h2.trans (le_trans ?_ h3))
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · exact (mul_le_mul (by linarith : Γ ≤ 1 + Γ) h2 (add_nonneg (hnn k) he)
        (by linarith)).trans h3

section Stability

variable {lam Λ e : ℝ} {f g : ∀ k, ι → (Fin k → ℝ) → ℝ}
  {f' g' : ∀ k, ι → (Fin k → ℝ) → Fin k → ℝ}
  {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}

local notation "h[" f ", " f' "]" => ampMemField lam f f' A v

/-- The denoised iterates of two iterations are as close as their histories and denoisers. -/
private theorem norm_ampMemDrive_sub_le {K j : ℕ} (hj : j < K) (hΛ : 0 ≤ Λ) {S : ℝ}
    (hf : ∀ i x y, |f j i x - f j i y| ≤ Λ * ‖x - y‖) (hS : 0 ≤ S)
    (hdist : ∀ a : Fin j,
      ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ ≤ S * √(Fintype.card ι))
    (hfg : ‖ampMemDrive f (h[g, g']) j - ampMemDrive g (h[g, g']) j‖ ≤ e * √(Fintype.card ι)) :
    ‖ampMemDrive f (h[f, f']) j - ampMemDrive g (h[g, g']) j‖ ≤
      (Λ * K * S + e) * √(Fintype.card ι) := by
  have h1 : ‖ampMemDrive f (h[f, f']) j - ampMemDrive f (h[g, g']) j‖ ≤
      Λ * ∑ a : Fin j, ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ := by
    rw [← WithLp.toLp_sub]
    refine norm_toLp_le_mul_sum_norm hΛ fun i => (hf i _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hΛ)
    exact pi_norm_sub_le_sum _ _
  have h2 : ∑ a : Fin j, ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ ≤
      K * (S * √(Fintype.card ι)) := by
    refine (sum_le_sum fun a _ => hdist a).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ampMemDrive f (h[g, g']) j) _).trans ?_
  refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hΛ)) hfg).trans_eq ?_
  ring

/-- The Onsager coefficients of two iterations are as close as their histories and derivatives. -/
private theorem abs_ampOnsager_sub_le {K k : ℕ} (hk : k < K) (hΛ : 0 ≤ Λ) {S : ℝ} (hS : 0 ≤ S)
    (j : Fin k) (hf' : ∀ i x y, |f' k i x j - f' k i y j| ≤ Λ * ‖x - y‖)
    (hdist : ∀ a : Fin k,
      ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ ≤ S * √(Fintype.card ι))
    (hfg' : (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f' k i (fun a => h[g, g'] (a + 1) i) j -
      g' k i (fun a => h[g, g'] (a + 1) i) j| ≤ e) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (fun a => h[f, f'] (a + 1) i) j -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, g' k i (fun a => h[g, g'] (a + 1) i) j| ≤
      Λ * K * S + e := by
  set x := fun (i : ι) (a : Fin k) => h[f, f'] (a + 1) i with hx
  set y := fun (i : ι) (a : Fin k) => h[g, g'] (a + 1) i with hy
  have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f' k i (x i) j - f' k i (y i) j| ≤
      Λ * ∑ a : Fin k, ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ / √(Fintype.card ι) :=
    average_le_mul_sum_norm hΛ fun i => (hf' i _ _).trans
      (mul_le_mul_of_nonneg_left (pi_norm_sub_le_sum _ _) hΛ)
  have h2 : ∑ a : Fin k, ‖h[f, f'] (a + 1) - h[g, g'] (a + 1)‖ / √(Fintype.card ι) ≤ K * S := by
    refine (sum_le_sum fun a _ => div_le_of_le_mul₀ (Real.sqrt_nonneg _) hS (hdist a)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) hS
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
  have h3 : (Fintype.card ι : ℝ)⁻¹ * |∑ i, (f' k i (x i) j - g' k i (y i) j)| ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f' k i (x i) j - f' k i (y i) j| +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f' k i (y i) j - g' k i (y i) j| := by
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => abs_sub_le _ _ _)) (by positivity)
  refine h3.trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hΛ)) hfg').trans_eq ?_)
  ring

/-- The distance at the next time in terms of the distances of the denoised iterates and of the
Onsager coefficients. -/
private theorem norm_ampMemField_succ_sub_le (k : ℕ) (hΛ : 0 ≤ Λ) (hlam : √lam ≤ Λ)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j ≤ k, ‖ampMemDrive f (h[f, f']) j - ampMemDrive g (h[g, g']) j‖ ≤
      δ * √(Fintype.card ι))
    (hm' : ∀ j < k, ‖ampMemDrive g (h[g, g']) j‖ ≤ Λ * √(Fintype.card ι))
    (hb : ∀ (j : Fin k) i x, |f' k i x j| ≤ Λ)
    (hbg : ∀ j : Fin k,
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f' k i (fun a => h[f, f'] (a + 1) i) j -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, g' k i (fun a => h[g, g'] (a + 1) i) j| ≤ δ) :
    ‖h[f, f'] (k + 1) - h[g, g'] (k + 1)‖ ≤
      ((Λ + Λ ^ 3) * δ + k * (Λ * δ + Λ * δ)) * √(Fintype.card ι) := by
  set N := (Fintype.card ι : ℝ) with hN
  set m := fun j => ampMemDrive f (h[f, f']) j with hmdef
  set m' := fun j => ampMemDrive g (h[g, g']) j with hm'def
  set b := fun j : Fin k => N⁻¹ * ∑ i, f' k i (fun a => h[f, f'] (a + 1) i) j with hbdef
  set b' := fun j : Fin k => N⁻¹ * ∑ i, g' k i (fun a => h[g, g'] (a + 1) i) j with hb'def
  have e1 : h[f, f'] (k + 1) - h[g, g'] (k + 1) =
      (A k (ampMemHistory lam f f' A v k) - A k (ampMemHistory lam g g' A v k)) +
        (√lam / N * (⟪v, m k⟫ - ⟪v, m' k⟫)) • v - ∑ j : Fin k, (b j • m j - b' j • m' j) := by
    rw [ampMemField_succ, ampMemField_succ, sum_sub_distrib, mul_sub, sub_smul]
    abel
  have h1 : ‖A k (ampMemHistory lam f f' A v k) - A k (ampMemHistory lam g g' A v k)‖ ≤
      Λ * (δ * √N) := by
    refine (hA _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    simpa only [le_refl, ite_true] using hm k le_rfl
  have h2 : ‖(√lam / N * (⟪v, m k⟫ - ⟪v, m' k⟫)) • v‖ ≤ Λ ^ 3 * (δ * √N) := by
    rw [← inner_sub_right, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ √lam / N)]
    have h3 := (abs_real_inner_le_norm v (m k - m' k)).trans
      (mul_le_mul hv (hm k le_rfl) (norm_nonneg _) (by positivity))
    refine (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hlam (Nat.cast_nonneg _)) h3
      (abs_nonneg _) (by positivity)) hv (norm_nonneg _) (by positivity)).trans ?_
    have h4 : √N * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h5 : N⁻¹ * N ≤ 1 := inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)
    have h6 : Λ / N * (Λ * √N * (δ * √N)) * (Λ * √N) = (N⁻¹ * N) * (Λ ^ 3 * (δ * √N)) := by
      linear_combination (Λ ^ 3 * δ * √N * N⁻¹) * h4
    rw [h6]
    exact mul_le_of_le_one_left (by positivity) h5
  have h7 : ‖∑ j : Fin k, (b j • m j - b' j • m' j)‖ ≤ k * ((Λ * δ + Λ * δ) * √N) := by
    refine (norm_sum_le _ _).trans
      ((sum_le_card_nsmul univ _ ((Λ * δ + Λ * δ) * √N) fun j _ => ?_).trans_eq (by simp))
    have e2 : b j • m j - b' j • m' j = b j • (m j - m' j) + (b j - b' j) • m' j := by
      rw [smul_sub, sub_smul]
      abel
    have hbj : |b j| ≤ Λ := by
      rw [hbdef]
      simp only [abs_mul]
      rw [abs_of_nonneg (inv_nonneg.2 (hN ▸ Nat.cast_nonneg (Fintype.card ι)) : (0 : ℝ) ≤ N⁻¹)]
      refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_card_nsmul univ _ Λ fun i _ => hb j i _)) (by positivity)).trans ?_
      rw [card_univ, nsmul_eq_mul, ← hN, ← mul_assoc]
      exact mul_le_of_le_one_left hΛ (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))
    rw [e2, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul hbj (hm j j.isLt.le) (norm_nonneg _) hΛ
    · rw [norm_smul, Real.norm_eq_abs, mul_comm Λ δ, mul_assoc]
      exact mul_le_mul (hbg j) (hm' j j.isLt) (norm_nonneg _) hδ
  rw [e1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h7).trans_eq ?_)
  ring

/-- **Stability of approximate message passing in the denoisers**: if `f` and its partial
derivatives are bounded and Lipschitz by `Λ`, and `g`, `g'` are within `e` of `f`, `f'` in
normalised norm along the iteration of `g`, then the two iterations are within a constant multiple
of `e`. -/
theorem norm_ampMemField_sub_le {K : ℕ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e) (hlam : √lam ≤ Λ)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖)
    (hf : ∀ k < K, ∀ i x y, |f k i x - f k i y| ≤ Λ * ‖x - y‖)
    (hf' : ∀ k < K, ∀ i x j, |f' k i x j| ≤ Λ)
    (hf'L : ∀ k < K, ∀ i x y j, |f' k i x j - f' k i y j| ≤ Λ * ‖x - y‖)
    (hm : ∀ j < K, ‖ampMemDrive g (h[g, g']) j‖ ≤ Λ * √(Fintype.card ι))
    (hfg : ∀ j < K,
      ‖ampMemDrive f (h[g, g']) j - ampMemDrive g (h[g, g']) j‖ ≤ e * √(Fintype.card ι))
    (hfg' : ∀ k < K, ∀ j : Fin k, (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, |f' k i (fun a => h[g, g'] (a + 1) i) j - g' k i (fun a => h[g, g'] (a + 1) i) j| ≤ e)
    {k : ℕ} (hk : k ≤ K) :
    ‖h[f, f'] k - h[g, g'] k‖ ≤
      (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e * √(Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Subsingleton.elim (h[f, f'] k) (h[g, g'] k), sub_self, norm_zero]
    positivity
  set Γ := (Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  have hN : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set δ := fun j => ‖h[f, f'] j - h[g, g'] j‖ / √(Fintype.card ι) with hδ
  set S := fun n => (range (n + 1)).sup' nonempty_range_add_one δ with hS
  have hδS {j n : ℕ} (hj : j ≤ n) : δ j ≤ S n := le_sup' δ (mem_range.2 (Nat.lt_succ_of_le hj))
  have hS0 (n) : 0 ≤ S n := (div_nonneg (norm_nonneg _) hN.le).trans (hδS (Nat.zero_le n))
  have hdist {j n : ℕ} (hj : j ≤ n) :
      ‖h[f, f'] j - h[g, g'] j‖ ≤ S n * √(Fintype.card ι) := (div_le_iff₀ hN).1 (hδS hj)
  have hstep (n : ℕ) (hn : n < K) : S (n + 1) ≤ max (S n) (Γ * (S n + e)) := by
    refine sup'_le _ _ fun j hj => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hj) with hj | rfl
    · exact le_max_of_le_left (hδS (Nat.lt_succ_iff.1 hj))
    refine le_max_of_le_right ((div_le_iff₀ hN).2 ?_)
    set μ := Λ * K * S n + e with hμ
    have hμ0 : 0 ≤ μ := by
      have := hS0 n
      positivity
    refine (norm_ampMemField_succ_sub_le (δ := μ) n hΛ hlam hv hA hμ0 (fun i hi => ?_)
      (fun i hi => hm i (hi.trans hn)) (fun i => (hf' n hn · · i)) fun i => ?_).trans
      (mul_le_mul_of_nonneg_right ?_ hN.le)
    · have hiK := hi.trans_lt hn
      exact norm_ampMemDrive_sub_le hiK hΛ (hf i hiK) (hS0 n)
        (fun a => hdist ((Nat.succ_le_of_lt a.isLt).trans hi)) (hfg i hiK)
    · exact abs_ampOnsager_sub_le hn hΛ (hS0 n) i (fun a b c => hf'L n hn a b c i)
        (fun a => hdist (Nat.succ_le_of_lt a.isLt)) (hfg' n hn i)
    · refine ampMem_step_bound hΛ (hS0 n) he le_rfl le_rfl (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn.le) (by positivity)
  have h0 : S 0 ≤ 0 := by
    refine sup'_le _ _ fun j hj => ?_
    obtain rfl : j = 0 := by simpa using hj
    simp [hδ, ampMemField_zero]
  refine (hdist (le_refl k)).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
  refine (le_pow_mul_of_recursion hΓ0 he h0 hS0 hstep k hk).trans
    (mul_le_mul_of_nonneg_right ?_ he)
  exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by linarith) hk)

end Stability

end ProbabilityTheory
