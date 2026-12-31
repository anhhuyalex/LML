/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCylinder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Analysis.Matrix.PowDiagLimit
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The free energy of the infinitely long Ising cylinder

As the number of rows `m + 1` of the Ising cylinder grows, `log Z / (m + 1)` tends to
`n log (2 cosh K₂) + ∑ p, log λ(θ_p)`, where `n = q + q` is the length of a row, the `θ_p` are the
antiperiodic momenta and `λ(θ)` is the top eigenvalue of a `2 × 2` matrix of determinant
`tanh² K₂` and trace `(1 + tanh² K₂) cosh 2K₁ - (1 - tanh² K₂) sinh 2K₁ cos θ`. All couplings are
real.

## Main results

* `Ising.tendsto_log_sum_exp_cylinder_div`: the limit.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
* The statement corresponds to the limit in the number of rows in
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
  `3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file
  `Ising/PaperII/Planar/Onsager/Analysis.lean`, whose authors agreed to the reuse. The source
  assumes `0 ≤ K₁, K₂`.
-/

public section

open Filter Matrix
open scoped Topology

namespace Ising

/-- Absorbing a square root of the interlayer weight makes the transfer product a power of a
symmetric matrix. -/
private lemma mul_pow_mul_eq_pow {M : Type*} [Monoid M] (D d : M) (m : ℕ) :
    D * (d * (D * D * d) ^ m) * D = (D * d * D) ^ (m + 1) := by
  calc D * (d * (D * D * d) ^ m) * D = D * d * ((D * (D * d)) ^ m * D) := by
        simp only [mul_assoc]
    _ = D * d * (D * (D * d * D) ^ m) := by rw [mul_pow_mul]
    _ = (D * d * D) ^ (m + 1) := by simp only [pow_succ', mul_assoc]

/-- The `2 × 2` matrix of one momentum, after absorbing a square root of the interlayer weight,
meets the hypotheses of the power method. -/
private lemma row_entries (K₁ θ t : ℝ) (hθ : 0 < Real.sin θ) (ht : t ^ 2 < 1) :
    let a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ
    let e := Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ
    let b := Real.sinh (2 * K₁) * Real.sin θ
    a * e - b ^ 2 = 1 ∧ 0 < a ∧ 0 ≤ t ^ 2 * e ∧ (t * b) ^ 2 ≤ a * (t ^ 2 * e) ∧
      (t * b = 0 → t ^ 2 * e < a) := by
  intro a e b
  set C := Real.cosh (2 * K₁) with hC
  set S := Real.sinh (2 * K₁) with hS
  have hCS : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have htr := Real.sin_sq_add_cos_sq θ
  have hdet : a * e - b ^ 2 = 1 := by
    simp only [a, e, b]
    linear_combination hCS - S ^ 2 * htr
  have ha0 : 0 < a := by
    have h1 : |S * Real.cos θ| < C := by
      refine abs_lt_of_sq_lt_sq ?_ (Real.cosh_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one θ) (sq_nonneg S)]
    exact sub_pos.2 (abs_lt.1 h1).2
  have he0 : 0 ≤ e := (pos_of_mul_pos_right (by nlinarith [sq_nonneg b]) ha0.le).le
  refine ⟨hdet, ha0, mul_nonneg (sq_nonneg _) he0, by nlinarith [sq_nonneg t], fun h ↦ ?_⟩
  rcases mul_eq_zero.1 h with h | h
  · rwa [h, zero_pow two_ne_zero, zero_mul]
  · have hS0 : S = 0 := (mul_eq_zero.1 h).resolve_right hθ.ne'
    have hC1 : C = 1 := by
      rw [hS0] at hCS
      nlinarith [Real.cosh_pos (2 * K₁), hC]
    have ha1 : a = 1 := by
      change C - S * Real.cos θ = 1
      rw [hS0, hC1, zero_mul, sub_zero]
    have he1 : e = 1 := by
      change C + S * Real.cos θ = 1
      rw [hS0, hC1, zero_mul, add_zero]
    rwa [ha1, he1, mul_one]

/-- The transfer product of one momentum is a power of the symmetrised matrix. -/
private lemma transfer_entry_eq_pow (a b e t : ℝ) (m : ℕ) :
    (!![a, b; b, e] * (!![1, 0; 0, t ^ 2] * !![a, b; b, e]) ^ m) 0 0 =
      (!![a, t * b; t * b, t ^ 2 * e] ^ (m + 1)) 0 0 := by
  have hsym : !![1, 0; 0, t] * !![a, b; b, e] * !![1, 0; 0, t] =
      !![a, t * b; t * b, t ^ 2 * e] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hτ : !![1, 0; 0, t ^ 2] = !![1, 0; 0, t] * !![1, 0; 0, t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  have key (X : Matrix (Fin 2) (Fin 2) ℝ) :
      (!![1, 0; 0, t] * X * !![1, 0; 0, t]) 0 0 = X 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [← hsym, ← mul_pow_mul_eq_pow, key, ← hτ]

/-- The factor of one momentum in the cylinder formula: it is positive and grows at the rate of the
top eigenvalue. -/
private lemma momentum_factor (K₁ K₂ θ : ℝ) (hθ : 0 < Real.sin θ) :
    let d : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ, Real.sinh (2 * K₁) * Real.sin θ;
        Real.sinh (2 * K₁) * Real.sin θ, Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ]
    let x : ℕ → ℝ := fun m ↦ (d * (!![1, 0; 0, Real.tanh K₂ ^ 2] * d) ^ m) 0 0
    let T := (1 + Real.tanh K₂ ^ 2) * Real.cosh (2 * K₁) -
      (1 - Real.tanh K₂ ^ 2) * Real.sinh (2 * K₁) * Real.cos θ
    (∀ m, 0 < x m) ∧ Tendsto (fun m : ℕ ↦ Real.log (x m) / (m + 1)) atTop
      (𝓝 (Real.log ((T + √(T ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2))) := by
  intro d x T
  set t := Real.tanh K₂ with ht
  have ht1 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one K₂)
  obtain ⟨hdet, ha0, he0, hbdet, htop⟩ := row_entries K₁ θ t hθ ht1
  set a := Real.cosh (2 * K₁) - Real.sinh (2 * K₁) * Real.cos θ with ha
  set e := Real.cosh (2 * K₁) + Real.sinh (2 * K₁) * Real.cos θ with he
  set b := Real.sinh (2 * K₁) * Real.sin θ with hb
  have hx (m : ℕ) : x m = (!![a, t * b; t * b, t ^ 2 * e] ^ (m + 1)) 0 0 :=
    transfer_entry_eq_pow a b e t m
  refine ⟨fun m ↦ hx m ▸ pow_fin_two_apply_pos ha0 he0 hbdet htop _, ?_⟩
  have hT : a + t ^ 2 * e = T := by
    simp only [T, ha, he]
    ring
  have hdisc : (a - t ^ 2 * e) ^ 2 + 4 * (t * b) ^ 2 = T ^ 2 - 4 * t ^ 2 := by
    rw [← hT]
    linear_combination -4 * t ^ 2 * hdet
  have h := (tendsto_log_pow_fin_two_apply_div ha0 he0 hbdet htop).comp (tendsto_add_atTop_nat 1)
  rw [hT, hdisc] at h
  refine h.congr fun m ↦ ?_
  rw [Function.comp_apply, hx, Nat.cast_add_one]

/-- **The free energy of the infinitely long Ising cylinder.** -/
theorem tendsto_log_sum_exp_cylinder_div (K₁ K₂ : ℝ) (q : ℕ) :
    Tendsto (fun m : ℕ ↦ Real.log (∑ s : Fin (m + 1) → Fin (q + q) → ℤˣ,
        (∏ y, Real.exp (∑ j, K₁ * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
          ∏ y : Fin m, Real.exp (∑ i, K₂ * (s y.castSucc i : ℝ) * (s y.succ i : ℝ))) / (m + 1))
      atTop (𝓝 ((q + q : ℕ) * Real.log (2 * Real.cosh K₂) +
        ∑ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let T := (1 + Real.tanh K₂ ^ 2) * Real.cosh (2 * K₁) -
            (1 - Real.tanh K₂ ^ 2) * Real.sinh (2 * K₁) * Real.cos θ
          Real.log ((T + √(T ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2))) := by
  have hθ (p : Fin q) :
      0 < Real.sin ((2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)) := by
    have hq : (0 : ℝ) < (q + q : ℕ) := by have := p.isLt; exact_mod_cast (by omega : 0 < q + q)
    have hp : (2 * (p : ℕ) + 1 : ℝ) < (q + q : ℕ) := by
      have := p.isLt
      exact_mod_cast (by omega : 2 * (p : ℕ) + 1 < q + q)
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by positivity) hq) ?_
    rw [div_lt_iff₀ hq, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right hp Real.pi_pos
  have hf (p : Fin q) := momentum_factor K₁ K₂ _ (hθ p)
  have hc : (0 : ℝ) < 2 * Real.cosh K₂ := mul_pos two_pos (Real.cosh_pos _)
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 := ((h1.const_mul ((q + q : ℕ) * Real.log 2)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul
      ((q + q : ℕ) * Real.log (2 * Real.cosh K₂)))).add
    (tendsto_finsetSum Finset.univ fun p _ ↦ (hf p).2)
  simp only [mul_zero, sub_zero, mul_one, zero_add] at h2
  refine h2.congr fun m ↦ ?_
  have hm : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hprod := Finset.prod_pos fun p (_ : p ∈ Finset.univ) ↦ (hf p).1 m
  conv_rhs =>
    rw [sum_exp_cylinder_eq_prod, Real.log_mul (by positivity) hprod.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod fun p _ ↦ ((hf p).1 m).ne', add_div, add_div, Finset.sum_div]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ ↦ rfl)
  push_cast
  field_simp
  ring

end Ising
