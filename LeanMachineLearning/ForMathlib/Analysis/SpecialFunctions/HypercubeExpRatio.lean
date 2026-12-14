/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverage
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ratios of exponential averages over the hypercube

Let `E σ ε` be a real function of a configuration `σ ∈ {-1, 1}^ι` and an auxiliary index `ε`
whose dependence on each coordinate `σ i` is bounded: changing `σ i` changes `E σ ε` by at most
`o i`. For means `x ∈ [-1, 1]^ι` and weights `|w ε| ≤ 1`, the ratio
`⟨∑_ε w ε e^{E · ε}⟩_x / ⟨∑_ε e^{E · ε}⟩_x` of averages over the product measure `λ_x` is
Lipschitz in `x` with coordinatewise constant `o i e^{o i}`
(`abs_div_sum_prod_sum_mul_exp_sub_le`). This is Talagrand's Lemma 6.3.3, in integrated form: for
the Gibbs-type ratio `⟨Av ε ℰ_r⟩_x / ⟨Av ℰ_r⟩_x` of (6.51), `ε = ±1`, `w ε = ε` and a term
`θ_j` of oscillation at most `2 S_j` in each of its variables gives
`o i = 2 S_j`, that is the constant `2 S_j e^{2 S_j}` of (6.57).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.3.3 and (6.57).
-/

@[expose] public section

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_exp_pos [Nonempty κ] (E : (ι → ℤˣ) → κ → ℝ) (σ : ι → ℤˣ) :
    0 < ∑ ε, Real.exp (E σ ε) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_sum_mul_exp_le {w : κ → ℝ} (hw : ∀ ε, |w ε| ≤ 1) (E : (ι → ℤˣ) → κ → ℝ)
    (σ : ι → ℤˣ) : |∑ ε, w ε * Real.exp (E σ ε)| ≤ ∑ ε, Real.exp (E σ ε) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hw ε)

omit [Fintype ι] [Fintype κ] in
/-- The discrete derivative in the `i`-th sign of `exp ∘ E` is at most `(o i / 2) e^{o i}` times
`exp (E η ε)`, when changing one coordinate `σ i` changes `E` by at most `o i`. -/
theorem abs_exp_update_sub_div_two_le {E : (ι → ℤˣ) → κ → ℝ} {o : ι → ℝ}
    (hE : ∀ i η a b ε, |E (Function.update η i a) ε - E (Function.update η i b) ε| ≤ o i)
    (i : ι) (η : ι → ℤˣ) (ε : κ) :
    |(Real.exp (E (Function.update η i 1) ε) - Real.exp (E (Function.update η i (-1)) ε)) / 2| ≤
      o i / 2 * Real.exp (o i) * Real.exp (E η ε) := by
  have h1 := hE i η 1 (η i) ε
  have h2 := hE i η (-1) (η i) ε
  have h3 := hE i η 1 (-1) ε
  rw [Function.update_eq_self] at h1 h2
  have h := Real.abs_exp_sub_exp_le_of_abs_le (u := E (Function.update η i 1) ε - E η ε)
    (v := E (Function.update η i (-1)) ε - E η ε) (M := o i) h1 h2
  have hsplit : Real.exp (E (Function.update η i 1) ε) -
      Real.exp (E (Function.update η i (-1)) ε) =
      Real.exp (E η ε) * (Real.exp (E (Function.update η i 1) ε - E η ε) -
        Real.exp (E (Function.update η i (-1)) ε - E η ε)) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  rw [hsplit, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_two]
  have hd : |E (Function.update η i 1) ε - E η ε -
      (E (Function.update η i (-1)) ε - E η ε)| ≤ o i := by
    rw [sub_sub_sub_cancel_right]; exact h3
  calc Real.exp (E η ε) * |Real.exp (E (Function.update η i 1) ε - E η ε) -
        Real.exp (E (Function.update η i (-1)) ε - E η ε)| / 2
      ≤ Real.exp (E η ε) * (Real.exp (o i) * o i) / 2 := by
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by ring

omit [Fintype ι] in
/-- The discrete derivative in the `i`-th sign of `∑_ε w ε exp (E · ε)` is at most
`(o i / 2) e^{o i} ∑_ε exp (E η ε)` when `|w| ≤ 1`. -/
theorem abs_sum_mul_exp_update_sub_div_two_le {E : (ι → ℤˣ) → κ → ℝ} {o : ι → ℝ}
    (hE : ∀ i η a b ε, |E (Function.update η i a) ε - E (Function.update η i b) ε| ≤ o i)
    {w : κ → ℝ} (hw : ∀ ε, |w ε| ≤ 1) (i : ι) (η : ι → ℤˣ) :
    |(∑ ε, w ε * Real.exp (E (Function.update η i 1) ε) -
      ∑ ε, w ε * Real.exp (E (Function.update η i (-1)) ε)) / 2| ≤
      o i / 2 * Real.exp (o i) * ∑ ε, Real.exp (E η ε) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ => ?_)
  rw [← mul_sub, mul_div_assoc, abs_mul]
  calc |w ε| * |(Real.exp (E (Function.update η i 1) ε) -
        Real.exp (E (Function.update η i (-1)) ε)) / 2|
      ≤ 1 * (o i / 2 * Real.exp (o i) * Real.exp (E η ε)) :=
        mul_le_mul (hw ε) (abs_exp_update_sub_div_two_le hE i η ε) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Lemma 6.3.3, integrated form.** Let `E σ ε` change by at most `o i` when one coordinate
`σ i` is changed, and let `|w ε| ≤ 1`. For means `x, y ∈ [-1, 1]^ι` the ratios of the averages
`⟨∑_ε w ε e^{E · ε}⟩ / ⟨∑_ε e^{E · ε}⟩` under `λ_x` and `λ_y` differ by at most
`∑ i, o i e^{o i} |x i - y i|`. -/
theorem abs_div_sum_prod_sum_mul_exp_sub_le [Nonempty κ] {w : κ → ℝ} (hw : ∀ ε, |w ε| ≤ 1)
    {E : (ι → ℤˣ) → κ → ℝ} {o : ι → ℝ}
    (hE : ∀ i η a b ε, |E (Function.update η i a) ε - E (Function.update η i b) ε| ≤ o i)
    {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |(∑ σ : ι → ℤˣ, (∏ j, (1 + x j * ((σ j : ℤ) : ℝ)) / 2) *
          ∑ ε, w ε * Real.exp (E σ ε)) /
        (∑ σ : ι → ℤˣ, (∏ j, (1 + x j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε, Real.exp (E σ ε)) -
      (∑ σ : ι → ℤˣ, (∏ j, (1 + y j * ((σ j : ℤ) : ℝ)) / 2) *
          ∑ ε, w ε * Real.exp (E σ ε)) /
        (∑ σ : ι → ℤˣ, (∏ j, (1 + y j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε, Real.exp (E σ ε))| ≤
      ∑ i, o i * Real.exp (o i) * |x i - y i| := by
  have hpos := sum_exp_pos E
  have hg := abs_sum_mul_exp_le hw E
  have := abs_div_sum_prod_sub_le hx hy (g := fun σ => ∑ ε, w ε * Real.exp (E σ ε))
    (h := fun σ => ∑ ε, Real.exp (E σ ε)) (c := fun i => o i / 2 * Real.exp (o i)) hpos hg
    (fun i η => abs_sum_mul_exp_update_sub_div_two_le hE hw i η)
    (fun i η => by
      simpa using abs_sum_mul_exp_update_sub_div_two_le hE (w := fun _ => (1 : ℝ))
        (fun _ => by simp) i η)
  refine this.trans_eq (Finset.sum_congr rfl fun i _ => by ring)

/-- The ratio `⟨∑_ε w ε e^{E · ε}⟩_x / ⟨∑_ε e^{E · ε}⟩_x` of exponential averages is at most
`1` in absolute value when `|w ε| ≤ 1` and the means `x` lie in `[-1, 1]`. -/
theorem abs_div_sum_prod_sum_mul_exp_le_one [Nonempty κ] {w : κ → ℝ} (hw : ∀ ε, |w ε| ≤ 1)
    (E : (ι → ℤˣ) → κ → ℝ) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |(∑ σ : ι → ℤˣ, (∏ j, (1 + x j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε, w ε * Real.exp (E σ ε)) /
        (∑ σ : ι → ℤˣ, (∏ j, (1 + x j * ((σ j : ℤ) : ℝ)) / 2) * ∑ ε, Real.exp (E σ ε))| ≤ 1 := by
  have hpos := sum_exp_pos E
  have hg := abs_sum_mul_exp_le hw E
  rw [abs_div, abs_of_pos (sum_prod_mul_pos hx hpos), div_le_one (sum_prod_mul_pos hx hpos)]
  exact abs_sum_prod_mul_le hx hg
