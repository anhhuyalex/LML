/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianHarnack
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable

/-!
# The Parisi recursion at two starting points

The value of the Parisi recursion of a function `f` without regularity can vary quickly with the
starting point. This file compares the values at two points: if all the weights are made smaller at
`x'`, the value at `x'` is at most the value at `x` plus an error of order `(x - x')²`. The bound
does not depend on `f`. At every level it is the Harnack inequality for a Gaussian smoothing, with a
part of the shift; the earlier levels are monotone and commute with constants. For weights that are
multiplied by `1 - ε` the best distribution of the shift gives the error
`(x - x')² / (2 ε ∑ ζ p (δ p)²)`.

## Main results

* `SpinGlasses.parisiRecursion_le_add_sum_sq`: the comparison for any distribution of the shift.
* `SpinGlasses.parisiRecursion_one_sub_mul_le_add_sq_of_pos`: proportional weights.
* `SpinGlasses.parisiRecursion_one_sub_mul_le_add_sq`: the comparison after a first step that is a
  mean; the first standard deviations may also differ.
* `SpinGlasses.parisiRecursion_comp_add_mul`: an affine change of variables in the function.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {f : ℝ → ℝ}

/-- If a property holds almost surely at `x + a + δ G`, it holds almost surely at `x + δ G`, because
the two laws have the same null sets. If `δ = 0`, the shift `a` has to be `0`. -/
private theorem ae_gaussianReal_of_ae_add {P : ℝ → Prop} {δ a : ℝ} (hδ : δ = 0 → a = 0) (x : ℝ)
    (h : ∀ᵐ y ∂gaussianReal 0 1, P (x + a + δ * y)) : ∀ᵐ y ∂gaussianReal 0 1, P (x + δ * y) := by
  rcases eq_or_ne δ 0 with h0 | h0
  · simpa [h0, hδ h0] using h
  rw [← TauCeti.Probability.stdGaussian_real] at h ⊢
  exact (TauCeti.Probability.ae_add_smul_stdGaussian_iff x h0).2
    ((TauCeti.Probability.ae_add_smul_stdGaussian_iff (x + a) h0).1 h)

/-- **Harnack inequality for the Parisi recursion.** Let the weights `ζ` of the `r` levels be at
most `1`, and let `0 < ζ' p < ζ p` at every level. Let `f` and `exp f` be integrable at the end
points of the recursions from `x` and from `x + ∑ a p`, and let `a p = 0` at the levels with
`δ p = 0`. Then the value at `x` for the smaller weights `ζ'` is at most the value at `x + ∑ a p`
for the weights `ζ`, plus the sum of `(a p)² / (2 (δ p)² (ζ p - ζ' p))` over the levels. The shift
`∑ a p` can be distributed over the levels in any way. -/
theorem parisiRecursion_le_add_sum_sq (hf : Measurable f) :
    ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ a : ℕ → ℝ) {x : ℝ}, (∀ p < r, ζ p ≤ 1) →
      (∀ p < r, 0 < ζ' p) → (∀ p < r, ζ' p < ζ p) → (∀ p < r, δ p = 0 → a p = 0) →
      Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
        (gaussianReal 0 1) →
      Integrable (fun y => f (x + ∑ p ∈ Finset.range r, a p +
        √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) →
      Integrable (fun y => Real.exp (f (x + ∑ p ∈ Finset.range r, a p +
        √(∑ p ∈ Finset.range r, δ p ^ 2) * y))) (gaussianReal 0 1) →
      parisiRecursion f r ζ' δ x ≤ parisiRecursion f r ζ δ (x + ∑ p ∈ Finset.range r, a p) +
        ∑ p ∈ Finset.range r, a p ^ 2 / (2 * δ p ^ 2 * (ζ p - ζ' p))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [parisiRecursion_zero]
  | r + 1, ζ, ζ', δ, a, x, h1, h0, hlt, hδ, hi, he, hi', he' => by
    have hζ : ∀ p < r + 1, ζ p ∈ Set.Icc (0 : ℝ) 1 := fun p h =>
      ⟨((h0 p h).trans (hlt p h)).le, h1 p h⟩
    have hζ' : ∀ p < r + 1, ζ' p ∈ Set.Icc (0 : ℝ) 1 := fun p h =>
      ⟨(h0 p h).le, (hlt p h).le.trans (h1 p h)⟩
    have hsum : x + ∑ p ∈ Finset.range (r + 1), a p =
        x + a 0 + ∑ p ∈ Finset.range r, a (p + 1) := by
      rw [Finset.sum_range_succ', add_comm (∑ p ∈ Finset.range r, a (p + 1)), add_assoc]
    have hsq := sq_sqrt_sum_range_succ r δ
    have h4 := ((parisiRecursion_mem_Icc_of_integrable hf δ hζ' hi he).2 r rfl).2
    have h5 := (parisiRecursion_mem_Icc_of_integrable hf δ hζ hi' he').2 r rfl
    rw [hsum] at hi' he' h5 ⊢
    set A := ∑ p ∈ Finset.range r, a (p + 1) with hA
    set E := ∑ p ∈ Finset.range r, a (p + 1) ^ 2 / (2 * δ (p + 1) ^ 2 * (ζ (p + 1) - ζ' (p + 1)))
    set U := parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1) with hU
    have e1 (y : ℝ) : x + a 0 + δ 0 * y + A = x + a 0 + A + δ 0 * y := by ring
    have h6 := integrable_exp_mul_of_integrable_exp h5.2 (hζ 0 r.succ_pos)
    have h7 : Integrable (fun y => Real.exp (ζ 0 * (U (x + a 0 + δ 0 * y + A) + E)))
        (gaussianReal 0 1) := by
      simpa only [e1, mul_add, Real.exp_add] using h6.mul_const _
    obtain ⟨h8, hstep⟩ := logMeanExp_comp_add_mul_gaussianReal_le (f := fun w => U (w + A) + E)
      (h0 0 r.succ_pos) (hlt 0 r.succ_pos) (hδ 0 r.succ_pos) x h7
    have hne (_ : ζ 0 = 0) : Integrable (fun y => U (x + a 0 + A + δ 0 * y)) (gaussianReal 0 1) :=
      h5.1
    have hne' : ζ' 0 ≠ 0 := (h0 0 r.succ_pos).ne'
    simp only [e1] at hstep
    rw [logMeanExp_add_const hne h6] at hstep
    rw [parisiRecursion_succ, parisiRecursion_succ, Finset.sum_range_succ', ← add_assoc]
    refine (logMeanExp_le_logMeanExp (fun h => absurd h hne')
      (integrable_exp_mul_of_integrable_exp h4 (hζ' 0 r.succ_pos)) (fun h => absurd h hne') h8
      ?_).trans hstep
    have k3 := ae_gaussianReal_of_ae_add (P := fun w => Integrable (fun z => f (w + A +
      √(∑ p ∈ Finset.range r, δ (p + 1) ^ 2) * z)) (gaussianReal 0 1)) (hδ 0 r.succ_pos) x
      (by simpa only [e1] using
        (integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq hi').1.prod_right_ae)
    have k4 := ae_gaussianReal_of_ae_add (P := fun w => Integrable (fun z => Real.exp
      (f (w + A + √(∑ p ∈ Finset.range r, δ (p + 1) ^ 2) * z))) (gaussianReal 0 1))
      (hδ 0 r.succ_pos) x (by simpa only [e1] using
        (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq he').1.prod_right_ae)
    filter_upwards [k3, k4,
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf hsq hi).1.prod_right_ae,
      (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp hsq he).1.prod_right_ae]
      with y k3 k4 k1 k2
    exact parisiRecursion_le_add_sum_sq hf (fun p => δ (p + 1)) (fun p => a (p + 1))
      (fun p h => h1 _ (Nat.succ_lt_succ h)) (fun p h => h0 _ (Nat.succ_lt_succ h))
      (fun p h => hlt _ (Nat.succ_lt_succ h)) (fun p h => hδ _ (Nat.succ_lt_succ h)) k1 k2 k3 k4

/-- **Harnack inequality for proportional weights:** if positive weights `ζ` are multiplied by
`1 - ε`, the value at `x'` is at most the value at `x` for the weights `ζ`, plus
`(x - x')² / (2 ε ∑ ζ p (δ p)²)`. The part of the shift at the level `p` is proportional to
`ζ p (δ p)²`. -/
theorem parisiRecursion_one_sub_mul_le_add_sq_of_pos (hf : Measurable f) {r : ℕ} {ζ δ : ℕ → ℝ}
    {x x' ε : ℝ} (hζ : ∀ p < r, ζ p ∈ Set.Ioc (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpos : 0 < ∑ p ∈ Finset.range r, ζ p * δ p ^ 2)
    (hi : Integrable (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
      (gaussianReal 0 1))
    (hi' : Integrable (fun y => f (x' + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1))
    (he' : Integrable (fun y => Real.exp (f (x' + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)))
      (gaussianReal 0 1)) :
    parisiRecursion f r (fun p => (1 - ε) * ζ p) δ x' ≤ parisiRecursion f r ζ δ x +
      (x - x') ^ 2 / (2 * ε * ∑ p ∈ Finset.range r, ζ p * δ p ^ 2) := by
  set W := ∑ p ∈ Finset.range r, ζ p * δ p ^ 2 with hW
  have hsum : x' + ∑ p ∈ Finset.range r, (x - x') / W * (ζ p * δ p ^ 2) = x := by
    rw [← Finset.mul_sum, ← hW, div_mul_cancel₀ _ hpos.ne']
    ring
  have key := parisiRecursion_le_add_sum_sq hf (ζ := ζ) (ζ' := fun p => (1 - ε) * ζ p) δ
    (fun p => (x - x') / W * (ζ p * δ p ^ 2)) (x := x') (fun p h => (hζ p h).2)
    (fun p h => mul_pos (sub_pos.2 hε1) (hζ p h).1)
    (fun p h => mul_lt_of_lt_one_left (hζ p h).1 (by linarith))
    (fun p _ h => by simp [h]) hi' he' (by rwa [hsum]) (by rwa [hsum])
  rw [hsum] at key
  refine key.trans_eq (congrArg _ ?_)
  have e : ∀ p ∈ Finset.range r, ((x - x') / W * (ζ p * δ p ^ 2)) ^ 2 /
      (2 * δ p ^ 2 * (ζ p - (1 - ε) * ζ p)) = (x - x') ^ 2 / (2 * ε * W ^ 2) * (ζ p * δ p ^ 2) :=
    fun p hp => by
      have h1 := (hζ p (Finset.mem_range.1 hp)).1.ne'
      rcases eq_or_ne (δ p) 0 with h2 | h2
      · simp [h2]
      have h3 : ζ p - (1 - ε) * ζ p = ε * ζ p := by ring
      rw [h3]
      field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← hW]
  field_simp

/-- **Harnack inequality after an averaged first step.** Let the first weight be `0`, so that the
first step is a mean, and let the recursions from `x` and from `x'` have the standard deviations
`δ` and `δ'`, which agree except at the first level. Let `0 < ε < 1`. If the weights for `x'` are
multiplied by `1 - ε`, the value at `x'` is at most the value at `x` plus an error, which is the
mean square `(x - x')² + (δ 0 - δ' 0)²` of the difference of the two points after the first step,
divided by `2 ε ∑ ζ p (δ p)²`. The integrability conditions are the ones at the end points of the
two recursions. -/
theorem parisiRecursion_one_sub_mul_le_add_sq (hf : Measurable f) {r : ℕ} {ζ δ δ' : ℕ → ℝ}
    {x x' ε : ℝ} (hζ0 : ζ 0 = 0) (hζ : ∀ p < r, ζ (p + 1) ∈ Set.Ioc (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ' : ∀ p < r, δ' (p + 1) = δ (p + 1))
    (hpos : 0 < ∑ p ∈ Finset.range (r + 1), ζ p * δ p ^ 2)
    (hi : Integrable (fun y => f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y))
      (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f (x + √(∑ p ∈ Finset.range (r + 1), δ p ^ 2) * y)))
      (gaussianReal 0 1))
    (hi' : Integrable (fun y => f (x' + √(∑ p ∈ Finset.range (r + 1), δ' p ^ 2) * y))
      (gaussianReal 0 1))
    (he' : Integrable (fun y => Real.exp (f (x' + √(∑ p ∈ Finset.range (r + 1), δ' p ^ 2) * y)))
      (gaussianReal 0 1)) :
    parisiRecursion f (r + 1) (fun p => (1 - ε) * ζ p) δ' x' ≤ parisiRecursion f (r + 1) ζ δ x +
      ((x - x') ^ 2 + (δ 0 - δ' 0) ^ 2) /
        (2 * ε * ∑ p ∈ Finset.range (r + 1), ζ p * δ p ^ 2) := by
  obtain ⟨hε0, hε1⟩ := hε
  set W := ∑ p ∈ Finset.range (r + 1), ζ p * δ p ^ 2 with hW
  have hW' : W = ∑ p ∈ Finset.range r, ζ (p + 1) * δ (p + 1) ^ 2 := by
    simp [hW, Finset.sum_range_succ', hζ0]
  have hw : ∀ p < r + 1, ζ p ∈ Set.Icc (0 : ℝ) 1 := fun p h => by
    rcases p with _ | p
    · simp [hζ0]
    · exact Set.Ioc_subset_Icc_self (hζ p (Nat.lt_of_succ_lt_succ h))
  have hw' : ∀ p < r + 1, (1 - ε) * ζ p ∈ Set.Icc (0 : ℝ) 1 := fun p h =>
    ⟨mul_nonneg (sub_pos.2 hε1).le (hw p h).1,
      (mul_le_of_le_one_left (hw p h).1 (by linarith)).trans (hw p h).2⟩
  have h2 := ((parisiRecursion_mem_Icc_of_integrable hf δ' hw' hi' he').2 _ rfl).1
  have h3 := ((parisiRecursion_mem_Icc_of_integrable hf δ hw hi he).2 _ rfl).1
  have hsq : Integrable (fun y => (x - x' + (δ 0 - δ' 0) * y) ^ 2) (gaussianReal 0 1) :=
    ((memLp_const _).add ((memLp_id_gaussianReal 2).const_mul _)).integrable_sq
  have hs : ∑ p ∈ Finset.range r, δ' (p + 1) ^ 2 = ∑ p ∈ Finset.range r, δ (p + 1) ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [hδ' p (Finset.mem_range.1 hp)]
  have e1 := sq_sqrt_sum_range_succ r δ
  have e2 := sq_sqrt_sum_range_succ r δ'
  rw [hs] at e2
  have e3 : ∫ y, (x - x' + (δ 0 - δ' 0) * y) ^ 2 ∂gaussianReal 0 1 =
      (x - x') ^ 2 + (δ 0 - δ' 0) ^ 2 := by
    rw [integral_add_mul_sq_gaussianReal]
    simp
  simp only [parisiRecursion_succ, hζ0, mul_zero, logMeanExp_zero]
  rw [← e3, ← integral_div, ← integral_add h3 (hsq.div_const (2 * ε * W))]
  refine integral_mono_ae h2 (h3.add (hsq.div_const (2 * ε * W))) ?_
  filter_upwards [
    (integrable_and_integral_comp_add_mul_prod_gaussianReal hf e2 hi').1.prod_right_ae,
    (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp e2 he').1.prod_right_ae,
    (integrable_and_integral_comp_add_mul_prod_gaussianReal hf e1 hi).1.prod_right_ae,
    (integrable_and_integral_comp_add_mul_prod_gaussianReal hf.exp e1 he).1.prod_right_ae]
    with y k1 k2 k3 k4
  exact (congrFun (parisiRecursion_congr f (fun _ _ => rfl) hδ') _).trans_le
    (parisiRecursion_one_sub_mul_le_add_sq_of_pos hf hζ hε0 hε1 (hW' ▸ hpos) k3 k4 k1 k2
      |>.trans_eq (by rw [← hW']; ring_nf))

/-- **The recursion of a function after an affine change of variables** is the recursion with
rescaled standard deviations from the image of the starting point. -/
theorem parisiRecursion_comp_add_mul (f : ℝ → ℝ) (b c : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
    parisiRecursion (fun y => f (b + c * y)) r ζ δ x =
      parisiRecursion f r ζ (fun p => c * δ p) (b + c * x)
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    simp only [parisiRecursion_succ, parisiRecursion_comp_add_mul f b c r, mul_add, mul_assoc,
      add_assoc]

end SpinGlasses
