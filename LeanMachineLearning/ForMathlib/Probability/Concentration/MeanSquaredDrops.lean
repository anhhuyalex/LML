/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import LeanMachineLearning.ForMathlib.Probability.MartingaleLogSobolev
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint

/-!
# The upper tail of a function with small mean squared drops

Let `f` be a function on a product of finite probability spaces whose factors satisfy the
logarithmic Sobolev inequality `α Ent (g²) ≤ Var g`. Suppose that at every point the sum over the
coordinates of the mean squared drops of `f`, when one coordinate is resampled, is at most `v`. Then
the upper tail of `f` is that of a normal variable with the variance `v / (2 α)`.

For independent signs `α = 1 / 2`, and resampling a sign changes it with probability `1 / 2`. So if
the sum of the squared drops under the change of one sign is at most `v`, then
`ℙ(f ≥ E f + t) ≤ exp (-t² / v)`.

## Main results

* `ProbabilityTheory.mul_entropy_exp_pi_le_of_drop_le`: the bound for the entropy of `exp (s f)`.
* `ProbabilityTheory.hasSubgammaMGF_sub_integral_pi_of_drop_le`: the bound for the exponential
  moments.
* `ProbabilityTheory.measureReal_integral_add_le_le_exp_of_flip_drop_le`: independent signs.
* `ProbabilityTheory.exists_flip_drop_le_and_exp_lt_measureReal`: the lower tail does not satisfy
  the same bound.

## Implementation notes

The book claims the bound for both tails, under the hypothesis on the drops alone. This is false for
the lower tail. For five signs let `f x` depend only on the number `d` of signs equal to `1`, with
an increment of about `1 / √d` from `d - 1` to `d`. The sum of the squared drops is at most one, but
`f` is smaller than `E f - 1.92` with probability `1 / 32 > exp (-1.92²)`. The bound for the lower
tail holds if the drops of `-f` are small, by the theorem for `-f`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 5.3.
-/

public section

open Finset Function MeasureTheory
open Real (exp exp_add exp_natCast_mul one_sub_le_exp_neg twoPointConstant_half lt_log_iff_exp_lt
  log_inv log_pow log_two_lt_d9)
open scoped NNReal

namespace ProbabilityTheory

/-- The drops of `exp (s a / 2)` in terms of those of `a`. -/
private theorem max_exp_sub_exp_sq_le {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    max (exp (s * a / 2) - exp (s * b / 2)) 0 ^ 2 ≤
      s ^ 2 / 4 * max (a - b) 0 ^ 2 * exp (s * a) := by
  have h : max (exp (s * a / 2) - exp (s * b / 2)) 0 ≤
      s / 2 * max (a - b) 0 * exp (s * a / 2) := by
    refine max_le ?_ (by positivity)
    have h1 : exp (s * b / 2) = exp (s * a / 2) * exp (-(s / 2 * (a - b))) := by
      rw [← exp_add]
      ring_nf
    have h2 := one_sub_le_exp_neg (s / 2 * (a - b))
    have h3 : s / 2 * (a - b) ≤ s / 2 * max (a - b) 0 := by
      gcongr
      exact le_max_left _ _
    calc exp (s * a / 2) - exp (s * b / 2)
        = (1 - exp (-(s / 2 * (a - b)))) * exp (s * a / 2) := by rw [h1]; ring
      _ ≤ _ := by gcongr; linarith
  refine (pow_le_pow_left₀ (le_max_right _ _) h 2).trans_eq ?_
  rw [mul_pow, mul_pow, div_pow, ← exp_natCast_mul]
  push_cast
  ring_nf

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] {α : ℝ} {f V : (∀ i, T i) → ℝ}

/-- **The entropy under a bound for the mean squared drops.** If every factor satisfies the
logarithmic Sobolev inequality `α Ent (g²) ≤ Var g`, and `V` bounds the sum of the mean squared
drops of `f`, then `α Ent (exp (s f)) ≤ s² / 4 E[V exp (s f)]` for `s ≥ 0`. -/
theorem mul_entropy_exp_pi_le_of_drop_le (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    (hV : ∀ x, ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i ≤ V x) {s : ℝ} (hs : 0 ≤ s) :
    α * (Measure.pi π).entropy (fun x ↦ exp (s * f x)) ≤
      s ^ 2 / 4 * ∫ x, V x * exp (s * f x) ∂Measure.pi π := by
  have hsq (x) : exp (s * f x / 2) ^ 2 = exp (s * f x) := by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  have key := mul_entropy_sq_pi_le π hα h fun x ↦ exp (s * f x / 2)
  simp only [hsq, integral_sub_coordAverage_sq_eq_integral_sq_max] at key
  refine key.trans ?_
  rw [← integral_finsetSum _ fun i _ ↦ .of_finite, ← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun x ↦ ?_
  calc ∑ i, ∫ t, max (exp (s * f x / 2) - exp (s * f (update x i t) / 2)) 0 ^ 2 ∂π i
      ≤ ∑ i, ∫ t, s ^ 2 / 4 * exp (s * f x) * max (f x - f (update x i t)) 0 ^ 2 ∂π i :=
        sum_le_sum fun i _ ↦ integral_mono .of_finite .of_finite fun t ↦
          (max_exp_sub_exp_sq_le hs _ _).trans_eq (by ring)
    _ = s ^ 2 / 4 * exp (s * f x) * ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i := by
        simp only [integral_const_mul, mul_sum]
    _ ≤ s ^ 2 / 4 * exp (s * f x) * V x := by gcongr; exact hV x
    _ = _ := by ring

/-- **The exponential moments under a bound for the mean squared drops.** If every factor satisfies
the logarithmic Sobolev inequality `α Ent (g²) ≤ Var g`, and the sum of the mean squared drops of
`f` is at most `v` everywhere, then `E exp (t (f - E f)) ≤ exp (t² v / (4 α))` for `t ≥ 0`. -/
theorem hasSubgammaMGF_sub_integral_pi_of_drop_le {α v : ℝ≥0} (hα : α ≠ 0)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i])
    (hv : ∀ x, ∑ i, ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i ≤ v) :
    TauCeti.HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi π) (v / (2 * α)) 0
      (Measure.pi π) := by
  refine TauCeti.hasSubgammaMGF_zero_of_entropy_le .of_finite (fun _ _ ↦ .of_finite) fun t ht ↦ ?_
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hα)
  refine le_of_mul_le_mul_left
    ((mul_entropy_exp_pi_le_of_drop_le π α.coe_nonneg h hv ht.le).trans_eq ?_) hα'
  rw [integral_const_mul]
  push_cast
  field

end Product

section Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (π : ι → Measure Bool)
  [∀ i, IsProbabilityMeasure (π i)]

/-- **The upper tail of a function of independent signs** (Boucheron, Lugosi and Massart, Theorem
5.3). If the sum of the squared drops of `f` when one sign is changed is at most `v`, then
`ℙ(f ≥ E f + t) ≤ exp (-t² / v)` for `t ≥ 0`. -/
theorem measureReal_integral_add_le_le_exp_of_flip_drop_le (hπ : ∀ i, (π i).real {true} = 1 / 2)
    {f : (ι → Bool) → ℝ} {v : ℝ≥0}
    (hv : ∀ x, ∑ i, max (f x - f (update x i (!x i))) 0 ^ 2 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi π).real {x | ∫ y, f y ∂Measure.pi π + t ≤ f x} ≤ exp (-(t ^ 2 / v)) := by
  have hπ' (i) : (π i).real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := π i)
    linarith [hπ i]
  have hlog (i) (g : Bool → ℝ) :
      ((1 / 2 : ℝ≥0) : ℝ) * (π i).entropy (fun x ↦ g x ^ 2) ≤ Var[g; π i] := by
    simpa [hπ', twoPointConstant_half] using (π i).twoPointConstant_mul_entropy_sq_le_variance g
  have hdrop (x) (i) : ∫ t, max (f x - f (update x i t)) 0 ^ 2 ∂π i =
      max (f x - f (update x i (!x i))) 0 ^ 2 / 2 := by
    simp [integral_update_bool_eq_half_add (hπ i) (fun y ↦ max (f x - f y) 0 ^ 2)]
  have key := (hasSubgammaMGF_sub_integral_pi_of_drop_le π (f := f) (v := v / 2) (by simp) hlog
    fun x ↦ by
      simp only [hdrop, ← sum_div]
      push_cast
      exact div_le_div_of_nonneg_right (hv x) zero_le_two).measureReal_ge_le ht
  simp only [le_sub_iff_add_le'] at key
  refine key.trans_eq ?_
  push_cast
  congr 3
  ring

/-- **The lower tail in the book is false.** For five independent signs there is a function whose
squared drops have a sum of at most one everywhere, but whose lower tail is larger than
`exp (-t²)` for some `t > 0`. -/
theorem exists_flip_drop_le_and_exp_lt_measureReal (π : Fin 5 → Measure Bool)
    [∀ i, IsProbabilityMeasure (π i)] (hπ : ∀ i, (π i).real {true} = 1 / 2) :
    ∃ (f : (Fin 5 → Bool) → ℝ) (t : ℝ), 0 < t ∧
      (∀ x, ∑ i, max (f x - f (update x i (!x i))) 0 ^ 2 ≤ 1) ∧
      exp (-t ^ 2) < (Measure.pi π).real {x | f x < ∫ y, f y ∂Measure.pi π - t} := by
  have hπ' (i) : (π i).real {false} = 1 / 2 := by
    have := probReal_singleton_true_eq_one_sub (μ := π i)
    linarith [hπ i]
  have hpt (x : Fin 5 → Bool) : (Measure.pi π).real {x} = 1 / 32 := by
    have h (i) : (π i).real {x i} = 1 / 2 := by cases x i <;> simp [hπ, hπ']
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [← measureReal_def, h, prod_const, card_univ, Fintype.card_fin]
    norm_num
  -- the values of the function at the points with `0, …, 5` signs equal to one, times `100`
  let g : (Fin 5 → Bool) → ℤ := fun x ↦ ![0, 100, 170, 227, 277, 321] (∑ i, if x i then 1 else 0)
  have hdrop : ∀ x, ∑ i, max (g x - g (update x i (!x i))) 0 ^ 2 ≤ 10000 := by decide +kernel
  have hsum : ∑ x, g x = 6176 := by decide +kernel
  have hg0 : g (fun _ ↦ false) = 0 := by decide +kernel
  refine ⟨fun x ↦ g x / 100, 48 / 25, by norm_num, fun x ↦ ?_, ?_⟩
  · have h1 (i) : max ((g x : ℝ) / 100 - g (update x i (!x i)) / 100) 0 ^ 2 =
        ((max (g x - g (update x i (!x i))) 0 ^ 2 : ℤ) : ℝ) / 10000 := by
      push_cast
      rw [← sub_div, ← zero_div (100 : ℝ), max_div_div_right (by norm_num), div_pow]
      norm_num
    simp only [h1, ← sum_div]
    rw [← Int.cast_sum, div_le_one (by norm_num)]
    exact_mod_cast hdrop x
  · have hE : ∫ y, (g y : ℝ) / 100 ∂Measure.pi π = 193 / 100 := by
      rw [integral_fintype .of_finite]
      simp only [hpt, smul_eq_mul, ← mul_sum, ← sum_div]
      rw [← Int.cast_sum, hsum]
      norm_num
    have hlog : exp (-(48 / 25 : ℝ) ^ 2) < 1 / 32 := by
      rw [← lt_log_iff_exp_lt (by norm_num), one_div, log_inv]
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
      push_cast
      linarith [log_two_lt_d9]
    refine hlog.trans_le ((hpt fun _ ↦ false).ge.trans (measureReal_mono ?_))
    simp only [Set.singleton_subset_iff, Set.mem_ofPred_eq, hE, hg0]
    norm_num

end Signs

end ProbabilityTheory
