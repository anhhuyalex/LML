/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Sobolev
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Recursive inequalities for the moments of a function of independent variables

Let `Z` be a function of independent variables, let `m` be a real number and `Y = (Z - m)₊`. The
`Φ`-Sobolev inequality for `Φ x = x ^ (q / α)` and the function `Y ^ α` bounds the moment `E Y ^ q`
by `(E Y ^ α) ^ (q / α)` and a term with the increments of `Z` and the lower power `Y ^ (q - 2)`.
These are generalized Efron–Stein inequalities: the variance is the case `q = 2`, `α = 1`.

## Main results

* `MeasureTheory.ofReal_integral_posPart_rpow_sub_le`: the inequality with an independent copy of
  each coordinate.
* `MeasureTheory.ofReal_integral_posPart_rpow_sub_le_of_le`: the inequality with functions
  `Z' i ≤ Z` that do not depend on the coordinate `i`.
* `MeasureTheory.integral_posPart_pow_three_counterexample`: the condition `Z' i ≤ Z` is needed.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemmas 15.1 and 15.2.
-/

public section

open Set Function
open scoped ENNReal

/-- A power with an exponent `β ≥ 1` of the positive part is Lipschitz below `w`, with the constant
its derivative at `w`. -/
theorem Real.abs_max_sub_rpow_sub_le {β : ℝ} (hβ : 1 ≤ β) (m : ℝ) {u v w : ℝ} (hu : u ≤ w)
    (hv : v ≤ w) : |max (v - m) 0 ^ β - max (u - m) 0 ^ β| ≤
      β * max (w - m) 0 ^ (β - 1) * |v - u| := by
  have hw : (0 : ℝ) ≤ max (w - m) 0 := le_max_right _ _
  have h := (convexOn_rpow hβ).abs_sub_le_of_monotoneOn
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)) (mem_Ici.2 hw)
    (Real.hasDerivAt_rpow_const (.inr hβ)).hasDerivWithinAt
    (max (u - m) 0) ⟨le_max_right _ _, max_le_max_right 0 (by linarith)⟩
    (max (v - m) 0) ⟨le_max_right _ _, max_le_max_right 0 (by linarith)⟩
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using abs_max_sub_max_le_abs (v - m) (u - m) 0

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {Z : (∀ i, X i) → ℝ} {q α m : ℝ}

/-- A lower moment of a nonnegative function is finite. -/
private theorem integrable_rpow_of_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {Y : Ω → ℝ} (hY : ∀ x, 0 ≤ Y x) (hYm : Measurable Y) (hα : 0 ≤ α)
    (hαq : α ≤ q) (h : Integrable (fun x => Y x ^ q) ν) : Integrable (fun x => Y x ^ α) ν := by
  refine ((integrable_const 1).add h).mono' (hYm.pow_const α).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY x) α), Pi.add_apply]
  rcases le_total (Y x) 1 with h1 | h1
  · linarith [Real.rpow_le_one (hY x) h1 hα, Real.rpow_nonneg (hY x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hαq]

/-- **Generalized Efron–Stein inequality with an independent copy** (Boucheron, Lugosi and Massart,
second inequality of Lemma 15.1). Here `m` is any real number, in the book it is the mean of `Z`.
For the negative part replace `Z` by `-Z`. -/
theorem ofReal_integral_posPart_rpow_sub_le (hq : q / 2 ≤ α) (hαq : α ≤ q - 1) (hZ : Measurable Z)
    (hZq : Integrable (fun x => max (Z x - m) 0 ^ q) (Measure.pi μ)) :
    ENNReal.ofReal (∫ x, max (Z x - m) 0 ^ q ∂Measure.pi μ -
        (∫ x, max (Z x - m) 0 ^ α ∂Measure.pi μ) ^ (q / α)) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2 *
        (α * (q - α) * max (Z x - m) 0 ^ (q - 2))) ∂μ i ∂Measure.pi μ := by
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hY (x : ∀ i, X i) : 0 ≤ max (Z x - m) 0 := le_max_right _ _
  have hYm : Measurable fun x => max (Z x - m) 0 := (hZ.sub_const m).max measurable_const
  have e (x : ∀ i, X i) : (max (Z x - m) 0 ^ α) ^ (q / α) = max (Z x - m) 0 ^ q := by
    rw [← Real.rpow_mul (hY x), mul_div_cancel₀ _ hα0.ne']
  have e' (x : ∀ i, X i) : (max (Z x - m) 0 ^ α) ^ (q / α - 1) = max (Z x - m) 0 ^ (q - α) := by
    rw [← Real.rpow_mul (hY x)]
    congr 1
    field_simp
  have hqα1 : 1 ≤ q / α := (one_le_div hα0).2 (by linarith)
  have hqα2 : q / α ≤ 2 := (div_le_iff₀ hα0).2 (by linarith)
  have hab (x : ∀ i, X i) : α * max (Z x - m) 0 ^ (α - 1) *
      ((q - α) * max (Z x - m) 0 ^ (q - α - 1)) = α * (q - α) * max (Z x - m) 0 ^ (q - 2) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (hY x) (by linarith) (by linarith)]
    congr 2
    ring
  have hα := integrable_rpow_of_le hY hYm hα0.le (by linarith) hZq
  have hΦ := hasJointlyConvexBregman_rpow hqα1 hqα2
  have h := hΦ.ofReal_phiEntropy_pi_le_sum_lintegral_posPart_sq (μ := μ)
    (t := Ici 0) (ψ := fun x => x ^ (q / α - 1)) (c := 0)
    (F := fun x => max (Z x - m) 0 ^ α) (Z := Z) (a := fun x => α * max (Z x - m) 0 ^ (α - 1))
    (b := fun x => (q - α) * max (Z x - m) 0 ^ (q - α - 1))
    (Real.concaveOn_rpow (by linarith) (by linarith))
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)) subset_rfl (fun _ hx => hx)
    (fun x hx => ?_) (hYm.pow_const α) (fun x => Real.rpow_nonneg (hY x) α) hα
    (by simpa only [e] using hZq) (by simpa only [e'] using hYm.pow_const _) hZ
    (fun i x y hxy => ?_) (fun i x y hxy => ?_)
  · simpa only [phiEntropy_def, e, hab] using h
  · rw [add_zero, ← Real.rpow_one_add' hx (by linarith), add_sub_cancel]
  · have := Real.abs_max_sub_rpow_sub_le hα1 m hxy le_rfl
    rwa [abs_of_nonneg (sub_nonneg.2 hxy)] at this
  · have := Real.abs_max_sub_rpow_sub_le (β := q - α) (by linarith) m hxy le_rfl
    simp only [e']
    rwa [abs_of_nonneg (sub_nonneg.2 hxy)] at this

/-- **Generalized Efron–Stein inequality with functions of the other variables** (Boucheron, Lugosi
and Massart, first inequality of Lemma 15.1, and Lemma 15.2 for `m = 0` and `Z' i ≥ 0`). The
condition `Z' i ≤ Z` is missing in Lemma 15.1; see
`integral_posPart_pow_three_counterexample`. -/
theorem ofReal_integral_posPart_rpow_sub_le_of_le (hq : q / 2 ≤ α) (hαq : α ≤ q - 1)
    (hZ : Measurable Z) (hZq : Integrable (fun x => max (Z x - m) 0 ^ q) (Measure.pi μ))
    {Z' : ι → (∀ i, X i) → ℝ} (hZ' : ∀ i, Measurable (Z' i)) (hle : ∀ i x, Z' i x ≤ Z x)
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) :
    ENNReal.ofReal (∫ x, max (Z x - m) 0 ^ q ∂Measure.pi μ -
        (∫ x, max (Z x - m) 0 ^ α ∂Measure.pi μ) ^ (q / α)) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((Z x - Z' i x) ^ 2 *
        (q * (q - α) / 2 * max (Z x - m) 0 ^ (q - 2))) ∂Measure.pi μ := by
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hY (z : ℝ) : 0 ≤ max (z - m) 0 := le_max_right _ _
  have hYm {W : (∀ i, X i) → ℝ} (hW : Measurable W) : Measurable fun x => max (W x - m) 0 :=
    (hW.sub_const m).max measurable_const
  have e (z : ℝ) : (max (z - m) 0 ^ α) ^ (q / α) = max (z - m) 0 ^ q := by
    rw [← Real.rpow_mul (hY z), mul_div_cancel₀ _ hα0.ne']
  have e' (z : ℝ) : (max (z - m) 0 ^ α) ^ (q / α - 1) = max (z - m) 0 ^ (q - α) := by
    rw [← Real.rpow_mul (hY z)]
    congr 1
    field_simp
  have hqα1 : 1 ≤ q / α := (one_le_div hα0).2 (by linarith)
  have hqα2 : q / α ≤ 2 := (div_le_iff₀ hα0).2 (by linarith)
  have hab (z : ℝ) : α * max (z - m) 0 ^ (α - 1) *
      (q / α * ((q - α) * max (z - m) 0 ^ (q - α - 1))) =
        q * (q - α) * max (z - m) 0 ^ (q - 2) := by
    rw [show q - 2 = α - 1 + (q - α - 1) by ring,
      Real.rpow_add_of_nonneg (hY z) (by linarith) (by linarith)]
    field_simp
  have hα := integrable_rpow_of_le (fun x => hY (Z x)) (hYm hZ) hα0.le (by linarith) hZq
  have hΦ := hasJointlyConvexBregman_rpow hqα1 hqα2
  have h := hΦ.ofReal_phiEntropy_pi_le_sum_lintegral_sq (μ := μ)
    (g := fun y => q / α * y ^ (q / α - 1)) (fun x hx y hy => ?_)
    (η := fun z => max (z - m) 0 ^ α) (Z := Z) (Z' := Z')
    (a := fun x => α * max (Z x - m) 0 ^ (α - 1))
    (b := fun x => q / α * ((q - α) * max (Z x - m) 0 ^ (q - α - 1))) convex_univ
    (fun z _ => Real.rpow_nonneg (hY z) α) (fun _ => mem_univ _) (fun _ _ => mem_univ _) hZi
    ((hYm hZ).pow_const α) (by simpa only [e] using (hYm hZ).pow_const q)
    (fun i => (hYm (hZ' i)).pow_const α)
    (fun i => by simpa only [e] using (hYm (hZ' i)).pow_const q)
    (fun i => by simpa only [e'] using ((hYm (hZ' i)).pow_const _).const_mul _) hα
    (by simpa only [e] using hZq) (fun i x u hu v hv => ?_) (fun i x u hu v hv => ?_)
  · simp only [phiEntropy_def, e, hab] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => lintegral_congr fun x => ?_)
    congr 1
    ring
  · exact (convexOn_rpow hqα1).add_mul_sub_le_of_hasDerivWithinAt hy hx
      (Real.hasDerivAt_rpow_const (.inr hqα1)).hasDerivWithinAt
  · rw [uIcc_of_le (hle i x)] at hu hv
    exact Real.abs_max_sub_rpow_sub_le hα1 m hu.2 hv.2
  · rw [uIcc_of_le (hle i x)] at hu hv
    simp only [e']
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.abs_max_sub_rpow_sub_le (β := q - α) (by linarith) m hu.2 hv.2) (by linarith)

open TauCeti.Probability in
/-- **The condition `Z' i ≤ Z` is needed.** For one random sign `Z`, the constant `Z' = 1`, `q = 3`
and `α = 2` the first inequality of Lemma 15.1 of Boucheron, Lugosi and Massart fails: the increment
`Z - Z'` vanishes where `Z > E Z = 0`, but `E Y ^ 3 = 1 / 2` is larger than
`(E Y ^ 2) ^ (3 / 2) = (1 / 2) ^ (3 / 2)` for `Y = Z₊`. -/
theorem integral_posPart_pow_three_counterexample :
    (∫ x, max x 0 ^ (2 : ℝ) ∂rademacherMeasure) ^ (3 / 2 : ℝ) +
        3 * (3 - 2) / 2 * ∫ x, (x - 1) ^ 2 * max x 0 ^ (3 - 2 : ℝ) ∂rademacherMeasure <
      ∫ x, max x 0 ^ (3 : ℝ) ∂rademacherMeasure := by
  have h : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  simp only [integral_rademacherMeasure]
  norm_num at h ⊢
  linarith

end MeasureTheory
