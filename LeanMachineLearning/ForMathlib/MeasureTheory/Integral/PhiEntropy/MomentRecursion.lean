/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Sobolev
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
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
theorem Real.abs_max_rpow_sub_le {β u v w : ℝ} (hβ : 1 ≤ β) (hu : u ≤ w) (hv : v ≤ w) :
    |max v 0 ^ β - max u 0 ^ β| ≤ β * max w 0 ^ (β - 1) * |v - u| := by
  have h := (convexOn_rpow hβ).abs_sub_le_of_monotoneOn
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)) (mem_Ici.2 (le_max_right w 0))
    (Real.hasDerivAt_rpow_const (.inr hβ)).hasDerivWithinAt
    (max u 0) ⟨le_max_right _ _, max_le_max_right 0 hu⟩
    (max v 0) ⟨le_max_right _ _, max_le_max_right 0 hv⟩
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using abs_max_sub_max_le_abs v u 0

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {S w Z : (∀ i, X i) → ℝ} {q α : ℝ}

private theorem rpow_rpow_div {y : ℝ} (hy : 0 ≤ y) (hα : α ≠ 0) (q : ℝ) :
    (y ^ α) ^ (q / α) = y ^ q := by
  rw [← Real.rpow_mul hy, mul_div_cancel₀ _ hα]

private theorem rpow_rpow_div_sub_one {y : ℝ} (hy : 0 ≤ y) (hα : α ≠ 0) (q : ℝ) :
    (y ^ α) ^ (q / α - 1) = y ^ (q - α) := by
  rw [← Real.rpow_mul hy, mul_sub_one, mul_div_cancel₀ _ hα]

/-- **Generalized Efron–Stein inequality with an independent copy.** Suppose that a change of one
coordinate that decreases `Z` changes `S` by at most as much as `Z`, and that `S` is at most `w x`
before and after such a change.

The choices `S = w = Z - m` and `S = w = m - Z`, with `-Z` for `Z`, give the second and the third
inequality of Lemma 15.1 of Boucheron, Lugosi and Massart, where `m` is the mean of `Z`. The choice
`S = m - Z` and `w = m - Z + M`, where `M` bounds the decrease of `Z`, gives the second inequality
of their Lemma 15.3. -/
theorem ofReal_integral_posPart_rpow_sub_le (hq : q / 2 ≤ α) (hαq : α ≤ q - 1) (hS : Measurable S)
    (hSq : Integrable (fun x => max (S x) 0 ^ q) (Measure.pi μ)) (hZ : Measurable Z)
    (hSw : ∀ x, S x ≤ w x) (hSw' : ∀ i x y, Z (update x i y) ≤ Z x → S (update x i y) ≤ w x)
    (hSZ : ∀ i x y, Z (update x i y) ≤ Z x → |S x - S (update x i y)| ≤ Z x - Z (update x i y)) :
    ENNReal.ofReal (∫ x, max (S x) 0 ^ q ∂Measure.pi μ -
        (∫ x, max (S x) 0 ^ α ∂Measure.pi μ) ^ (q / α)) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2 *
        (α * (q - α) * max (w x) 0 ^ (q - 2))) ∂μ i ∂Measure.pi μ := by
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hY (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  have hYm : Measurable fun x => max (S x) 0 := hS.max measurable_const
  have e (z : ℝ) : (max z 0 ^ α) ^ (q / α) = max z 0 ^ q := rpow_rpow_div (hY z) hα0.ne' q
  have e' (z : ℝ) : (max z 0 ^ α) ^ (q / α - 1) = max z 0 ^ (q - α) :=
    rpow_rpow_div_sub_one (hY z) hα0.ne' q
  have hqα1 : 1 ≤ q / α := (one_le_div hα0).2 (by linarith)
  have hqα2 : q / α ≤ 2 := (div_le_iff₀ hα0).2 (by linarith)
  have hab (z : ℝ) : α * max z 0 ^ (α - 1) * ((q - α) * max z 0 ^ (q - α - 1)) =
      α * (q - α) * max z 0 ^ (q - 2) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (hY z) (by linarith) (by linarith)]
    congr 2
    ring
  have hLip {β : ℝ} (hβ : 1 ≤ β) (i : ι) (x : ∀ i, X i) (y : X i)
      (hxy : Z (update x i y) ≤ Z x) : |max (S x) 0 ^ β - max (S (update x i y)) 0 ^ β| ≤
        β * max (w x) 0 ^ (β - 1) * (Z x - Z (update x i y)) :=
    (Real.abs_max_rpow_sub_le hβ (hSw' i x y hxy) (hSw x)).trans <|
      mul_le_mul_of_nonneg_left (hSZ i x y hxy) (by positivity)
  have hα := (integral_rpow_le_integral_rpow_rpow hα0.le (by linarith)
    (.of_forall fun x => hY (S x)) hSq).1
  have hΦ := hasJointlyConvexBregman_rpow hqα1 hqα2
  have h := hΦ.ofReal_phiEntropy_pi_le_sum_lintegral_posPart_sq (μ := μ)
    (t := Ici 0) (ψ := fun x => x ^ (q / α - 1)) (c := 0)
    (F := fun x => max (S x) 0 ^ α) (Z := Z) (a := fun x => α * max (w x) 0 ^ (α - 1))
    (b := fun x => (q - α) * max (w x) 0 ^ (q - α - 1))
    (Real.concaveOn_rpow (by linarith) (by linarith))
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)) subset_rfl (fun _ hx => hx)
    (fun x hx => ?_) (hYm.pow_const α) (fun x => Real.rpow_nonneg (hY (S x)) α) hα
    (by simpa only [e] using hSq) (by simpa only [e'] using hYm.pow_const _) hZ (hLip hα1)
    (by simpa only [e'] using hLip (β := q - α) (by linarith))
  · simpa only [phiEntropy_def, e, hab] using h
  · rw [add_zero, ← Real.rpow_one_add' hx (by linarith), add_sub_cancel]

/-- **Generalized Efron–Stein inequality with functions of the other variables.** Let `S' i` not
depend on the coordinate `i`, and let `S` and all `S' i` be at most `w`.

The choice `S = w = Z - m` with `Z' i ≤ Z` gives the first inequality of Lemma 15.1 of Boucheron,
Lugosi and Massart, and for `m = 0` their Lemma 15.2. The condition `Z' i ≤ Z` is missing in
Lemma 15.1; see `integral_posPart_pow_three_counterexample`. The choice `S = m - Z` and
`w = m - Z + M`, where `Z - Z' i ≤ M`, gives the first inequality of their Lemma 15.3. -/
theorem ofReal_integral_posPart_rpow_sub_le_of_le (hq : q / 2 ≤ α) (hαq : α ≤ q - 1)
    (hS : Measurable S) (hSq : Integrable (fun x => max (S x) 0 ^ q) (Measure.pi μ))
    {S' : ι → (∀ i, X i) → ℝ} (hS' : ∀ i, Measurable (S' i))
    (hSi : ∀ i x y, S' i (update x i y) = S' i x) (hSw : ∀ x, S x ≤ w x)
    (hSw' : ∀ i x, S' i x ≤ w x) :
    ENNReal.ofReal (∫ x, max (S x) 0 ^ q ∂Measure.pi μ -
        (∫ x, max (S x) 0 ^ α ∂Measure.pi μ) ^ (q / α)) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((S x - S' i x) ^ 2 *
        (q * (q - α) / 2 * max (w x) 0 ^ (q - 2))) ∂Measure.pi μ := by
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hY (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  have hYm {W : (∀ i, X i) → ℝ} (hW : Measurable W) : Measurable fun x => max (W x) 0 :=
    hW.max measurable_const
  have e (z : ℝ) : (max z 0 ^ α) ^ (q / α) = max z 0 ^ q := rpow_rpow_div (hY z) hα0.ne' q
  have e' (z : ℝ) : (max z 0 ^ α) ^ (q / α - 1) = max z 0 ^ (q - α) :=
    rpow_rpow_div_sub_one (hY z) hα0.ne' q
  have hqα1 : 1 ≤ q / α := (one_le_div hα0).2 (by linarith)
  have hqα2 : q / α ≤ 2 := (div_le_iff₀ hα0).2 (by linarith)
  have hab (z : ℝ) : α * max z 0 ^ (α - 1) * (q / α * ((q - α) * max z 0 ^ (q - α - 1))) =
      q * (q - α) * max z 0 ^ (q - 2) := by
    rw [show q - 2 = α - 1 + (q - α - 1) by ring,
      Real.rpow_add_of_nonneg (hY z) (by linarith) (by linarith)]
    field_simp
  have hα := (integral_rpow_le_integral_rpow_rpow hα0.le (by linarith)
    (.of_forall fun x => hY (S x)) hSq).1
  have hΦ := hasJointlyConvexBregman_rpow hqα1 hqα2
  have h := hΦ.ofReal_phiEntropy_pi_le_sum_lintegral_sq (μ := μ)
    (g := fun y => q / α * y ^ (q / α - 1)) (fun x hx y hy => ?_)
    (η := fun z => max z 0 ^ α) (Z := S) (Z' := S')
    (a := fun x => α * max (w x) 0 ^ (α - 1))
    (b := fun x => q / α * ((q - α) * max (w x) 0 ^ (q - α - 1))) convex_univ
    (fun z _ => Real.rpow_nonneg (hY z) α) (fun _ => mem_univ _) (fun _ _ => mem_univ _) hSi
    ((hYm hS).pow_const α) (by simpa only [e] using (hYm hS).pow_const q)
    (fun i => (hYm (hS' i)).pow_const α)
    (fun i => by simpa only [e] using (hYm (hS' i)).pow_const q)
    (fun i => by simpa only [e'] using ((hYm (hS' i)).pow_const _).const_mul _) hα
    (by simpa only [e] using hSq) (fun i x u hu v hv => ?_) (fun i x u hu v hv => ?_)
  · simp only [phiEntropy_def, e, hab] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => lintegral_congr fun x => ?_)
    congr 1
    ring
  · exact (convexOn_rpow hqα1).add_mul_sub_le_of_hasDerivWithinAt hy hx
      (Real.hasDerivAt_rpow_const (.inr hqα1)).hasDerivWithinAt
  · exact Real.abs_max_rpow_sub_le hα1 (hu.2.trans (sup_le (hSw' i x) (hSw x)))
      (hv.2.trans (sup_le (hSw' i x) (hSw x)))
  · simp only [e']
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith), mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.abs_max_rpow_sub_le (β := q - α) (by linarith)
      (hu.2.trans (sup_le (hSw' i x) (hSw x))) (hv.2.trans (sup_le (hSw' i x) (hSw x))))
      (by linarith)

private theorem ofReal_max_rpow (z : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (max z 0 ^ p) = ENNReal.ofReal z ^ p := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp, ENNReal.ofReal_max,
    ENNReal.ofReal_zero, max_eq_left zero_le]

/-- A bound of `∫ Y ^ r - (∫ Y ^ (r - 1)) ^ (r / (r - 1))` as an inequality for lower Lebesgue
integrals of `Y = S₊`. -/
private theorem lintegral_ofReal_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hq : 2 ≤ q)
    (hSq : Integrable (fun x => max (S x) 0 ^ q) P) {R : ℝ≥0∞}
    (h : ENNReal.ofReal (∫ x, max (S x) 0 ^ q ∂P -
      (∫ x, max (S x) 0 ^ (q - 1) ∂P) ^ (q / (q - 1))) ≤ R) :
    ∫⁻ x, ENNReal.ofReal (S x) ^ q ∂P ≤
      (∫⁻ x, ENNReal.ofReal (S x) ^ (q - 1) ∂P) ^ (q / (q - 1)) + R := by
  have hY (x : Ω) : 0 ≤ max (S x) 0 := le_max_right _ _
  have e {p : ℝ} (hp : 0 ≤ p) (hi : Integrable (fun x => max (S x) 0 ^ p) P) :
      ∫⁻ x, ENNReal.ofReal (S x) ^ p ∂P = ENNReal.ofReal (∫ x, max (S x) 0 ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => Real.rpow_nonneg (hY x) p)]
    simp only [ofReal_max_rpow _ hp]
  have hi := (integral_rpow_le_integral_rpow_rpow (by linarith) (by linarith : q - 1 ≤ q)
    (.of_forall hY) hSq).1
  have h0 : 0 ≤ ∫ x, max (S x) 0 ^ (q - 1) ∂P := integral_nonneg fun x => Real.rpow_nonneg (hY x) _
  rw [e (by linarith) hSq, e (by linarith) hi,
    ENNReal.ofReal_rpow_of_nonneg h0 (div_nonneg (by linarith) (by linarith))]
  refine le_trans ?_ (add_le_add le_rfl h)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

/-- The sum of lower integrals is at most the integral of the sum, without measurability. -/
private theorem sum_lintegral_le {Ω κ : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset κ)
    (f : κ → Ω → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂P ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **The moment recursion with an independent copy,** for lower Lebesgue integrals and `α = q - 1`:
the function `V` bounds the sum of the mean squares of the decreases of `Z`. -/
theorem lintegral_ofReal_rpow_le_of_sum_lintegral_le (hq : 2 ≤ q) (hS : Measurable S)
    (hSq : Integrable (fun x => max (S x) 0 ^ q) (Measure.pi μ)) (hZ : Measurable Z)
    (hSw : ∀ x, S x ≤ w x) (hSw' : ∀ i x y, Z (update x i y) ≤ Z x → S (update x i y) ≤ w x)
    (hSZ : ∀ i x y, Z (update x i y) ≤ Z x → |S x - S (update x i y)| ≤ Z x - Z (update x i y))
    {V : (∀ i, X i) → ℝ≥0∞} (hV : ∀ᵐ x ∂Measure.pi μ,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂μ i ≤ V x) :
    ∫⁻ x, ENNReal.ofReal (S x) ^ q ∂Measure.pi μ ≤
      (∫⁻ x, ENNReal.ofReal (S x) ^ (q - 1) ∂Measure.pi μ) ^ (q / (q - 1)) +
        ENNReal.ofReal (q - 1) * ∫⁻ x, V x * ENNReal.ofReal (w x) ^ (q - 2) ∂Measure.pi μ := by
  refine lintegral_ofReal_rpow_le hq hSq ((ofReal_integral_posPart_rpow_sub_le (by linarith) le_rfl
    hS hSq hZ hSw hSw' hSZ).trans ?_)
  refine (sum_lintegral_le _ _ _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hV.mono fun x hx => ?_)
  have e (i : ι) : ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2 *
      ((q - 1) * (q - (q - 1)) * max (w x) 0 ^ (q - 2))) ∂μ i =
        (∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂μ i) *
          (ENNReal.ofReal (q - 1) * ENNReal.ofReal (w x) ^ (q - 2)) := by
    rw [← ofReal_max_rpow (w x) (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, sub_sub_cancel, mul_one]
    simp only [ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [e, ← Finset.sum_mul]
  calc _ ≤ V x * (ENNReal.ofReal (q - 1) * ENNReal.ofReal (w x) ^ (q - 2)) := by gcongr
    _ = _ := by ring

/-- **The moment recursion with functions of the other variables,** for lower Lebesgue integrals and
`α = q - 1`: the function `V` bounds the sum of the squares `(S - S' i) ^ 2`. -/
theorem lintegral_ofReal_rpow_le_of_sum_sq_le (hq : 2 ≤ q) (hS : Measurable S)
    (hSq : Integrable (fun x => max (S x) 0 ^ q) (Measure.pi μ))
    {S' : ι → (∀ i, X i) → ℝ} (hS' : ∀ i, Measurable (S' i))
    (hSi : ∀ i x y, S' i (update x i y) = S' i x) (hSw : ∀ x, S x ≤ w x)
    (hSw' : ∀ i x, S' i x ≤ w x) {V : (∀ i, X i) → ℝ≥0∞} (hV : ∀ᵐ x ∂Measure.pi μ,
      ENNReal.ofReal (∑ i, (S x - S' i x) ^ 2) ≤ V x) :
    ∫⁻ x, ENNReal.ofReal (S x) ^ q ∂Measure.pi μ ≤
      (∫⁻ x, ENNReal.ofReal (S x) ^ (q - 1) ∂Measure.pi μ) ^ (q / (q - 1)) +
        ENNReal.ofReal (q / 2) * ∫⁻ x, V x * ENNReal.ofReal (w x) ^ (q - 2) ∂Measure.pi μ := by
  refine lintegral_ofReal_rpow_le hq hSq ((ofReal_integral_posPart_rpow_sub_le_of_le (by linarith)
    le_rfl hS hSq hS' hSi hSw hSw').trans ?_)
  refine (sum_lintegral_le _ _ _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hV.mono fun x hx => ?_)
  simp only [ENNReal.ofReal_mul (sq_nonneg _), ← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, sub_sub_cancel, mul_one,
    ENNReal.ofReal_mul (by linarith), ofReal_max_rpow (w x) (by linarith)]
  calc _ ≤ V x * (ENNReal.ofReal (q / 2) * ENNReal.ofReal (w x) ^ (q - 2)) := by gcongr
    _ = _ := by ring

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
