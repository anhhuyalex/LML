/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropyExpMaximum
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The entropy of the exponential of a maximum of sums of independent variables

Let `X s i`, for `s` in a countable set `S` and `i` in a finite set, be functions of the
coordinate `x i` of a product probability space, and let `τ x` be an index `s` of the largest sum
`∑ i, X s i (x i)`. The entropies of `e ^ (t ∑ i, X (τ x) i (x i))` and of
`e ^ (-∑ i, X (τ x) i (x i))` are bounded by means of the same function against sums over `i` which
depend on the index `τ x`. The bounds follow from the inequalities for one coordinate by
tensorization of the entropy.

## Main results

* `MeasureTheory.mul_entropy_pi_le_integral_sum`: tensorization of the entropy, if the bound in each
  coordinate is an integral over this coordinate.
* `MeasureTheory.mul_entropy_exp_sum_le_of_isMax`: the bound for the exponential of a maximum.
* `MeasureTheory.mul_entropy_exp_neg_sum_le_of_isMax`: the bound for the exponential of a minimum.

## References

* T. Klein and E. Rio, *Concentration around the mean for maxima of empirical processes*, Ann.
  Probab. 33 (2005), 1060–1077.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.9 and 12.10.
-/

public section

open Finset Real TauCeti

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **Tensorization with integrated bounds**: if the entropy of `f` in each coordinate is at most
the integral of a function `G i` over this coordinate, up to a factor `a ≥ 0`, then the entropy of
`f` is at most the sum of the integrals of the functions `G i`, up to the same factor. -/
theorem mul_entropy_pi_le_integral_sum [DecidableEq ι] {f : (∀ i, β i) → ℝ}
    (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hf : AEStronglyMeasurable f (Measure.pi P))
    (hlog : Integrable (fun x ↦ f x * log (f x)) (Measure.pi P)) {a : ℝ} (ha : 0 ≤ a)
    {G : ι → (∀ i, β i) → ℝ} (hG : ∀ i, Integrable (G i) (Measure.pi P))
    (h : ∀ i x, a * (P i).entropy (fun y ↦ f (Function.update x i y)) ≤
      ∫ y, G i (Function.update x i y) ∂P i) :
    a * (Measure.pi P).entropy f ≤ ∫ x, ∑ i, G i x ∂Measure.pi P := by
  refine (mul_le_mul_of_nonneg_left (entropy_pi_le_sum_integral P hf0 hf hlog) ha).trans ?_
  rw [mul_sum, integral_finsetSum _ fun i _ ↦ hG i]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← integral_const_mul, ← integral_integral_update_pi P i (hG i)]
  refine integral_mono ((integrable_entropyAlong P hf hlog i).const_mul a)
    (integrable_comp_update_prod P i (hG i)).integral_prod_left fun x ↦ ?_
  simpa only [entropyAlong_def] using h i x

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {X : S → ∀ i, β i → ℝ} {τ : (∀ i, β i) → S} {t : ℝ}

omit [Fintype ι] in
private lemma measurable_apply_selection (hXm : ∀ s i, Measurable (X s i)) (hτm : Measurable τ)
    (i : ι) : Measurable fun x ↦ X (τ x) i (x i) :=
  (measurable_from_prod_countable_left (f := fun p : (∀ i, β i) × S ↦ X p.2 i (p.1 i)) fun s ↦
    (hXm s i).comp (measurable_pi_apply i)).comp (measurable_id.prodMk hτm)

omit [∀ i, MeasurableSpace (β i)] in
private lemma sum_apply_update [DecidableEq ι] (Y : ∀ i, β i → ℝ) (x : ∀ i, β i) (i : ι) (y : β i) :
    ∑ j, Y j (Function.update x i y j) = ∑ j ∈ univ.erase i, Y j (x j) + Y i y := by
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [∀ i, MeasurableSpace (β i)] in
private lemma abs_sum_apply_le {Y : ∀ i, β i → ℝ} {b : ℝ} (hY : ∀ i y, |Y i y| ≤ b)
    (x : ∀ i, β i) : |∑ i, Y i (x i)| ≤ Fintype.card ι * b :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ hY i (x i)).trans_eq (by simp))

private lemma measurable_sum_selection (hXm : ∀ s i, Measurable (X s i)) (hτm : Measurable τ) :
    Measurable fun x ↦ ∑ i, X (τ x) i (x i) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_apply_selection hXm hτm i

/-- Tensorization for `e ^ (r ∑ i, X (τ x) i (x i))`, where the index `τ x` depends on all the
coordinates. In each coordinate the entropy is controlled by the function of the selected index and
by a weight `w` of the selected index. -/
private lemma mul_entropy_exp_sum_selection_le [DecidableEq ι] {b C r a p q : ℝ} {w : S → ι → ℝ}
    (hXm : ∀ s i, Measurable (X s i)) (hX : ∀ s i y, |X s i y| ≤ b) (hw : ∀ s i, |w s i| ≤ C)
    (hτm : Measurable τ) (ha : 0 ≤ a)
    (h : ∀ i x, a * (P i).entropy (fun y ↦ exp (r * (∑ j ∈ univ.erase i,
        X (τ (Function.update x i y)) j (x j) + X (τ (Function.update x i y)) i y))) ≤
      p * ∫ y, exp (r * (∑ j ∈ univ.erase i, X (τ (Function.update x i y)) j (x j) +
          X (τ (Function.update x i y)) i y)) * w (τ (Function.update x i y)) i ∂P i +
        q * ∫ y, exp (r * (∑ j ∈ univ.erase i, X (τ (Function.update x i y)) j (x j) +
          X (τ (Function.update x i y)) i y)) * X (τ (Function.update x i y)) i y ∂P i) :
    a * (Measure.pi P).entropy (fun x ↦ exp (r * ∑ i, X (τ x) i (x i))) ≤
      p * ∫ x, exp (r * ∑ i, X (τ x) i (x i)) * ∑ i, w (τ x) i ∂Measure.pi P +
        q * ∫ x, exp (r * ∑ i, X (τ x) i (x i)) * ∑ i, X (τ x) i (x i) ∂Measure.pi P := by
  have hum (i : ι) := measurable_apply_selection hXm hτm i
  have hwm (i : ι) : Measurable fun x ↦ w (τ x) i :=
    (measurable_of_countable fun s ↦ w s i).comp hτm
  have hZm := measurable_sum_selection hXm hτm
  have hZb (x : ∀ i, β i) : |r * ∑ i, X (τ x) i (x i)| ≤ |r| * (Fintype.card ι * b) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_apply_le (fun i y ↦ hX _ i y) x) (abs_nonneg _)
  have hmulm {k : (∀ i, β i) → ℝ} (hk : Measurable k) :
      Measurable fun x ↦ exp (r * ∑ i, X (τ x) i (x i)) * k x := (hZm.const_mul r).exp.mul hk
  have hmulb {k : (∀ i, β i) → ℝ} {D : ℝ} (hkD : ∀ x, |k x| ≤ D) (x : ∀ i, β i) :
      ‖exp (r * ∑ i, X (τ x) i (x i)) * k x‖ ≤ exp (|r| * (Fintype.card ι * b)) * D := by
    rw [norm_mul, norm_of_nonneg (exp_nonneg _), norm_eq_abs]
    exact mul_le_mul (exp_le_exp.2 ((le_abs_self _).trans (hZb x))) (hkD x) (abs_nonneg _)
      (exp_nonneg _)
  have hi {k : (∀ i, β i) → ℝ} {D : ℝ} (hk : Measurable k) (hkD : ∀ x, |k x| ≤ D) :
      Integrable (fun x ↦ exp (r * ∑ i, X (τ x) i (x i)) * k x) (Measure.pi P) :=
    .of_bound (hmulm hk).aestronglyMeasurable _ (.of_forall (hmulb hkD))
  have hi' {k : (∀ i, β i) → ℝ} {D : ℝ} (hk : Measurable k) (hkD : ∀ x, |k x| ≤ D) (i : ι)
      (x : ∀ i, β i) := Integrable.of_bound (μ := P i)
    ((hmulm hk).comp (measurable_update x (a := i))).aestronglyMeasurable _
      (.of_forall fun y ↦ hmulb hkD (Function.update x i y))
  have h1 (i : ι) := (hi (hwm i) fun x ↦ hw _ i).const_mul p
  have h2 (i : ι) := (hi (hum i) fun x ↦ hX _ i _).const_mul q
  refine (mul_entropy_pi_le_integral_sum (.of_forall fun x ↦ exp_nonneg _)
    (hZm.const_mul r).exp.aestronglyMeasurable (by simpa using hi (hZm.const_mul r) hZb) ha
    (fun i ↦ (h1 i).add (h2 i)) fun i x ↦ ?_).trans_eq ?_
  · have h3 := integral_add ((hi' (hwm i) (fun x ↦ hw _ i) i x).const_mul p)
      ((hi' (hum i) (fun x ↦ hX _ i _) i x).const_mul q)
    simp only [Function.comp_def, integral_const_mul] at h3
    simp only [Pi.add_apply]
    rw [h3]
    simpa only [sum_apply_update, Function.update_self] using h i x
  · have h4 := integrable_finsetSum univ fun i _ ↦ h1 i
    have h5 := integrable_finsetSum univ fun i _ ↦ h2 i
    simp only [← mul_sum] at h4 h5
    simp only [Pi.add_apply, sum_add_distrib, ← mul_sum]
    rw [integral_add h4 h5, integral_const_mul, integral_const_mul]

/-- **The entropy of the exponential of a maximum of sums of independent variables.** The functions
`X s i` are centered with `|X s i| ≤ 1`, and `τ x` is an index of the largest sum. -/
theorem mul_entropy_exp_sum_le_of_isMax (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ 1) (hmean : ∀ s i, ∫ y, X s i y ∂P i = 0) (ht : 0 ≤ t)
    (hτm : Measurable τ) (hτ : ∀ x s, ∑ i, X s i (x i) ≤ ∑ i, X (τ x) i (x i)) :
    (1 + t * exp (2 * t)) * (Measure.pi P).entropy (fun x ↦ exp (t * ∑ i, X (τ x) i (x i))) ≤
      t ^ 2 / 2 * exp (2 * t) * ∫ x, exp (t * ∑ i, X (τ x) i (x i)) *
          ∑ i, ∫ y, X (τ x) i y ^ 2 ∂P i ∂Measure.pi P +
        t ^ 2 * exp (2 * t) * ∫ x, exp (t * ∑ i, X (τ x) i (x i)) * ∑ i, X (τ x) i (x i)
          ∂Measure.pi P := by
  classical
  have hw (s : S) (i : ι) : |∫ y, X s i y ^ 2 ∂P i| ≤ 1 := by
    rw [abs_of_nonneg (integral_nonneg fun y ↦ sq_nonneg _)]
    exact (integral_mono_of_nonneg (.of_forall fun y ↦ sq_nonneg _) (integrable_const 1)
      (.of_forall fun y ↦ (sq_le_one_iff_abs_le_one _).2 (hX _ i y))).trans_eq (by simp)
  refine mul_entropy_exp_sum_selection_le hXm hX (w := fun s i ↦ ∫ y, X s i y ^ 2 ∂P i) hw hτm
    (by positivity) fun i x ↦ ?_
  have hup : Measurable fun y ↦ Function.update x i y := measurable_update x
  have h := mul_entropy_exp_le_of_isMax (μ := P i) (X := fun s ↦ X s i)
    (c := fun s ↦ ∑ j ∈ univ.erase i, X s j (x j)) (τ := fun y ↦ τ (Function.update x i y))
    (fun s ↦ hXm s i) (fun s ↦ hX s i) (fun s ↦ hmean s i) ht
    (fun y s ↦ by simpa only [sum_apply_update] using hτ (Function.update x i y) s)
    (by simpa only [Function.comp_def, sum_apply_update] using
      (measurable_sum_selection hXm hτm).comp hup)
    (by simpa only [Function.comp_def, Function.update_self] using
      (measurable_apply_selection hXm hτm i).comp hup)
    ((measurable_of_countable fun s ↦ ∫ y, X s i y ^ 2 ∂P i).comp (hτm.comp hup))
  refine h.trans_eq ?_
  simp only [mul_left_comm _ t, integral_const_mul]
  ring

/-- **The entropy of the exponential of a minimum of sums of independent variables.** The functions
`Y s i ≤ l` are normalized by `∫ e ^ (-Y s i) = 1`, and `τ x` is an index of the largest sum. -/
theorem mul_entropy_exp_neg_sum_le_of_isMax {b l : ℝ} (hXm : ∀ s i, Measurable (X s i))
    (hX : ∀ s i y, |X s i y| ≤ b) (hXl : ∀ s i y, X s i y ≤ l) (hl : 0 ≤ l) (hl1 : l * exp l ≤ 1)
    (hmean : ∀ s i, ∫ y, exp (-X s i y) ∂P i = 1)
    (hτm : Measurable τ) (hτ : ∀ x s, ∑ i, X s i (x i) ≤ ∑ i, X (τ x) i (x i)) :
    (1 - l * exp l) * (Measure.pi P).entropy (fun x ↦ exp (-∑ i, X (τ x) i (x i))) ≤
      exp l * ∫ x, exp (-∑ i, X (τ x) i (x i)) *
          ∑ i, (P i).entropy (fun y ↦ exp (-X (τ x) i y)) ∂Measure.pi P +
        l * exp l * ∫ x, exp (-∑ i, X (τ x) i (x i)) * ∑ i, X (τ x) i (x i) ∂Measure.pi P := by
  classical
  have hw (s : S) (i : ι) : |(P i).entropy fun y ↦ exp (-X s i y)| ≤ exp b * b := by
    have h := entropy_exp_neg_mem_Icc (hXm s i) (hX s i) (hmean s i)
    exact abs_le.2 ⟨by linarith [h.1, h.2], h.2⟩
  have hkey := mul_entropy_exp_sum_selection_le (P := P) (r := -1) (p := exp l) (q := l * exp l)
    hXm hX (w := fun s i ↦ (P i).entropy fun y ↦ exp (-X s i y)) hw hτm (sub_nonneg.2 hl1)
    fun i x ↦ ?_
  · simpa only [neg_one_mul] using hkey
  have hup : Measurable fun y ↦ Function.update x i y := measurable_update x
  simpa only [neg_one_mul] using mul_entropy_exp_neg_le_of_isMax (μ := P i) (Y := fun s ↦ X s i)
    (c := fun s ↦ ∑ j ∈ univ.erase i, X s j (x j)) (τ := fun y ↦ τ (Function.update x i y))
    (fun s ↦ hXm s i) (fun s ↦ hX s i) (fun s ↦ hXl s i) hl (fun s ↦ hmean s i)
    (fun y s ↦ by simpa only [sum_apply_update] using hτ (Function.update x i y) s)
    (by simpa only [Function.comp_def, sum_apply_update] using
      (measurable_sum_selection hXm hτm).comp hup)
    (by simpa only [Function.comp_def, Function.update_self] using
      (measurable_apply_selection hXm hτm i).comp hup)
    ((measurable_of_countable fun s ↦ (P i).entropy fun y ↦ exp (-X s i y)).comp (hτm.comp hup))

end MeasureTheory
