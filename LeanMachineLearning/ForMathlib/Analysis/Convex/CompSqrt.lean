/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Convex functions of the square of the variable

If `h' x / x` is nondecreasing, then `h` is a convex function of `x ^ 2`, that is, `z ↦ h (√z)` is
convex. As an example, `(1 + x) ^ r + (1 - x) ^ r` is a convex function of `x ^ 2` on `[0, 1]` for
`1 ≤ r ≤ 2`, and so is its power with an exponent at least `1`.

If `u' 0 = 0` and `u'` is concave on `[0, ∞)`, then `u` is a concave function of `x ^ 2`. For an
even function `u` this gives `𝔼 u(H) ≤ u (√(𝔼 H²))`.

## Main results

* `convexOn_comp_sqrt`, `concaveOn_comp_sqrt_of_concaveOn_deriv`: the criteria.
* `ConcaveOn.integral_comp_le_of_even`: Jensen's inequality for the square of a random variable.
* `Real.convexOn_one_add_sqrt_rpow_add`, `Real.convexOn_one_add_sqrt_rpow_add_rpow`: the example.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 14.4.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Lemma 2.4, for the concave case.
-/

public section

open MeasureTheory Set

/-- **A criterion for a convex function of the square.** If `h' x / x` is nondecreasing, then
`z ↦ h (√z)` is convex. -/
theorem convexOn_comp_sqrt {h h' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hD0 : D ⊆ Ici 0)
    (hc : ContinuousOn h (Real.sqrt '' D))
    (hd : ∀ z ∈ interior D, HasDerivAt h (h' √z) √z)
    (hm : MonotoneOn (fun z => h' √z / √z) (interior D)) : ConvexOn ℝ D fun z => h √z := by
  have hpos {z : ℝ} (hz : z ∈ interior D) : 0 < z := by
    simpa only [interior_Ici, mem_Ioi] using interior_mono hD0 hz
  have hder {z : ℝ} (hz : z ∈ interior D) :
      HasDerivAt (fun z => h √z) (2⁻¹ * (h' √z / √z)) z :=
    ((hd z hz).comp z (Real.hasDerivAt_sqrt (hpos hz).ne')).congr_deriv (by ring)
  refine MonotoneOn.convexOn_of_deriv hD
    (hc.comp Real.continuous_sqrt.continuousOn (mapsTo_image _ _))
    (fun z hz => (hder hz).differentiableAt.differentiableWithinAt) fun x hx y hy hxy => ?_
  rw [(hder hx).deriv, (hder hy).deriv]
  exact mul_le_mul_of_nonneg_left (hm hx hy hxy) (by norm_num)

/-- **A criterion for a concave function of the square.** If `u' 0 = 0` and `u'` is concave on
`[0, ∞)`, then `z ↦ u (√z)` is concave on `[0, ∞)`. -/
theorem concaveOn_comp_sqrt_of_concaveOn_deriv {u : ℝ → ℝ} (hd : Differentiable ℝ u)
    (h0 : deriv u 0 = 0) (h : ConcaveOn ℝ (Ici 0) (deriv u)) :
    ConcaveOn ℝ (Ici 0) fun z => u √z := by
  refine neg_convexOn_iff.1 (convexOn_comp_sqrt (h := fun x => -u x) (h' := fun x => -deriv u x)
    (convex_Ici 0) subset_rfl hd.continuous.neg.continuousOn (fun z _ => (hd _).hasDerivAt.neg)
    fun x hx y hy hxy => ?_)
  rw [interior_Ici, mem_Ioi] at hx hy
  have hs := h.neg.secant_mono (a := 0) self_mem_Ici (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    (Real.sqrt_pos.2 hx).ne' (Real.sqrt_pos.2 hy).ne' (Real.sqrt_le_sqrt hxy)
  simpa [h0] using hs

/-- **Jensen's inequality for the square of a random variable.** Let `u` be even and continuous, and
let `z ↦ u (√z)` be concave on `[0, ∞)`. If `H²` and `u(H)` are integrable, then
`𝔼 u(H) ≤ u (√(𝔼 H²))`. -/
theorem ConcaveOn.integral_comp_le_of_even {u : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h : ConcaveOn ℝ (Ici 0) fun z => u √z)
    (hc : Continuous u) (hu : u.Even) {H : Ω → ℝ} (hH : Integrable (fun ω => H ω ^ 2) P)
    (hi : Integrable (fun ω => u (H ω)) P) :
    ∫ ω, u (H ω) ∂P ≤ u √(∫ ω, H ω ^ 2 ∂P) := by
  have e (x : ℝ) : u √(x ^ 2) = u x := by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice x with h | h <;> simp [h, hu x]
  simpa only [e] using h.le_map_integral (f := fun ω => H ω ^ 2)
    (hc.comp Real.continuous_sqrt).continuousOn isClosed_Ici
    (.of_forall fun ω => sq_nonneg (H ω)) hH (by simpa only [Function.comp_def, e] using hi)

namespace Real

/-- For `0 ≤ s ≤ 1` the function `(1 + x) ^ s - (1 - x) ^ s` is convex on `[0, 1)`. -/
private theorem convexOn_one_add_rpow_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ConvexOn ℝ (Ico 0 1) fun x : ℝ => (1 + x) ^ s - (1 - x) ^ s := by
  have hd {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun x : ℝ => (1 + x) ^ s - (1 - x) ^ s)
      (s * ((1 + x) ^ (s - 1) + (1 - x) ^ (s - 1))) x :=
    ((((hasDerivAt_id x).const_add 1).rpow_const (.inl (by simp; linarith [hx.1]))).sub
      (((hasDerivAt_id x).const_sub 1).rpow_const (.inl (by simp; linarith [hx.2])))).congr_deriv
        (by simp; ring)
  have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hsubi : interior (Ico (0 : ℝ) 1) ⊆ Ioo (-1) 1 := interior_subset.trans hsub
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 1)
    (fun x hx => (hd (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd (hsubi hx)).differentiableAt.differentiableWithinAt) fun x hx y hy hxy => ?_
  rw [(hd (hsubi hx)).deriv, (hd (hsubi hy)).deriv]
  refine mul_le_mul_of_nonneg_left ?_ h0
  -- The convex function `w ^ (s - 1)` has a larger mean at the points `1 ± y`.
  rw [interior_Ico] at hx hy
  have hk : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ (s - 1) := by
    simpa using (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (sub_nonneg.2 h1)).convexOn
  have h := hk.add_le_add_of_add_eq (x := 1 - y)
    (y := 1 - x) (z := 1 + x) (w := 1 + y) (mem_Ioi.2 (by linarith [hy.2]))
    (mem_Ioi.2 (by linarith [hy.1])) (by linarith) (by linarith [hx.1, hy.1]) (by ring)
  linarith

/-- **`(1 + x) ^ r + (1 - x) ^ r` is a convex function of `x ^ 2`** on `[0, 1]` for `1 ≤ r ≤ 2`. -/
theorem convexOn_one_add_sqrt_rpow_add {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    ConvexOn ℝ (Icc 0 1) fun z : ℝ => (1 + √z) ^ r + (1 - √z) ^ r := by
  have hr : 0 < r := by linarith
  have hmem {z : ℝ} (hz : z ∈ interior (Icc (0 : ℝ) 1)) : √z ∈ Ioo (0 : ℝ) 1 := by
    rw [interior_Icc] at hz
    exact ⟨sqrt_pos.2 hz.1, (sqrt_lt' one_pos).2 (by simpa using hz.2)⟩
  refine convexOn_comp_sqrt (h := fun x => (1 + x) ^ r + (1 - x) ^ r)
    (h' := fun x => r * ((1 + x) ^ (r - 1) - (1 - x) ^ (r - 1))) (convex_Icc 0 1)
    Icc_subset_Ici_self ?_ (fun z hz => ?_) fun z hz w hw hzw => ?_
  · exact Continuous.continuousOn (((continuous_const.add continuous_id).rpow_const fun _ =>
      .inr hr.le).add ((continuous_const.sub continuous_id).rpow_const fun _ => .inr hr.le))
  · exact ((((hasDerivAt_id _).const_add 1).rpow_const (.inr h1)).add
      (((hasDerivAt_id _).const_sub 1).rpow_const (.inr h1))).congr_deriv (by simp; ring)
  · have hz' := hmem hz
    have hw' := hmem hw
    have h := (convexOn_one_add_rpow_sub (sub_nonneg.2 h1) (by linarith)).secant_mono (a := 0)
      ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self hz') (Ioo_subset_Ico_self hw') hz'.1.ne' hw'.1.ne'
      (sqrt_le_sqrt hzw)
    simp only [add_zero, sub_zero, one_rpow, sub_self] at h
    simp only [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h hr.le

/-- **A power of `(1 + x) ^ r + (1 - x) ^ r` is a convex function of `x ^ 2`** on `[0, 1]`, for
`1 ≤ r ≤ 2` and an exponent `q ≥ 1`. For `q = 2 / r` this is Exercise 14.4 of Boucheron, Lugosi and
Massart. -/
theorem convexOn_one_add_sqrt_rpow_add_rpow {r q : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (hq : 1 ≤ q) :
    ConvexOn ℝ (Icc 0 1) fun z : ℝ => ((1 + √z) ^ r + (1 - √z) ^ r) ^ q :=
  (convexOn_rpow hq).comp_of_mapsTo (convexOn_one_add_sqrt_rpow_add h1 h2)
    (monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)) fun z hz =>
      add_nonneg (rpow_nonneg (by positivity) _)
        (rpow_nonneg (sub_nonneg.2 (sqrt_le_one.2 hz.2)) _)

end Real
