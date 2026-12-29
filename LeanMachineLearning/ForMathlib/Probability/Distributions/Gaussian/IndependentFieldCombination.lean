/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.ProductMeasure

/-!
# Linear combinations of independent Gaussian fields

Let `V k` be independent centered Gaussian fields on a finite set. The field
`b ↦ ∑ k, c b k * V k (p b)` is a centered Gaussian field with the covariance
`∑ k, c b k * c b' k * 𝔼 V k (p b) V k (p b')`. If the `V k` are copies of one field `X`, then the
covariance is `(∑ k, c b k * c b' k) * 𝔼 X (p b) X (p b')`.

## Main declarations

* `ProbabilityTheory.iIndepFun.hasGaussianLaw_sum_mul_of_centered`: independent fields.
* `ProbabilityTheory.hasGaussianLaw_sum_mul_infinitePi_of_centered`: copies of one field, on the
  product space.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Linear combinations of independent centered Gaussian fields.** Let `V k` be independent
centered Gaussian fields on a finite set. Then the field `b ↦ ∑ k, c b k * V k (p b)` is a centered
Gaussian field, and its covariance is `∑ k, c b k * c b' k * 𝔼 V k (p b) V k (p b')`. -/
theorem iIndepFun.hasGaussianLaw_sum_mul_of_centered {Ω κ α β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype κ] [Finite α] [Finite β] {V : κ → Ω → α → ℝ} (hi : iIndepFun V P)
    (hG : ∀ k, HasGaussianLaw (V k) P) (h0 : ∀ k a, ∫ ω, V k ω a ∂P = 0) (c : β → κ → ℝ)
    (p : β → α) :
    HasGaussianLaw (fun ω b => ∑ k, c b k * V k ω (p b)) P ∧
    (∀ b, ∫ ω, ∑ k, c b k * V k ω (p b) ∂P = 0) ∧
    ∀ b b', ∫ ω, (∑ k, c b k * V k ω (p b)) * ∑ k, c b' k * V k ω (p b') ∂P =
      ∑ k, c b k * c b' k * ∫ ω, V k ω (p b) * V k ω (p b') ∂P := by
  classical
  have := hi.isProbabilityMeasure
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hL : ∀ k a, MemLp (fun ω => V k ω a) 2 P := fun k a => ((hG k).eval a).memLp_two
  have hlaw : ∀ k, HasLaw (V k) (P.map (V k)) P := fun k => ⟨(hG k).aemeasurable, rfl⟩
  have hm : ∀ (t : ℝ) a, Measurable fun x : α → ℝ => t * x a := fun t a =>
    measurable_const.mul (measurable_pi_apply a)
  have hL' : ∀ k a (t : ℝ), MemLp (fun x : α → ℝ => t * x a) 2 (P.map (V k)) := fun k a t =>
    (memLp_map_measure_iff (hm t a).aestronglyMeasurable (hG k).aemeasurable).2
      ((hL k a).const_mul t)
  refine ⟨?_, fun b => ?_, fun b b' => ?_⟩
  · let L : (κ → α → ℝ) →L[ℝ] (β → ℝ) := ContinuousLinearMap.pi fun b => ∑ k, c b k •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) (p b)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => α → ℝ) k)
    convert (iIndepFun.hasGaussianLaw hG hi).map_fun L using 1
    ext ω b
    simp [L]
  · rw [integral_finsetSum _ fun k _ => ((hL k _).integrable one_le_two).const_mul _]
    simp [integral_const_mul, h0]
  · refine (integral_sum_comp_mul_sum_comp_of_iIndepFun hi hlaw id id
      (f := fun k x => c b k * x (p b)) (g := fun k x => c b' k * x (p b'))
      (fun k => hL' k _ _) (fun k => hL' k _ _) fun k => ?_).trans ?_
    · rw [id, integral_map (hG k).aemeasurable (hm _ _).aestronglyMeasurable]
      rw [integral_const_mul,
        h0, mul_zero]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [id, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine (integral_map (f := fun x : α → ℝ => c b k * x (p b) * (c b' k * x (p b')))
        (hG k).aemeasurable ((hm _ _).mul (hm _ _)).aestronglyMeasurable).trans ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω => by ring)

/-- **Linear combinations of independent copies of a centered Gaussian field**, as functions on
the product space of the copies. -/
theorem hasGaussianLaw_sum_mul_infinitePi_of_centered {Ω ι κ α β : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype κ] [Finite α] [Finite β] {X : Ω → α → ℝ} (hXm : Measurable X)
    (hX : HasGaussianLaw X P) (h0 : ∀ a, ∫ ω, X ω a ∂P = 0) {e : κ → ι}
    (he : Function.Injective e) (c : β → κ → ℝ) (p : β → α) :
    HasGaussianLaw (fun (w : ι → Ω) b => ∑ k, c b k * X (w (e k)) (p b))
      (Measure.infinitePi fun _ : ι => P) ∧
    (∀ b, ∫ w : ι → Ω, ∑ k, c b k * X (w (e k)) (p b) ∂(Measure.infinitePi fun _ => P) = 0) ∧
    ∀ b b', ∫ w : ι → Ω, (∑ k, c b k * X (w (e k)) (p b)) * ∑ k, c b' k * X (w (e k)) (p b')
        ∂(Measure.infinitePi fun _ => P) =
      (∑ k, c b k * c b' k) * ∫ ω, X ω (p b) * X ω (p b') ∂P := by
  have := hX.isProbabilityMeasure
  have hm := fun k => measurePreserving_eval_infinitePi (fun _ : ι => P) (e k)
  have hc : ∀ k (f : Ω → ℝ), AEStronglyMeasurable f P →
      ∫ w : ι → Ω, f (w (e k)) ∂(Measure.infinitePi fun _ => P) = ∫ ω, f ω ∂P := fun k f hf =>
    (hm k).hasLaw.integral_comp hf
  have hXa : ∀ a, Measurable fun ω => X ω a := fun a => (measurable_pi_apply a).comp hXm
  have h := iIndepFun.hasGaussianLaw_sum_mul_of_centered (P := Measure.infinitePi fun _ : ι => P)
    (V := fun k w => X (w (e k)))
    ((iIndepFun_infinitePi (P := fun _ : ι => P) (X := fun _ => X) fun _ => hXm).precomp he)
    (fun k => ?_) (fun k a => ?_) c p
  · refine ⟨h.1, h.2.1, fun b b' => (h.2.2 b b').trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg _
      (hc k (fun ω => X ω (p b) * X ω (p b')) ((hXa _).mul (hXa _)).aestronglyMeasurable)
  · have := hX.isGaussian_map
    exact ((⟨hX.aemeasurable, rfl⟩ : HasLaw X (P.map X) P).comp (hm k).hasLaw).hasGaussianLaw
  · exact (hc k (fun ω => X ω a) (hXa a).aestronglyMeasurable).trans (h0 a)

end ProbabilityTheory
