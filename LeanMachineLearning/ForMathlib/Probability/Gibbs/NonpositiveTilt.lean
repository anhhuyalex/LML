/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Replica averages under a tilt by a nonpositive function

Let `ν` be a probability measure and `V ≤ 0`. A replica average under `ν.tilted V` of a function
`F ≥ 0` of `n` replicas is at most `ν^n(F) ν(exp (-n V))`. If `V = u ∘ S` for a Gaussian field `S`
and `-D (1 + |x|) ≤ u x ≤ 0`, and `F` does not depend on the field, then the expected average is at
most the average without the tilt times an exponential moment of the variance of the field.

## Main results

* `MeasureTheory.integral_pi_tilted_le_mul_integral_exp_neg_of_nonpos`: the bound for a fixed `V`.
* `MeasureTheory.integral_integral_pi_tilted_comp_field_le`: the bound for a Gaussian field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MeasureTheory

/-- **Jensen's inequality for the inverse power of a partition function.** -/
theorem inv_pow_integral_exp_le_integral_exp_neg_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {V : α → ℝ} (hV : AEStronglyMeasurable V ν)
    (hV0 : ∀ a, V a ≤ 0) (n : ℕ) (hVn : Integrable (fun a => Real.exp (-(n * V a))) ν) :
    ((∫ a, Real.exp (V a) ∂ν) ^ n)⁻¹ ≤ ∫ a, Real.exp (-(n * V a)) ∂ν := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hVi : Integrable V ν := hVn.mono' hV (ae_of_all _ fun a => by
    rw [Real.norm_of_nonpos (hV0 a)]
    have h1 : 1 * -V a ≤ n * -V a := mul_le_mul_of_nonneg_right hn1 (neg_nonneg.2 (hV0 a))
    have h2 := Real.add_one_le_exp (-(n * V a))
    linarith only [h1, h2])
  have hVe : Integrable (fun a => Real.exp (V a)) ν :=
    (integrable_const (1 : ℝ)).mono' hV.aemeasurable.exp.aestronglyMeasurable
      (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (hV0 a))
  have h1 : Real.exp (∫ a, V a ∂ν) ≤ ∫ a, Real.exp (V a) ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hVi hVe
  have h2 : Real.exp (∫ a, -(n * V a) ∂ν) ≤ ∫ a, Real.exp (-(n * V a)) ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hVi.const_mul _).neg hVn
  refine le_trans ?_ h2
  rw [integral_neg, integral_const_mul, Real.exp_neg, Real.exp_natCast_mul]
  exact inv_anti₀ (pow_pos (Real.exp_pos _) _) (pow_le_pow_left₀ (Real.exp_pos _).le h1 _)

/-- **Removing a tilt by a nonpositive function.** For `V ≤ 0` and a function `F ≥ 0` of `n`
replicas, the average of `F` under `ν.tilted V` is at most `ν^n(F) ν(exp (-n V))`. -/
theorem integral_pi_tilted_le_mul_integral_exp_neg_of_nonpos {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {ν : Measure α} [IsProbabilityMeasure ν] {V : α → ℝ}
    (hV : AEStronglyMeasurable V ν) (hV0 : ∀ a, V a ≤ 0)
    (hVn : Integrable (fun a => Real.exp (-(Fintype.card ι * V a))) ν) {F : (ι → α) → ℝ}
    (hF0 : ∀ σ, 0 ≤ F σ) (hF : Integrable F (Measure.pi fun _ : ι => ν)) :
    ∫ σ, F σ ∂(Measure.pi fun _ : ι => ν.tilted V) ≤
      (∫ σ, F σ ∂(Measure.pi fun _ : ι => ν)) *
        ∫ a, Real.exp (-(Fintype.card ι * V a)) ∂ν := by
  rw [integral_pi_tilted_eq_div, integral_pi_exp_sum, div_eq_mul_inv]
  refine mul_le_mul ?_ (inv_pow_integral_exp_le_integral_exp_neg_mul hV hV0 _ hVn)
    (inv_nonneg.2 (pow_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) _))
    (integral_nonneg hF0)
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => mul_nonneg (hF0 σ) (Real.exp_pos _).le)
    hF (ae_of_all _ fun σ => mul_le_of_le_one_right (hF0 σ) ?_)
  exact Real.exp_le_one_iff.2 (Finset.sum_nonpos fun i _ => hV0 _)

/-- The exponential moment of the absolute value of a linear form of standard Gaussians. -/
theorem integrable_exp_mul_abs_dotProduct_add_and_integral_le {K : Type*} [Fintype K]
    (a : K → ℝ) (c t : ℝ) :
    Integrable (fun p : (K → ℝ) × ℝ => Real.exp (t * |a ⬝ᵥ p.1 + c * p.2|))
        ((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ p : (K → ℝ) × ℝ, Real.exp (t * |a ⬝ᵥ p.1 + c * p.2|)
          ∂((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
        2 * Real.exp (t ^ 2 * (a ⬝ᵥ a + c ^ 2) / 2) := by
  set P := (Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)
  have hsplit (s : ℝ) (p : (K → ℝ) × ℝ) : Real.exp (s * (a ⬝ᵥ p.1 + c * p.2)) =
      Real.exp (s * (a ⬝ᵥ p.1)) * Real.exp (s * c * p.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi (s : ℝ) : Integrable (fun p : (K → ℝ) × ℝ =>
      Real.exp (s * (a ⬝ᵥ p.1 + c * p.2))) P := by
    simp only [hsplit]
    exact (integrable_exp_const_mul_dotProduct_gaussianReal s a).mul_prod
      (integrable_exp_mul_gaussianReal (s * c))
  have hv (s : ℝ) : ∫ p, Real.exp (s * (a ⬝ᵥ p.1 + c * p.2)) ∂P =
      Real.exp (s ^ 2 * (a ⬝ᵥ a + c ^ 2) / 2) := by
    simp only [hsplit]
    rw [integral_prod_mul (fun w : K → ℝ => Real.exp (s * (a ⬝ᵥ w)))
      fun ξ : ℝ => Real.exp (s * c * ξ), integral_exp_mul_gaussianReal_zero_one]
    have h : ∀ y : K → ℝ, Real.exp (s * (a ⬝ᵥ y)) = Real.exp (∑ i, (s * a i) * y i) := fun y => by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    simp only [h]
    rw [integral_exp_sum_mul_gaussianReal, ← Real.exp_add, ← Finset.sum_div]
    simp only [dotProduct, mul_pow, ← Finset.mul_sum, ← pow_two]
    congr 1
    ring
  have hle (p : (K → ℝ) × ℝ) : Real.exp (t * |a ⬝ᵥ p.1 + c * p.2|) ≤
      Real.exp (t * (a ⬝ᵥ p.1 + c * p.2)) + Real.exp (-t * (a ⬝ᵥ p.1 + c * p.2)) := by
    rcases abs_cases (a ⬝ᵥ p.1 + c * p.2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hint := (hi t).add (hi (-t))
  have hI : Integrable (fun p : (K → ℝ) × ℝ => Real.exp (t * |a ⬝ᵥ p.1 + c * p.2|)) P := by
    refine hint.mono' ?_ (ae_of_all _ fun p => ?_)
    · have : Measurable fun p : (K → ℝ) × ℝ => a ⬝ᵥ p.1 := by
        simp only [dotProduct]
        fun_prop
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle p
  refine ⟨hI, (integral_mono hI hint hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  have h := hv (-t)
  rw [neg_sq] at h
  rw [integral_add (hi t) (hi (-t)), hv, h, two_mul]

/-- Joint integrability of the exponential of a linear Gaussian field with random coefficients, and
the bound for its integral. -/
theorem integrable_exp_mul_abs_field_and_integral_le {E K : Type*} [MeasurableSpace E]
    [Fintype K] {G : Measure E} [SFinite G] {A : E → K → ℝ}
    (hA : ∀ k, Measurable fun x => A x k) (c t : ℝ)
    (hG : Integrable (fun x => Real.exp (t ^ 2 * (A x ⬝ᵥ A x + c ^ 2) / 2)) G) :
    Integrable (fun p : (K → ℝ) × (E × ℝ) => Real.exp (t * |A p.2.1 ⬝ᵥ p.1 + c * p.2.2|))
        ((Measure.pi fun _ : K => gaussianReal 0 1).prod (G.prod (gaussianReal 0 1))) ∧
      ∫ w, ∫ p, Real.exp (t * |A p.1 ⬝ᵥ w + c * p.2|) ∂(G.prod (gaussianReal 0 1))
          ∂(Measure.pi fun _ : K => gaussianReal 0 1) ≤
        2 * ∫ x, Real.exp (t ^ 2 * (A x ⬝ᵥ A x + c ^ 2) / 2) ∂G := by
  set γ := Measure.pi fun _ : K => gaussianReal 0 1
  set γ₁ := gaussianReal 0 1
  let H (q : E × ((K → ℝ) × ℝ)) := Real.exp (t * |A q.1 ⬝ᵥ q.2.1 + c * q.2.2|)
  have hHm : Measurable H := by
    simp only [H, dotProduct]
    fun_prop
  have hx (x : E) := integrable_exp_mul_abs_dotProduct_add_and_integral_le (A x) c t
  have hH : Integrable H (G.prod (γ.prod γ₁)) := by
    refine (integrable_prod_iff hHm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => (hx x).1, ?_⟩
    refine (hG.const_mul 2).mono'
      hHm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [H, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact (hx x).2
  have he : MeasurePreserving (fun p : (K → ℝ) × (E × ℝ) => (p.2.1, (p.1, p.2.2)))
      (γ.prod (G.prod γ₁)) (G.prod (γ.prod γ₁)) :=
    (measurePreserving_prodAssoc G γ γ₁).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id γ₁)).comp
        ((measurePreserving_prodAssoc γ G γ₁).symm MeasurableEquiv.prodAssoc))
  have hI : Integrable (fun p : (K → ℝ) × (E × ℝ) =>
      Real.exp (t * |A p.2.1 ⬝ᵥ p.1 + c * p.2.2|)) (γ.prod (G.prod γ₁)) :=
    he.integrable_comp_of_integrable hH
  refine ⟨hI, ?_⟩
  rw [← integral_prod (fun p : (K → ℝ) × (E × ℝ) =>
    Real.exp (t * |A p.2.1 ⬝ᵥ p.1 + c * p.2.2|)) hI, ← integral_const_mul]
  refine (he.integral_comp_of_aestronglyMeasurable hHm.aestronglyMeasurable).trans_le ?_
  rw [integral_prod _ hH]
  exact integral_mono hH.integral_prod_left (hG.const_mul 2) fun x => (hx x).2

/-- **Removing a tilt by a function of a Gaussian field.** Let `S w (x, ξ) = A x ⬝ᵥ w + c ξ` with
standard Gaussians `w` (shared by the replicas) and `ξ` (one for each replica), and let
`-D (1 + |s|) ≤ u s ≤ 0`. The average over `w` of the replica average of `F ≥ 0` under
`(G ⊗ 𝒩(0, 1)).tilted (u ∘ S w)` is at most
`2 exp (n D) G^n(F) G(exp (n² D² (‖A x‖² + c²) / 2))` for `n` replicas. -/
theorem integral_integral_pi_tilted_comp_field_le {E K ι : Type*} [MeasurableSpace E] [Fintype K]
    [Fintype ι] {G : Measure E} [IsProbabilityMeasure G] {A : E → K → ℝ}
    (hA : ∀ k, Measurable fun x => A x k) (c : ℝ) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ s, u s ≤ 0) {D : ℝ} (hD : ∀ s, -D * (1 + |s|) ≤ u s)
    (hG : Integrable (fun x => Real.exp ((Fintype.card ι * D) ^ 2 * (A x ⬝ᵥ A x + c ^ 2) / 2)) G)
    {F : (ι → E) → ℝ} (hF0 : ∀ σ, 0 ≤ F σ) (hF : Integrable F (Measure.pi fun _ : ι => G)) :
    ∫ w, ∫ σ : ι → E × ℝ, F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (G.prod (gaussianReal 0 1)).tilted
          fun p => u (A p.1 ⬝ᵥ w + c * p.2)) ∂(Measure.pi fun _ : K => gaussianReal 0 1) ≤
      2 * Real.exp (Fintype.card ι * D) * (∫ σ, F σ ∂(Measure.pi fun _ : ι => G)) *
        ∫ x, Real.exp ((Fintype.card ι * D) ^ 2 * (A x ⬝ᵥ A x + c ^ 2) / 2) ∂G := by
  set γ := Measure.pi fun _ : K => gaussianReal 0 1
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := by
    have h1 := hD 0
    rw [abs_zero, add_zero, mul_one] at h1
    linarith only [h1, hu0 0]
  obtain ⟨hI, hIle⟩ := integrable_exp_mul_abs_field_and_integral_le hA c (n * D) hG
  let S (w : K → ℝ) (p : E × ℝ) := A p.1 ⬝ᵥ w + c * p.2
  have hSm : Measurable fun q : (K → ℝ) × (E × ℝ) => S q.1 q.2 := by
    simp only [S, dotProduct]
    fun_prop
  have hle (w : K → ℝ) (p : E × ℝ) : Real.exp (-(n * u (S w p))) ≤
      Real.exp (n * D) * Real.exp (n * D * |S w p|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hD (S w p)) hn0
    linarith only [this]
  have hJ0 : 0 ≤ ∫ σ, F σ ∂(Measure.pi fun _ : ι => G) := integral_nonneg hF0
  have hpt : ∀ᵐ w ∂γ, ∫ σ : ι → E × ℝ, F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (G.prod (gaussianReal 0 1)).tilted fun p => u (S w p)) ≤
      (∫ σ, F σ ∂(Measure.pi fun _ : ι => G)) * (Real.exp (n * D) *
        ∫ p, Real.exp (n * D * |S w p|) ∂(G.prod (gaussianReal 0 1))) := by
    filter_upwards [hI.prod_right_ae] with w hw
    have hSw : Measurable (S w) := hSm.of_uncurry_left
    have hVn : Integrable (fun p => Real.exp (-(n * u (S w p)))) (G.prod (gaussianReal 0 1)) :=
      (hw.const_mul (Real.exp (n * D))).mono'
        ((hu.comp hSw).const_mul n).neg.exp.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle w p)
    have hfst : MeasurePreserving (fun σ : ι → E × ℝ => fun i => (σ i).1)
        (Measure.pi fun _ : ι => G.prod (gaussianReal 0 1)) (Measure.pi fun _ : ι => G) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_fst
    have h := integral_pi_tilted_le_mul_integral_exp_neg_of_nonpos (ι := ι)
      (ν := G.prod (gaussianReal 0 1)) (V := fun p => u (S w p))
      (hu.comp hSw).aestronglyMeasurable (fun p => hu0 _) hVn
      (F := fun σ => F fun i => (σ i).1) (fun σ => hF0 _) (hfst.integrable_comp_of_integrable hF)
    rw [hfst.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hJ0)
    rw [← integral_const_mul]
    exact integral_mono hVn (hw.const_mul _) (hle w)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => integral_nonneg fun σ => hF0 _)
    ((hI.integral_prod_left.const_mul _).const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIle (Real.exp_pos _).le)
    hJ0).trans_eq ?_
  ring

end MeasureTheory
