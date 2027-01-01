/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential moments of Lipschitz functions on product spaces

The Laplace functional of a metric probability space is the largest exponential moment of a
`1`-Lipschitz function with mean zero. The Laplace functional of a product space, with the sum of
the distances, is at most the product of the Laplace functionals. Here this is proved for arbitrary
costs in place of the distances.

## Main results

* `MeasureTheory.lintegral_exp_mul_sub_integral_prod_le`: two spaces.
* `MeasureTheory.integrable_pi_of_abs_update_sub_le`: integrability from costs of the coordinates.
* `MeasureTheory.lintegral_exp_mul_sub_integral_pi_le_prod`: finitely many spaces.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 7.5.
* M. Ledoux, *The Concentration of Measure Phenomenon*, AMS (2001), Section 1.6.
-/

open Function Finset
open scoped ENNReal

public section

namespace MeasureTheory

/-- **Exponential moments on a product of two spaces.** Bound the exponential moments of `f (x, ·)`
about its mean for every `x`, and the exponential moment of the function `x ↦ ∫ f (x, y) dν(y)`
about its mean. The product of the two bounds is a bound for `f`. -/
theorem lintegral_exp_mul_sub_integral_prod_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X × Y → ℝ} (hf : Measurable f) (hfi : Integrable f (μ.prod ν))
    {l : ℝ} {L M : ℝ≥0∞}
    (hM : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (l * (f (x, y) - ∫ z, f (x, z) ∂ν))) ∂ν ≤ M)
    (hL : ∫⁻ x, ENNReal.ofReal
      (Real.exp (l * (∫ y, f (x, y) ∂ν - ∫ x, ∫ y, f (x, y) ∂ν ∂μ))) ∂μ ≤ L) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (l * (f p - ∫ q, f q ∂μ.prod ν))) ∂μ.prod ν ≤ L * M := by
  have hF : Measurable fun x ↦ ∫ y, f (x, y) ∂ν :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  rw [lintegral_prod _ (by fun_prop), integral_prod _ hfi]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (Real.exp (l * (f (x, y) - ∫ x, ∫ y, f (x, y) ∂ν ∂μ))) ∂ν ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal
          (Real.exp (l * (∫ y, f (x, y) ∂ν - ∫ x, ∫ y, f (x, y) ∂ν ∂μ))) * M ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (hM x) _)
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        ring_nf
    _ ≤ L * M := by
        rw [lintegral_mul_const _ (by fun_prop)]
        exact mul_le_mul_left hL _

/-- A function whose change in each coordinate is at most an integrable cost is integrable. -/
theorem integrable_pi_of_abs_update_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : ∀ i, α i → α i → ℝ}
    (hc : ∀ i x, Integrable (c i x) (μ i)) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (h : ∀ x i y, |f x - f (update x i y)| ≤ c i (x i) y) : Integrable f (Measure.pi μ) := by
  have hne (i : ι) : Nonempty (α i) := (μ i).nonempty_of_neZero
  let z : ∀ i, α i := fun i ↦ (hne i).some
  have h1 : Integrable (fun x : ∀ i, α i ↦ |f z| + ∑ i, c i (z i) (x i)) (Measure.pi μ) :=
    (integrable_const _).add (integrable_finsetSum _ fun i _ ↦
      (measurePreserving_eval μ i).integrable_comp_of_integrable (hc i (z i)))
  refine h1.mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h2 := dist_le_sum_of_dist_update_le_cost (s := fun _ ↦ Set.univ) (f := f) (c := c)
    (fun x _ i y _ ↦ h x i y) (x := z) (y := x) (fun _ ↦ trivial) fun _ ↦ trivial
  rw [Real.dist_eq, abs_sub_comm] at h2
  have h3 := abs_add_le (f z) (f x - f z)
  rw [add_sub_cancel] at h3
  exact h3.trans (by gcongr)

/-- The case of `Fin n`. -/
private theorem lintegral_exp_mul_sub_integral_pi_fin_le {l : ℝ} (n : ℕ) :
    ∀ {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : ∀ i, α i → α i → ℝ}
    (_ : ∀ i x, Integrable (c i x) (μ i)) {L : Fin n → ℝ≥0∞}
    (_ : ∀ i, ∀ g : α i → ℝ, Measurable g → (∀ x y, |g x - g y| ≤ c i x y) →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * (g x - ∫ y, g y ∂μ i))) ∂μ i ≤ L i)
    {f : (∀ i, α i) → ℝ} (_ : Measurable f)
    (_ : ∀ x i y, |f x - f (update x i y)| ≤ c i (x i) y),
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * (f x - ∫ y, f y ∂Measure.pi μ))) ∂Measure.pi μ ≤
      ∏ i, L i := by
  induction n with
  | zero =>
    intro α _ μ _ c _ L _ f _ _
    rw [Measure.pi_of_empty μ isEmptyElim]
    simp [Subsingleton.elim _ (isEmptyElim : ∀ i, α i)]
  | succ n ih =>
    intro α _ μ _ c hc L hL f hf h
    have hi := integrable_pi_of_abs_update_sub_le hc hf h
    have he := measurePreserving_piFinSuccAbove μ 0
    set e := MeasurableEquiv.piFinSuccAbove α 0
    have hfe : Measurable (f ∘ e.symm) := hf.comp e.symm.measurable
    have hce (x : α 0) (y : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
        e.symm (x, y) = Fin.insertNth 0 x y := rfl
    have h0 (x x' : α 0) (y : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
        |f (e.symm (x, y)) - f (e.symm (x', y))| ≤ c 0 x x' := by
      have h1 := h (Fin.insertNth 0 x y) 0 x'
      rwa [Fin.update_insertNth, Fin.insertNth_apply_same] at h1
    have h1 (x : α 0) (y : ∀ j : Fin n, α (Fin.succAbove 0 j)) (j : Fin n)
        (z : α (Fin.succAbove 0 j)) :
        |f (e.symm (x, y)) - f (e.symm (x, update y j z))| ≤ c (Fin.succAbove 0 j) (y j) z := by
      have h1 := h (Fin.insertNth 0 x y) (Fin.succAbove 0 j) z
      rwa [← Fin.insertNth_update, Fin.insertNth_apply_succAbove] at h1
    have hsec (x : α 0) : Measurable fun y ↦ f (e.symm (x, y)) :=
      hfe.comp measurable_prodMk_left
    have hseci (x : α 0) := integrable_pi_of_abs_update_sub_le
      (μ := fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ hc _) (hsec x) (h1 x)
    have key := lintegral_exp_mul_sub_integral_prod_le (l := l) hfe
      (he.symm.integrable_comp_of_integrable hi)
      (fun x ↦ ih (fun j ↦ hc _) (fun j ↦ hL _) (hsec x) (h1 x))
      (hL 0 (fun x ↦ ∫ y, f (e.symm (x, y)) ∂Measure.pi fun j ↦ μ (Fin.succAbove 0 j))
        hfe.stronglyMeasurable.integral_prod_right'.measurable fun x x' ↦ ?_)
    · rw [Fin.prod_univ_succAbove _ 0]
      have h2 : ∫ q, (f ∘ e.symm) q ∂(μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j)) =
          ∫ y, f y ∂Measure.pi μ := he.symm.integral_comp' f
      rw [h2] at key
      refine le_trans (le_of_eq ?_) key
      exact (he.symm.lintegral_comp_emb e.symm.measurableEmbedding _).symm
    · rw [← integral_sub (hseci x) (hseci x')]
      refine (norm_integral_le_of_norm_le_const
        (f := fun y ↦ f (e.symm (x, y)) - f (e.symm (x', y)))
        (ae_of_all _ fun y ↦ h0 x x' y)).trans_eq ?_
      rw [probReal_univ, mul_one]

/-- **Exponential moments on a product space.** Let `L i` bound the exponential moment of order `l`,
about the mean, of every function `g` on the space `α i` with `|g x - g y| ≤ c i x y`. If a change
of the coordinate `i` changes `f` by at most the cost `c i`, then the exponential moment of `f`
about its mean is at most `∏ i, L i`. For a distance `c i`, the smallest number `L i` is the Laplace
functional of the metric probability space `α i`. -/
theorem lintegral_exp_mul_sub_integral_pi_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {c : ∀ i, α i → α i → ℝ}
    (hc : ∀ i x, Integrable (c i x) (μ i)) {l : ℝ} {L : ι → ℝ≥0∞}
    (hL : ∀ i, ∀ g : α i → ℝ, Measurable g → (∀ x y, |g x - g y| ≤ c i x y) →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * (g x - ∫ y, g y ∂μ i))) ∂μ i ≤ L i)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (h : ∀ x i y, |f x - f (update x i y)| ≤ c i (x i) y) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * (f x - ∫ y, f y ∂Measure.pi μ))) ∂Measure.pi μ ≤
      ∏ i, L i := by
  let e := (Fintype.equivFin ι).symm
  have he := measurePreserving_piCongrLeft μ e
  have key := lintegral_exp_mul_sub_integral_pi_fin_le (l := l) _ (fun j ↦ hc (e j))
    (fun j ↦ hL (e j)) (hf.comp (MeasurableEquiv.piCongrLeft α e).measurable) fun x i y ↦ ?_
  · rw [e.prod_comp L] at key
    refine le_trans (le_of_eq ?_) key
    rw [← he.integral_comp' f]
    exact (he.lintegral_comp_emb (MeasurableEquiv.piCongrLeft α e).measurableEmbedding _).symm
  · have h1 := h (MeasurableEquiv.piCongrLeft α e x) (e i) y
    have h2 : update (MeasurableEquiv.piCongrLeft α e x) (e i) y =
        MeasurableEquiv.piCongrLeft α e (update x i y) := by
      ext j
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rcases eq_or_ne k i with rfl | hk
      · simp
      · rw [update_of_ne (e.injective.ne hk), update_of_ne hk,
          MeasurableEquiv.piCongrLeft_apply_apply]
    rw [h2, MeasurableEquiv.piCongrLeft_apply_apply] at h1
    exact h1
end MeasureTheory
