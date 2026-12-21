/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Replica averages under a small bounded energy perturbation

If `ρ` is a probability measure and `δ` a bounded energy, the `ι`-replica average of an observable
under `ρ.tilted δ` is close to that under `ρ` when `ρ(δ²)` is small, with an exponential factor in
the sup norm of `δ` only.  The bound follows from the weighted tilt comparison
`abs_integral_tilted_sub_integral_tilted_le_weighted` and `Measure.pi_tilted_eq_tilted_sum`.

* `MeasureTheory.abs_integral_pi_tilted_sub_le`: the comparison.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Replica averages under a small bounded energy perturbation.** Let `ρ` be a probability
measure and `δ` a measurable energy with `|δ| ≤ S`. For an `ι`-replica observable `F` bounded by
`A`, the average over `ι` independent copies of `ρ.tilted δ` differs from that over `ρ` by at most
`e^{2 |ι| S} (l A² + l⁻¹ |ι|² ρ(δ²)) / 2` for every `l > 0`. -/
theorem abs_integral_pi_tilted_sub_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {δ : X → ℝ} (hδ : Measurable δ) {S : ℝ}
    (hS : ∀ x, |δ x| ≤ S) {F : (ι → X) → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ τ, |F τ| ≤ A)
    {l : ℝ} (hl : 0 < l) :
    |∫ τ, F τ ∂(Measure.pi fun _ : ι => ρ.tilted δ) - ∫ τ, F τ ∂(Measure.pi fun _ : ι => ρ)| ≤
      Real.exp (2 * ((Fintype.card ι : ℝ) * S)) *
        ((l * A ^ 2 + l⁻¹ * ((Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ)) / 2) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ρ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x₀)
  have hw0 : 0 ≤ (Fintype.card ι : ℝ) * S := by positivity
  have hW : Measurable fun τ : ι → X => ∑ i, δ (τ i) :=
    Finset.measurable_sum _ fun i _ => hδ.comp (measurable_pi_apply i)
  have hWb (τ : ι → X) : |∑ i, δ (τ i)| ≤ (Fintype.card ι : ℝ) * S :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hS (τ i)
  have h := abs_integral_tilted_sub_integral_tilted_le_weighted
    (ν := Measure.pi fun _ : ι => ρ) (W₀ := fun _ => 0) (W₁ := fun τ => ∑ i, δ (τ i)) (g := F)
    measurable_const hW hF (w := (Fintype.card ι : ℝ) * S) (G := A) (fun _ => by simpa using hw0)
    hWb hA hl
  rw [← pi_tilted_eq_tilted_pi (μ := ρ) (E := δ), show (fun _ : ι → X => (0 : ℝ)) = 0 from rfl,
    tilted_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hFm : ∫ τ, F τ ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤ A ^ 2 := by
    have : ∀ τ, F τ ^ 2 ≤ A ^ 2 := fun τ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA τ) 2
    calc _ ≤ ∫ τ, A ^ 2 ∂(Measure.pi fun _ : ι => ρ) :=
          integral_mono_of_nonneg (ae_of_all _ fun τ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ this)
      _ = A ^ 2 := by simp
  have hδ2 : ∫ τ, (∑ i, δ (τ i) - 0) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
      (Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ := by
    have hi (i : ι) : Integrable (fun τ : ι → X => δ (τ i) ^ 2) (Measure.pi fun _ : ι => ρ) :=
      integrable_of_measurable_bound (M := S ^ 2)
        ((hδ.comp (measurable_pi_apply i)).pow_const 2) fun τ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS _) 2
    have hpt (τ : ι → X) : (∑ i, δ (τ i) - 0) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, δ (τ i) ^ 2 := by
      rw [sub_zero]
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => δ (τ i))
    calc _ ≤ ∫ τ, (Fintype.card ι : ℝ) * ∑ i, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) :=
          integral_mono_of_nonneg (ae_of_all _ fun τ => sq_nonneg _)
            ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (ae_of_all _ hpt)
      _ = (Fintype.card ι : ℝ) * ∑ i : ι, ∫ τ, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
      _ = (Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ := by
          have : ∀ i : ι, ∫ τ, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) = ∫ x, δ x ^ 2 ∂ρ :=
            fun i => (measurePreserving_eval (fun _ : ι => ρ) i)
              |>.integral_comp_of_aestronglyMeasurable (g := fun x => δ x ^ 2)
                (hδ.pow_const 2).aestronglyMeasurable
          simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have := mul_le_mul_of_nonneg_left hFm hl.le
  have := mul_le_mul_of_nonneg_left hδ2 (inv_nonneg.2 hl.le)
  linarith

end MeasureTheory
