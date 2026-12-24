/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence in probability from almost every sequence

Let `z` be a sequence of independent variables with the same law `ρ`, and let `y` be independent of
`z`, with a law `Q n` that depends on `n`. Suppose that for almost every fixed sequence `z` the
probability of an event of `(z 0, …, z (n - 1))` and `y` tends to zero. Then the probability of the
event for random `z` tends to zero. In statistical physics the first statement is quenched in `z`.

## Main results

* `MeasureTheory.tendsto_measureReal_pi_prod_of_ae_infinitePi`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, Theorem 1.23 (dominated convergence).
-/

public section

open Filter Topology

namespace MeasureTheory

/-- **Convergence of the averaged probabilities.** If for almost every sequence `z` the section of
the event `S n` at `(z 0, …, z (n - 1))` has a probability that tends to zero, then so has `S n`. -/
theorem tendsto_measureReal_pi_prod_of_ae_infinitePi {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] {Q : ∀ n, Measure (Y n)}
    [∀ n, IsProbabilityMeasure (Q n)] {S : ∀ n, Set ((Fin n → X) × Y n)}
    (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => ρ),
      Tendsto (fun n => (Q n).real (Prod.mk (fun i : Fin n => z i) ⁻¹' S n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin n => ρ).prod (Q n)).real (S n)) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : Measurable fun x : Fin n → X => (Q n).real (Prod.mk x ⁻¹' S n) :=
    (measurable_measure_prodMk_left (hS n)).ennreal_toReal
  have hmap (n : ℕ) : MeasurePreserving (fun (z : ℕ → X) (i : Fin n) => z i)
      (Measure.infinitePi fun _ : ℕ => ρ) (Measure.pi fun _ : Fin n => ρ) :=
    ⟨by fun_prop, by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ) Fin.val_injective⟩
  have heq (n : ℕ) : ((Measure.pi fun _ : Fin n => ρ).prod (Q n)).real (S n) =
      ∫ z, (Q n).real (Prod.mk (fun i : Fin n => z i) ⁻¹' S n)
        ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
    have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ => ρ)
      (hmap n).measurable.aemeasurable (hmeas n).aestronglyMeasurable
    rw [(hmap n).map_eq] at h1
    rw [← h1, measureReal_def, Measure.prod_apply (hS n)]
    exact (integral_toReal (measurable_measure_prodMk_left (hS n)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  simp only [heq]
  rw [← integral_zero (ℕ → X) ℝ (μ := Measure.infinitePi fun _ : ℕ => ρ)]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hmeas n).comp (hmap n).measurable).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one) h

end MeasureTheory
