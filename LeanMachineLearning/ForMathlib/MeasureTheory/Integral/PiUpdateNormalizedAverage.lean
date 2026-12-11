/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The marginal of a normalized average over a product

For a probability measure `μ` and a bounded positive weight `E (ρ, ε)`, `ε ∈ α^L`, the density
`ε ↦ ⟨E(·, ε)⟩_μ / ⟨Av E⟩_μ` has the one-coordinate marginal
`y ↦ ⟨W(·, y)⟩_μ / ∫ ⟨W(·, y')⟩_μ dη(y')` with `W (ρ, y) = ∫ E (ρ, ε[ℓ := y]) dη^{⊗ L}`
(`MeasureTheory.integral_update_div_integral_integral_eq`): integrating out the other coordinates
first. This identifies the density of one removed spin with a normalized average of one weight
(Talagrand's (6.77) and (6.137)).
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {Ρ α L : Type*} [MeasurableSpace Ρ] [MeasurableSpace α] [Fintype L] [DecidableEq L]
  (η : Measure α) [IsProbabilityMeasure η]

/-- **The marginal of a normalized average over `ε ∈ α^L`.** For a probability measure `μ` on `Ρ`
and a bounded positive jointly measurable `E (ρ, ε)`, the density `ε ↦ ⟨E(·, ε)⟩_μ / ⟨Av E⟩_μ`
has the marginal at `ℓ` equal to `y ↦ ⟨W(·, y)⟩_μ / ∫ ⟨W(·, y')⟩_μ dη(y')`, with
`W (ρ, y) = ∫ E (ρ, ε[ℓ := y]) dη^{⊗ L}`: integrate out the other coordinates first. -/
theorem integral_update_div_integral_integral_eq (μ : Measure Ρ) [IsProbabilityMeasure μ]
    {E : Ρ → (L → α) → ℝ} (hE : Measurable (Function.uncurry E)) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ ρ ε, m ≤ E ρ ε ∧ E ρ ε ≤ M) (ℓ : L) (y : α) :
    ∫ ε', (∫ ρ, E ρ (update ε' ℓ y) ∂μ) / ∫ ρ, ∫ ε, E ρ ε ∂(Measure.pi fun _ : L => η) ∂μ
        ∂(Measure.pi fun _ : L => η) =
      (∫ ρ, ∫ ε', E ρ (update ε' ℓ y) ∂(Measure.pi fun _ : L => η) ∂μ) /
        ∫ y', ∫ ρ, ∫ ε', E ρ (update ε' ℓ y') ∂(Measure.pi fun _ : L => η) ∂μ ∂η := by
  set Q : Measure (L → α) := Measure.pi fun _ : L => η with hQ
  have hEb : ∀ ρ ε, ‖E ρ ε‖ ≤ M := fun ρ ε => by
    rw [Real.norm_eq_abs, abs_of_pos (hm.trans_le (hb ρ ε).1)]; exact (hb ρ ε).2
  have hEi : Integrable (Function.uncurry E) (μ.prod Q) :=
    Integrable.of_bound hE.aestronglyMeasurable M (ae_of_all _ fun z => hEb z.1 z.2)
  -- the partially evaluated weight
  have hupd : ∀ y' : α, Measurable fun p : Ρ × (L → α) => E p.1 (update p.2 ℓ y') := fun y' =>
    hE.comp (measurable_fst.prodMk
      (measurable_update'.comp (measurable_snd.prodMk measurable_const)))
  have hGm : Measurable fun z : (Ρ × α) × (L → α) => E z.1.1 (update z.2 ℓ z.1.2) :=
    hE.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_update'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hGint : ∀ y' : α, Integrable (fun p : Ρ × (L → α) => E p.1 (update p.2 ℓ y')) (μ.prod Q) :=
    fun y' => Integrable.of_bound (hupd y').aestronglyMeasurable M
      (ae_of_all _ fun z => hEb z.1 _)
  have hGsm : Measurable fun q : Ρ × α => ∫ ε', E q.1 (update ε' ℓ q.2) ∂Q :=
    (hGm.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hGb : ∀ q : Ρ × α, ‖∫ ε', E q.1 (update ε' ℓ q.2) ∂Q‖ ≤ M := fun q => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ε' => hEb _ _)).trans ?_
    simp
  have hGi : Integrable (fun q : Ρ × α => ∫ ε', E q.1 (update ε' ℓ q.2) ∂Q) (μ.prod η) :=
    Integrable.of_bound hGsm.aestronglyMeasurable M (ae_of_all _ hGb)
  -- numerator
  have hnum : ∫ ε', (∫ ρ, E ρ (update ε' ℓ y) ∂μ) ∂Q =
      ∫ ρ, ∫ ε', E ρ (update ε' ℓ y) ∂Q ∂μ :=
    integral_integral_swap (f := fun ε' ρ => E ρ (update ε' ℓ y)) (by exact (hGint y).swap)
  -- the normalization
  have hZ : ∫ ρ, ∫ ε, E ρ ε ∂Q ∂μ = ∫ y', ∫ ρ, ∫ ε', E ρ (update ε' ℓ y') ∂Q ∂μ ∂η := by
    have h1 : ∀ ρ, ∫ ε, E ρ ε ∂Q = ∫ y', ∫ ε', E ρ (update ε' ℓ y') ∂Q ∂η := fun ρ => by
      have hfi : Integrable (E ρ) Q := by
        refine Integrable.of_bound
          (hE.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          M (ae_of_all _ fun ε => hEb ρ ε)
      have hP := integrable_update_pi (fun _ : L => η) ℓ hfi
      rw [integral_pi_eq_integral_update (fun _ : L => η) ℓ hfi,
        integral_integral_swap (f := fun x t => E ρ (update x ℓ t)) (by exact hP)]
    simp_rw [h1]
    exact integral_integral_swap (f := fun ρ y' => ∫ ε', E ρ (update ε' ℓ y') ∂Q) hGi
  rw [integral_div, hnum, hZ]

end MeasureTheory
