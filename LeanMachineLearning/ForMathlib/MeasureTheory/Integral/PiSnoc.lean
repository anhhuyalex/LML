/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Integrals over `Fin (n + 1) → X` split at the last coordinate

For the product measure `μ^{⊗(n+1)}`, the vector `z : Fin (n + 1) → X` is rebuilt from its first `n`
coordinates `a` and its last coordinate `c` by `Fin.snoc a c`. The change of variables
`MeasurableEquiv.piFinSuccAbove` turns the integral over `z` into an integral over the product
`μ ⊗ μ^{⊗n}` of `(c, a)`:

* `MeasureTheory.integral_pi_snoc`:
  `∫ z, f z ∂μ^{⊗(n+1)} = ∫ (c, a), f (Fin.snoc a c) ∂(μ ⊗ μ^{⊗n})`;
* `MeasureTheory.integral_integral_pi_snoc`: the iterated form `∫ c, ∫ a, f (Fin.snoc a c)` for an
  integrable `f`;
* `MeasureTheory.integral_integral_pi_snoc_swap`: for a bounded jointly measurable `K z w`, the
  integral `∫ z, ∫ w, K z w` equals `∫ w, ∫ a, ∫ c, K (Fin.snoc a c) w`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Splitting off the last coordinate with `Fin.snoc`.** An integral against the i.i.d. product
law on `Fin (n + 1) → X` is the integral of `f (Fin.snoc a c)` against the product of the
law of the last coordinate `c` and the i.i.d. law of the first `n` coordinates `a`. -/
theorem integral_pi_snoc (μ : Measure X) [SigmaFinite μ] {n : ℕ} (f : (Fin (n + 1) → X) → V) :
    ∫ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ p : X × (Fin n → X), f (Fin.snoc (α := fun _ : Fin (n + 1) => X) p.2 p.1)
        ∂μ.prod (Measure.pi fun _ : Fin n => μ) := by
  rw [← integral_pi_succ_last μ (fun p : X × (Fin n → X) =>
    f (Fin.snoc (α := fun _ : Fin (n + 1) => X) p.2 p.1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg f (Fin.snoc_init_self z).symm

/-- **The iterated form of `integral_pi_snoc`:** first the last coordinate `c`, then the first `n`
coordinates `a`, for a function integrable for the product law of `(c, a)`. -/
theorem integral_integral_pi_snoc (μ : Measure X) [SigmaFinite μ] {n : ℕ}
    (f : (Fin (n + 1) → X) → V)
    (hf : Integrable (fun p : X × (Fin n → X) =>
      f (Fin.snoc (α := fun _ : Fin (n + 1) => X) p.2 p.1))
      (μ.prod (Measure.pi fun _ : Fin n => μ))) :
    ∫ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ c, ∫ a, f (Fin.snoc (α := fun _ : Fin (n + 1) => X) a c)
        ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  rw [integral_pi_snoc, integral_prod _ hf]

private theorem hbd_aux {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {f : α → ℝ} {C : ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- **Reordering a bounded double integral over `Fin (n + 1) → X` and a second variable.** For a
bounded jointly measurable `K`, the integral over `z` and `w` becomes: first the last coordinate
`c` of `z`, then its first `n` coordinates `a`, all inside the integral in `w`. -/
theorem integral_integral_pi_snoc_swap {W : Type*} [MeasurableSpace W] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure W) [IsFiniteMeasure ν] {n : ℕ}
    (K : (Fin (n + 1) → X) → W → ℝ) (hK : Measurable (Function.uncurry K)) {C : ℝ}
    (hC : ∀ z w, |K z w| ≤ C) :
    ∫ z, ∫ w, K z w ∂ν ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ w, ∫ a, ∫ c, K (Fin.snoc (α := fun _ : Fin (n + 1) => X) a c) w ∂μ
        ∂(Measure.pi fun _ : Fin n => μ) ∂ν := by
  have hKz : ∀ w, Measurable fun z => K z w := fun w =>
    hK.comp (measurable_id.prodMk measurable_const)
  have hsn : Measurable fun p : X × (Fin n → X) =>
      (Fin.snoc (α := fun _ : Fin (n + 1) => X) p.2 p.1 : Fin (n + 1) → X) :=
    by
      have h := (MeasurableEquiv.finSuccProd X n).symm.measurable.comp
        (measurable_swap : Measurable (Prod.swap : X × (Fin n → X) → (Fin n → X) × X))
      convert h using 2 with p
      exact (MeasurableEquiv.finSuccProd_symm_apply n (p.2, p.1)).symm
  rw [integral_integral_swap (hbd_aux hK fun p => hC _ _)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [integral_integral_pi_snoc μ (fun z => K z w)
    (hbd_aux ((hKz w).comp hsn) fun p => hC _ _)]
  exact integral_integral_swap (f := fun (c : X) (a : Fin n → X) => K (Fin.snoc a c) w)
    (hbd_aux ((hKz w).comp hsn) fun p => hC _ _)

end MeasureTheory
