/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiFinConsSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Integrals over `Fin (n + 1) → X` split at the last coordinate

For the product measure `μ^{⊗(n+1)}`, the vector `z : Fin (n + 1) → X` is rebuilt from its first `n`
coordinates `a` and its last coordinate `c` by `Fin.snoc a c`. The change of variables
`MeasurableEquiv.piFinSuccAbove` turns the integral over `z` into an integral over the product
`μ ⊗ μ^{⊗n}` of `(c, a)`:

* `MeasureTheory.integral_pi_eq_integral_finSnoc`: the general form, for different spaces and laws;
* `MeasureTheory.integral_pi_snoc`:
  `∫ z, f z ∂μ^{⊗(n+1)} = ∫ (c, a), f (Fin.snoc a c) ∂(μ ⊗ μ^{⊗n})`;
* `MeasureTheory.integral_integral_pi_snoc`: the iterated form `∫ c, ∫ a, f (Fin.snoc a c)` for an
  integrable `f`;
* `MeasureTheory.integral_integral_pi_snoc_swap`: for a bounded jointly measurable `K z w`, the
  integral `∫ z, ∫ w, K z w` equals `∫ w, ∫ a, ∫ c, K (Fin.snoc a c) w`;
* `MeasureTheory.integral_integral_prod_pi_eq_zero_of_snoc`: an iterated integral vanishes if the
  double integral over the last coordinate and one further variable does.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Splitting off the last coordinate with `Fin.snoc`, for different spaces and laws.** An
integral against a product law on `∀ i : Fin (n + 1), α i` is the integral of `f (Fin.snoc a c)`
against the product of the law of the last coordinate `c` and the law of the first `n` coordinates
`a`. The function `f` is arbitrary. -/
theorem integral_pi_eq_integral_finSnoc {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : (∀ i, α i) → V) :
    ∫ z, f z ∂Measure.pi μ = ∫ p : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
      f (Fin.snoc p.2 p.1) ∂(μ (Fin.last n)).prod (Measure.pi fun i : Fin n => μ i.castSucc) := by
  have he : MeasurableEmbedding fun p : α (Fin.last n) × (∀ i : Fin n, α i.castSucc) =>
      (Fin.snoc p.2 p.1 : ∀ i, α i) :=
    .of_measurable_inverse (measurable_fin_snoc_pair.comp measurable_swap)
      (by
        convert MeasurableSet.univ
        exact Set.range_eq_univ.2 fun z => ⟨(z (Fin.last n), Fin.init z), Fin.snoc_init_self z⟩)
      (g := fun z => (z (Fin.last n), fun j => z j.castSucc))
      ((measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply _))
      fun p => by simp
  exact (((Measure.measurePreserving_finSnoc_castSucc μ).comp
    Measure.measurePreserving_swap).integral_comp he f).symm

/-- **Splitting off the last coordinate with `Fin.snoc`.** An integral against the i.i.d. product
law on `Fin (n + 1) → X` is the integral of `f (Fin.snoc a c)` against the product of the
law of the last coordinate `c` and the i.i.d. law of the first `n` coordinates `a`. -/
theorem integral_pi_snoc (μ : Measure X) [SigmaFinite μ] {n : ℕ} (f : (Fin (n + 1) → X) → V) :
    ∫ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ p : X × (Fin n → X), f (Fin.snoc (α := fun _ : Fin (n + 1) => X) p.2 p.1)
        ∂μ.prod (Measure.pi fun _ : Fin n => μ) :=
  integral_pi_eq_integral_finSnoc (fun _ => μ) f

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
  rw [integral_integral_swap (integrable_of_measurable_bound hK fun p => hC _ _)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [integral_integral_pi_snoc μ (fun z => K z w)
    (integrable_of_measurable_bound ((hKz w).comp hsn) fun p => hC _ _)]
  exact integral_integral_swap (f := fun (c : X) (a : Fin n → X) => K (Fin.snoc a c) w)
    (integrable_of_measurable_bound ((hKz w).comp hsn) fun p => hC _ _)

/-- **An iterated integral that vanishes through its last coordinates.** Let `Φ` be bounded and
jointly measurable in `(z, z') ∈ Z × (Fin (n + 1) → X)` and `(y, t) ∈ Y × T`. If, with `z`, the
first `n` coordinates of `z'` and `y` fixed, the double integral of `Φ` over the last coordinate of
`z'` and over `t` vanishes, then the full integral vanishes. -/
theorem integral_integral_prod_pi_eq_zero_of_snoc {Z Y T : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace T] {κ : Measure Z} [IsFiniteMeasure κ] {μ : Measure X}
    [IsProbabilityMeasure μ] {ρ : Measure Y} [IsFiniteMeasure ρ] {ν : Measure T}
    [IsFiniteMeasure ν] {n : ℕ} {Φ : Z × (Fin (n + 1) → X) → Y × T → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) {C : ℝ} (hC : ∀ p ω, |Φ p ω| ≤ C)
    (h : ∀ z (a : Fin n → X) y,
      ∫ c, ∫ t, Φ (z, Fin.snoc (α := fun _ => X) a c) (y, t) ∂ν ∂μ = 0) :
    ∫ p, ∫ ω, Φ p ω ∂ρ.prod ν ∂κ.prod (Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
  have hm : Measurable fun p => ∫ ω, Φ p ω ∂ρ.prod ν :=
    (StronglyMeasurable.integral_prod_right hΦ.stronglyMeasurable).measurable
  rw [integral_prod _ (integrable_of_measurable_bound hm fun p =>
    (Real.norm_eq_abs _).symm.trans_le
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => hC p ω)))]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  have e (z' : Fin (n + 1) → X) :
      ∫ ω, Φ (z, z') ω ∂ρ.prod ν = ∫ y, ∫ t, Φ (z, z') (y, t) ∂ν ∂ρ :=
    integral_prod _ (integrable_of_measurable_bound
      (hΦ.comp (measurable_const.prodMk measurable_id)) fun ω => hC _ ω)
  simp only [e]
  rw [integral_integral_pi_snoc_swap μ ρ (fun z' y => ∫ t, Φ (z, z') (y, t) ∂ν)
    (StronglyMeasurable.integral_prod_right (f := fun (p : (Fin (n + 1) → X) × Y) t =>
      Φ (z, p.1) (p.2, t)) (hΦ.comp (((measurable_const.prodMk
        (measurable_fst.comp measurable_fst)).prodMk ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd)))).stronglyMeasurable).measurable
    fun z' y => (Real.norm_eq_abs _).symm.trans_le
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun t => hC _ _))]
  simp [h]

end MeasureTheory
