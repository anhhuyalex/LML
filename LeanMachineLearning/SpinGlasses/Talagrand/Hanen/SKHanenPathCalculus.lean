/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.LinearAlgebra.FiniteProductBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# The cavity-path average as a positive linear functional

For fixed `N, n, β, q, h` and `u`, the cavity-path average `f ↦ ν_u(f)` of an `n`-replica
observable (`skCavityPathMean`) is a positive linear functional.  Bundling it as a
`LinearMap` gives access to the generic bounds of
`ForMathlib/LinearAlgebra/FiniteProductBound.lean` (Cauchy-Schwarz, absolute values, products
of linear combinations).

## Main declarations

* `SpinGlasses.skCavityPathMeanLM`: `ν_u` as a linear functional.
* `SpinGlasses.skCavityPathMean_mono`: monotonicity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- `skCavityPathMean` is the nested Gibbs average for `skCavityPathEnergy` at the angle
`arccos √u`, that is, for Talagrand's `t = u`. -/
theorem skCavityPathMean_eq (N n : ℕ) (β q h u : ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h u f =
      ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n =>
          Measure.count.tilted (skCavityPathEnergy N β q h (Real.arccos √u) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := rfl

theorem skCavityPathMean_finset_sum (N n : ℕ) (β q h u : ℝ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (G : ι → (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h u (fun σ => ∑ j ∈ s, c j * G j σ) =
      ∑ j ∈ s, c j * skCavityPathMean N n β q h u (G j) := by
  simp only [skCavityPathMean_eq]
  exact integral_nested_gibbs_finset_sum (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
    (R := Fin n) _ (measurable_skCavityPathEnergy N β q h (Real.arccos √u)) s c G

/-- Marginalizing unused replicas preserves the cavity-path average at every path parameter. -/
theorem skCavityPathMean_comp_injective (N : ℕ) (β q h u : ℝ) {n R : ℕ}
    {ι : Fin n → Fin R} (hι : Function.Injective ι)
    (F : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N R β q h u (fun σ => F (fun r => σ (ι r))) =
      skCavityPathMean N n β q h u F := by
  simp only [skCavityPathMean_eq]
  apply integral_congr_ae (ae_of_all _ fun _ => ?_)
  apply integral_congr_ae (ae_of_all _ fun _ => ?_)
  exact integral_pi_comp_injective _ hι F (measurable_of_finite _).aestronglyMeasurable

/-- Domination passes through the cavity-path average. -/
theorem abs_skCavityPathMean_le (N n : ℕ) (β q h u : ℝ)
    {G H : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} (hGH : ∀ σ, |G σ| ≤ H σ) :
    |skCavityPathMean N n β q h u G| ≤ skCavityPathMean N n β q h u H := by
  simp only [skCavityPathMean_eq]
  exact abs_integral_nested_gibbs_le (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
    _ (measurable_skCavityPathEnergy N β q h (Real.arccos √u)) hGH

/-- The cavity-path average as a linear functional of the observable. -/
noncomputable def skCavityPathMeanLM (N n : ℕ) (β q h u : ℝ) :
    ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := skCavityPathMean N n β q h u f
  map_add' f g := by
    have := skCavityPathMean_finset_sum N n β q h u (Finset.univ : Finset (Fin 2)) (fun _ => 1)
      ![f, g]
    simp only [Fin.sum_univ_two, one_mul] at this
    exact this
  map_smul' c f := by
    have := skCavityPathMean_finset_sum N n β q h u (Finset.univ : Finset Unit) (fun _ => c)
      (fun _ => f)
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    simp only [RingHom.id_apply, smul_eq_mul]
    exact this

theorem skCavityPathMeanLM_apply (N n : ℕ) (β q h u : ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMeanLM N n β q h u f = skCavityPathMean N n β q h u f := rfl

/-- The cavity-path average commutes with multiplication by a constant. -/
theorem skCavityPathMean_const_mul (N n : ℕ) (β q h u c : ℝ)
    (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h u (fun σ => c * f σ) = c * skCavityPathMean N n β q h u f :=
  (skCavityPathMeanLM N n β q h u).map_smul c f

/-- The cavity-path average is monotone. -/
theorem skCavityPathMean_mono (N n : ℕ) (β q h u : ℝ)
    {f g : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    skCavityPathMean N n β q h u f ≤ skCavityPathMean N n β q h u g := by
  simp only [skCavityPathMean_eq]
  exact integral_nested_gibbs_mono _ _ _
    (measurable_skCavityPathEnergy N β q h (Real.arccos √u)) hfg

/-- The cavity-path averages of two observables differ by at most the average of the absolute
difference. -/
theorem abs_skCavityPathMean_sub_le (N n : ℕ) (β q h u : ℝ)
    (f g : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    |skCavityPathMean N n β q h u f - skCavityPathMean N n β q h u g| ≤
      skCavityPathMean N n β q h u (fun σ => |f σ - g σ|) :=
  (congrArg abs ((skCavityPathMeanLM N n β q h u).map_sub f g)).symm.trans_le
    (abs_skCavityPathMean_le N n β q h u fun _ => le_rfl)

/-- Cauchy-Schwarz for the cavity-path average. -/
theorem skCavityPathMean_mul_sq_le (N n : ℕ) (β q h u : ℝ)
    (f g : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h u (fun σ => f σ * g σ) ^ 2 ≤
      skCavityPathMean N n β q h u (fun σ => f σ ^ 2) *
        skCavityPathMean N n β q h u (fun σ => g σ ^ 2) :=
  (skCavityPathMeanLM N n β q h u).apply_mul_sq_le
    (fun _ _ hfg => skCavityPathMean_mono N n β q h u hfg) f g

end SpinGlasses
