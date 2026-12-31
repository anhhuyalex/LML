/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSuccAbove

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Splitting one constraint off the Shcherbina--Tirozzi model

In a system with `M + 1` constraints and one potential per constraint, the constraint `k` can be
separated from the others: its row of disorder is independent of the system without it, and it
changes the Gibbs measure by the density `exp (u k (S k))`. The corresponding statement for the
free energy is `SpinGlasses.integral_log_partition_shcherbinaTirozzi_sub_removeRow`.

## Main declarations

* `SpinGlasses.integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow`: averages of a function of
  the row `k` and of the replicas.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

variable {N M : ℕ}

/-- **Separating one constraint.** The average over the disorder of a replica average of a function
of the row `k` and of the replicas is computed with an independent row `g`, which changes the Gibbs
measure of the system without the constraint `k` by the density `exp (u k (S g))`. -/
theorem integral_integral_pi_shcherbinaTirozziGibbs_eq_removeRow {R : Type*} [Fintype R] {κ h : ℝ}
    {u : Fin (M + 1) → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (k : Fin (M + 1))
    {F : (Fin N → ℝ) → (R → ℝ^N) → ℝ}
    (hF : Measurable fun p : (Fin N → ℝ) × (R → ℝ^N) => F p.1 p.2)
    (hi : Integrable (fun d : Dis[N, M + 1] => ∫ σ, F (d.1 k) σ
      ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d])) law[N, M + 1]) :
    Integrable (fun d : Dis[N, M] => ∫ g, ∫ σ, F g σ
        ∂(Measure.pi fun _ : R => Measure.tilted volume fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 x +
            u k ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) law[N, M] ∧
    ∫ d : Dis[N, M + 1], ∫ σ, F (d.1 k) σ ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d])
        ∂law[N, M + 1] =
      ∫ d : Dis[N, M], ∫ g, ∫ σ, F g σ ∂(Measure.pi fun _ : R => Measure.tilted volume fun x =>
          -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) d.1 d.2 x +
            u k ((Real.sqrt N)⁻¹ * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂law[N, M] := by
  have he := measurePreserving_piSuccAbove_prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1) k
  let f (p : Dis[N, M] × (Fin N → ℝ)) := ∫ σ, F p.2 σ
    ∂(Measure.pi fun _ : R => Measure.tilted volume fun x =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) p.1.1 p.1.2 x +
        u k ((Real.sqrt N)⁻¹ * ∑ i, p.2 i * x i))
  have hE : Measurable fun p : (Dis[N, M] × (Fin N → ℝ)) × ℝ^N =>
      -shcherbinaTirozziHamiltonian κ h (fun j => u (k.succAbove j)) p.1.1.1 p.1.1.2 p.2 +
        u k ((Real.sqrt N)⁻¹ * ∑ i, p.1.2 i * p.2 i) :=
    ((measurable_shcherbinaTirozziHamiltonian κ h fun j => hu (k.succAbove j)).neg.comp
      (g := fun q : Dis[N, M] × ℝ^N => -shcherbinaTirozziHamiltonian κ h
        (fun j => u (k.succAbove j)) q.1.1 q.1.2 q.2)
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
        ((hu k).comp (by fun_prop))
  have hf : Measurable f := measurable_integral_pi_tilted hE
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hfe (d : Dis[N, M + 1]) : f ((fun j => d.1 (k.succAbove j), d.2), d.1 k) =
      ∫ σ, F (d.1 k) σ ∂(Measure.pi fun _ : R => gibbs[κ, h, u, d]) := by
    simp only [f, neg_shcherbinaTirozziHamiltonian_eq_removeRow_add κ h u k d.1 d.2]
  simp only [← hfe] at hi ⊢
  have hfi := (he.integrable_comp hf.aestronglyMeasurable).1 hi
  refine ⟨hfi.integral_prod_left, ?_⟩
  rw [← integral_prod f hfi]
  exact he.integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable

end SpinGlasses
