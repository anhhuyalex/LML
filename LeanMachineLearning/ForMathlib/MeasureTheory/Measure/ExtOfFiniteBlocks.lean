/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite measures on arrays are determined by their finite blocks

A finite Borel measure on the arrays `ℕ → ℕ → X` is determined by the averages of the bounded
continuous functions of the upper-left `n × n` blocks, for all `n`. The proof extends a block by a
constant outside it: these extensions converge to the array, and dominated convergence passes the
equality of the averages to every bounded continuous function of the whole array.

## Main declarations

* `MeasureTheory.Measure.ext_of_forall_integral_block_eq`: two finite measures on arrays with the
  same averages of bounded continuous block functions are equal.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_tendsto_integral_block`: laws of arrays in a
  compact set converge weakly, along any filter, if the averages of the bounded continuous block
  functions converge.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- **A finite measure on arrays is determined by its finite blocks.** Two finite measures on the
arrays `ℕ → ℕ → X` agree if the bounded continuous functions of the upper-left `n × n` blocks have
the same averages for all `n`. -/
theorem Measure.ext_of_forall_integral_block_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SecondCountableTopology X] {μ ν : Measure (ℕ → ℕ → X)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ (n : ℕ) (F : BoundedContinuousFunction (Fin n → Fin n → X) ℝ),
      ∫ R, F (fun k k' => R k k') ∂μ = ∫ R, F (fun k k' => R k k') ∂ν) : μ = ν := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · rw [μ.eq_zero_of_isEmpty, ν.eq_zero_of_isEmpty]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  -- the array that agrees with `Q` on the block and is `x₀` outside
  let E (n : ℕ) (Q : Fin n → Fin n → X) : ℕ → ℕ → X := fun k k' =>
    if hk : k < n ∧ k' < n then Q ⟨k, hk.1⟩ ⟨k', hk.2⟩ else x₀
  have hE (n : ℕ) : Continuous (E n) :=
    continuous_pi fun k => continuous_pi fun k' => by
      simp only [E]; split_ifs <;> fun_prop
  have hlim (R : ℕ → ℕ → X) : Tendsto (fun n => E n fun k k' => R k k') atTop (𝓝 R) :=
    tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' => tendsto_const_nhds.congr'
      ((eventually_gt_atTop (max k k')).mono fun n hn => by
        simp [E, (le_max_left k k').trans_lt hn, (le_max_right k k').trans_lt hn])
  have hG (ρ : Measure (ℕ → ℕ → X)) [IsFiniteMeasure ρ] : Tendsto
      (fun n => ∫ R, G (E n fun k k' => R k k') ∂ρ) atTop (𝓝 (∫ R, G R ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖G‖)
      (fun n => (G.continuous.comp ((hE n).comp (by fun_prop :
        Continuous fun R : ℕ → ℕ → X => fun k k' : Fin n => R k k'))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun R => G.norm_coe_le_norm _)
      (ae_of_all _ fun R => (G.continuous.tendsto R).comp (hlim R))
  refine tendsto_nhds_unique (hG μ) ((hG ν).congr fun n => ?_)
  exact (h n (G.compContinuous ⟨E n, hE n⟩)).symm

/-- **Weak convergence of the laws of arrays from their finite blocks.** Let the laws `μ i` on the
arrays `ℕ → ℕ → X` be eventually carried by one compact set. If the averages of the bounded
continuous functions of the upper-left `n × n` blocks converge to the averages under `ν` for all
`n`, then `μ i` converges weakly to `ν`. The filter is arbitrary. -/
theorem ProbabilityMeasure.tendsto_of_forall_tendsto_integral_block {ι X : Type*} {l : Filter ι}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X] [T2Space X]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → X)} {ν : ProbabilityMeasure (ℕ → ℕ → X)}
    {K : Set (ℕ → ℕ → X)} (hK : IsCompact K)
    (hμ : ∀ᶠ i in l, (μ i : Measure (ℕ → ℕ → X)) K = 1)
    (h : ∀ (n : ℕ) (F : BoundedContinuousFunction (Fin n → Fin n → X) ℝ),
      Tendsto (fun i => ∫ R, F (fun k k' => R k k') ∂(μ i : Measure (ℕ → ℕ → X))) l
        (𝓝 (∫ R, F (fun k k' => R k k') ∂(ν : Measure (ℕ → ℕ → X))))) :
    Tendsto μ l (𝓝 ν) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  obtain ⟨ν', hν'⟩ := ProbabilityMeasure.exists_tendsto_ultrafilter_of_measure_eq_one hK (hU hμ)
  have hν : ν' = ν := ProbabilityMeasure.toMeasure_injective <|
    Measure.ext_of_forall_integral_block_eq fun n F => tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν'
        (F.compContinuous ⟨fun R k k' => R k k', by fun_prop⟩)) ((h n F).mono_left hU)
  exact hν ▸ hν'

end MeasureTheory
