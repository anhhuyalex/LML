/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.UnaryClauses
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundMean
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp

/-!
# Pressure of the diluted model with unary clauses

With one spin in each clause, the partition function factors over the sites. The pressure
is the expected log partition function of a single site for every positive system size.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

/-- With unary clauses, the normalized expected log partition function is its one-site value.
The finite spin type and the mark law are arbitrary. -/
theorem dilutedPressure_unary {ι S T : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype S] [Nonempty S] [MeasurableSpace T] {θ : T → (Fin 1 → S) → ℝ}
    (hθm : ∀ s, Measurable (fun t => θ t s)) {B : T → ℝ} (hBm : Measurable B)
    (hθ : ∀ t s, |θ t s| ≤ B t) (ν : Measure T) [IsProbabilityMeasure ν] (hB : Integrable B ν)
    (γ : ℝ≥0) :
    dilutedPressure ι 1 θ ν γ =
      ∫ z : ℕ × (ℕ → T), log (∑ s : S, exp (∑ j ∈ range z.1, θ (z.2 j) fun _ => s))
        ∂(poissonMeasure γ).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  let P := (poissonMeasure γ).prod (Measure.infinitePi fun _ : ℕ => ν)
  let E (z : ℕ × (ℕ → T)) (s : S) := ∑ j ∈ range z.1, θ (z.2 j) fun _ => s
  let G (z : ℕ × (ℕ → T)) := log (∑ s : S, exp (E z s))
  have hEm (s : S) : Measurable (fun z => E z s) :=
    measurable_from_prod_countable_right (f := fun z => E z s) fun n => by
      change Measurable (fun y : ℕ → T => ∑ j ∈ range n, θ (y j) (fun _ => s))
      exact Finset.measurable_sum _ fun j _ => (hθm (fun _ => s)).comp (measurable_pi_apply j)
  have hEB (z : ℕ × (ℕ → T)) (s : S) : |E z s| ≤ ∑ j ∈ range z.1, B (z.2 j) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hθ _ _)
  have hBi : Integrable (fun z : ℕ × (ℕ → T) => ∑ j ∈ range z.1, B (z.2 j)) P :=
    (integrable_and_integral_sum_range_poisson_infinitePi (ν := ν) hBm hB γ).1
  have hG : Integrable G P := by
    exact integrable_log_sum_exp_of_abs_le (fun s => (hEm s).aemeasurable) hBi (ae_of_all _ hEB)
  have hZ (ω : {I : Finset ι // I.card = 1} → ℕ × (ℕ → T)) :
      log (∑ σ, exp (dilutedEnergy 1 θ (fun I => (ω I).1) (fun I => (ω I).2) σ)) =
        ∑ i, G (ω (unaryClauseEquiv ι i)) := by
    calc
      _ = log (∑ σ : ι → S, ∏ i, exp (E (ω (unaryClauseEquiv ι i)) (σ i))) := by
        congr 1
        refine sum_congr rfl fun σ _ => ?_
        rw [dilutedEnergy_unary, exp_sum]
      _ = _ := by
        rw [← Fintype.prod_sum (fun i s => exp (E (ω (unaryClauseEquiv ι i)) s))]
        exact log_prod fun _ _ => (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [dilutedPressure, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one,
    Real.toNNReal_coe, hZ]
  change (Fintype.card ι : ℝ)⁻¹ * (∫ ω, ∑ i, G (ω (unaryClauseEquiv ι i))
    ∂Measure.pi (fun _ : {I : Finset ι // I.card = 1} => P)) = ∫ z, G z ∂P
  have hEval (i : ι) :=
    measurePreserving_eval (fun _ : {I : Finset ι // I.card = 1} => P) (unaryClauseEquiv ι i)
  have hi (i : ι) : Integrable (fun ω => G (ω (unaryClauseEquiv ι i)))
      (Measure.pi fun _ : {I : Finset ι // I.card = 1} => P) :=
    (hEval i).integrable_comp_of_integrable hG
  have hmean (i : ι) : ∫ ω, G (ω (unaryClauseEquiv ι i))
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = 1} => P) = ∫ z, G z ∂P :=
    (hEval i).integral_comp_of_aestronglyMeasurable
      hG.aestronglyMeasurable
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [hmean, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

end SpinGlasses
