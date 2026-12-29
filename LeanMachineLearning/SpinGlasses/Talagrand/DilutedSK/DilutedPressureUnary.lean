/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureCavityEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneDecoupledSites
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.UnaryClauses
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundMean
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.RandomSum

/-!
# Pressure of the diluted model with unary clauses

With one spin in each clause, the partition function factors over the sites. The pressure
is the expected log partition function of a single site for every positive system size.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

/-- The one-site log-partition function of a Poisson number of independent unary clauses is
integrable. -/
private theorem integrable_log_sum_exp_sum_range_unary {S T : Type*} [Fintype S] [MeasurableSpace T]
    {θ : T → (Fin 1 → S) → ℝ} (hθm : ∀ s, Measurable fun t => θ t s) {B : T → ℝ}
    (hθ : ∀ t s, |θ t s| ≤ B t) (ν : Measure T) [IsProbabilityMeasure ν] (hB : Integrable B ν)
    (γ : ℝ≥0) :
    Integrable (fun z : ℕ × (ℕ → T) => log (∑ s : S, exp (∑ j ∈ range z.1, θ (z.2 j) fun _ => s)))
      ((poissonMeasure γ).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  refine integrable_log_sum_exp_of_abs_le (fun s => (measurable_from_prod_countable_right
    (f := fun z : ℕ × (ℕ → T) => ∑ j ∈ range z.1, θ (z.2 j) fun _ => s) fun n =>
      Finset.measurable_fun_sum (range n) fun j _ =>
        (hθm fun _ => s).comp (measurable_pi_apply j)).aemeasurable)
    (integrable_and_integral_sum_range_infinitePi (ν := ν) hB
      (TauCeti.Probability.integrable_natCast_poissonMeasure γ)).1
    (ae_of_all _ fun _ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hθ _ _))

/-- With unary clauses, the normalized expected log partition function is its one-site value.
The finite spin type and the mark law are arbitrary. -/
theorem dilutedPressure_unary {ι S T : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [Fintype S] [Nonempty S] [MeasurableSpace T] {θ : T → (Fin 1 → S) → ℝ}
    (hθm : ∀ s, Measurable (fun t => θ t s)) {B : T → ℝ}
    (hθ : ∀ t s, |θ t s| ≤ B t) (ν : Measure T) [IsProbabilityMeasure ν] (hB : Integrable B ν)
    (γ : ℝ≥0) :
    dilutedPressure ι 1 θ ν γ =
      ∫ z : ℕ × (ℕ → T), log (∑ s : S, exp (∑ j ∈ range z.1, θ (z.2 j) fun _ => s))
        ∂(poissonMeasure γ).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  let P := (poissonMeasure γ).prod (Measure.infinitePi fun _ : ℕ => ν)
  let E (z : ℕ × (ℕ → T)) (s : S) := ∑ j ∈ range z.1, θ (z.2 j) fun _ => s
  let G (z : ℕ × (ℕ → T)) := log (∑ s : S, exp (E z s))
  have hG : Integrable G P := integrable_log_sum_exp_sum_range_unary hθm hθ ν hB γ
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
  have hEval (i : ι) :=
    measurePreserving_eval (fun _ : {I : Finset ι // I.card = 1} => P) (unaryClauseEquiv ι i)
  have hi (i : ι) : Integrable (fun ω => G (ω (unaryClauseEquiv ι i)))
      (Measure.pi fun _ : {I : Finset ι // I.card = 1} => P) :=
    (hEval i).integrable_comp_of_integrable hG
  have hmean (i : ι) : ∫ ω, G (ω (unaryClauseEquiv ι i))
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = 1} => P) = ∫ z, G z ∂P :=
    (hEval i).integral_comp_of_aestronglyMeasurable
      hG.aestronglyMeasurable
  have hsum := integral_finsetSum univ fun i _ => hi i
  simp only [hmean, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact (congrArg ((Fintype.card ι : ℝ)⁻¹ * ·) hsum).trans (inv_mul_cancel_left₀ hN _)

/-- The term of (6.105) for `r` unary clauses: there are no cavity spins, so the logarithm of the
average is the one-site log-partition function minus `log 2`. -/
private theorem integral_log_termsCavityAverage_unary {T : Type*} [MeasurableSpace T]
    {θ : T → (Fin 1 → ℤˣ) → ℝ} (hθm : ∀ s, Measurable (fun t => θ t s)) (ν : Measure T)
    [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℕ}
    (hi : Integrable (fun y : ℕ → T => log (∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s)))
      (Measure.infinitePi fun _ : ℕ => ν)) :
    ∫ z : Fin r → ((Fin 1 → ℤˣ) → ℝ) × (Fin 0 → ℝ),
        log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ)) =
      ∫ y : ℕ → T, log (∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s))
        ∂Measure.infinitePi (fun _ : ℕ => ν) - log 2 := by
  have hθ : Measurable θ := measurable_pi_iff.2 hθm
  have : IsProbabilityMeasure (ν.map θ) :=
    (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).2 inferInstance
  let L (w : Fin r → (Fin 1 → ℤˣ) → ℝ) := log ((2 : ℝ)⁻¹ * ∑ s : ℤˣ, exp (∑ j, w j fun _ => s))
  have hL : AEStronglyMeasurable L (Measure.pi fun _ : Fin r => ν.map θ) :=
    (Measurable.log ((Finset.measurable_fun_sum _ fun s _ => (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply (fun _ : Fin 1 => s)).comp (measurable_pi_apply j)).exp).const_mul
        _)).aestronglyMeasurable
  have h1 := measurePreserving_pi
    (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ)) (fun _ => ν.map θ)
    fun _ => measurePreserving_fst
  have h2 := (measurePreserving_pi (fun _ : Fin r => ν) (fun _ => ν.map θ)
    fun _ => hθ.measurePreserving ν).comp (Measure.measurePreserving_prefixMap ν r)
  calc _ = ∫ z : Fin r → ((Fin 1 → ℤˣ) → ℝ) × (Fin 0 → ℝ), L (fun j => (z j).1)
        ∂Measure.pi (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ)) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [L, termsCavityAverage, Fintype.sum_unique, univ_eq_empty, prod_empty, one_mul,
          Fin.snoc_zero]
    _ = ∫ w, L w ∂Measure.pi fun _ : Fin r => ν.map θ :=
        h1.integral_comp_of_aestronglyMeasurable hL
    _ = ∫ y : ℕ → T, L (fun j => θ (y j)) ∂Measure.infinitePi (fun _ : ℕ => ν) :=
        (h2.integral_comp_of_aestronglyMeasurable hL).symm
    _ = ∫ y : ℕ → T, (log (∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s)) - log 2)
          ∂Measure.infinitePi (fun _ : ℕ => ν) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have hpos : 0 < ∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s) :=
          sum_pos (fun _ _ => exp_pos _) univ_nonempty
        have hsum (s : ℤˣ) :
            ∑ j : Fin r, θ (y j) (fun _ => s) = ∑ j ∈ range r, θ (y j) fun _ => s :=
          Fin.sum_univ_eq_sum_range (fun k => θ (y k) fun _ => s) r
        simp only [L, hsum]
        rw [log_mul (by norm_num) hpos.ne', log_inv]
        ring
    _ = _ := integral_sub_const_of_isProbabilityMeasure _ _ _ hi

/-- For a unary Ising clause, the finite-volume pressure agrees exactly with (6.105). -/
theorem dilutedPressure_eq_dilutedPressureFormula_unary {ι T : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [MeasurableSpace T]
    {θ : T → (Fin 1 → ℤˣ) → ℝ} (hθm : ∀ s, Measurable (fun t => θ t s))
    {Sθ : T → ℝ} (hθ : ∀ t s, |θ t s| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (hS : Integrable Sθ ν)
    (γ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    dilutedPressure ι 1 θ ν γ = dilutedPressureFormula θ ν γ μ := by
  have hu : Integrable (fun t => ∑ s : ℤˣ, |θ t fun _ => s|) ν :=
    integrable_finsetSum _ fun s _ => hS.mono'
      (continuous_abs.measurable.comp (hθm _)).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using hθ t fun _ => s)
  rw [dilutedPressure_unary hθm hθ ν hS γ,
    integral_prod _ (integrable_log_sum_exp_sum_range_unary hθm hθ ν hS γ)]
  simp only [dilutedPressureFormula, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  simp_rw [fun r => integral_log_termsCavityAverage_unary hθm ν μ
    (integrable_log_sum_exp_range ν (fun t s => θ t fun _ => s) (fun _ => hθm _) hu r)]
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _
    (integrable_integral_log_sum_exp_range ν (fun t s => θ t fun _ => s) (fun _ => hθm _) hu γ)]
  ring

end SpinGlasses
