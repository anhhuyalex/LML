/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.DilutedPressureCavityEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FranzLeoneSites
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

/-- For a unary Ising clause, the finite-volume pressure agrees exactly with (6.105). -/
theorem dilutedPressure_eq_dilutedPressureFormula_unary {ι T : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [MeasurableSpace T]
    {θ : T → (Fin 1 → ℤˣ) → ℝ} (hθm : ∀ s, Measurable (fun t => θ t s))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t s, |θ t s| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (hS : Integrable Sθ ν)
    (γ : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    dilutedPressure ι 1 θ ν γ = dilutedPressureFormula θ ν γ μ := by
  let V (r : ℕ) (y : ℕ → T) :=
    log (∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s))
  let R := Measure.infinitePi fun _ : ℕ => ν
  let u (t : T) (s : ℤˣ) := θ t (fun _ => s)
  have hum (s : ℤˣ) : Measurable (fun t => u t s) := hθm _
  have hu : Integrable (fun t => ∑ s, |u t s|) ν :=
    integrable_finsetSum _ fun s _ =>
      hS.mono' (continuous_abs.measurable.comp (hum s)).aestronglyMeasurable
        (ae_of_all _ fun t => by simpa using hθ t (fun _ => s))
  have hVi (r : ℕ) : Integrable (V r) R := integrable_log_sum_exp_range ν u hum hu r
  have hVV : Integrable (fun r => ∫ y, V r y ∂R) (poissonMeasure γ) :=
    integrable_integral_log_sum_exp_range ν u hum hu γ
  have hVprod : Integrable (fun z : ℕ × (ℕ → T) => V z.1 z.2) ((poissonMeasure γ).prod R) := by
    have hBm := (integrable_and_integral_sum_range_poisson_infinitePi (ν := ν) hSm hS γ).1
    exact integrable_log_sum_exp_of_abs_le
      (fun s => (measurable_from_prod_countable_right
        (f := fun z : ℕ × (ℕ → T) => ∑ j ∈ range z.1, u (z.2 j) s) fun r => by
          change Measurable (fun y : ℕ → T => ∑ j ∈ range r, u (y j) s)
          exact Finset.measurable_sum _ fun j _ =>
            (hum s).comp (measurable_pi_apply j)).aemeasurable)
      hBm (ae_of_all _ fun _ s => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hθ _ _))
  rw [dilutedPressure_unary hθm hSm hθ ν hS γ, integral_prod _ hVprod]
  simp only [dilutedPressureFormula, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have hinner (r : ℕ) :
      (∫ z : Fin r → ((Fin 1 → ℤˣ) → ℝ) × (Fin 0 → ℝ),
        log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ))) =
      ∫ y, V r y ∂R - log 2 := by
    let G (x : ((Fin 1 → ℤˣ) → ℝ) × (Fin 0 → ℝ)) := x.1
    let F (y : ℕ → T) (j : Fin r) := θ (y j)
    have hG : Measurable G := measurable_fst
    have hF : Measurable F := measurable_pi_iff.2 fun j =>
      (measurable_pi_iff.2 hθm).comp (measurable_pi_apply (j : ℕ))
    let L (z : Fin r → ((Fin 1 → ℤˣ) → ℝ)) :=
      log ((2 : ℝ)⁻¹ * ∑ s : ℤˣ, exp (∑ j, z j fun _ => s))
    have hL : Measurable L := by
      apply Measurable.log
      exact (Finset.measurable_sum _ fun s _ =>
        (Finset.measurable_sum _ fun j _ =>
          (measurable_pi_apply (fun _ : Fin 1 => s)).comp (measurable_pi_apply j)).exp).const_mul _
    have hGpush : (Measure.pi fun _ : Fin r =>
        (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ)).map (fun z j => G (z j)) =
        Measure.pi (fun _ : Fin r => ν.map θ) := by
      rw [Measure.pi_map_pi (fun _ => hG.aemeasurable)]
      congr 1
      funext
      exact Measure.fst_prod
    have hFpush : R.map F = Measure.pi (fun _ : Fin r => ν.map θ) := by
      have hθv : Measurable (fun (z : Fin r → T) (j : Fin r) => θ (z j)) :=
        measurable_pi_iff.2 fun j => (measurable_pi_iff.2 hθm).comp (measurable_pi_apply j)
      have hres : Measurable (fun (y : ℕ → T) (j : Fin r) => y j) :=
        measurable_pi_iff.2 fun j => measurable_pi_apply _
      change R.map ((fun (z : Fin r → T) j => θ (z j)) ∘
        (fun (y : ℕ → T) (j : Fin r) => y j)) = _
      rw [← Measure.map_map hθv hres]
      have hprefix := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => ν)
        (f := fun j : Fin r => (j : ℕ)) Fin.val_injective
      rw [show R.map (fun (y : ℕ → T) (j : Fin r) => y j) =
        Measure.pi (fun _ : Fin r => ν) by simpa [R, Measure.infinitePi_eq_pi] using hprefix]
      exact Measure.pi_map_pi (fun _ => (measurable_pi_iff.2 hθm).aemeasurable)
    have hLcomp (y : ℕ → T) : L (F y) = V r y - log 2 := by
      have hpos : 0 < ∑ s : ℤˣ, exp (∑ j : Fin r, θ (y j) fun _ => s) :=
        sum_pos (fun _ _ => exp_pos _) univ_nonempty
      change log (2⁻¹ * ∑ s : ℤˣ, exp (∑ j : Fin r, θ (y j) fun _ => s)) =
        log (∑ s : ℤˣ, exp (∑ j ∈ range r, θ (y j) fun _ => s)) - log 2
      have hsum (s : ℤˣ) : ∑ j : Fin r, θ (y j) (fun _ => s) = ∑ j ∈ range r, θ (y j) fun _ => s :=
        Fin.sum_univ_eq_sum_range (fun k => θ (y k) fun _ => s) r
      rw [log_mul (by norm_num) hpos.ne', log_inv]
      simp only [hsum]
      ring
    calc
      _ = ∫ z, L (fun j => G (z j))
          ∂Measure.pi (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ)) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [L, G, termsCavityAverage, Fintype.sum_unique, univ_eq_empty, prod_empty,
          one_mul, Fin.snoc_zero]
      _ = ∫ y, L (F y) ∂R := by
        have hm : Measurable fun (z : Fin r → ((Fin 1 → ℤˣ) → ℝ) × (Fin 0 → ℝ)) j => G (z j) :=
          measurable_pi_iff.2 fun j => hG.comp (measurable_pi_apply j)
        rw [show (∫ z, L (fun j => G (z j)) ∂Measure.pi (fun _ : Fin r =>
            (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ))) = ∫ w, L w ∂((Measure.pi
              (fun _ : Fin r => (ν.map θ).prod (Measure.pi fun _ : Fin 0 => μ))).map
                fun z j => G (z j)) from
            (integral_map hm.aemeasurable hL.aestronglyMeasurable).symm,
          hGpush, ← hFpush, integral_map hF.aemeasurable hL.aestronglyMeasurable]
      _ = _ := by simp_rw [hLcomp, integral_sub (hVi r) (integrable_const _), integral_const,
          probReal_univ, one_smul]
  simp_rw [hinner]
  rw [integral_sub hVV (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

end SpinGlasses
