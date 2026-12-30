/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The mean field equations of the fully connected Potts model

Krzakala--Zdeborová, Exercise 1.6: `N` spins with values in a finite set `S` and the Hamiltonian
`H = N⁻¹ ∑ᵢ ∑ⱼ (1 - δ (σᵢ, σⱼ))`. For independent spins with laws `Q i` the variational bound of
Section 1.3 reads `𝔼 (-β H) + ∑ᵢ H (Q i) ≤ log Z`, and a maximizer over such laws satisfies
`Q j {t} ∝ exp (2 β / N ∑_{i ≠ j} Q i {t})`.

## Main results

* `SpinGlasses.integral_pi_potts_energy`: the mean energy under independent spins.
* `SpinGlasses.potts_meanField_le_log_sum_exp`: the variational bound, part (a).
* `SpinGlasses.potts_meanField_equations`: the self-consistent equations, part (b).

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Exercise 1.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Function

namespace SpinGlasses

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The mean energy of the Potts model under independent spins.** -/
theorem integral_pi_potts_energy (β : ℝ) (Q : ι → Measure S) [∀ i, IsProbabilityMeasure (Q i)] :
    ∫ x, -(β / Fintype.card ι) * ∑ i, ∑ k, ((1 : ℝ) - if x i = x k then 1 else 0)
        ∂Measure.pi Q =
      -(β / Fintype.card ι) *
        ∑ i, ∑ k ∈ univ.erase i, (1 - ∑ s, (Q i).real {s} * (Q k).real {s}) := by
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => .of_finite]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ fun _ _ => .of_finite, ← sum_erase_add _ _ (mem_univ i)]
  have h0 : ∫ x : ι → S, ((1 : ℝ) - if x i = x i then 1 else 0) ∂Measure.pi Q = 0 := by simp
  rw [h0, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hdiag : MeasurableSet (Set.diagonal S) := measurableSet_diagonal
  have hmp := TauCeti.measurePreserving_eval_pair Q (ne_of_mem_erase hk).symm
  have heq : ∫ x : ι → S, (if x i = x k then (1 : ℝ) else 0) ∂Measure.pi Q =
      ∑ s, (Q i).real {s} * (Q k).real {s} := by
    calc
      _ = (Measure.pi Q).real ((fun x : ι → S => (x i, x k)) ⁻¹' Set.diagonal S) := by
        rw [← integral_indicator_one (hdiag.preimage hmp.measurable)]
        congr 1
        funext x
        by_cases hx : x i = x k <;> simp [Set.diagonal, hx]
      _ = ((Q i).prod (Q k)).real (Set.diagonal S) := by
        rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hdiag]
      _ = _ := by rw [Measure.prod_real_diagonal, tsum_fintype]
  rw [integral_sub .of_finite .of_finite, heq]
  simp

/-- **Exercise 1.6 (a): the variational bound** for the fully connected Potts model. -/
theorem potts_meanField_le_log_sum_exp (β : ℝ) (Q : ι → Measure S)
    [∀ i, IsProbabilityMeasure (Q i)] :
    -(β / Fintype.card ι) *
          ∑ i, ∑ k ∈ univ.erase i, (1 - ∑ s, (Q i).real {s} * (Q k).real {s}) +
        ∑ i, ∑ s, negMulLog ((Q i).real {s}) ≤
      log (∑ x : ι → S,
        exp (-(β / Fintype.card ι) * ∑ i, ∑ k, ((1 : ℝ) - if x i = x k then 1 else 0))) := by
  rw [← integral_pi_potts_energy β Q]
  exact InformationTheory.integral_add_sum_sum_negMulLog_le_log_sum_exp Q _

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **One site of a pairwise sum.** For a symmetric kernel vanishing on the diagonal, the sum over
ordered pairs after setting the spin `j` to `t` splits into the pairs avoiding `j` and twice the
interaction of `t` with the other spins. -/
private theorem sum_sum_update_of_symm {g : S → S → ℝ} (hg : ∀ a b, g a b = g b a)
    (h0 : ∀ a, g a a = 0) (x : ι → S) (j : ι) (t : S) :
    ∑ i, ∑ k, g (update x j t i) (update x j t k) =
      (∑ i ∈ univ.erase j, ∑ k ∈ univ.erase j, g (x i) (x k)) +
        2 * ∑ i ∈ univ.erase j, g (x i) t := by
  have hu : ∀ i ∈ univ.erase j, update x j t i = x i := fun i hi =>
    update_of_ne (ne_of_mem_erase hi) _ _
  have hrow (a : S) : ∑ k, g a (update x j t k) = (∑ k ∈ univ.erase j, g a (x k)) + g a t := by
    rw [← sum_erase_add _ _ (mem_univ j), update_self]
    exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [hu k hk])
  simp only [hrow]
  have hoff : ∑ i ∈ univ.erase j, ((∑ k ∈ univ.erase j, g (update x j t i) (x k)) +
      g (update x j t i) t) = (∑ i ∈ univ.erase j, ∑ k ∈ univ.erase j, g (x i) (x k)) +
      ∑ i ∈ univ.erase j, g (x i) t := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [hu i hi]
  rw [← sum_erase_add _ _ (mem_univ j), update_self, h0, hoff]
  simp only [hg t]
  ring

/-- **Exercise 1.6 (b): the mean field equations.** If independent laws `Q` maximize the
variational functional in the coordinate `j`, then
`Q j {t} = exp (2 β / N ∑_{i ≠ j} Q i {t}) / ∑ₛ exp (2 β / N ∑_{i ≠ j} Q i {s})`. -/
theorem potts_meanField_equations (β : ℝ) (Q : ι → Measure S)
    [∀ i, IsProbabilityMeasure (Q i)] (j : ι)
    (hmax : ∀ ν : Measure S, IsProbabilityMeasure ν →
      ∫ x, -(β / Fintype.card ι) * ∑ i, ∑ k, ((1 : ℝ) - if x i = x k then 1 else 0)
            ∂Measure.pi (update Q j ν) +
          ∑ i, ∑ s, negMulLog ((update Q j ν i).real {s}) ≤
        ∫ x, -(β / Fintype.card ι) * ∑ i, ∑ k, ((1 : ℝ) - if x i = x k then 1 else 0)
            ∂Measure.pi Q +
          ∑ i, ∑ s, negMulLog ((Q i).real {s})) (t : S) :
    (Q j).real {t} = exp (2 * β / Fintype.card ι * ∑ i ∈ univ.erase j, (Q i).real {t}) /
      ∑ s, exp (2 * β / Fintype.card ι * ∑ i ∈ univ.erase j, (Q i).real {s}) := by
  have h := InformationTheory.eq_tilted_of_forall_meanField_update_le Q _ j hmax
  set C : ℝ := ∫ x : ι → S, -(β / Fintype.card ι) *
    ((∑ i ∈ univ.erase j, ∑ k ∈ univ.erase j, ((1 : ℝ) - if x i = x k then 1 else 0)) +
      2 * ∑ i ∈ univ.erase j, (1 : ℝ)) ∂Measure.pi Q with hC
  have hcond (s : S) : ∫ x : ι → S, -(β / Fintype.card ι) *
        ∑ i, ∑ k, ((1 : ℝ) - if update x j s i = update x j s k then 1 else 0) ∂Measure.pi Q =
      C + 2 * β / Fintype.card ι * ∑ i ∈ univ.erase j, (Q i).real {s} := by
    have h1 (i : ι) : ∫ x : ι → S, (if x i = s then (1 : ℝ) else 0) ∂Measure.pi Q =
        (Q i).real {s} := by
      have e := integral_map (μ := Measure.pi Q) (φ := eval i)
        (f := ({s} : Set S).indicator (1 : S → ℝ)) (measurable_pi_apply i).aemeasurable
        .of_discrete
      rw [(measurePreserving_eval Q i).map_eq,
        integral_indicator_one (measurableSet_singleton s)] at e
      rw [e]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [Set.indicator_apply])
    have h2 : (fun x : ι → S => -(β / Fintype.card ι) *
          ∑ i, ∑ k, ((1 : ℝ) - if update x j s i = update x j s k then 1 else 0)) = fun x =>
        -(β / Fintype.card ι) * ((∑ i ∈ univ.erase j, ∑ k ∈ univ.erase j,
              ((1 : ℝ) - if x i = x k then 1 else 0)) +
            2 * ∑ i ∈ univ.erase j, (1 : ℝ)) +
          2 * β / Fintype.card ι * ∑ i ∈ univ.erase j, (if x i = s then (1 : ℝ) else 0) := by
      funext x
      rw [sum_sum_update_of_symm (g := fun a b : S => (1 : ℝ) - if a = b then 1 else 0)
        (fun a b => by simp [eq_comm]) (fun a => by simp), sum_sub_distrib]
      ring
    rw [h2, integral_add .of_finite .of_finite, ← hC, integral_const_mul]
    exact congrArg (C + _ * ·) ((integral_finsetSum _ fun _ _ => .of_finite).trans
      (sum_congr rfl fun i _ => h1 i))
  simp only [hcond] at h
  rw [h, real_count_tilted_singleton]
  simp only [exp_add]
  rw [← mul_sum, mul_div_mul_left _ _ (exp_pos C).ne']

end SpinGlasses
