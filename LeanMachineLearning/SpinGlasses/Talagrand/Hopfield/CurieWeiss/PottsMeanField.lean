/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.GibbsVariational
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted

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

omit [DecidableEq ι] in
/-- Independent coordinates of a finite product agree with probability `∑ₛ Q i {s} Q k {s}`. -/
theorem integral_pi_ite_eq (Q : ι → Measure S) [∀ i, IsProbabilityMeasure (Q i)] {i k : ι}
    (hik : i ≠ k) :
    ∫ x, (if x i = x k then (1 : ℝ) else 0) ∂Measure.pi Q =
      ∑ s, (Q i).real {s} * (Q k).real {s} := by
  classical
  have hbox (s : S) : {x : ι → S | x i = s ∧ x k = s} =
      Set.univ.pi (update (update (fun _ : ι => (Set.univ : Set S)) i {s}) k {s}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h l => ?_, fun h => ⟨?_, ?_⟩⟩
    · rcases eq_or_ne l k with rfl | hlk
      · simp [h.2]
      rcases eq_or_ne l i with rfl | hli
      · simp [hlk, h.1]
      simp [hlk, hli]
    · simpa [hik] using h i
    · simpa using h k
  have hmeas (s : S) : (Measure.pi Q).real {x | x i = s ∧ x k = s} =
      (Q i).real {s} * (Q k).real {s} := by
    have h1 : ∀ l, Q l (update (update (fun _ : ι => (Set.univ : Set S)) i {s}) k {s} l) =
        update (update (fun _ : ι => (1 : ENNReal)) i (Q i {s})) k (Q k {s}) l := fun l => by
      rcases eq_or_ne l k with rfl | hlk
      · simp
      rcases eq_or_ne l i with rfl | hli
      · simp [hlk]
      simp [hlk, hli]
    rw [hbox, Measure.real, Measure.pi_pi]
    simp only [h1]
    rw [prod_update_of_mem (mem_univ k), prod_update_of_mem (by simp [hik])]
    simp [ENNReal.toReal_mul, mul_comm, Measure.real]
  have hsum : (fun x : ι → S => if x i = x k then (1 : ℝ) else 0) =
      fun x => ∑ s, ({x | x i = s ∧ x k = s} : Set (ι → S)).indicator 1 x := by
    funext x
    rw [sum_eq_single (x i)]
    · by_cases h : x i = x k
      · simp [h]
      · simp [h, Ne.symm h]
    · exact fun s _ hs => by simp [Ne.symm hs]
    · simp
  rw [hsum, integral_finsetSum _ fun _ _ => .of_finite]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_indicator_one (Set.toFinite _).measurableSet, hmeas]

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
  rw [integral_sub .of_finite .of_finite, integral_pi_ite_eq Q (ne_of_mem_erase hk).symm]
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
  rw [← sum_erase_add _ _ (mem_univ j), update_self, h0, add_zero,
    sum_congr rfl fun i hi => by rw [hu i hi], sum_add_distrib,
    sum_congr rfl fun k (_ : k ∈ univ.erase j) => hg t (x k)]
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
    rw [h2, integral_add .of_finite .of_finite, ← hC, integral_const_mul,
      integral_finsetSum _ fun _ _ => .of_finite]
    simp only [h1]
  simp only [hcond] at h
  rw [h, real_count_tilted_singleton]
  simp only [exp_add]
  rw [← mul_sum, mul_div_mul_left _ _ (exp_pos C).ne']

end SpinGlasses
