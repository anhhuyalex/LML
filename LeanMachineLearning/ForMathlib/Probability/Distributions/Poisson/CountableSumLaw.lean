/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Independence.LaplaceTransform
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundLaplace

/-!
# The law of a countable sum of independent Poisson variables

Let `X i ~ Po(r i)` be independent, for `i` in a countable index type. The sum `∑ X i`, with values
in `[0, ∞]`, has the law `Po(∑ r i)` if `∑ r i < ∞` and is almost surely infinite otherwise. The
two cases have one proof: the Laplace transform of the sum is `exp(-(∑ r i) (1 - exp(-n)))`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- **Countable sums of independent Poisson variables.** If `X i ~ Po(r i)` are independent and
`R = ∑ r i`, then `∑ X i` has the law `Po(R)` if `R < ∞`, and `∑ X i = ∞` almost surely if
`R = ∞`. -/
theorem iIndepFun.hasLaw_tsum_natCast_poissonMeasure_of_tsum_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {P : Measure Ω} {X : ι → Ω → ℕ} {r : ι → ℝ≥0} (hX : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) Po(r i) P) {R : ℝ≥0∞} (hR : ∑' i, (r i : ℝ≥0∞) = R) :
    HasLaw (fun ω => ∑' i, (X i ω : ℝ≥0∞))
      (if R = ∞ then Measure.dirac ∞ else Po(R.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have := hX.isProbabilityMeasure
  have hcast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_of_countable _
  have hXm : ∀ i, AEMeasurable (fun ω => (X i ω : ℝ≥0∞)) P := fun i =>
    hcast.comp_aemeasurable (hLaw i).aemeasurable
  have hSm : AEMeasurable (fun ω => ∑' i, (X i ω : ℝ≥0∞)) P := AEMeasurable.tsum hXm
  refine ⟨hSm, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff hSm).2 ‹_›
  have hcp : ∀ s : ℝ≥0, IsProbabilityMeasure (Po(s).map (Nat.cast : ℕ → ℝ≥0∞)) := fun s =>
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (if R = ∞ then Measure.dirac ∞ else
      Po(R.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) := by
    split_ifs <;> infer_instance
  refine Measure.ext_of_lintegral_exp_neg_nat_mul fun n => ?_
  have hn : Measurable fun x : ℝ≥0∞ => EReal.exp (-((n * x : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (measurable_const_mul _)
  -- with `b = exp(-n)`, the transform of `Po(s)` is the generating function at `b`
  set b : ℝ≥0∞ := EReal.exp (-((n : ℝ≥0∞) : EReal)) with hb
  have hpow : ∀ m : ℕ, EReal.exp (-((n * m : ℝ≥0∞) : EReal)) = b ^ m := fun m => by
    rw [mul_comm, EReal.exp_neg_coe_nat_mul]
  have hpo : ∀ s : ℝ≥0, ∫⁻ m, b ^ m ∂Po(s) = EReal.exp (-((s * (1 - b) : ℝ≥0∞) : EReal)) :=
    fun s => lintegral_pow_poissonMeasure_of_le_one s (EReal.exp_neg_coe_le_one _)
  have hL : ∫⁻ ω, EReal.exp (-((n * ∑' i, (X i ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((R * (1 - b) : ℝ≥0∞) : EReal)) := by
    simp only [← ENNReal.tsum_mul_left, ← hR, ← ENNReal.tsum_mul_right]
    refine (hX.comp (fun _ m => (n : ℝ≥0∞) * (m : ℝ≥0∞)) fun _ =>
      measurable_of_countable _).lintegral_exp_neg_tsum (fun i => (hXm i).const_mul _) fun i => ?_
    simpa only [Function.comp_apply, hpow, hpo] using (hLaw i).lintegral_comp
      (f := fun m : ℕ => b ^ m) (measurable_of_countable _).aemeasurable
  rw [lintegral_map' hn.aemeasurable hSm, hL]
  split_ifs with h
  · rw [h, lintegral_dirac' _ hn]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [hb]
    · have : b < 1 := by
        rw [hb, ← EReal.exp_zero]
        exact EReal.exp_strictMono (by simpa using hpos)
      rw [ENNReal.top_mul (tsub_pos_of_lt this).ne', ENNReal.mul_top (by exact_mod_cast hpos.ne')]
  · rw [lintegral_map hn hcast]
    simp only [hpow, hpo, ENNReal.coe_toNNReal h]

end ProbabilityTheory
