/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPoincare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# The Mecke formula for compound Poisson sums

Let `S = x 0 + ⋯ + x (N - 1)` with `N ~ Po(r)` and independent jumps of law `ν`. Then
`𝔼 ∑_{i < N} F (S - x i, x i) = r 𝔼 F (S, y)` for an independent jump `y`. The sum without a jump
is written as a sum over the other indices, so the jumps may lie in any commutative monoid.

* `ProbabilityTheory.lintegral_sum_range_erase_poissonMeasure`: the Mecke formula.
* `ProbabilityTheory.evariance_compoundPoissonMeasure_le_lintegral_sum_erase_add`: the Poincaré
  inequality in which the increases of the function are written for the existing jumps.
-/

public section

open MeasureTheory Finset TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] {ν : Measure E}
  [IsProbabilityMeasure ν]

/-- One jump of an i.i.d. sequence is independent of the sum of the other jumps in a finite set. -/
theorem lintegral_infinitePi_sum_erase {F : E → E → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    ∫⁻ x, F (∑ j ∈ s.erase i, x j) (x i) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) =
      ∫⁻ z, ∫⁻ y, F z y ∂ν ∂ν.convolutionPower (#s - 1) := by
  have hlaw := Measure.hasLaw_finset_sum_infinitePi_convolutionPower ν (s.erase i)
  rw [card_erase_of_mem hi] at hlaw
  have hev : HasLaw (fun x : ℕ → E ↦ x i) ν (Measure.infinitePi fun _ ↦ ν) :=
    (measurePreserving_eval_infinitePi (fun _ ↦ ν) i).hasLaw
  have hind : IndepFun (fun x : ℕ → E ↦ ∑ j ∈ s.erase i, x j) (fun x ↦ x i)
      (Measure.infinitePi fun _ ↦ ν) := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x)
      (by fun_prop)).indepFun_finsetSum_of_notMem₀
      (fun j ↦ (measurable_pi_apply j).aemeasurable) (notMem_erase i s)
    simpa only [sum_fn] using h
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hlaw.aemeasurable hev.aemeasurable).1 hind
  rw [hlaw.map_eq, hev.map_eq] at hprod
  have hmap := lintegral_map' (hF.aemeasurable (μ := Measure.map (fun x : ℕ → E ↦
    (∑ j ∈ s.erase i, x j, x i)) (Measure.infinitePi fun _ ↦ ν)))
    (hlaw.aemeasurable.prodMk hev.aemeasurable)
  rw [hprod, lintegral_prod _ hF.aemeasurable] at hmap
  exact hmap.symm

/-- **The Mecke formula for a compound Poisson sum**: the mean of the sum over the jumps of a
function of the sum without the jump and of the jump is the rate times the mean with an independent
jump. -/
theorem lintegral_sum_range_erase_poissonMeasure {F : E → E → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (r : ℝ≥0) :
    ∫⁻ n, ∫⁻ x, ∑ i ∈ range n, F (∑ j ∈ (range n).erase i, x j) (x i)
        ∂Measure.infinitePi (fun _ : ℕ ↦ ν) ∂poissonMeasure r =
      r * ∫⁻ z, ∫⁻ y, F z y ∂ν ∂compoundPoissonMeasure r ν := by
  have hmul := lintegral_mul_poissonMeasure r fun n ↦
    ∫⁻ z, ∫⁻ y, F z y ∂ν ∂ν.convolutionPower (n - 1)
  simp only [Nat.add_sub_cancel] at hmul
  rw [lintegral_compoundPoissonMeasure, ← hmul]
  refine lintegral_congr fun n ↦ ?_
  have hm (i : ℕ) (_ : i ∈ range n) :
      Measurable fun x : ℕ → E ↦ F (∑ j ∈ (range n).erase i, x j) (x i) :=
    hF.comp (by fun_prop : Measurable fun x : ℕ → E ↦ (∑ j ∈ (range n).erase i, x j, x i))
  rw [lintegral_finsetSum _ hm, sum_congr rfl fun i hi ↦ lintegral_infinitePi_sum_erase hF hi]
  simp

/-- **The Poincaré inequality for compound Poisson laws with the increases written for the existing
jumps**: the variance of `f` is at most the mean of the sum of the squared decreases of `f` when one
jump is removed, plus the rate times the mean squared decrease of `f` when one jump is added. -/
theorem evariance_compoundPoissonMeasure_le_lintegral_sum_erase_add {f : E → ℝ} (hf : Measurable f)
    (r : ℝ≥0) :
    evariance f (compoundPoissonMeasure r ν) ≤
      ∫⁻ n, ∫⁻ x, ∑ i ∈ range n, ENNReal.ofReal
          (max (f (∑ j ∈ range n, x j) - f (∑ j ∈ (range n).erase i, x j)) 0 ^ 2)
          ∂Measure.infinitePi (fun _ : ℕ ↦ ν) ∂poissonMeasure r +
        r * ∫⁻ z, ∫⁻ y, ENNReal.ofReal (max (f z - f (z + y)) 0 ^ 2) ∂ν
          ∂compoundPoissonMeasure r ν := by
  have hF : Measurable (Function.uncurry fun z y ↦
      ENNReal.ofReal (max (f (z + y) - f z) 0 ^ 2)) := by
    exact ((((hf.comp (measurable_fst.add measurable_snd)).sub (hf.comp measurable_fst)).max
      measurable_const).pow_const 2).ennreal_ofReal
  have hsplit (z y : E) : ENNReal.ofReal ((f (z + y) - f z) ^ 2) =
      ENNReal.ofReal (max (f (z + y) - f z) 0 ^ 2) +
        ENNReal.ofReal (max (f z - f (z + y)) 0 ^ 2) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1
    rcases le_total (f (z + y)) (f z) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  refine (evariance_compoundPoissonMeasure_le r hf).trans_eq ?_
  have hmecke := lintegral_sum_range_erase_poissonMeasure (ν := ν) hF r
  have hsum (n : ℕ) (x : ℕ → E) : ∑ i ∈ range n, ENNReal.ofReal
      (max (f (∑ j ∈ (range n).erase i, x j + x i) - f (∑ j ∈ (range n).erase i, x j)) 0 ^ 2) =
      ∑ i ∈ range n, ENNReal.ofReal
        (max (f (∑ j ∈ range n, x j) - f (∑ j ∈ (range n).erase i, x j)) 0 ^ 2) :=
    sum_congr rfl fun i hi ↦ by rw [sum_erase_add _ _ hi]
  simp only [hsum] at hmecke
  have hG : Measurable fun z ↦ ∫⁻ y, ENNReal.ofReal (max (f (z + y) - f z) 0 ^ 2) ∂ν :=
    hF.lintegral_prod_right'
  rw [hmecke, ← mul_add, ← lintegral_add_left hG]
  simp only [hsplit]
  congr 1
  exact lintegral_congr fun z ↦ lintegral_add_left (hF.comp measurable_prodMk_left) _

end ProbabilityTheory
