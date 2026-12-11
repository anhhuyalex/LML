/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Expected replica averages of triple sums

The expected `R`-replica Gibbs average of `r ∑_a ∑_{b ≠ a} ∑_{c ≠ a} f a b c` for bounded jointly
measurable observables `f a b c` is `r` times the triple sum of the expected averages of the
`f a b c`.

* `MeasureTheory.integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase`.
-/

@[expose] public section

open Finset MeasureTheory

namespace MeasureTheory

/-- **Expected replica averages commute with triple sums.** -/
theorem integral_integral_pi_tilted_const_mul_sum_sum_erase_sum_erase {Ω α ι R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [Fintype R]
    {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ι → ι → ι → Ω → (R → α) → ℝ}
    (hf : ∀ a b c, Measurable fun p : Ω × (R → α) => f a b c p.1 p.2) {C : ℝ}
    (hfb : ∀ a b c ω σ, |f a b c ω σ| ≤ C) (r : ℝ) :
    ∫ ω, ∫ σ, r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a, f a b c ω σ
        ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        ∫ ω, ∫ σ, f a b c ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have hint (ω : Ω) (a b c : ι) :
      Integrable (fun σ => f a b c ω σ) (Measure.pi fun _ : R => μ.tilted (E ω)) := by
    have := hprob ω
    exact integrable_of_measurable_bound
      ((hf a b c).comp (measurable_const.prodMk measurable_id)) (hfb a b c ω)
  have e1 (ω : Ω) : ∫ σ, r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a, f a b c ω σ
        ∂(Measure.pi fun _ : R => μ.tilted (E ω)) =
      r * ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase a,
        ∫ σ, f a b c ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => hint ω a b c]
    refine congrArg (r * ·) (sum_congr rfl fun a _ => ?_)
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint ω a b c]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => hint ω a b c]
  have hint' (a b c : ι) : Integrable (fun ω => ∫ σ, f a b c ω σ
      ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P :=
    integrable_integral_pi_tilted hE hprob (hf a b c) (hfb a b c)
  simp_rw [e1]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hint' a b c]
  refine congrArg (r * ·) (sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint' a b c]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => hint' a b c]

end MeasureTheory
