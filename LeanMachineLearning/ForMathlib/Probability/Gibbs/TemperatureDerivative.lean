/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionCavity
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# The inverse-temperature derivative of the expected free energy

For the energy `β ∑ₖ gₖ Xₖ` with i.i.d. standard Gaussian `gₖ`, the derivative of
`β ↦ 𝔼 log ∫ e^{β ∑ gₖ Xₖ} dμ` is `β ∑ₖ 𝔼 (⟨Xₖ²⟩ - ⟨Xₖ⟩²)`. This is the case `sₖ(β) = β` of the
general derivative `hasDerivAt_integral_log_partition_cavity_path`. It is the computation of
`∂p_N/∂β` in the proof of Theorem 1.12.3 of Talagrand's book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] [DecidableEq K] {μ : Measure α}
  [IsFiniteMeasure μ] [NeZero μ] {X : K → α → ℝ} {B : ℝ}

/-- **Temperature derivative of the expected free energy.**  For a family `g` of i.i.d. standard
Gaussians and bounded measurable features `Xₖ`,
`d/db 𝔼 log ∫ e^{b ∑ gₖ Xₖ} dμ = b ∑ₖ 𝔼 (⟨Xₖ²⟩_b - ⟨Xₖ⟩_b²)`, where `⟨·⟩_b` is the average for the
Gibbs measure with energy `b ∑ gₖ Xₖ`. -/
theorem hasDerivAt_integral_log_partition_temperature {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : K → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hXb : ∀ k a, |X k a| ≤ B)
    (hg : HasGaussianLaw (fun ω k => g k ω) P) (hmean : ∀ k, ∫ ω, g k ω ∂P = 0)
    (hcov : ∀ i l, ∫ ω, g i ω * g l ω ∂P = if i = l then 1 else 0) (b : ℝ) :
    HasDerivAt (fun s => ∫ ω, Real.log (∫ a, Real.exp (∑ k, g k ω * (s * X k a)) ∂μ) ∂P)
      (b * ∑ k, ∫ ω, (∫ a, X k a ^ 2 ∂μ.tilted (fun a => ∑ l, g l ω * (b * X l a)) -
        (∫ a, X k a ∂μ.tilted fun a => ∑ l, g l ω * (b * X l a)) ^ 2) ∂P) b := by
  have hE (s : ℝ) (ω : Ω) (a : α) : ∑ k, g k ω * (s * X k a) = ∑ k, s * g k ω * X k a :=
    Finset.sum_congr rfl fun k _ => by ring
  have h := hasDerivAt_integral_log_partition_cavity_path (μ := μ) (D := fun _ => 0) (X := X)
    (Xs := fun (j : Empty) _ => j.elim) (Eb := 0) measurable_const hX (fun j => j.elim)
    (fun _ => by simp) hXb (fun j => j.elim) hg hmean (s := fun _ r => r) (s' := fun _ _ => 1)
    (c := fun j _ => j.elim) (c' := fun j _ => j.elim) (t := b) (C := 1) one_pos
    (fun k r _ => hasDerivAt_id r) (fun j => j.elim) (fun k r _ => by simp) (fun j => j.elim)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    zero_add, one_mul, hcov, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum] at h
  simpa only [hE, pow_two] using h

end MeasureTheory
