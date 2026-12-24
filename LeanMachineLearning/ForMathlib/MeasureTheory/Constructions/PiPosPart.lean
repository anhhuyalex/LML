/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Squared positive parts of independent symmetric variables

For independent real variables with symmetric laws and no atom at zero, the vector of squared
positive parts has the law of the vector of squares in which a uniformly random subset of the
coordinates is kept and the others are set to zero. This is how a ReLU layer of width `n` becomes a
binomial mixture of linear layers.

## Main results

* `MeasureTheory.lintegral_comp_posPart_sq_pi`: the mixture identity.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.16), which uses the identity for Gaussian variables.
  The statement for arbitrary symmetric laws is not stated there.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **Positive parts of symmetric variables.** If the `μ i` are symmetric probability measures on
`ℝ` without atom at zero, then integrating `F` at the squared positive parts is averaging over all
subsets `s` of coordinates the integral of `F` at the squares restricted to `s`. -/
theorem lintegral_comp_posPart_sq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hsymm : ∀ i, (μ i).map (fun x => -x) = μ i)
    (h0 : ∀ i, μ i {0} = 0) {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (fun i => max (g i) 0 ^ 2) ∂Measure.pi μ =
      (2 ^ Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ s : Finset ι, ∫⁻ g, F (fun i => if i ∈ s then g i ^ 2 else 0) ∂Measure.pi μ := by
  have hflip : ∀ s : Finset ι, MeasurePreserving
      (fun (g : ι → ℝ) i => if i ∈ s then g i else -g i) (Measure.pi μ) (Measure.pi μ) := by
    intro s
    refine measurePreserving_pi μ μ (f := fun i x => if i ∈ s then x else -x) fun i => ?_
    split_ifs
    · exact MeasurePreserving.id _
    · exact ⟨measurable_neg, hsymm i⟩
  have hpos : Measurable fun g : ι → ℝ => F (fun i => max (g i) 0 ^ 2) := by fun_prop
  have hres : ∀ s : Finset ι, Measurable fun g : ι → ℝ =>
      F (fun i => if i ∈ s then g i ^ 2 else 0) := fun s => by
    refine hF.comp (Measurable.of_eval fun i => ?_)
    split_ifs <;> fun_prop
  have hne : ∀ᵐ g ∂Measure.pi μ, ∀ i, g i ≠ 0 := by
    refine ae_all_iff.2 fun i => ?_
    refine (measurePreserving_eval μ i).quasiMeasurePreserving.ae (p := fun x => x ≠ 0) ?_
    exact measure_eq_zero_iff_ae_notMem.1 (h0 i)
  have hsum : ∫⁻ g, ∑ s : Finset ι, F (fun i => max (if i ∈ s then g i else -g i) 0 ^ 2)
        ∂Measure.pi μ =
      ∫⁻ g, ∑ s : Finset ι, F (fun i => if i ∈ s then g i ^ 2 else 0) ∂Measure.pi μ := by
    refine lintegral_congr_ae (hne.mono fun g hg => ?_)
    have hinv : Function.Involutive fun s : Finset ι =>
        Finset.univ.filter fun i => (i ∈ s ↔ 0 < g i) := fun s => by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    refine Fintype.sum_bijective _ hinv.bijective _ _ fun s => congrArg F (funext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> rcases (hg i).lt_or_gt with h | h <;>
      simp [hi, h, h.le, not_lt_of_gt]
  have hterm : ∀ s : Finset ι, ∫⁻ g, F (fun i => max (if i ∈ s then g i else -g i) 0 ^ 2)
      ∂Measure.pi μ = ∫⁻ g, F (fun i => max (g i) 0 ^ 2) ∂Measure.pi μ := fun s =>
    (hflip s).lintegral_comp hpos
  rw [← lintegral_finsetSum _ fun s _ => hres s, ← hsum,
    lintegral_finsetSum _ fun s _ => ?_]
  · simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  · exact hpos.comp (hflip s).measurable

end MeasureTheory
