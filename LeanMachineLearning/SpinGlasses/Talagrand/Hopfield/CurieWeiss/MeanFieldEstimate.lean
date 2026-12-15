/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.TanhMeanFieldEstimate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Cavity

/-!
# The mean-field equation for one spin of the Curie--Weiss model

Krzakala--Zdeborová, Appendix 1.C, Theorem 5. The new spin of the cavity construction has mean
`⟨sinh (β S̄ + h)⟩_N / ⟨cosh (β S̄ + h)⟩_N`
(`SpinGlasses.integral_last_spin_curieWeiss`), and the model-free estimate
`MeasureTheory.abs_integral_sinh_div_integral_cosh_sub_tanh_le` compares this with
`tanh (β ⟨S̄⟩_N + h)`, up to the standard deviation of `S̄` under the system of `N` spins. As in
`Cavity.lean`, the field `h` is the product `β h` of the notes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **Mean-field equation for one spin** (Krzakala--Zdeborová, Appendix 1.C, Theorem 5): the mean
of the new spin of a system of `N + 1` spins is within `2 |β| cosh (|β| + |h|) √Var S̄` of
`tanh (β ⟨S̄⟩_N + h)`, where `S̄` is the magnetization of the first `N` spins. The constant
depends only on `β` and `h`, and the estimate holds for every real `β`, `h` and every `N`. -/
theorem abs_integral_last_spin_curieWeiss_sub_tanh_le (β h : ℝ) (N : ℕ) :
    |(∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) -
      Real.tanh (β * ∫ ρ : Fin N → ℤˣ, (∑ i, ((ρ i : ℤ) : ℝ)) / N ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) + h)| ≤
      2 * |β| * Real.cosh (|β| + |h|) * √(Var[fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N;
        Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)]) := by
  rw [integral_last_spin_curieWeiss]
  have hb : ∀ ρ : Fin N → ℤˣ, |(∑ i, ((ρ i : ℤ) : ℝ)) / N| ≤ 1 := fun ρ => by
    simpa using abs_le.2 (by simpa using sum_spins_div_card_mem_Icc ρ)
  simpa only [mul_one] using abs_integral_sinh_div_integral_cosh_sub_tanh_le β h
    (MemLp.of_discrete (p := 2)).aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- **Mean-field equation for one spin, variance form.** The error in
`⟨σ_{N+1}⟩ ≈ tanh (β ⟨S̄⟩_N + h)` is at most `|β| ^ 3 cosh β ^ 2 Var S̄`. It is
linear in the variance of the magnetization `S̄`, and the constant does not depend on the field
`h`. Whenever `Var S̄` is of order `1 / N`, this gives an error of order `1 / N` instead of
`1 / √N`. -/
theorem abs_integral_last_spin_curieWeiss_sub_tanh_le_mul_variance (β h : ℝ) (N : ℕ) :
    |(∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) -
      Real.tanh (β * ∫ ρ : Fin N → ℤˣ, (∑ i, ((ρ i : ℤ) : ℝ)) / N ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) + h)| ≤
      |β| ^ 3 * Real.cosh β ^ 2 * Var[fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N;
        Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)] := by
  rw [integral_last_spin_curieWeiss]
  have hb : ∀ ρ : Fin N → ℤˣ, |(∑ i, ((ρ i : ℤ) : ℝ)) / N| ≤ 1 := fun ρ => by
    simpa using abs_le.2 (by simpa using sum_spins_div_card_mem_Icc ρ)
  simpa only [one_mul] using abs_integral_sinh_div_integral_cosh_sub_tanh_le_mul_variance β h
    (MemLp.of_discrete (p := 2)).aestronglyMeasurable (Filter.Eventually.of_forall hb)

end SpinGlasses
