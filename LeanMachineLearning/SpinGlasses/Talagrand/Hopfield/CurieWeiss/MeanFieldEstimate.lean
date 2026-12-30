/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTiltedSymmetry
import LeanMachineLearning.ForMathlib.Probability.Moments.ReweightedMean
import LeanMachineLearning.ForMathlib.Probability.Moments.TanhMeanFieldEstimate
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Cavity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The mean-field equation for one spin of the Curie--Weiss model

Krzakala--Zdeborová, Appendix 1.C, Theorem 5. The new spin of the cavity construction has mean
`⟨sinh (β S̄ + h)⟩_N / ⟨cosh (β S̄ + h)⟩_N`
(`SpinGlasses.integral_last_spin_curieWeiss`), and the model-free estimate
`MeasureTheory.abs_integral_sinh_div_integral_cosh_sub_tanh_le` compares this with
`tanh (β ⟨S̄⟩_N + h)`, up to the standard deviation of `S̄` under the system of `N` spins. As in
`Cavity.lean`, the field `h` is the product `β h` of the notes.

The notes state the equation for a spin of the same system
(`SpinGlasses.abs_integral_spin_curieWeiss_sub_tanh_le`). It follows, because the mean of the new
spin is a reweighted mean of `S̄`.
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
  have hb : ∀ ρ : Fin N → ℤˣ, |(∑ i, ((ρ i : ℤ) : ℝ)) / N| ≤ 1 := fun ρ =>
    abs_sum_units_div_le_one ρ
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
  have hb : ∀ ρ : Fin N → ℤˣ, |(∑ i, ((ρ i : ℤ) : ℝ)) / N| ≤ 1 := fun ρ =>
    abs_sum_units_div_le_one ρ
  simpa only [one_mul] using abs_integral_sinh_div_integral_cosh_sub_tanh_le_mul_variance β h
    (MemLp.of_discrete (p := 2)).aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- **The mean of the new spin as a reweighted mean of the old magnetization.** The spins of the
system of `N + 1` spins have the same law, so the mean of the last spin is the mean of the
magnetization `S̄` of the first `N` spins. This is `⟨S̄ cosh (β S̄ + h)⟩_N / ⟨cosh (β S̄ + h)⟩_N`.
-/
theorem integral_last_spin_curieWeiss_eq_reweighted (β h : ℝ) {N : ℕ} (hN : N ≠ 0) :
    ∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
        β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) =
      (∫ ρ : Fin N → ℤˣ, (∑ i, ((ρ i : ℤ) : ℝ)) / N *
          Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) /
      ∫ ρ : Fin N → ℤˣ, Real.cosh (β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) := by
  have : NeZero N := ⟨hN⟩
  rw [integral_count_tilted_apply_eq_integral_sum_div
    (fun e σ => by simp [Equiv.sum_comp e fun i => ((σ i : ℤ) : ℝ)]) (fun s : ℤˣ => ((s : ℤ) : ℝ))
    (s := Finset.univ.map Fin.castSuccEmb) (by simp) (Fin.last N)]
  simp only [Finset.sum_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Fin.coe_castSuccEmb]
  rw [count_tilted_curieWeiss_snoc]
  refine (integral_count_tilted_fin_snoc_cavity_units N
    (fun ρ => β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
    (fun ρ => β * ((∑ i, ((ρ i : ℤ) : ℝ)) / N) + h)
    (fun σ => (∑ j : Fin N, ((σ j.castSucc : ℤ) : ℝ)) / N)).trans ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
  simp only [Fin.snoc_castSucc, Real.cosh_eq]
  ring

/-- **The mean-field equation for a spin of the same system** (Krzakala--Zdeborová, Appendix 1.C,
Theorem 5, as printed): `⟨σ i⟩_N` is within `3 |β| cosh (|β| + |h|) √Var S̄` of
`tanh (β ⟨S̄⟩_N + h)`. Here `⟨σ i⟩_N = ⟨S̄⟩_N` by symmetry. The mean of the new spin of
`abs_integral_last_spin_curieWeiss_sub_tanh_le` is a reweighted mean of `S̄`, so it differs from
`⟨S̄⟩_N` by at most `|β| sinh (|β| + |h|) √Var S̄`. -/
theorem abs_integral_spin_curieWeiss_sub_tanh_le (β h : ℝ) {N : ℕ} (i : Fin N) :
    |(∫ ρ : Fin N → ℤˣ, ((ρ i : ℤ) : ℝ) ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) -
      Real.tanh (β * ∫ ρ : Fin N → ℤˣ, (∑ i, ((ρ i : ℤ) : ℝ)) / N ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)) + h)| ≤
      3 * |β| * Real.cosh (|β| + |h|) * √(Var[fun ρ : Fin N → ℤˣ => (∑ i, ((ρ i : ℤ) : ℝ)) / N;
        Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)]) := by
  have hnew := abs_integral_last_spin_curieWeiss_sub_tanh_le β h N
  rw [integral_last_spin_curieWeiss_eq_reweighted β h (Fin.pos i).ne'] at hnew
  have hsym := integral_count_tilted_apply_eq_integral_sum_div
    (E := fun ρ : Fin N → ℤˣ =>
      β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
    (fun e σ => by simp [Equiv.sum_comp e fun i => ((σ i : ℤ) : ℝ)]) (fun s : ℤˣ => ((s : ℤ) : ℝ))
    (s := Finset.univ) ⟨i, Finset.mem_univ i⟩ i
  simp only [Finset.card_univ, Fintype.card_fin] at hsym
  rw [hsym]
  set ν := Measure.count.tilted fun ρ : Fin N → ℤˣ =>
    β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)
  set X : (Fin N → ℤˣ) → ℝ := fun ρ => (∑ i, ((ρ i : ℤ) : ℝ)) / N
  have hb : ∀ ρ, |X ρ| ≤ 1 := fun ρ => abs_sum_units_div_le_one ρ
  have hm : |∫ ρ, X ρ ∂ν| ≤ 1 := by
    exact norm_integral_le_of_ae_norm_le (μ := ν) (f := X) (ae_of_all _ hb)
  have hM : ∀ x : ℝ, |x| ≤ 1 → |β * x + h| ≤ |β| + |h| := fun x hx => (abs_add_le _ _).trans <|
    add_le_add_left ((abs_mul β x).trans_le (mul_le_of_le_one_right (abs_nonneg β) hx)) _
  have hold := abs_integral_mul_div_integral_sub_integral_le (ν := ν) (O := X) (X := X)
    (W := fun ρ => Real.cosh (β * X ρ + h)) (C := 1) (L := Real.sinh (|β| + |h|) * |β|) (a := 1)
    (c := Real.cosh (β * ∫ ρ, X ρ ∂ν + h)) (MemLp.of_discrete (p := 2)).aestronglyMeasurable
    (ae_of_all _ hb) (MemLp.of_discrete (p := 2)).aestronglyMeasurable MemLp.of_discrete
    (by positivity) one_pos (ae_of_all _ fun ρ => Real.one_le_cosh _) (ae_of_all _ fun ρ => by
      refine (abs_cosh_sub_cosh_le_sinh_mul (hM _ (hb ρ)) (hM _ hm)).trans_eq ?_
      rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, mul_assoc])
  have hs : Real.sinh (|β| + |h|) * |β| * √(Var[X; ν]) ≤
      Real.cosh (|β| + |h|) * |β| * √(Var[X; ν]) := by
    gcongr
    exact (Real.sinh_lt_cosh _).le
  rw [abs_sub_comm] at hold
  calc _ ≤ 1 * (Real.sinh (|β| + |h|) * |β|) * √(Var[X; ν]) / 1 +
        2 * |β| * Real.cosh (|β| + |h|) * √(Var[X; ν]) :=
        (abs_sub_le _ _ _).trans (add_le_add hold hnew)
    _ ≤ _ := by linarith

end SpinGlasses
