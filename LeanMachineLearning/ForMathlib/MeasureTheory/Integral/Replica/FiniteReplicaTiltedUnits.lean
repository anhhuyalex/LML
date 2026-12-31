/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSumReplicas
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Replicas of a spin tilt and the cavity measure

For a finite set `α` and energies `A, Y : α → ℝ`, the tilt of the counting measure on `α × ℤˣ` by
`A(a) + ε Y(a)` is the cavity form of a Gibbs measure with one extra spin `ε` in the field `Y`
(Talagrand, (4.178), (4.181)). Its replica averages are cavity averages under `count.tilted A`
weighted by `∏_r e^{ε_r Y(ρ_r)} / 2` and normalized by `⟨cosh Y⟩_A ^ |R|`. Since
`⟨cosh Y⟩_A ≥ 1`, this gives two-sided comparisons for nonnegative observables, which are the
finite-volume part of Talagrand's Lemma 4.6.5.

* `MeasureTheory.integral_pi_count_tilted_units_eq`: the exact identity.
* `MeasureTheory.integral_pi_count_tilted_units_le`: upper transfer with weight `∏ e^{|Y|} / 2`.
* `MeasureTheory.integral_pi_count_tilted_le_units`: lower transfer for observables of the
  configurations only, with constant `⟨cosh Y⟩_A ^ |R|`.
* `MeasureTheory.integral_pi_count_tilted_add_sum_units_mul`: several signs that interact only with
  the configuration give the terms `log cosh` (Panchenko, proof of Theorem 4.1).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Replicas of a spin tilt in cavity form.** For the tilt of the counting measure on `α × ℤˣ`
by `A(a) + ε Y(a)`, the average over `|R|` replicas of `f(ρ, ε)` is the average over the replicas
of `count.tilted A` of `∑_ε f(ρ, ε) ∏_r e^{ε_r Y(ρ_r)} / 2`, divided by `⟨cosh Y⟩_A ^ |R|`. -/
theorem integral_pi_count_tilted_units_eq [Finite α] [Nonempty α] [Fintype R] [DecidableEq R]
    (A Y : α → ℝ)
    (f : (R → α × ℤˣ) → ℝ) :
    ∫ σ, f σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : α × ℤˣ =>
        A x.1 + ((x.2 : ℤ) : ℝ) * Y x.1) =
      (∫ ρ, ∑ ε : R → ℤˣ, f (fun r => (ρ r, ε r)) *
          ∏ r, (Real.exp (((ε r : ℤ) : ℝ) * Y (ρ r)) / 2)
          ∂(Measure.pi fun _ : R => Measure.count.tilted A)) /
        (∫ a, Real.cosh (Y a) ∂(Measure.count.tilted A)) ^ Fintype.card R := by
  have := Fintype.ofFinite α
  classical
  rw [integral_pi_count_tilted, integral_pi_count_tilted, integral_count_tilted_smul]
  simp only [smul_eq_mul]
  set ZA : ℝ := ∑ b, Real.exp (A b) with hZA
  have hZA0 : 0 < ZA := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  set C : ℝ := ∑ a, Real.exp (A a) / ZA * Real.cosh (Y a) with hC
  have hZ : ∑ x : α × ℤˣ, Real.exp (A x.1 + ((x.2 : ℤ) : ℝ) * Y x.1) = 2 * ZA * C := by
    rw [Fintype.sum_prod_type, hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_units_int, Real.cosh_eq]
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      Real.exp_add]
    field_simp
  have hC0 : 0 < C := by
    rw [hC]
    exact Finset.sum_pos (fun a _ => mul_pos (div_pos (Real.exp_pos _) hZA0)
      (Real.cosh_pos _)) Finset.univ_nonempty
  rw [hZ]
  clear_value ZA C
  rw [Finset.sum_div, ← (Equiv.arrowProdEquivProdArrow R (fun _ => α)
    (fun _ => ℤˣ)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.prod_const, Finset.prod_const, Finset.card_univ]
  simp only [Real.exp_add, Finset.prod_mul_distrib]
  rw [mul_pow, mul_pow]
  field_simp

/-- **Upper transfer from a spin tilt to the cavity measure.** For `f ≥ 0`, the average under
replicas of the tilt by `A(a) + ε Y(a)` is at most the cavity average of
`∑_ε f(ρ, ε) ∏_r e^{|Y(ρ_r)|} / 2`, since `e^{ε Y} ≤ e^{|Y|}` and `⟨cosh Y⟩_A ≥ 1`. -/
theorem integral_pi_count_tilted_units_le [Finite α] [Nonempty α] [Fintype R] [DecidableEq R]
    (A Y : α → ℝ)
    {f : (R → α × ℤˣ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    ∫ σ, f σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : α × ℤˣ =>
        A x.1 + ((x.2 : ℤ) : ℝ) * Y x.1) ≤
      ∫ ρ, (∑ ε : R → ℤˣ, f (fun r => (ρ r, ε r))) * ∏ r, (Real.exp |Y (ρ r)| / 2)
        ∂(Measure.pi fun _ : R => Measure.count.tilted A) := by
  rw [integral_pi_count_tilted_units_eq]
  have hC : 1 ≤ (∫ a, Real.cosh (Y a) ∂(Measure.count.tilted A)) ^ Fintype.card R :=
    one_le_pow₀ (one_le_integral_cosh _ Y)
  have hnum : 0 ≤ ∫ ρ, ∑ ε : R → ℤˣ, f (fun r => (ρ r, ε r)) *
      ∏ r, (Real.exp (((ε r : ℤ) : ℝ) * Y (ρ r)) / 2)
        ∂(Measure.pi fun _ : R => Measure.count.tilted A) :=
    integral_nonneg fun ρ => Finset.sum_nonneg fun ε _ => mul_nonneg (hf _)
      (Finset.prod_nonneg fun r _ => by positivity)
  refine (div_le_self hnum hC).trans (integral_mono Integrable.of_finite Integrable.of_finite
    fun ρ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_ (hf _)
  gcongr with r
  calc ((ε r : ℤ) : ℝ) * Y (ρ r) ≤ |((ε r : ℤ) : ℝ) * Y (ρ r)| := le_abs_self _
    _ = |Y (ρ r)| := by
      rw [abs_mul, abs_unit_intCast, one_mul]

/-- **Lower transfer from the cavity measure to a spin tilt.** For `f ≥ 0` depending on the
configurations only, the cavity average of `f` is at most `⟨cosh Y⟩_A ^ |R|` times its average
under replicas of the tilt by `A(a) + ε Y(a)`: summing out the spins gives the weight
`∏_r cosh Y(ρ_r) ≥ 1`. -/
theorem integral_pi_count_tilted_le_units [Finite α] [Nonempty α] [Fintype R]
    (A Y : α → ℝ) {f : (R → α) → ℝ} (hf : ∀ ρ, 0 ≤ f ρ) :
    ∫ ρ, f ρ ∂(Measure.pi fun _ : R => Measure.count.tilted A) ≤
      (∫ a, Real.cosh (Y a) ∂(Measure.count.tilted A)) ^ Fintype.card R *
        ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R => Measure.count.tilted
          fun x : α × ℤˣ => A x.1 + ((x.2 : ℤ) : ℝ) * Y x.1) := by
  classical
  rw [integral_pi_count_tilted_units_eq A Y (fun σ => f fun r => (σ r).1)]
  have hC : 0 < (∫ a, Real.cosh (Y a) ∂(Measure.count.tilted A)) ^ Fintype.card R :=
    pow_pos (zero_lt_one.trans_le (one_le_integral_cosh _ Y)) _
  rw [mul_div_cancel₀ _ hC.ne']
  refine integral_mono Integrable.of_finite Integrable.of_finite fun ρ => ?_
  have hsum : ∑ ε : R → ℤˣ, f ρ * ∏ r, (Real.exp (((ε r : ℤ) : ℝ) * Y (ρ r)) / 2) =
      f ρ * ∏ r, Real.cosh (Y (ρ r)) := by
    rw [← Finset.mul_sum, hypercube_sum_prod_eq_prod_add
      (fun r (s : ℤˣ) => Real.exp (((s : ℤ) : ℝ) * Y (ρ r)) / 2)]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.cosh_eq]
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
    ring
  simp only [hsum]
  exact le_mul_of_one_le_right (hf ρ) (Finset.one_le_prod₀ fun r _ => Real.one_le_cosh _)

/-- **A sum over independent signs gives the terms `log cosh`.** Let a state `a` interact with
signs `δ k` through the energy `D a + ∑ k, δ k * z k a`. Then the law of `a` is the Gibbs measure
of the energy `D a + ∑ k, log cosh (z k a)`, for any number of replicas. -/
theorem integral_pi_count_tilted_add_sum_units_mul {α κ R F : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype κ] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : α → ℝ) (z : κ → α → ℝ) (Φ : (R → α) → F) :
    ∫ τ : R → α × (κ → ℤˣ), Φ (fun r => (τ r).1) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun x : α × (κ → ℤˣ) => D x.1 + ∑ k, ((x.2 k : ℤ) : ℝ) * z k x.1) =
      ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => D a + ∑ k, Real.log (Real.cosh (z k a))) := by
  have h := integral_pi_tilted_prod_fst_of_aestronglyMeasurable (μ := (Measure.count : Measure α))
    (ν := Measure.pi fun _ : κ => (Measure.count : Measure ℤˣ)) (R := R) (f := Φ)
    (E := fun x : α × (κ → ℤˣ) => D x.1 + ∑ k, ((x.2 k : ℤ) : ℝ) * z k x.1) .of_finite
    .of_discrete
  rw [Measure.pi_count, Measure.count_prod_count] at h
  rw [h]
  have e : ∀ a, Real.log (∫ b : κ → ℤˣ, Real.exp (D a + ∑ k, ((b k : ℤ) : ℝ) * z k a)
      ∂Measure.count) = D a + ∑ k, Real.log (Real.cosh (z k a)) + Fintype.card κ * Real.log 2 :=
    fun a => by
    classical
    rw [integral_count]
    simp_rw [Real.exp_add]
    rw [← Finset.mul_sum, Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh, Real.log_mul
      (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    ring
  simp only [e]
  exact integral_pi_count_tilted_add_const _ _ _

end MeasureTheory
