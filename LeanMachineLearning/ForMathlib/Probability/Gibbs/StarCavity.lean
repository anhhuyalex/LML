/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SignValued
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The cavity recursion for one Ising spin and independent neighbours

One new spin `s₀` is coupled by `Jᵢ s₀ sᵢ` to spins `sᵢ` which are otherwise independent, with
arbitrary laws `νᵢ` and magnetizations `mᵢ`. Summing out the neighbours, the new spin is exactly
one spin in the effective field `b + ∑ᵢ artanh (mᵢ tanh Jᵢ)`. This is the root of the cavity
method on graphs (Krzakala–Zdeborová, Section 4.1, equation (4.1); there `b = β h`, `Jᵢ = β J`
and `mᵢ = tanh (β hᵢ)`). No Gibbs-measure definition is introduced: the joint law is an
exponential tilt of a product measure.

## Main results

* `MeasureTheory.log_integral_exp_mul_units`: the message of one neighbour;
* `MeasureTheory.integral_sum_units_exp_star`,
  `MeasureTheory.integral_exp_mul_units_mul_units`: the site and link partition functions of the
  cavity free entropy;
* `MeasureTheory.map_fst_tilted_star_units`: the law of the new spin;
* `MeasureTheory.integral_fst_tilted_star_units`: its magnetization;
* `MeasureTheory.integral_fst_count_tilted_star`: equation (4.1) for the Ising model on a star.
-/

@[expose] public section

open Real Finset

namespace MeasureTheory

/-- A spin of law `ν` and magnetization `m` in the field `J s` has partition function
`cosh J + s m sinh J`. -/
theorem integral_exp_mul_units (ν : Measure ℤˣ) [IsProbabilityMeasure ν] (J : ℝ) (s : ℤˣ) :
    ∫ y : ℤˣ, exp (J * (s : ℝ) * (y : ℝ)) ∂ν =
      cosh J + (s : ℝ) * (∫ y : ℤˣ, (y : ℝ) ∂ν) * sinh J := by
  have hsign (y : ℤˣ) : (y : ℝ) = 1 ∨ (y : ℝ) = -1 := by
    rcases Int.units_eq_one_or y with rfl | rfl <;> simp
  rw [integral_exp_mul_of_eq_one_or_neg_one
    (measurable_of_countable fun y : ℤˣ => (y : ℝ)).aestronglyMeasurable (ae_of_all _ hsign)]
  rcases hsign s with h | h <;> rw [h] <;>
    simp only [mul_one, mul_neg_one, cosh_neg, sinh_neg] <;> ring

/-- **The message of one neighbour.** A spin of law `ν` and magnetization `m`, coupled by `J s y`
to a spin frozen at `s`, contributes `s · artanh (m tanh J)` to the log partition function, up to
a term which does not depend on `s`. -/
theorem log_integral_exp_mul_units (ν : Measure ℤˣ) [IsProbabilityMeasure ν] (J : ℝ) (s : ℤˣ) :
    log (∫ y : ℤˣ, exp (J * (s : ℝ) * (y : ℝ)) ∂ν) =
      (log (cosh J) + log (1 - ((∫ y : ℤˣ, (y : ℝ) ∂ν) * tanh J) ^ 2) / 2) +
        (s : ℝ) * artanh ((∫ y : ℤˣ, (y : ℝ) ∂ν) * tanh J) := by
  set m := ∫ y : ℤˣ, (y : ℝ) ∂ν with hm
  have hsign (y : ℤˣ) : (y : ℝ) = 1 ∨ (y : ℝ) = -1 :=
    Int.units_cast_eq_one_or y
  have hm1 : |m| ≤ 1 := by
    have h := norm_integral_le_of_ae_norm_le (μ := ν) (C := 1) (f := fun y : ℤˣ => (y : ℝ))
      (ae_of_all _ fun y => by rcases hsign y with h | h <;> simp [h])
    simpa only [Real.norm_eq_abs, ← hm] using h
  have hx : |m * tanh J| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans_lt (abs_tanh_lt_one J)
  have hsx : (s : ℝ) * (m * tanh J) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rcases hsign s with h | h <;> rw [h] <;>
      constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hZ : ∫ y : ℤˣ, exp (J * (s : ℝ) * (y : ℝ)) ∂ν =
      cosh J * (1 + (s : ℝ) * (m * tanh J)) := by
    have hc := (cosh_pos J).ne'
    rw [integral_exp_mul_units, ← hm, tanh_eq_sinh_div_cosh]
    field_simp
  have hsq : ((s : ℝ) * (m * tanh J)) ^ 2 = (m * tanh J) ^ 2 := by
    rcases hsign s with h | h <;> rw [h] <;> ring
  have hodd : artanh ((s : ℝ) * (m * tanh J)) = (s : ℝ) * artanh (m * tanh J) := by
    rcases hsign s with h | h <;> rw [h] <;> simp [artanh_neg_eq_neg_artanh]
  rw [hZ, log_mul (cosh_pos J).ne' (by linarith [hsx.1]),
    log_one_add_eq_log_one_sub_sq_div_two_add_artanh hsx, hsq, hodd]
  ring

/-- **The partition function of a link** between two independent spins of magnetizations `m₁`
and `m₂` (Krzakala–Zdeborová, Section 4.3.2). -/
theorem integral_exp_mul_units_mul_units (ν₁ ν₂ : Measure ℤˣ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (J : ℝ) :
    ∫ p : ℤˣ × ℤˣ, exp (J * (p.1 : ℝ) * (p.2 : ℝ)) ∂ν₁.prod ν₂ =
      cosh J + (∫ y : ℤˣ, (y : ℝ) ∂ν₁) * (∫ y : ℤˣ, (y : ℝ) ∂ν₂) * sinh J := by
  have hi (f : ℤˣ → ℝ) (ν : Measure ℤˣ) [IsProbabilityMeasure ν] : Integrable f ν :=
    .of_finite
  rw [integral_prod _ .of_finite]
  simp only [integral_exp_mul_units]
  rw [integral_add (hi _ _) (hi _ _), integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_mul_const]

variable {ι : Type*} [Fintype ι]

/-- **The partition function of a site** of field `b` with independent neighbours of
magnetizations `m i` (Krzakala–Zdeborová, Section 4.3.2). -/
theorem integral_sum_units_exp_star (ν : ι → Measure ℤˣ) [∀ i, IsProbabilityMeasure (ν i)]
    (b : ℝ) (J : ι → ℝ) :
    ∫ y : ι → ℤˣ, ∑ s : ℤˣ, exp ((s : ℝ) * b + ∑ i, J i * (s : ℝ) * (y i : ℝ)) ∂Measure.pi ν =
      ∑ s : ℤˣ, exp ((s : ℝ) * b) *
        ∏ i, (cosh (J i) + (s : ℝ) * (∫ y : ℤˣ, (y : ℝ) ∂ν i) * sinh (J i)) := by
  rw [integral_finsetSum _ fun _ _ => .of_finite]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [exp_add, exp_sum]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (μ := ν) (𝕜 := ℝ)
    fun i (y : ℤˣ) => exp (J i * (s : ℝ) * (y : ℝ))]
  simp_rw [integral_exp_mul_units]

/-- **The cavity recursion, as laws.** For neighbours with arbitrary independent laws `ν i`, the
new spin (in the field `b`, coupled by `J i`) has the law of a single spin in the field
`b + ∑ i, artanh (m i * tanh (J i))`. -/
theorem map_fst_tilted_star_units (ν : ι → Measure ℤˣ) [∀ i, IsProbabilityMeasure (ν i)]
    (b : ℝ) (J : ι → ℝ) :
    ((Measure.count.prod (Measure.pi ν)).tilted
        fun p : ℤˣ × (ι → ℤˣ) => (p.1 : ℝ) * b + ∑ i, J i * (p.1 : ℝ) * (p.2 i : ℝ)).map
        Prod.fst =
      Measure.count.tilted fun s : ℤˣ =>
        (s : ℝ) * (b + ∑ i, artanh ((∫ y : ℤˣ, (y : ℝ) ∂ν i) * tanh (J i))) := by
  rw [map_fst_tilted_prod_pi Measure.count ν (D := fun s : ℤˣ => (s : ℝ) * b)
    (V := fun s i y => J i * (s : ℝ) * (y : ℝ)) Integrable.of_finite]
  simp_rw [log_integral_exp_mul_units, sum_add_distrib]
  rw [← Measure.tilted_add_const Measure.count
    (fun s : ℤˣ => (s : ℝ) * (b + ∑ i, artanh ((∫ y : ℤˣ, (y : ℝ) ∂ν i) * tanh (J i))))
    (∑ i, (log (cosh (J i)) + log (1 - ((∫ y : ℤˣ, (y : ℝ) ∂ν i) * tanh (J i)) ^ 2) / 2))]
  congr 1
  funext s
  rw [mul_add, mul_sum, sum_add_distrib]
  ring

/-- **The cavity recursion for magnetizations:**
`m₀ = tanh (b + ∑ i, artanh (m i * tanh (J i)))`. -/
theorem integral_fst_tilted_star_units (ν : ι → Measure ℤˣ) [∀ i, IsProbabilityMeasure (ν i)]
    (b : ℝ) (J : ι → ℝ) :
    ∫ p : ℤˣ × (ι → ℤˣ), (p.1 : ℝ) ∂((Measure.count.prod (Measure.pi ν)).tilted
        fun p : ℤˣ × (ι → ℤˣ) => (p.1 : ℝ) * b + ∑ i, J i * (p.1 : ℝ) * (p.2 i : ℝ)) =
      tanh (b + ∑ i, artanh ((∫ y : ℤˣ, (y : ℝ) ∂ν i) * tanh (J i))) := by
  rw [← integral_count_tilted_units_int_eq_tanh, ← map_fst_tilted_star_units ν b J,
    integral_map measurable_fst.aemeasurable
      (measurable_of_countable fun s : ℤˣ => (s : ℝ)).aestronglyMeasurable]

/-- **Equation (4.1).** For the Ising model on a star, with field `b` at the centre, fields `h i`
at the leaves and couplings `J i` (all including the factor `β`), the magnetization of the centre
is `tanh (b + ∑ i, artanh (tanh (h i) * tanh (J i)))`: each leaf enters through its magnetization
`tanh (h i)` in the absence of the centre. -/
theorem integral_fst_count_tilted_star (b : ℝ) (J h : ι → ℝ) :
    ∫ p : ℤˣ × (ι → ℤˣ), (p.1 : ℝ) ∂(Measure.count.tilted
        fun p : ℤˣ × (ι → ℤˣ) =>
          (p.1 : ℝ) * b + ∑ i, (J i * (p.1 : ℝ) * (p.2 i : ℝ) + (p.2 i : ℝ) * h i)) =
      tanh (b + ∑ i, artanh (tanh (h i) * tanh (J i))) := by
  have key := integral_fst_tilted_star_units
    (fun i => Measure.count.tilted fun y : ℤˣ => (y : ℝ) * h i) b J
  simp only [integral_count_tilted_units_int_eq_tanh] at key
  rw [← key]
  congr 1
  have hsplit : (fun p : ℤˣ × (ι → ℤˣ) => (p.1 : ℝ) * b + ∑ i, J i * (p.1 : ℝ) * (p.2 i : ℝ)) =
      (fun p => (p.1 : ℝ) * b) + fun p => ∑ i, J i * (p.1 : ℝ) * (p.2 i : ℝ) := rfl
  rw [hsplit, ← tilted_tilted .of_finite, tilted_prod_comp_fst _ _ fun s : ℤˣ => (s : ℝ) * b]
  simp only [Measure.pi_tilted, Measure.prod_tilted, Measure.pi_count,
    Measure.count_prod_count, tilted_tilted .of_finite]
  congr 1
  funext p
  simp only [Pi.add_apply, sum_add_distrib]
  ring

end MeasureTheory
