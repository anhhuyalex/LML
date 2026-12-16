/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTiltedShift
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SignValued

/-!
# The cavity recursion for one Ising spin and independent neighbours

One new spin `s₀` is coupled by `Jᵢ s₀ sᵢ` to spins `sᵢ` which are otherwise independent, with
arbitrary laws `νᵢ` and magnetizations `mᵢ`. Summing out the neighbours, the new spin is exactly
one spin in the effective field `b + ∑ᵢ artanh (mᵢ tanh Jᵢ)`. This is the root of the cavity
method on graphs (Krzakala–Zdeborová, Section 4.1, equation (4.1); there `b = β h`, `Jᵢ = β J`
and `mᵢ = tanh (β hᵢ)`). No Gibbs-measure definition is introduced: the joint law is an
exponential tilt of a product measure.

## Main results

* `SpinGlasses.log_integral_exp_mul_units`: the message of one neighbour;
* `SpinGlasses.map_fst_tilted_star_units`: the law of the new spin;
* `SpinGlasses.integral_fst_tilted_star_units`: its magnetization;
* `SpinGlasses.integral_fst_count_tilted_star`: equation (4.1) for the Ising model on a star.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace SpinGlasses

/-- **The message of one neighbour.** A spin of law `ν` and magnetization `m`, coupled by `J s y`
to a spin frozen at `s`, contributes `s · artanh (m tanh J)` to the log partition function, up to
a term which does not depend on `s`. -/
theorem log_integral_exp_mul_units (ν : Measure ℤˣ) [IsProbabilityMeasure ν] (J : ℝ) (s : ℤˣ) :
    log (∫ y : ℤˣ, exp (J * (s : ℝ) * (y : ℝ)) ∂ν) =
      (log (cosh J) + log (1 - ((∫ y : ℤˣ, (y : ℝ) ∂ν) * tanh J) ^ 2) / 2) +
        (s : ℝ) * artanh ((∫ y : ℤˣ, (y : ℝ) ∂ν) * tanh J) := by
  set m := ∫ y : ℤˣ, (y : ℝ) ∂ν with hm
  have hsign (y : ℤˣ) : (y : ℝ) = 1 ∨ (y : ℝ) = -1 := by
    rcases Int.units_eq_one_or y with rfl | rfl <;> simp
  have hm1 : |m| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (f := fun y : ℤˣ => (y : ℝ))
      (ae_of_all _ fun y => by rcases hsign y with h | h <;> simp [h])
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs, ← hm] using h
  have hx : |m * tanh J| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans_lt (abs_tanh_lt_one J)
  have hsx : (s : ℝ) * (m * tanh J) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rcases hsign s with h | h <;> rw [h] <;>
      constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hZ : ∫ y : ℤˣ, exp (J * (s : ℝ) * (y : ℝ)) ∂ν =
      cosh J * (1 + (s : ℝ) * (m * tanh J)) := by
    rw [integral_exp_mul_of_eq_one_or_neg_one
      (measurable_of_countable fun y : ℤˣ => (y : ℝ)).aestronglyMeasurable (ae_of_all _ hsign),
      ← hm, tanh_eq_sinh_div_cosh]
    have hc := (cosh_pos J).ne'
    rcases hsign s with h | h <;> rw [h] <;>
      simp only [mul_one, mul_neg_one, cosh_neg, sinh_neg] <;> field_simp
  have hsq : ((s : ℝ) * (m * tanh J)) ^ 2 = (m * tanh J) ^ 2 := by
    rcases hsign s with h | h <;> rw [h] <;> ring
  have hodd : artanh ((s : ℝ) * (m * tanh J)) = (s : ℝ) * artanh (m * tanh J) := by
    rcases hsign s with h | h <;> rw [h] <;> simp [artanh_neg_eq_neg_artanh]
  rw [hZ, log_mul (cosh_pos J).ne' (by linarith [hsx.1]),
    log_one_add_eq_log_one_sub_sq_div_two_add_artanh hsx, hsq, hodd]
  ring

variable {ι : Type*} [Fintype ι]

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
  rw [← tilted_add_const_exponent Measure.count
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
  -- the magnetizations of the isolated leaves
  have hmag (i : ι) : ∫ y : ℤˣ, (y : ℝ) ∂Measure.count.tilted (fun y : ℤˣ => (y : ℝ) * h i) =
      tanh (h i) := integral_count_tilted_units_int_eq_tanh (h i)
  have hmsg (i : ι) (s : ℤˣ) :
      log (∫ y : ℤˣ, exp (J i * (s : ℝ) * (y : ℝ) + (y : ℝ) * h i) ∂Measure.count) =
        (log (∫ y : ℤˣ, exp ((y : ℝ) * h i) ∂Measure.count) +
            (log (cosh (J i)) + log (1 - (tanh (h i) * tanh (J i)) ^ 2) / 2)) +
          (s : ℝ) * artanh (tanh (h i) * tanh (J i)) := by
    have : IsProbabilityMeasure (Measure.count.tilted fun y : ℤˣ => (y : ℝ) * h i) :=
      isProbabilityMeasure_tilted Integrable.of_finite
    have hZ : 0 < ∫ y : ℤˣ, exp ((y : ℝ) * h i) ∂Measure.count :=
      integral_exp_pos Integrable.of_finite
    have hsplit : ∫ y : ℤˣ, exp (J i * (s : ℝ) * (y : ℝ) + (y : ℝ) * h i) ∂Measure.count =
        (∫ y : ℤˣ, exp ((y : ℝ) * h i) ∂Measure.count) *
          ∫ y : ℤˣ, exp (J i * (s : ℝ) * (y : ℝ))
            ∂Measure.count.tilted (fun y : ℤˣ => (y : ℝ) * h i) := by
      rw [integral_exp_tilted, mul_div_cancel₀ _ hZ.ne']
      simp only [Pi.add_apply, add_comm]
    rw [hsplit, log_mul hZ.ne' (integral_exp_pos Integrable.of_finite).ne',
      log_integral_exp_mul_units, hmag]
    ring
  have hmap := map_fst_tilted_prod_pi Measure.count (fun _ : ι => (Measure.count : Measure ℤˣ))
    (D := fun s : ℤˣ => (s : ℝ) * b)
    (V := fun s i y => J i * (s : ℝ) * (y : ℝ) + (y : ℝ) * h i) Integrable.of_finite
  rw [Measure.pi_count, Measure.count_prod_count] at hmap
  have hlaw : (Measure.count.tilted fun p : ℤˣ × (ι → ℤˣ) => (p.1 : ℝ) * b +
        ∑ i, (J i * (p.1 : ℝ) * (p.2 i : ℝ) + (p.2 i : ℝ) * h i)).map Prod.fst =
      Measure.count.tilted fun s : ℤˣ =>
        (s : ℝ) * (b + ∑ i, artanh (tanh (h i) * tanh (J i))) := by
    rw [hmap]
    simp_rw [hmsg, sum_add_distrib]
    rw [← tilted_add_const_exponent Measure.count
      (fun s : ℤˣ => (s : ℝ) * (b + ∑ i, artanh (tanh (h i) * tanh (J i))))
      (∑ i, (log (∫ y : ℤˣ, exp ((y : ℝ) * h i) ∂Measure.count) +
        (log (cosh (J i)) + log (1 - (tanh (h i) * tanh (J i)) ^ 2) / 2)))]
    congr 1
    funext s
    rw [mul_add, mul_sum, sum_add_distrib, sum_add_distrib]
    ring
  rw [← integral_count_tilted_units_int_eq_tanh, ← hlaw,
    integral_map measurable_fst.aemeasurable
      (measurable_of_countable fun s : ℤˣ => (s : ℝ)).aestronglyMeasurable]

end SpinGlasses
