/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation

/-!
# Reversing the external field of the SK model

The SK energy is unchanged when all spins and the external field change sign. Hence the average
of an observable of `n` replicas at the field `-h` is the average at the field `h` of the
observable composed with the spin flip. In particular, functions of the overlaps have the same
averages at `h` and at `-h`.

## Main results

* `SpinGlasses.integral_integral_sk_replica_neg_field`: the field reversal.
* `SpinGlasses.integral_tanh_pow_neg_field`: the even moments of `tanh (w Z + h)` are even in `h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The `n`-replica SK average at the field `-h` is the average at the field `h` after flipping all
spins of all replicas. -/
theorem integral_integral_sk_replica_neg_field {R : Type*} [Fintype R] (N : ℕ) (β h : ℝ)
    (Φ : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ g, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (fun a : Fin (N + 1) → ℤˣ =>
      (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      (-h) * ∑ i, (a i : ℝ)))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      ∫ g, ∫ σ, Φ (-σ) ∂(Measure.pi fun _ : R => Measure.count.tilted (fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * β *
          (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
        h * ∑ i, (a i : ℝ)))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have h1 := integral_integral_pi_tilted_comp_of_map_eq (R := R)
    (ρ := Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) (Tz := id)
    (ν := (Measure.count : Measure (Fin (N + 1) → ℤˣ))) (Tξ := Neg.neg) measurable_id
    (measurable_of_finite _) Measure.map_id
    (measurePreserving_count_equiv (Equiv.neg (Fin (N + 1) → ℤˣ))).map_eq
    (h := fun _ σ => Φ σ) (γ := skEnergy% N β (-h)) (by fun_prop) (by fun_prop)
  rw [← h1]
  simp only [id, Pi.neg_apply, Units.val_neg, Int.cast_neg, mul_neg, neg_mul, neg_neg,
    Finset.sum_neg_distrib]
  rfl

/-- The even moments of `tanh (w Z + h)` are even functions of `h`. -/
theorem integral_tanh_pow_neg_field (w h : ℝ) {k : ℕ} (hk : Even k) :
    ∫ z, Real.tanh (w * z + -h) ^ k ∂gaussianReal 0 1 =
      ∫ z, Real.tanh (w * z + h) ^ k ∂gaussianReal 0 1 :=
  integral_comp_mul_add_neg_gaussianReal (f := fun x => Real.tanh x ^ k)
    (fun x => by simp only [Real.tanh_neg, hk.neg_pow]) 1 w h

end SpinGlasses
