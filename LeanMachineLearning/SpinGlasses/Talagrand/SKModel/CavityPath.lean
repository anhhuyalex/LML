/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The cavity path (Talagrand, Section 1.6)

The cavity method compares the SK model with the system in which the last spin is decoupled from the
others.  `SpinGlasses.skCavityPathEnergy` is the Hamiltonian (1.147) that interpolates between the
two, for `N + 1` spins and a constant external field.  Its values at the two ends are the
Hamiltonian (1.143) of the SK model (`skCavityPathEnergy_zero`) and the Hamiltonian (1.146)
(`skCavityPathEnergy_pi_div_two`).  `SpinGlasses.skCavityPathKernel` is the kernel of its
derivative.
-/

@[expose] public section

open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The Hamiltonian of the cavity path** (Talagrand, Eq. (1.147), with `√t = cos s` and
`√(1 - t) = sin s`): the function `-H_t` of a configuration `a` at the angle `s`.  The couplings
`ω.1` between the last spin and the old spins have weight `cos s`, the independent Gaussian field
`β √q ω.2` on the last spin has weight `sin s`, and the couplings `g'` among the old spins and the
external field do not change.

The model differs from the book in two points: there are `N + 1` spins instead of `N`, so that the
normalization is `β / √(N + 1)`, and the external field is a constant `h` instead of random
fields `h_i`. -/
noncomputable def skCavityPathEnergy (N : ℕ) (β q h s : ℝ) (g' : FinPairs N → ℝ)
    (ω : (Fin N → ℝ) × ℝ) (a : Fin (N + 1) → ℤˣ) : ℝ :=
  Real.cos s * ((Real.sqrt (N + 1))⁻¹ * β *
    (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
  Real.sin s * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) +
  ((Real.sqrt (N + 1))⁻¹ * β *
    (∑ p : FinPairs N, g' p * (a p.val.1.castSucc : ℝ) * (a p.val.2.castSucc : ℝ)) +
    h * ∑ i : Fin (N + 1), (a i : ℝ))

/-- The defining formula of `skCavityPathEnergy`, for rewriting. -/
theorem skCavityPathEnergy_def (N : ℕ) (β q h s : ℝ) (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ)
    (a : Fin (N + 1) → ℤˣ) :
    skCavityPathEnergy N β q h s g' ω a =
      Real.cos s * ((Real.sqrt (N + 1))⁻¹ * β *
        (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ)) +
      Real.sin s * (β * (a (Fin.last N) : ℝ) * ω.2 * Real.sqrt q) +
      ((Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N, g' p * (a p.val.1.castSucc : ℝ) * (a p.val.2.castSucc : ℝ)) +
        h * ∑ i : Fin (N + 1), (a i : ℝ)) := rfl

/-- The energy of a configuration on the cavity path is measurable in the disorder. -/
theorem measurable_skCavityPathEnergy (N : ℕ) (β q h s : ℝ) (a : Fin (N + 1) → ℤˣ) :
    Measurable fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) =>
      skCavityPathEnergy N β q h s x.1 x.2 a := by
  simp only [skCavityPathEnergy_def]
  fun_prop

/-- At the angle `0` (`t = 1`) the last spin is coupled to the old spins and the extra field is
absent: this is the Hamiltonian (1.143) of the SK model. -/
theorem skCavityPathEnergy_zero (N : ℕ) (β q h : ℝ) (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ)
    (a : Fin (N + 1) → ℤˣ) :
    skCavityPathEnergy N β q h 0 g' ω a =
      (Real.sqrt (N + 1))⁻¹ * β * (a (Fin.last N) : ℝ) * ∑ i : Fin N, ω.1 i * (a i.castSucc : ℝ) +
      ((Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N, g' p * (a p.val.1.castSucc : ℝ) * (a p.val.2.castSucc : ℝ)) +
        h * ∑ i : Fin (N + 1), (a i : ℝ)) := by
  simp only [skCavityPathEnergy_def, Real.cos_zero, Real.sin_zero, zero_mul, one_mul, add_zero]

/-- At the angle `π / 2` (`t = 0`) the last spin is decoupled from the old spins: this is the
Hamiltonian (1.146), the energy of the old spins plus the last spin times the field
`β ω.2 √q + h`. -/
theorem skCavityPathEnergy_pi_div_two (N : ℕ) (β q h : ℝ) (g' : FinPairs N → ℝ)
    (ω : (Fin N → ℝ) × ℝ) (a : Fin (N + 1) → ℤˣ) :
    skCavityPathEnergy N β q h (π / 2) g' ω a =
      ((Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N, g' p * (a p.val.1.castSucc : ℝ) * (a p.val.2.castSucc : ℝ)) +
        h * ∑ i : Fin N, (a i.castSucc : ℝ)) +
      (a (Fin.last N) : ℝ) * (β * ω.2 * Real.sqrt q + h) := by
  simp only [skCavityPathEnergy_def, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Fin.sum_univ_castSucc]
  ring

/-- The kernel `K(a, b) = β² ε ε' (R⁻ - q)` of the derivative of the cavity path (Talagrand,
Eq. (1.151)): `ε`, `ε'` are the last spins of the configurations `a`, `b`, and `R⁻` is the overlap
of their first `N` spins (Eq. (1.148), with the normalization `1 / (N + 1)`). -/
noncomputable def skCavityPathKernel (N : ℕ) (β q : ℝ) (a b : Fin (N + 1) → ℤˣ) : ℝ :=
  β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
    ((N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)) - q)

/-- The defining formula of `skCavityPathKernel`, for rewriting. -/
theorem skCavityPathKernel_def (N : ℕ) (β q : ℝ) (a b : Fin (N + 1) → ℤˣ) :
    skCavityPathKernel N β q a b =
      β ^ 2 * (a (Fin.last N) : ℝ) * (b (Fin.last N) : ℝ) *
        ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin N => (b i.castSucc : ℝ)) - q) :=
  rfl

end SpinGlasses
