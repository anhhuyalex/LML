/-
Copyright (c) 2027 LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMachineLearning contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import Mathlib.Tactic.Ring

/-!
# Weight two Eisenstein forms attached to a function on the divisors of the level

For every `w : ℕ → ℂ` the combination `∑_{t ∣ N} w(t) (E₂(z) - t E₂(tz))` is a modular form of
weight two on `Γ₀(N)`, and its Fourier coefficients are explicit divisor sums. The forms
`E₂(z) - t E₂(tz)` are Tau Ceti's `TauCeti.EisensteinSeries.correctedE2`; the classical reference is
F. Diamond and J. Shurman, *A First Course in Modular Forms*, Chapter 4.

The case of level `12` gives the form `1 + 6 (σ(q²) - 2 σ(q⁴) + 3 σ(q⁶) - 6 σ(q¹²))`, where
`σ(qᵈ)` is `∑ σ₁(n) q^{dn}`. Numerically, this is the generating series of the closed walks of the
simple cubic lattice in the variable of Bertin's modular parametrisation; that identity is not
proved here.

## Main results

* `EisensteinSeries.exists_modularForm_sum_divisors_correctedE2`: the form and its expansion.
* `EisensteinSeries.exists_modularForm_gamma0_twelve`: the form of level `12` above.
-/

public section

open CongruenceSubgroup ModularForm UpperHalfPlane TauCeti.EisensteinSeries

open scoped MatrixGroups ArithmeticFunction.sigma

namespace EisensteinSeries

/-- The combination `∑_{t ∣ N} w(t) (E₂(z) - t E₂(tz))` is a modular form of weight two on `Γ₀(N)`
with explicit Fourier coefficients. -/
theorem exists_modularForm_sum_divisors_correctedE2 (N : ℕ) (w : ℕ → ℂ) :
    ∃ F : ModularForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ z : ℍ,
      HasSum (fun n : ℕ ↦ (∑ t ∈ N.divisors, w t * (if n = 0 then 1 - (t : ℂ) else
        -24 * ((σ 1 n : ℂ) - if t ∣ n then t * (σ 1 (n / t) : ℂ) else 0))) *
          Function.Periodic.qParam 1 z ^ n) (F z) := by
  have h (t : N.divisors) :
      ∃ G : ModularForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ z : ℍ,
        HasSum (fun n : ℕ ↦ (if n = 0 then 1 - ((t : ℕ) : ℂ) else
          -24 * ((σ 1 n : ℂ) - if (t : ℕ) ∣ n then (t : ℕ) * (σ 1 (n / t) : ℂ) else 0)) *
            Function.Periodic.qParam 1 z ^ n) (G z) := by
    have : NeZero (t : ℕ) := ⟨(Nat.pos_of_mem_divisors t.property).ne'⟩
    exact ⟨(correctedE2 t).restrict (Subgroup.map_mono
      (Gamma0_le_Gamma0_of_dvd (Nat.dvd_of_mem_divisors t.property))), hasSum_correctedE2 t⟩
  choose G hG using h
  refine ⟨∑ t : N.divisors, w t • G t, fun z ↦ ?_⟩
  have hs : HasSum (fun n : ℕ ↦ ∑ t : N.divisors, w t * ((if n = 0 then 1 - ((t : ℕ) : ℂ) else
      -24 * ((σ 1 n : ℂ) - if (t : ℕ) ∣ n then (t : ℕ) * (σ 1 (n / t) : ℂ) else 0)) *
        Function.Periodic.qParam 1 z ^ n)) (∑ t : N.divisors, w t * G t z) :=
    hasSum_sum fun t _ ↦ (hG t z).mul_left (w t)
  have hz : (∑ t : N.divisors, w t • G t) z = ∑ t : N.divisors, w t * G t z := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ rfl
  rw [hz]
  refine hs.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_coe_sort N.divisors]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **A weight two form of level `12`**: `1 + 6 (σ(q²) - 2 σ(q⁴) + 3 σ(q⁶) - 6 σ(q¹²))` is a modular
form on `Γ₀(12)`. It is `(c₂ - c₄ + c₆ - c₁₂) / 8` for `c_t(z) = E₂(z) - t E₂(tz)`. -/
theorem exists_modularForm_gamma0_twelve :
    ∃ F : ModularForm ((Gamma0 12).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ z : ℍ,
      HasSum (fun n : ℕ ↦ (if n = 0 then 1 else
        6 * ((if 2 ∣ n then (σ 1 (n / 2) : ℂ) else 0) -
          2 * (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) +
          3 * (if 6 ∣ n then (σ 1 (n / 6) : ℂ) else 0) -
          6 * (if 12 ∣ n then (σ 1 (n / 12) : ℂ) else 0))) *
        Function.Periodic.qParam 1 z ^ n) (F z) := by
  obtain ⟨F, hF⟩ := exists_modularForm_sum_divisors_correctedE2 12 fun t ↦
    if t = 2 ∨ t = 6 then 8⁻¹ else if t = 4 ∨ t = 12 then -8⁻¹ else 0
  refine ⟨F, fun z ↦ (hF z).congr_fun fun n ↦ ?_⟩
  have h : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  congr 1
  simp only [h, Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, or_false, or_true, not_false_eq_true,
    ite_true, ite_false]
  split_ifs <;> push_cast <;> ring

end EisensteinSeries
