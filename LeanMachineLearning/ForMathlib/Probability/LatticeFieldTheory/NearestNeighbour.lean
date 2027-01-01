/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.PressureLimit
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

/-!
# The nearest-neighbour coupling on `ℤ^ι`

The coupling joining two sites of `ℤ^ι` that differ by a unit step in the direction `i` with
strength `K i`, and the existence of its pressure.

## Main definitions

* `TauCeti.LatticeFieldTheory.nearestNeighbourCoupling K`.

## Main results

* `TauCeti.LatticeFieldTheory.exists_tendsto_log_partitionFunction_nearestNeighbourCoupling_div`:
  the pressure of the nearest-neighbour model exists, for couplings `K i` of either sign.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Chapter 3.
-/

public section

open MeasureTheory Finset Filter
open scoped Topology

namespace TauCeti.LatticeFieldTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℝ)

/-- The nearest-neighbour coupling on `ℤ^ι` with strength `K i` in the direction `i`. -/
def nearestNeighbourCoupling : Sym2 (ι → ℤ) → ℝ :=
  Sym2.lift ⟨fun x y ↦ ∑ i, if y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then K i else 0,
    fun _ _ ↦ sum_congr rfl fun _ _ ↦ if_congr or_comm rfl rfl⟩

@[simp]
theorem nearestNeighbourCoupling_apply (x y : ι → ℤ) :
    nearestNeighbourCoupling K s(x, y) =
      ∑ i, if y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then K i else 0 := by
  rw [nearestNeighbourCoupling, Sym2.lift_mk]

theorem nearestNeighbourCoupling_nonneg (hK : ∀ i, 0 ≤ K i) (f : Sym2 (ι → ℤ)) :
    0 ≤ nearestNeighbourCoupling K f := by
  induction f using Sym2.ind with
  | _ x y =>
    rw [nearestNeighbourCoupling_apply]
    refine sum_nonneg fun i _ ↦ ?_
    split_ifs <;> simp [hK i]

@[simp]
theorem nearestNeighbourCoupling_zero_single (i : ι) :
    nearestNeighbourCoupling K s(0, Pi.single i 1) = K i := by
  rw [nearestNeighbourCoupling_apply, sum_eq_single i]
  · simp
  · refine fun j _ hj ↦ ite_eq_right fun h ↦ ?_
    rcases h with h | h <;> simpa [Pi.single_apply, hj.symm] using congrFun h i
  · simp

theorem nearestNeighbourCoupling_const_mul (b : ℝ) (f : Sym2 (ι → ℤ)) :
    nearestNeighbourCoupling (fun i ↦ b * K i) f = b * nearestNeighbourCoupling K f := by
  induction f using Sym2.ind with
  | _ x y => simp only [nearestNeighbourCoupling_apply, mul_sum, mul_ite, mul_zero]

/-- On a finite set of sites, the energy of the nearest-neighbour model is the sum over the
directions of the unit bonds `(x, x + eᵢ)`, each counted once. -/
theorem hamiltonian_nearestNeighbourCoupling (Λ : Finset (ι → ℤ)) (φ : Λ → ℝ) :
    hamiltonian (nearestNeighbourCoupling K ∘ Sym2.map ((↑) : Λ → ι → ℤ)) φ =
      -∑ i, K i * ∑ x : Λ, ∑ y : Λ,
        if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then φ x * φ y else 0 := by
  have h (x y : Λ) :
      (if x = y then 0
        else (nearestNeighbourCoupling K ∘ Sym2.map ((↑) : Λ → ι → ℤ)) s(x, y) * (φ x * φ y)) =
      ∑ i, (K i * (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then φ x * φ y else 0) +
        K i * (if (x : ι → ℤ) = (y : ι → ℤ) + Pi.single i 1 then φ y * φ x else 0)) := by
    have hne (i : ι) (z : ι → ℤ) : z ≠ z + Pi.single i 1 := by simp
    rcases eq_or_ne x y with rfl | hxy
    · simp [hne]
    rw [ite_eq_right hxy, Function.comp_apply, Sym2.map_mk, nearestNeighbourCoupling_apply, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    have hex : ¬((y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 ∧
        (x : ι → ℤ) = (y : ι → ℤ) + Pi.single i 1) := by
      rintro ⟨h1, h2⟩
      have := congrFun (h1 ▸ h2) i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      lia
    simp only [sub_eq_iff_eq_add', mul_comm (φ y)]
    by_cases h1 : (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right fun h2 ↦ hex ⟨h1, h2⟩,
        mul_zero, add_zero]
    by_cases h2 : (x : ι → ℤ) = (y : ι → ℤ) + Pi.single i 1
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, mul_zero, zero_add]
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, mul_zero,
        zero_mul, add_zero]
  have hsum (i : ι) : ∑ x : Λ, ∑ y : Λ,
        (K i * (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then φ x * φ y else 0) +
          K i * (if (x : ι → ℤ) = (y : ι → ℤ) + Pi.single i 1 then φ y * φ x else 0)) =
      2 * (K i * ∑ x : Λ, ∑ y : Λ,
        if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then φ x * φ y else 0) := by
    simp only [sum_add_distrib, ← mul_sum]
    rw [two_mul]
    exact congrArg _ (congrArg _ sum_comm)
  simp only [hamiltonian_eq_sum_sum, h]
  rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm, sum_congr rfl fun i _ ↦ hsum i, ← mul_sum]
  ring

/-- The nearest-neighbour coupling is translation invariant. -/
theorem nearestNeighbourCoupling_map_add_right (v : ι → ℤ) (e : Sym2 (ι → ℤ)) :
    nearestNeighbourCoupling K (e.map (· + v)) = nearestNeighbourCoupling K e := by
  induction e using Sym2.ind with
  | _ x y => simp [add_sub_add_right_eq_sub]

@[simp]
theorem nearestNeighbourCoupling_add_single (x : ι → ℤ) (i : ι) :
    nearestNeighbourCoupling K s(x, x + Pi.single i 1) = K i := by
  have h := nearestNeighbourCoupling_map_add_right K x s(0, Pi.single i 1)
  rwa [Sym2.map_mk, zero_add, add_comm (Pi.single i 1),
    nearestNeighbourCoupling_zero_single] at h

/-- Only the `2 |ι|` unit steps are coupled to the origin, so all the moments of the
nearest-neighbour coupling are finite. -/
theorem summable_abs_nearestNeighbourCoupling_mul (w : (ι → ℤ) → ℝ) :
    Summable fun v : ι → ℤ ↦ |nearestNeighbourCoupling K s(0, v)| * w v := by
  refine summable_of_hasFiniteSupport (Set.Finite.subset
    ((Set.finite_range fun i : ι ↦ (Pi.single i 1 : ι → ℤ)).union
      (Set.finite_range fun i : ι ↦ -(Pi.single i 1 : ι → ℤ))) fun v hv ↦ ?_)
  have h : nearestNeighbourCoupling K s(0, v) ≠ 0 := by
    rw [Function.mem_support] at hv
    exact abs_ne_zero.1 (left_ne_zero_of_mul hv)
  rw [nearestNeighbourCoupling_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  rcases (ite_ne_right_iff.1 hi).1 with h | h
  · exact Or.inl ⟨i, by simpa using h.symm⟩
  · exact Or.inr ⟨i, by simpa using (congrArg Neg.neg h).symm⟩

/-- **The pressure of the nearest-neighbour model exists**, in every dimension and for couplings of
either sign. -/
theorem exists_tendsto_log_partitionFunction_nearestNeighbourCoupling_div {ρ : Measure ℝ} {R : ℝ}
    [IsFiniteMeasure ρ] [NeZero ρ] (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) :
    ∃ p, Tendsto (fun n : ι → ℕ ↦
      Real.log (partitionFunction (nearestNeighbourCoupling K ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ι → ℤ)) ρ).toReal / ∏ i, (n i : ℝ))
      atTop (𝓝 p) :=
  exists_tendsto_log_partitionFunction_box_div _ (nearestNeighbourCoupling_map_add_right K)
    (by simpa using summable_abs_nearestNeighbourCoupling_mul K 1) hρ

end TauCeti.LatticeFieldTheory
