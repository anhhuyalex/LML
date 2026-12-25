/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.PressureLimit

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

/-- The nearest-neighbour coupling is translation invariant. -/
theorem nearestNeighbourCoupling_map_add_right (v : ι → ℤ) (e : Sym2 (ι → ℤ)) :
    nearestNeighbourCoupling K (e.map (· + v)) = nearestNeighbourCoupling K e := by
  induction e using Sym2.ind with
  | _ x y => simp [add_sub_add_right_eq_sub]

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
