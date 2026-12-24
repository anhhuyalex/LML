/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# The field observable of the cavity step in Theorem 5.4.3

Talagrand, Section 5.4, (5.54)--(5.57). In the proof of Theorem 5.4.3 the quantity
`E⟨(α u(S_{k₀}, y) - γ(y)) A_*(y)⟩` is differentiated along the second interpolation of the cavity
at the removed constraint `k₀`, where `A_*(y) = c ∑_{k ∈ K \ {k₀}} u(S_k, y) - γ(y)` does not
depend on the field `S_{k₀}`. This file builds the observable
`Φ(Y) = (a u(Y_{r₀ k₀}, y) - g₁) (c ∑_{k ∈ K \ {k₀}} u(Y_{r₀ k}, y) - g₂)` of the field vectors of
the replicas as a `ReplicaFieldObservable`, from the observables
`Y ↦ u(Y_{r₀ k}, y)` of one coordinate (`replicaFieldObservable_of_coords`) and the combinators
`ReplicaFieldObservable.smul`, `.add`, `.sum`, `.mul`, and shows that its value and its
`k₀`-partials are dominated by a multiple of the second factor, which is what the bound (5.37) of
`CavityDerivativeBound` needs.

## Main statements

* `SpinGlasses.exists_replicaFieldObservable_mul_sum_pair`: the observable and its domination.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset

namespace SpinGlasses

/-- **The observable `Φ = (a u(Y_{k₀}, y) - g₁) (c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - g₂)` of the field
vectors of a replica `r₀`** is a `ReplicaFieldObservable` for a two-body potential `u` with the
bounds `PairPotential`. Its value and its partials and second partials in the coordinate `k₀`
(the only partials that do not vanish on the second factor) are dominated by `A |f|` with
`A = |a| D + |g₁|` and `f` the second factor, because that factor does not contain the field
`Y_{r₀ k₀}`. -/
theorem exists_replicaFieldObservable_mul_sum_pair {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (r₀ : R) (K : Finset ι) (k₀ : ι) (a c g₁ g₂ y : ℝ) :
    ∃ (Φ' : ι → R → X → (R → ι → ℝ) → ℝ) (Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ)
      (C C' C'' : ℝ), ReplicaFieldObservable (fun (_ : X) (Y : R → ι → ℝ) =>
        (a * u (Y r₀ k₀) y - g₁) * (c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂)) Φ' Φ'' C C' C'' ∧
      (∀ (_ : X) (Y : R → ι → ℝ),
        |(a * u (Y r₀ k₀) y - g₁) * (c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂)| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) ∧
      (∀ (r : R) (x : X) (Y : R → ι → ℝ), |Φ' k₀ r x Y| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) ∧
      (∀ (r r' : R) (x : X) (Y : R → ι → ℝ), |Φ'' k₀ r r' x Y| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) := by
  classical
  have hD : 0 ≤ D := hu.D_nonneg
  have one (k : ι) : ReplicaFieldObservable (fun (_ : X) (Y : R → ι → ℝ) => u (Y r₀ k) y)
      (fun k' r _ Y => if r = r₀ ∧ k' = k then w (Y r₀ k) y else 0)
      (fun k' r r' _ Y => if r = r₀ ∧ k' = k then
        if r' = r₀ ∧ k' = k then w₁ (Y r₀ k) y else 0 else 0) D D D := by
    simpa using replicaFieldObservable_of_coords (X := X) (fun _ : Unit => (r₀, k))
      (g := fun x => u (x ()) y) (g' := fun _ x => w (x ()) y) (g'' := fun _ _ x => w₁ (x ()) y)
      (fun x => ((hu.hasDerivAt_fst _ y).comp_hasFDerivAt x
        (hasFDerivAt_apply () x)).congr_fderiv (by simp))
      (fun _ x => ((hu.hasDerivAt_partial _ y).comp_hasFDerivAt x
        (hasFDerivAt_apply () x)).congr_fderiv (by simp))
      (fun _ _ => hu.measurable_partial₂.comp
        (by fun_prop : Measurable fun x : Unit → ℝ => (x (), y)))
      (fun x => hu.abs_le _ y) (fun _ x => hu.abs_partial_le _ y)
      fun _ _ x => hu.abs_partial₂_le _ y
  have hA := ((one k₀).smul a).add (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₁))
  have hB := (ReplicaFieldObservable.sum (K.erase k₀) fun k _ => (one k).smul c).add
    (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₂))
  have hAB := hA.mul hB
  have hF (Y : R → ι → ℝ) : ∑ k ∈ K.erase k₀, c * u (Y r₀ k) y + -g₂ =
      c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂ := by
    rw [← Finset.mul_sum, sub_eq_add_neg]
  have hz (p : Prop) [Decidable p] (v : ι → ℝ) :
      ∑ j ∈ K.erase k₀, c * (if p ∧ k₀ = j then v j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
  have hle {p : Prop} [Decidable p] {v F : ℝ} (hv : |v| ≤ D) :
      |a * (if p then v else 0) * F| ≤ (|a| * D + |g₁|) * |F| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)).trans
      (le_add_of_nonneg_right (abs_nonneg g₁))) (abs_nonneg _)
    split_ifs
    exacts [hv, by rwa [abs_zero]]
  refine ⟨_, _, _, _, _, by simpa only [hF, ← sub_eq_add_neg] using hAB, fun x Y => ?_,
    fun r x Y => ?_, fun r r' x Y => ?_⟩
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) (abs_nonneg a)
  · simpa only [hz _ fun j => w (Y r₀ j) y, hF, add_zero, mul_zero, and_true] using
      hle (p := r = r₀) (hu.abs_partial_le _ y)
  · simp only [hz _ fun j => w (Y r₀ j) y, hz _ fun j => if r' = r₀ ∧ k₀ = j then _ else 0,
      add_zero, mul_zero, and_true]
    exact hle (by split_ifs; exacts [hu.abs_partial₂_le _ y, by rwa [abs_zero]])

end SpinGlasses
