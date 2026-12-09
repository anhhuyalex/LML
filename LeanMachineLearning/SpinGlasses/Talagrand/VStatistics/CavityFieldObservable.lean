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
the replicas as a `ReplicaFieldObservable`, from the one-coordinate observable
`replicaFieldObservable_of_oneCoord` and the combinators `ReplicaFieldObservable.smul`, `.add`,
`.sum`, `.mul`, and shows that its value and its `k₀`-partials are dominated by a multiple of the
second factor, which is what the bound (5.37) of `CavityDerivativeBound` needs.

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
  have hUm : Measurable (uncurry u) :=
    (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable
  have hy : Measurable fun x : ℝ => (x, y) := measurable_id.prodMk measurable_const
  have hud : ∀ x, HasDerivAt (fun x => u x y) (w x y) x := fun x => by
    have := (hu.hasFDerivAt x y).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    exact this.congr_deriv (by simp)
  have one (k : ι) : ReplicaFieldObservable (fun (_ : X) (Y : R → ι → ℝ) => u (Y r₀ k) y)
      (fun k' r _ Y => if r = r₀ ∧ k' = k then w (Y r₀ k) y else 0)
      (fun k' s₁ s₂ _ Y => if s₁ = r₀ ∧ s₂ = r₀ ∧ k' = k then w₁ (Y r₀ k) y else 0) D D D :=
    replicaFieldObservable_of_oneCoord (g := fun x => u x y) (g₁ := fun x => w x y)
      (g₁₁ := fun x => w₁ x y) r₀ k hud (fun x => hu.hasDerivAt_partial x y)
      (fun x => hu.abs_le x y) (fun x => hu.abs_partial_le x y) (fun x => hu.abs_partial₂_le x y)
      (hUm.comp hy) (hu.measurable_partial.comp hy) (hu.measurable_partial₂.comp hy)
  have hA := ((one k₀).smul a).add (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₁))
  have hB := (ReplicaFieldObservable.sum (K.erase k₀) fun k _ => (one k).smul c).add
    (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₂))
  have hAB := hA.mul hB (by positivity) (by positivity) (by positivity)
  have hΦ : (fun (_ : X) (Y : R → ι → ℝ) =>
      (a * u (Y r₀ k₀) y - g₁) * (c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂)) =
      fun (_ : X) (Y : R → ι → ℝ) => (a * u (Y r₀ k₀) y + -g₁) *
        (∑ k ∈ K.erase k₀, c * u (Y r₀ k) y + -g₂) := by
    funext x Y
    rw [Finset.mul_sum]
    ring
  refine ⟨_, _, _, _, _, (by rw [hΦ]; exact hAB), ?_, ?_, ?_⟩
  · intro x Y
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) (abs_nonneg a)
  · intro r x Y
    have hz : ∑ j ∈ K.erase k₀, c * (if r = r₀ ∧ k₀ = j then w (Y r₀ j) y else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : k₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [this]
    have hF : ∑ j ∈ K.erase k₀, c * u (Y r₀ j) y + -g₂ =
        c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂ := by
      rw [← Finset.mul_sum]; ring
    simp only [hz, hF, add_zero, mul_zero, and_true]
    rw [abs_mul]
    refine mul_le_mul ?_ le_rfl (abs_nonneg _) (by positivity)
    split_ifs
    · rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left (hu.abs_partial_le (Y r₀ k₀) y) (abs_nonneg a),
        abs_nonneg g₁]
    · simp only [mul_zero, abs_zero]
      positivity
  · intro r r' x Y
    have hz1 : ∑ j ∈ K.erase k₀, c * (if r = r₀ ∧ k₀ = j then w (Y r₀ j) y else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : k₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [this]
    have hz2 : ∑ j ∈ K.erase k₀, c * (if r' = r₀ ∧ k₀ = j then w (Y r₀ j) y else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : k₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [this]
    have hz3 : ∑ j ∈ K.erase k₀, c * (if r = r₀ ∧ r' = r₀ ∧ k₀ = j then w₁ (Y r₀ j) y else 0)
        = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : k₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [this]
    have hF : ∑ j ∈ K.erase k₀, c * u (Y r₀ j) y + -g₂ =
        c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂ := by
      rw [← Finset.mul_sum]; ring
    simp only [hz1, hz2, hz3, hF, add_zero, mul_zero, and_true]
    rw [abs_mul]
    refine mul_le_mul ?_ le_rfl (abs_nonneg _) (by positivity)
    split_ifs
    · rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left (hu.abs_partial₂_le (Y r₀ k₀) y) (abs_nonneg a),
        abs_nonneg g₁]
    · simp only [mul_zero, abs_zero]
      positivity

end SpinGlasses
