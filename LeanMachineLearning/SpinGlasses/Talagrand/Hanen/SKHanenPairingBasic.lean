/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenRectangular
public import LeanMachineLearning.Optimization.Renormalization.PairingCardinality
public import LeanMachineLearning.Optimization.Renormalization.PairingWick

/-!
# Truncated rectangular overlaps

The rectangular kernel is the block weight in the generic finite-partition Wick sum.
Analytic derivative arguments are kept in `SKHanenPairing.lean`.
-/

@[expose] public section

open Finset
open scoped BigOperators Real Matrix
namespace SpinGlasses

/-- Truncated rectangular difference $U_J^-$ for two replica pairs.
This kernel is used in the pairing derivative and its orientation sums; naming the kernel
keeps those statements readable without introducing a second pairing representation. -/
noncomputable def skCavityRectTrunc (N n m : ℕ) (q : ℝ)
    (pairMap : Fin (2 * m) → Fin n × Fin n) (u v : Fin (2 * m))
    (ρ : Fin n → Fin N → ℤˣ) : ℝ :=
  let x1 := (pairMap u).1
  let x2 := (pairMap u).2
  let y1 := (pairMap v).1
  let y2 := (pairMap v).2
  ((N + 1 : ℝ)⁻¹ * ((fun i => (ρ x1 i : ℝ)) ⬝ᵥ (fun i => (ρ y1 i : ℝ))) - q) -
  ((N + 1 : ℝ)⁻¹ * ((fun i => (ρ x2 i : ℝ)) ⬝ᵥ (fun i => (ρ y1 i : ℝ))) - q) -
  ((N + 1 : ℝ)⁻¹ * ((fun i => (ρ x1 i : ℝ)) ⬝ᵥ (fun i => (ρ y2 i : ℝ))) - q) +
  ((N + 1 : ℝ)⁻¹ * ((fun i => (ρ x2 i : ℝ)) ⬝ᵥ (fun i => (ρ y2 i : ℝ))) - q)

/-- $U_{\{u, v\}}^-$ is a signed sum of four overlap fluctuations, one for each choice of an
endpoint of the pair `u` and of the pair `v`. Here `true` selects the second endpoint and carries
the sign `-1`. -/
theorem skCavityRectTrunc_eq_sum_bool (N n m : ℕ) (q : ℝ)
    (pairMap : Fin (2 * m) → Fin n × Fin n) (u v : Fin (2 * m))
    (ρ : Fin n → Fin N → ℤˣ) :
    skCavityRectTrunc N n m q pairMap u v ρ =
      ∑ e : Bool × Bool, ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
        ((N + 1 : ℝ)⁻¹ *
          ((fun i : Fin N => (ρ (if e.1 then (pairMap u).2 else (pairMap u).1) i : ℝ)) ⬝ᵥ
            fun i : Fin N => (ρ (if e.2 then (pairMap v).2 else (pairMap v).1) i : ℝ)) - q) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    skCavityRectTrunc]
  ring

/-- The full rectangle of overlaps as the same signed sum of four overlap fluctuations. -/
theorem skRectOverlap_eq_sum_bool {N n : ℕ} (q : ℝ) (σ : Fin n → Fin (N + 1) → ℤˣ)
    (x y : Fin n × Fin n) :
    skRectOverlap% N σ x.1 x.2 y.1 y.2 =
      ∑ e : Bool × Bool, ((if e.1 then (-1 : ℝ) else 1) * (if e.2 then (-1 : ℝ) else 1)) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (if e.1 then x.2 else x.1) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (if e.2 then y.2 else y.1) i : ℝ)) - q) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    dotProduct]
  ring

/-- Two pairs `x`, `y` without a common endpoint: each endpoint of `x` differs from each endpoint of
`y`. The four cases are the four terms of a rectangle. -/
theorem ite_endpoint_ne {κ : Type*} {x y : κ × κ}
    (h : x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) (e : Bool × Bool) :
    (if e.1 then x.2 else x.1) ≠ if e.2 then y.2 else y.1 := by
  obtain ⟨_ | _, _ | _⟩ := e
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The full rectangle of overlaps of two pairs of replicas is symmetric in the two pairs. -/
theorem rect_overlap_comm {N n : ℕ} (σ : Fin n → Fin N → ℤˣ) (c : ℝ) (a b : Fin n × Fin n) :
    c * (∑ i, (σ a.1 i : ℝ) * (σ b.1 i : ℝ)) - c * (∑ i, (σ a.2 i : ℝ) * (σ b.1 i : ℝ)) -
        c * (∑ i, (σ a.1 i : ℝ) * (σ b.2 i : ℝ)) + c * (∑ i, (σ a.2 i : ℝ) * (σ b.2 i : ℝ)) =
      c * (∑ i, (σ b.1 i : ℝ) * (σ a.1 i : ℝ)) - c * (∑ i, (σ b.2 i : ℝ) * (σ a.1 i : ℝ)) -
        c * (∑ i, (σ b.1 i : ℝ) * (σ a.2 i : ℝ)) + c * (∑ i, (σ b.2 i : ℝ) * (σ a.2 i : ℝ)) := by
  have h (s t : Fin n) : ∑ i, (σ s i : ℝ) * (σ t i : ℝ) = ∑ i, (σ t i : ℝ) * (σ s i : ℝ) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h a.1 b.1, h a.2 b.1, h a.1 b.2, h a.2 b.2]
  ring

/-- Symmetry of $U_{\{u, v\}}^-$ under swapping $u$ and $v$. -/
theorem skCavityRectTrunc_comm (N n m : ℕ) (q : ℝ)
    (pairMap : Fin (2 * m) → Fin n × Fin n) (u v : Fin (2 * m))
    (ρ : Fin n → Fin N → ℤˣ) :
    skCavityRectTrunc N n m q pairMap u v ρ = skCavityRectTrunc N n m q pairMap v u ρ := by
  dsimp only [skCavityRectTrunc]
  have hdot (a b : Fin n) :
      ((fun i => (ρ a i : ℝ)) ⬝ᵥ (fun i => (ρ b i : ℝ))) =
      ((fun i => (ρ b i : ℝ)) ⬝ᵥ (fun i => (ρ a i : ℝ))) := dotProduct_comm _ _
  rw [hdot (pairMap u).1 (pairMap v).1, hdot (pairMap u).2 (pairMap v).1,
      hdot (pairMap u).1 (pairMap v).2, hdot (pairMap u).2 (pairMap v).2]
  ring

end SpinGlasses
