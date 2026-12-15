/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.GuerraInterpolation

/-!
# Guerra's interpolation at fixed magnetization

Krzakala--Zdeborová, Sections 2.3.1 and 2.3.2 restrict the sums to configurations with
`S̄ = N⁻¹ ∑ᵢ σᵢ = m`. For the constrained partition function
`Z_t^m (β, h) = ∑_{σ : S̄ = m} exp (β ∑ᵢ σᵢ (hᵢ + m (1 - t)) + β t N / 2 · S̄ ^ 2)`,
the interaction term is a constant on the constraint set, and the interpolation is explicit:

* `SpinGlasses.rfimConstrainedPartition_eq`:
  `Z_t^m = exp (β N m² (1 - t / 2)) ∑_{σ : S̄ = m} exp (β ∑ᵢ σᵢ hᵢ)`;
* `SpinGlasses.hasDerivAt_inv_mul_log_rfimConstrainedPartition`: `∂ₜ N⁻¹ log Z_t^m = -β m² / 2`, the
  displayed computation of Section 2.3.2 with the Gibbs average of `(m - S̄) ^ 2` equal to `0`
  (the notes: "the last equality to 0 arises because we have restricted the magnetization");
* `SpinGlasses.inv_mul_log_rfimConstrainedPartition_le`: the Chernoff bound
  (the weak duality of the Gärtner--Ellis step of Section 2.3.1) for every `y`,
  `N⁻¹ log Z_1^m ≤ N⁻¹ ∑ᵢ log 2 cosh (β hᵢ + y) - y m + β m² / 2`, the empirical action
  `G_N (m, y)`.
-/

@[expose] public section

open Filter Topology Finset

namespace SpinGlasses

open scoped Classical in
/-- **The constrained interpolating partition function** (Krzakala--Zdeborová, Section 2.3.2):
the sum defining `rfimInterpolatedPartition` restricted to `∑ᵢ σᵢ = N m`. -/
noncomputable def rfimConstrainedPartition (β m t : ℝ) {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
    Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) +
      β * t / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)

variable {N : ℕ} {β m : ℝ} {h : Fin N → ℝ}

open scoped Classical in
/-- **The constrained interpolation is explicit** (Krzakala--Zdeborová, Section 2.3.2): on the
constraint set `∑ᵢ σᵢ = N m` the Gibbs weight is
`exp (β N m² (1 - t / 2)) · exp (β ∑ᵢ σᵢ hᵢ)`. -/
theorem rfimConstrainedPartition_eq (hN : N ≠ 0) (t : ℝ) :
    rfimConstrainedPartition β m t h = Real.exp (β * N * m ^ 2 * (1 - t / 2)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
        Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [rfimConstrainedPartition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hS : ∑ i, ((σ i : ℤ) : ℝ) = N * m := (Finset.mem_filter.1 hσ).2
  have hlin : ∑ i, ((σ i : ℤ) : ℝ) * (h i + m * (1 - t)) =
      ∑ i, ((σ i : ℤ) : ℝ) * h i + m * (1 - t) * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Real.exp_add, hlin, hS]
  congr 1
  field_simp
  ring

open scoped Classical in
theorem rfimConstrainedPartition_pos (hN : N ≠ 0) (hne : ∃ σ : Fin N → ℤˣ,
    ∑ i, ((σ i : ℤ) : ℝ) = N * m) (t : ℝ) : 0 < rfimConstrainedPartition β m t h := by
  obtain ⟨σ, hσ⟩ := hne
  rw [rfimConstrainedPartition_eq hN]
  exact mul_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩)

/-- **The `t`-derivative at fixed magnetization** (Krzakala--Zdeborová, Section 2.3.2): the Gibbs
average of `(m - S̄) ^ 2` vanishes on the constraint set, so `∂ₜ N⁻¹ log Z_t^m = -β m² / 2`. -/
theorem hasDerivAt_inv_mul_log_rfimConstrainedPartition (hN : N ≠ 0)
    (hne : ∃ σ : Fin N → ℤˣ, ∑ i, ((σ i : ℤ) : ℝ) = N * m) (t : ℝ) :
    HasDerivAt (fun t => (N : ℝ)⁻¹ * Real.log (rfimConstrainedPartition β m t h))
      (-(β * m ^ 2 / 2)) t := by
  classical
  obtain ⟨σ, hσ⟩ := hne
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set W : ℝ := ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
    Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i) with hW
  have hWpos : 0 < W := Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩
  have hfun : (fun t => (N : ℝ)⁻¹ * Real.log (rfimConstrainedPartition β m t h)) =
      fun t => β * m ^ 2 * (1 - t / 2) + (N : ℝ)⁻¹ * Real.log W := by
    funext t
    rw [rfimConstrainedPartition_eq hN, Real.log_mul (Real.exp_pos _).ne' hWpos.ne',
      Real.log_exp]
    field_simp
  rw [hfun]
  have := (((hasDerivAt_id t).div_const 2).const_sub 1).const_mul (β * m ^ 2) |>.add_const
    ((N : ℝ)⁻¹ * Real.log W)
  convert this using 1
  simp
  ring

open scoped Classical in
/-- **Weak duality at fixed magnetization** (the Chernoff half of the Gärtner--Ellis step of
Krzakala--Zdeborová, Section 2.3.1): for every `y`, the constrained free entropy of the random
field Ising model is at most the empirical action,
`N⁻¹ log Z_1^m ≤ N⁻¹ ∑ᵢ log (2 cosh (β hᵢ + y)) - y m + β m² / 2`.
Averaged over the fields the right-hand side is `G (m, y)` of Section 2.2.3. -/
theorem inv_mul_log_rfimConstrainedPartition_le (hN : N ≠ 0)
    (hne : ∃ σ : Fin N → ℤˣ, ∑ i, ((σ i : ℤ) : ℝ) = N * m) (y : ℝ) :
    (N : ℝ)⁻¹ * Real.log (rfimConstrainedPartition β m 1 h) ≤
      (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * h i + y)) - y * m + β * m ^ 2 / 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hpos := rfimConstrainedPartition_pos hN hne (β := β) (h := h) 1
  -- the Chernoff bound `1_{S = N m} ≤ exp (y (S - N m))` on the decoupled sum
  have hW : ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
      Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i) ≤
        Real.exp (-(y * N * m)) * ∏ i, 2 * Real.cosh (β * h i + y) := by
    calc ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
          Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i)
        = ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ) = N * m),
            Real.exp (-(y * N * m)) * Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * h i + y)) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hS : ∑ i, ((σ i : ℤ) : ℝ) = N * m := (Finset.mem_filter.1 hσ).2
          rw [← Real.exp_add]
          refine congrArg Real.exp ?_
          have : ∑ i, ((σ i : ℤ) : ℝ) * (β * h i + y) =
              β * ∑ i, ((σ i : ℤ) : ℝ) * h i + y * ∑ i, ((σ i : ℤ) : ℝ) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hS]
          ring
      _ ≤ ∑ σ : Fin N → ℤˣ, Real.exp (-(y * N * m)) *
            Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * h i + y)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = _ := by
          rw [← Finset.mul_sum, sum_exp_sum_units_mul_eq_prod (fun i => β * h i + y)]
  have h1 : rfimConstrainedPartition β m 1 h ≤ Real.exp (β * N * m ^ 2 / 2 - y * N * m) *
      ∏ i, 2 * Real.cosh (β * h i + y) := by
    rw [rfimConstrainedPartition_eq hN, show β * N * m ^ 2 * (1 - 1 / 2) =
      β * N * m ^ 2 / 2 by ring, sub_eq_add_neg, Real.exp_add]
    calc _ ≤ Real.exp (β * N * m ^ 2 / 2) * (Real.exp (-(y * N * m)) *
            ∏ i, 2 * Real.cosh (β * h i + y)) :=
          mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
      _ = _ := by ring
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos fun i _ =>
    mul_pos two_pos (Real.cosh_pos _)).ne', Real.log_exp,
    Real.log_prod fun i _ => (mul_pos two_pos (Real.cosh_pos _)).ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hN'.le)
  have h4 : (N : ℝ)⁻¹ * (β * N * m ^ 2 / 2 - y * N * m + ∑ i,
      Real.log (2 * Real.cosh (β * h i + y))) = β * m ^ 2 / 2 - y * m + (N : ℝ)⁻¹ * ∑ i,
        Real.log (2 * Real.cosh (β * h i + y)) := by
    field_simp
  linarith

end SpinGlasses
