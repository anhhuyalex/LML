/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spin configurations and the overlap

Spin configurations of the Sherrington-Kirkpatrick model [Panchenko, 2013, §1.1] are the points of
the hypercube `Σ_ι = {-1, +1}^ι`.  This file fixes the conventions used throughout `SpinGlasses`
and proves the elementary properties of the central order parameter, the *overlap*
`R(σ¹, σ²) = |ι|⁻¹ ∑ᵢ σ¹ᵢ σ²ᵢ = (Fintype.card ι : ℝ)⁻¹ * (σ¹ ⬝ᵥ σ²)` ([Panchenko, 2013, Eq. (1.2)]).

* a configuration is a function `σ : ι → ℤˣ` (the units `ℤˣ = {1, -1}`), read as the real vector
  `fun i => (σ i : ℝ)` when sums are formed; the statements below hold for arbitrary real vectors
  `σ : ι → ℝ`, with `∀ i, σ i ^ 2 = 1` (or `|σ i| ≤ 1`) assumed only where it is needed;
* the overlap is the explicit expression `(Fintype.card ι : ℝ)⁻¹ * (σ¹ ⬝ᵥ σ²)`; it is not named,
  since it is a one-line expression in `⬝ᵥ`, and so it is stated for arbitrary real vectors and
  serves the hypercube, its convex hull and the sphere alike;
* its symmetry is `dotProduct_comm`, and its invariance under orthogonal transformations is
  `Matrix.mulVec_dotProduct_mulVec_of_transpose_mul_self` (`ForMathlib/.../MulTranspose.lean`);
* the uniform probability measure on the hypercube is Tau Ceti's
  `TauCeti.Probability.empiricalFiniteMeasure id`, the empirical measure of the family of all
  configurations;
* the index type `ι` is an arbitrary finite type, with `N = Fintype.card ι`.

## Main declarations

* `SpinGlasses.card_inv_mul_dotProduct_self_eq_one`: the self-overlap is `1` on the hypercube.
* `SpinGlasses.abs_inv_mul_dotProduct_le_one`, `SpinGlasses.abs_card_inv_mul_dotProduct_le_one`:
  the overlap (normalized by any `c ≥ N`, or by `N`) is at most `1` in absolute value when the
  coordinates lie in `[-1, 1]`.
* `SpinGlasses.abs_inv_mul_units_dotProduct_le_one`,
  `SpinGlasses.abs_inv_mul_units_dotProduct_sub_le_two`,
  `SpinGlasses.inv_mul_units_dotProduct_self`: the bounds `|R| ≤ 1` and `|R - q| ≤ 2` and the
  identity `R(σ, σ) = 1` for Ising configurations.
* `SpinGlasses.card_spin_configurations`: the hypercube has `2 ^ N` points.
* `SpinGlasses.log_card_spin_configurations`: its entropy is `N * log 2`, and
  `SpinGlasses.card_inv_mul_log_card_spin_configurations` gives `log 2` per spin.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.1.
* [D. Sherrington, S. Kirkpatrick, *Solvable model of a spin-glass*, Phys. Rev. Lett. 35, 1975].
-/

@[expose] public section

open Matrix

namespace SpinGlasses

variable {ι : Type*} [Fintype ι]

/-- **The self-overlap of a configuration of the hypercube is `1`:**
`N⁻¹ (σ ⬝ σ) = 1` whenever `σᵢ² = 1` for all `i`. -/
theorem card_inv_mul_dotProduct_self_eq_one [Nonempty ι] (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) :
    (Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ σ) = 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [dotProduct, ← sq, hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN

/-- **A normalized dot product of vectors in the unit cube is at most one:** if all coordinates
lie in `[-1, 1]` and `c ≥ N`, then `|c⁻¹ (σ ⬝ τ)| ≤ 1`. Each term `|σᵢ τᵢ|` is at most `1`, so no
Cauchy-Schwarz is needed; `ι` may be empty. -/
theorem abs_inv_mul_dotProduct_le_one {c : ℝ} (hc : (Fintype.card ι : ℝ) ≤ c) (σ τ : ι → ℝ)
    (hσ : ∀ i, |σ i| ≤ 1) (hτ : ∀ i, |τ i| ≤ 1) : |c⁻¹ * (σ ⬝ᵥ τ)| ≤ 1 := by
  have hsum : |σ ⬝ᵥ τ| ≤ Fintype.card ι :=
    calc |σ ⬝ᵥ τ| ≤ ∑ i, |σ i * τ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (abs_mul_le_mul_of_abs_le (hσ i) (hτ i)).trans_eq (one_mul 1)
      _ = Fintype.card ι := by simp
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h0 | h0
  · have : σ ⬝ᵥ τ = 0 := abs_nonpos_iff.1 (hsum.trans h0.symm.le)
    simp [this]
  · have hc0 : 0 < c := h0.trans_le hc
    rw [abs_mul, abs_inv, abs_of_pos hc0]
    exact (inv_mul_le_iff₀ hc0).2 (by simpa using hsum.trans hc)

/-- **The overlap is at most one:** if all coordinates lie in `[-1, 1]` then
`|N⁻¹ (σ ⬝ τ)| ≤ 1`; the case `c = N` of `abs_inv_mul_dotProduct_le_one`. -/
theorem abs_card_inv_mul_dotProduct_le_one (σ τ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 1)
    (hτ : ∀ i, |τ i| ≤ 1) : |(Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)| ≤ 1 :=
  abs_inv_mul_dotProduct_le_one le_rfl σ τ hσ hτ

/-- **Cauchy–Schwarz for the normalized dot product:** `|c⁻¹ (σ ⬝ τ)| ≤ 1` when `‖σ‖² ≤ c` and
`‖τ‖² ≤ c`. This covers the sphere of radius `√c` as well as the cube. -/
theorem abs_inv_mul_dotProduct_le_one_of_dotProduct_self_le {c : ℝ} (σ τ : ι → ℝ)
    (hσ : σ ⬝ᵥ σ ≤ c) (hτ : τ ⬝ᵥ τ ≤ c) : |c⁻¹ * (σ ⬝ᵥ τ)| ≤ 1 := by
  have hσ0 : 0 ≤ σ ⬝ᵥ σ := Finset.sum_nonneg fun i _ => mul_self_nonneg (σ i)
  have hτ0 : 0 ≤ τ ⬝ᵥ τ := Finset.sum_nonneg fun i _ => mul_self_nonneg (τ i)
  have hc : 0 ≤ c := hσ0.trans hσ
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ σ τ
  have h2 : |σ ⬝ᵥ τ| ≤ c := abs_le_of_sq_le_sq (by
    calc (σ ⬝ᵥ τ) ^ 2 ≤ (σ ⬝ᵥ σ) * (τ ⬝ᵥ τ) := by simpa [dotProduct, sq] using h
      _ ≤ c * c := mul_le_mul hσ hτ hτ0 hc
      _ = c ^ 2 := (sq c).symm) hc
  rw [abs_mul, abs_inv, abs_of_nonneg hc, inv_mul_eq_div]
  exact div_le_one_of_le₀ h2 hc

/-- A normalized dot product of vectors in the unit cube differs from any `q ∈ [-1, 1]` by at most
two. -/
theorem abs_inv_mul_dotProduct_sub_le_two {c q : ℝ} (hc : (Fintype.card ι : ℝ) ≤ c) (hq : |q| ≤ 1)
    (σ τ : ι → ℝ) (hσ : ∀ i, |σ i| ≤ 1) (hτ : ∀ i, |τ i| ≤ 1) : |c⁻¹ * (σ ⬝ᵥ τ) - q| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_inv_mul_dotProduct_le_one hc σ τ hσ hτ) hq).trans_eq
    one_add_one_eq_two)

/-- **The overlap of two Ising configurations is at most one:** for any `c ≥ |ι|`,
`|c⁻¹ (σ ⬝ τ)| ≤ 1`. Covers both full overlaps (`c = N + 1` on `Fin (N + 1)`) and truncated cavity
overlaps (`c = N + 1` on `Fin N`). -/
theorem abs_inv_mul_units_dotProduct_le_one {c : ℝ} (hc : (Fintype.card ι : ℝ) ≤ c)
    (σ τ : ι → ℤˣ) :
    |c⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))| ≤ 1 :=
  abs_inv_mul_dotProduct_le_one hc _ _ (fun _ => Int.abs_units_cast_le_one _)
    (fun _ => Int.abs_units_cast_le_one _)

/-- The overlap of two configurations of `N` spins is in `[-1, 1]`. -/
theorem overlap_mem_Icc {N : ℕ} (σ τ : Fin N → ℤˣ) :
    (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)

/-- **The overlap of two Ising configurations differs from any `q ∈ [-1, 1]` by at most two.** -/
theorem abs_inv_mul_units_dotProduct_sub_le_two {c q : ℝ} (hc : (Fintype.card ι : ℝ) ≤ c)
    (hq : |q| ≤ 1) (σ τ : ι → ℤˣ) :
    |c⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) - q| ≤ 2 :=
  abs_inv_mul_dotProduct_sub_le_two hc hq _ _ (fun _ => Int.abs_units_cast_le_one _)
    (fun _ => Int.abs_units_cast_le_one _)

/-- The magnetization `|ι|⁻¹ ∑ σ i` lies in `[-1, 1]`; for an empty index type it is `0`. -/
theorem sum_spins_div_card_mem_Icc (σ : ι → ℤˣ) :
    (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [abs_div, Nat.abs_cast]
  exact div_le_one_of_le₀ (Int.abs_sum_units_cast_le σ) (Nat.cast_nonneg _)

/-- The magnetization `N⁻¹ ∑ σ i` of `N` Ising spins has absolute value at most one. -/
theorem abs_sum_units_div_le_one {N : ℕ} (σ : Fin N → ℤˣ) :
    |(∑ i, ((σ i : ℤ) : ℝ)) / N| ≤ 1 := by
  simpa using abs_le.2 (by simpa using sum_spins_div_card_mem_Icc σ)

/-- The normalized overlap of two `(N + 1)`-spin configurations differs from any `q ∈ [0, 1]` by at
most two. -/
theorem abs_spin_overlap_sub_le_two {N : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (x y : Fin (N + 1) → ℤˣ) :
    |((N : ℝ) + 1)⁻¹ * ∑ i, ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q| ≤ 2 :=
  abs_inv_mul_units_dotProduct_sub_le_two (by simp) (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) x y

/-- A spin configuration has self-overlap `1`: `σ ⬝ σ` is the number of sites. -/
theorem dotProduct_units_cast_self {ι : Type*} [Fintype ι] (σ : ι → ℤˣ) :
    (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((σ i : ℤ) : ℝ)) = Fintype.card ι := by
  simp [dotProduct, ← sq]

/-- **The scalar product of two spin configurations counts the disagreements:**
`σ ⬝ τ = |ι| - 2 #{i | σ i ≠ τ i}`. -/
theorem units_dotProduct_eq_card_sub_two_mul {ι : Type*} [Fintype ι] (σ τ : ι → ℤˣ) :
    (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((τ i : ℤ) : ℝ)) =
      Fintype.card ι - 2 * (Finset.univ.filter fun i => σ i ≠ τ i).card := by
  have h (i : ι) : ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) = 1 - 2 * if σ i ≠ τ i then 1 else 0 := by
    rcases Int.units_eq_one_or (σ i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (τ i) with h2 | h2 <;> simp [h1, h2] <;> norm_num
  simp only [dotProduct, h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- **The overlap of an Ising configuration with itself is `1`**, with the normalization
`c = |ι|`. -/
theorem inv_mul_units_dotProduct_self {c : ℝ} (hc : (Fintype.card ι : ℝ) = c) (hc0 : c ≠ 0)
    (σ : ι → ℤˣ) :
    c⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = 1 := by
  rw [dotProduct_units_cast_self, hc, inv_mul_cancel₀ hc0]

/-- The hypercube `ι → ℤˣ` of spin configurations has `2 ^ N` points. -/
theorem card_spin_configurations [DecidableEq ι] :
    Fintype.card (ι → ℤˣ) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_units_int]

/-- The entropy of the hypercube: `log |{-1, 1}^ι| = |ι| log 2`. -/
lemma log_card_spin_configurations [DecidableEq ι] :
    Real.log (Fintype.card (ι → ℤˣ)) = Fintype.card ι * Real.log 2 := by
  rw [card_spin_configurations, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- The entropy per spin of counting measure on `{-1, 1}^ι` is `log 2` for any nonempty finite
index type `ι`. -/
theorem card_inv_mul_log_card_spin_configurations [DecidableEq ι] [Nonempty ι] :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card (ι → ℤˣ)) = Real.log 2 := by
  rw [log_card_spin_configurations, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-- The entropy per spin of counting measure is `log 2` for a positive number of spins; the case
`ι = Fin N` of `card_inv_mul_log_card_spin_configurations`. -/
theorem inv_mul_log_card_spin_configurations {N : ℕ} (hN : 0 < N) :
    (N : ℝ)⁻¹ * Real.log (Fintype.card (Fin N → ℤˣ)) = Real.log 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  simpa using card_inv_mul_log_card_spin_configurations (ι := Fin N)

end SpinGlasses
