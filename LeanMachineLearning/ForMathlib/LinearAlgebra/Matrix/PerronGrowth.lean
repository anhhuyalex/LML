/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Convergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The growth of the matrix elements of a positive matrix

For a matrix with positive entries, the matrix elements `x ⬝ᵥ A ^ m *ᵥ x` between positive vectors
grow like the powers of the Perron eigenvalue. So the limit of `(1/m) log (x ⬝ᵥ A ^ m *ᵥ x)`
is the logarithm of that eigenvalue: an exact free energy gives the largest eigenvalue of a
transfer matrix, without computing any eigenvector.

The convergence `A ^ m / r ^ m → v uᵀ / (u ⬝ᵥ v)` behind this is Tau Ceti's
`Matrix.IsPrimitive.tendsto_inv_pow_smul_pow`.

## Main results

* `Matrix.exists_pos_mulVec_eq_smul_tendsto_log`: the statement above.
* `Matrix.exists_eq_smul_of_map_mulVec_eq_smul`: a complex eigenvector for the Perron eigenvalue
  is a multiple of the positive eigenvector.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 1981, Chapter 1.
-/

public section

open Finset Filter
open scoped Topology

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- A linear form of a vector over an algebra commutes with a matrix over the base ring: real and
imaginary parts of a vector can be taken through a real matrix. -/
theorem mulVec_linearMap_comp {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    (M : Matrix m n K) (f : L →ₗ[K] K) (v : n → L) :
    M *ᵥ (f ∘ v) = f ∘ (M.map (algebraMap K L) *ᵥ v) := by
  funext j
  simp [mulVec, dotProduct, ← Algebra.smul_def]

/-- **The Perron eigenvector is simple over `ℂ`**: a complex eigenvector of a positive real matrix
for the Perron eigenvalue is a multiple of the positive one. This is the complex form of Tau
Ceti's `Matrix.exists_eq_smul_of_mulVec_eq_smul`. -/
theorem exists_eq_smul_of_map_mulVec_eq_smul {A : Matrix n n ℝ} {r : ℝ} {u : n → ℝ}
    {w : n → ℂ} (hA : ∀ i j, 0 < A i j) (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u)
    (hAw : A.map Complex.ofReal *ᵥ w = (r : ℂ) • w) :
    ∃ c : ℂ, w = c • (Complex.ofReal ∘ u) := by
  have key (f : ℂ →ₗ[ℝ] ℝ) : ∃ a : ℝ, f ∘ w = a • u := by
    refine exists_eq_smul_of_mulVec_eq_smul hA hu hAu ?_
    rw [mulVec_linearMap_comp, Complex.coe_algebraMap, hAw]
    funext i
    exact (congrArg f Complex.real_smul.symm).trans (map_smul f r (w i))
  obtain ⟨a, ha⟩ := key Complex.reLm
  obtain ⟨b, hb⟩ := key Complex.imLm
  refine ⟨⟨a, b⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
  · simpa [Complex.mul_re] using congrFun ha i
  · simpa [Complex.mul_im] using congrFun hb i

/-- **The Perron eigenvalue from the growth of a matrix element.** A matrix with positive entries
has a positive eigenvalue `r` with a positive eigenvector such that
`log (x ⬝ᵥ A ^ m *ᵥ x) / (m + 1) → log r` for every positive vector `x`. -/
theorem exists_pos_mulVec_eq_smul_tendsto_log [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = r • u ∧
      ∀ x : n → ℝ, (∀ i, 0 < x i) →
        Tendsto (fun m : ℕ ↦ Real.log (x ⬝ᵥ (A ^ m *ᵥ x)) / (m + 1)) atTop (𝓝 (Real.log r)) := by
  obtain ⟨r, hr, u, hu, hAu⟩ := exists_mulVec_eq_smul_of_pos hA
  refine ⟨r, hr, u, hu, hAu, fun x hx ↦ ?_⟩
  -- A positive left eigenvector has the same eigenvalue.
  obtain ⟨s, -, w, hw, hAw⟩ := exists_mulVec_eq_smul_of_pos (A := Aᵀ) fun i j ↦ hA j i
  rw [mulVec_transpose] at hAw
  have hpos {a b : n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : 0 < a ⬝ᵥ b :=
    sum_pos (fun i _ ↦ mul_pos (ha i) (hb i)) univ_nonempty
  obtain rfl : s = r := by
    refine mul_right_cancel₀ (hpos hw hu).ne' ?_
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, ← hAw, ← dotProduct_mulVec, hAu,
      dotProduct_smul]
  have hprim : A.IsPrimitive := ⟨fun i j ↦ (hA i j).le, 1, one_pos, by simpa using hA⟩
  set L : ℝ := x ⬝ᵥ (((w ⬝ᵥ u)⁻¹ • vecMulVec u w) *ᵥ x) with hL
  have hL0 : 0 < L := by
    have : L = (w ⬝ᵥ u)⁻¹ * ((w ⬝ᵥ x) * (x ⬝ᵥ u)) := by
      rw [hL, smul_mulVec, dotProduct_smul, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
    rw [this]
    exact mul_pos (inv_pos.2 (hpos hw hu)) (mul_pos (hpos hw hx) (hpos hx hu))
  set g : ℕ → ℝ := fun m ↦ x ⬝ᵥ (((s ^ m)⁻¹ • A ^ m) *ᵥ x) with hg
  have hlim : Tendsto g atTop (𝓝 L) :=
    ((Continuous.dotProduct continuous_const
      (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp
      (hprim.tendsto_inv_pow_smul_pow hu hAu hw hAw)
  have hsplit : ∀ᶠ m in atTop, Real.log (g m) / (m + 1) + (1 - 1 / ((m : ℝ) + 1)) * Real.log s =
      Real.log (x ⬝ᵥ (A ^ m *ᵥ x)) / (m + 1) := by
    filter_upwards [hlim.eventually_const_lt hL0] with m hm
    have h : x ⬝ᵥ (A ^ m *ᵥ x) = s ^ m * g m := by
      simp only [hg, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (pow_pos hr m).ne']
    have : (m : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [h, Real.log_mul (pow_pos hr m).ne' hm.ne', Real.log_pow]
    field_simp
    ring
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Tendsto (fun m : ℕ ↦ Real.log (g m) / (m + 1)) atTop (𝓝 0) := by
    have := (hlim.log hL0.ne').mul h1
    rw [mul_zero] at this
    simpa only [mul_one_div] using this
  have h3 := h2.add ((h1.const_sub 1).mul_const (Real.log s))
  rw [sub_zero, one_mul, zero_add] at h3
  exact h3.congr' hsplit

end Matrix
