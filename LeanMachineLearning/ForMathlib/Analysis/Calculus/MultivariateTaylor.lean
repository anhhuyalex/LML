/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor's theorem along a line and in coordinates

## Main results

* `iteratedDeriv_comp_add_smul` : the derivatives of `t ↦ f (v + t • y)`.
* `ContDiff.exists_sub_sum_iteratedFDeriv_eq` : Taylor's theorem with the Lagrange remainder for a
  real function on a normed space, at a point `v + t • y` with `0 < t ≤ 1`.
* `ContinuousMultilinearMap.apply_const_eq_sum_pi_single` : the value of a multilinear map on
  `ℝ ^ d` at `(y, …, y)` in terms of the values at the basis vectors.
* `ContDiff.abs_sum_iteratedFDeriv_sub_le` : the error of the Taylor polynomial of degree `r - 1` on
  `ℝ ^ d`, for a bound of the partial derivatives of order `r`.

The integral form of the remainder, for functions with values in a Banach space, is
`map_add_eq_sum_add_integral_iteratedFDeriv` in `Mathlib.Analysis.Calculus.TaylorIntegral`.
-/

public section

open Finset Set
open scoped Nat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The `n`-th derivative of `f` along the line `t ↦ v + t • y`. -/
theorem iteratedDeriv_comp_add_smul {f : E → F} {n : ℕ} (hf : ContDiff ℝ n f) (v y : E) (t : ℝ) :
    iteratedDeriv n (fun t : ℝ => f (v + t • y)) t =
      iteratedFDeriv ℝ n f (v + t • y) fun _ => y := by
  have h : (fun t : ℝ => f (v + t • y)) =
      (fun x => f (v + x)) ∘ ContinuousLinearMap.toSpanSingleton ℝ y := by
    ext t
    simp
  have h' : ContDiff ℝ n fun x => f (v + x) := hf.comp (by fun_prop)
  rw [iteratedDeriv_eq_iteratedFDeriv, h,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ h' _ le_rfl, iteratedFDeriv_comp_add_left]
  simp

/-- **Taylor's theorem** with the Lagrange form of the remainder, for a real function on a normed
space. The derivative of order `r` is taken at a point `v + t • y` with `0 < t ≤ 1`.
The value `t = 1` is needed for `r = 0`, where the identity is `f (v + y) = f (v + t • y)`: for
`f x = x` on `ℝ`, `v = 0` and `y = 1` it says `1 = t`. -/
theorem ContDiff.exists_sub_sum_iteratedFDeriv_eq {f : E → ℝ} {r : ℕ} (hf : ContDiff ℝ r f)
    (v y : E) : ∃ t ∈ Ioc (0 : ℝ) 1,
    f (v + y) - ∑ n ∈ range r, (n ! : ℝ)⁻¹ * iteratedFDeriv ℝ n f v (fun _ => y) =
      (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r f (v + t • y) fun _ => y := by
  obtain _ | r := r
  · exact ⟨1, by norm_num, by simp⟩
  have hφ : ContDiff ℝ (r + 1 : ℕ) fun t : ℝ => f (v + t • y) := by fun_prop
  obtain ⟨t, ht01, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := (0 : ℝ)) (x := 1)
    (n := r) zero_ne_one (by exact_mod_cast hφ.contDiffOn)
  refine ⟨t, Ioo_subset_Ioc_self (by simpa using ht01), ?_⟩
  rw [taylor_within_apply, iteratedDeriv_comp_add_smul hf] at ht
  have e : ∀ n ∈ range (r + 1), ((n ! : ℝ)⁻¹ * (1 - 0) ^ n) •
      iteratedDerivWithin n (fun t : ℝ => f (v + t • y)) (uIcc 0 1) 0 =
        (n ! : ℝ)⁻¹ * iteratedFDeriv ℝ n f v fun _ => y := fun n hn => by
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ (r + 1 : ℕ) := by
      exact_mod_cast (Finset.mem_range.1 hn).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hφ.of_le hn).contDiffAt left_mem_uIcc, iteratedDeriv_comp_add_smul (hf.of_le hn)]
    simp
  rw [Finset.sum_congr rfl e] at ht
  simp only [one_smul, sub_zero, one_pow, mul_one] at ht
  rw [ht, div_eq_inv_mul]

/-- The value of a multilinear map on `ℝ ^ ι` at `(y, …, y)`, in terms of the values at the vectors
of the standard basis. -/
theorem ContinuousMultilinearMap.apply_const_eq_sum_pi_single {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) F)
    (y : ι → ℝ) :
    A (fun _ => y) = ∑ j : Fin n → ι, (∏ i, y (j i)) • A fun i => Pi.single (j i) 1 := by
  have hy : y = ∑ i, y i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun j _ => A.map_smul_univ _ _

/-- **The error of the Taylor polynomial of degree `r - 1`** on `ℝ ^ ι`. If the partial derivatives
of order `r` are bounded by `M` and `|y i| ≤ δ` for all `i`, the error at `v + y` is at most
`M (d δ) ^ r / r!`, where `d` is the number of coordinates. -/
theorem ContDiff.abs_sum_iteratedFDeriv_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {r : ℕ} (hf : ContDiff ℝ r f) {M δ : ℝ}
    (hM : ∀ (j : Fin r → ι) x, |iteratedFDeriv ℝ r f x fun i => Pi.single (j i) 1| ≤ M)
    (v : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ δ) :
    |∑ n ∈ range r, (n ! : ℝ)⁻¹ * iteratedFDeriv ℝ n f v (fun _ => y) - f (v + y)| ≤
      M * (Fintype.card ι * δ) ^ r / r ! := by
  obtain ⟨t, -, ht⟩ := hf.exists_sub_sum_iteratedFDeriv_eq v y
  have hfac (a : ℝ) : |(r ! : ℝ)⁻¹ * a| = |a| / r ! := by
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  rw [abs_sub_comm, ht, ContinuousMultilinearMap.apply_const_eq_sum_pi_single, hfac]
  gcongr
  calc _ ≤ ∑ j : Fin r → ι, |(∏ i, y (j i)) • iteratedFDeriv ℝ r f (v + t • y) fun i =>
        Pi.single (j i) 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin r → ι, δ ^ r * M := Finset.sum_le_sum fun j _ => by
        rw [smul_eq_mul, abs_mul, Finset.abs_prod]
        refine mul_le_mul ?_ (hM j _) (abs_nonneg _) ?_
        · simpa using Finset.prod_le_prod₀ (s := univ) (f := fun i => |y (j i)|) (g := fun _ => δ)
            (fun _ _ => abs_nonneg _) fun i _ => hy (j i)
        · obtain _ | r := r
          · simp
          · exact pow_nonneg ((abs_nonneg _).trans (hy (j 0))) _
    _ = M * (Fintype.card ι * δ) ^ r := by simp [mul_pow]; ring

end
