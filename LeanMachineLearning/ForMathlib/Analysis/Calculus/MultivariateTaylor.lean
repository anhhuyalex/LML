/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Taylor's theorem along a line and in coordinates

## Main results

* `ContDiff.exists_sub_sum_iteratedFDeriv_eq` : Taylor's theorem with the Lagrange remainder for a
  real function on a normed space, at a point `v + t • y` with `0 < t ≤ 1`.
* `ContDiff.norm_sub_sum_iteratedFDeriv_le` : the error of the Taylor polynomial of degree `r - 1`
  for functions between normed spaces, for a bound of the derivative of order `r` on the segment.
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
  rw [taylor_within_apply, hf.contDiffAt.iteratedDeriv_comp_add_smul] at ht
  have e : ∀ n ∈ range (r + 1), ((n ! : ℝ)⁻¹ * (1 - 0) ^ n) •
      iteratedDerivWithin n (fun t : ℝ => f (v + t • y)) (uIcc 0 1) 0 =
        (n ! : ℝ)⁻¹ * iteratedFDeriv ℝ n f v fun _ => y := fun n hn => by
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ (r + 1 : ℕ) := by
      exact_mod_cast (Finset.mem_range.1 hn).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hφ.of_le hn).contDiffAt left_mem_uIcc, (hf.of_le hn).contDiffAt.iteratedDeriv_comp_add_smul]
    simp
  rw [Finset.sum_congr rfl e] at ht
  simp only [one_smul, sub_zero, one_pow, mul_one] at ht
  rw [ht, div_eq_inv_mul]

/-- **The error of the Taylor polynomial of degree `r - 1`** for a function between normed spaces.
If the derivative of order `r` is at most `M` in norm on the segment from `v` to `v + y`, the error
at `v + y` is at most `M ‖y‖ ^ r / r!`. The space of values need not be complete. -/
theorem ContDiff.norm_sub_sum_iteratedFDeriv_le {f : E → F} {r : ℕ} (hf : ContDiff ℝ r f) {M : ℝ}
    (v y : E) (hM : ∀ t ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ r f (v + t • y)‖ ≤ M) :
    ‖f (v + y) - ∑ n ∈ range r, (n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f v (fun _ => y)‖ ≤
      M / r ! * ‖y‖ ^ r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by norm_num))
  refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun ℓ => ?_
  obtain ⟨t, ht, h⟩ := (ℓ.contDiff.comp hf).exists_sub_sum_iteratedFDeriv_eq v y
  have e : ∀ n ≤ r, ∀ x, iteratedFDeriv ℝ n (ℓ ∘ f) x (fun _ => y) =
      ℓ (iteratedFDeriv ℝ n f x fun _ => y) := fun n hn x => by
    rw [ℓ.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast hn)]
    rfl
  rw [Finset.sum_congr rfl fun n hn => by rw [e n (Finset.mem_range.1 hn).le], e r le_rfl] at h
  have hb : ‖iteratedFDeriv ℝ r f (v + t • y) fun _ => y‖ ≤ M * ‖y‖ ^ r := by
    simpa using (iteratedFDeriv ℝ r f (v + t • y)).le_of_opNorm_le (hM t ht) fun _ => y
  calc _ = ‖(r ! : ℝ)⁻¹ * ℓ (iteratedFDeriv ℝ r f (v + t • y) fun _ => y)‖ := by
        rw [← h]; simp [map_sum]
    _ ≤ (r ! : ℝ)⁻¹ * (‖ℓ‖ * (M * ‖y‖ ^ r)) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact ℓ.le_of_opNorm_le_of_le le_rfl hb
    _ = M / r ! * ‖y‖ ^ r * ‖ℓ‖ := by ring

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
