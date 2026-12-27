/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Recovering spins from noisy parities

Each observation `J e ∈ {±1}` is a sign `x a e` of the hidden configuration `a`, flipped with
probability `p = 1 / (1 + exp (2 β))`. Under a uniform prior the posterior is the Gibbs measure of
`a ↦ β ∑ e, J e * x a e`; for `x a e = a i * a j` this is the Ising model with couplings `J`
(Krzakala–Zdeborová, (11.1)–(11.3), the spin glass game).

The linear stability criterion of belief propagation is `c (1 - 2 p) tanh β = c tanh² β = 1`
for mean excess degree `c`. It is solved by `β = artanh (1 / √c)` (the notes' (11.26) has
`√(1 / artanh c)`), and in the dense limit `N tanh² (β / √N) → β²`.

## Main results

* `BinarySymmetric.ite_eq_exp_div_two_cosh`: the noise law as an exponential family.
* `BinarySymmetric.posterior_eq_gibbs`: the posterior is a Gibbs measure.
* `BinarySymmetric.one_sub_two_mul_inv_one_add_exp`: `1 - 2 p = tanh β`.
* `BinarySymmetric.mul_tanh_sq_eq_one_iff`, `BinarySymmetric.tendsto_mul_tanh_div_sqrt_sq`.
-/

@[expose] public section

open Real Filter Finset
open scoped Topology

namespace BinarySymmetric

/-- `1 - 2 p = tanh β` for the flip probability `p = 1 / (1 + exp (2 β))`. -/
theorem one_sub_two_mul_inv_one_add_exp (β : ℝ) : 1 - 2 * (1 + exp (2 * β))⁻¹ = tanh β := by
  have h : exp (2 * β) = exp β * exp β := by rw [← exp_add, two_mul]
  rw [h, tanh_eq, exp_neg]
  field_simp
  ring

/-- **The noise law is an exponential family**: the observation `u` of the sign `v` has
probability `exp (β u v) / (2 cosh β)` when the flip probability is `1 / (1 + exp (2 β))`. -/
theorem ite_eq_exp_div_two_cosh (β : ℝ) (u v : ℤˣ) :
    (if u = v then 1 - (1 + exp (2 * β))⁻¹ else (1 + exp (2 * β))⁻¹) =
      exp (β * ((u : ℝ) * v)) / (2 * cosh β) := by
  have h : exp (2 * β) = exp β * exp β := by rw [← exp_add, two_mul]
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
  · simp [h, cosh_eq, exp_neg]
    field_simp
    ring

/-- **The posterior of noisy parities under a uniform prior is a Gibbs measure**
((11.1)–(11.3)). -/
theorem posterior_eq_gibbs {α E : Type*} [Fintype α] [Fintype E] (β : ℝ) (x : α → E → ℤˣ)
    (J : E → ℤˣ) (a : α) :
    (∏ e, if J e = x a e then 1 - (1 + exp (2 * β))⁻¹ else (1 + exp (2 * β))⁻¹) /
        ∑ b, ∏ e, (if J e = x b e then 1 - (1 + exp (2 * β))⁻¹ else (1 + exp (2 * β))⁻¹) =
      exp (β * ∑ e, (J e : ℝ) * x a e) / ∑ b, exp (β * ∑ e, (J e : ℝ) * x b e) := by
  have h (b : α) :
      (∏ e, if J e = x b e then 1 - (1 + exp (2 * β))⁻¹ else (1 + exp (2 * β))⁻¹) =
      exp (β * ∑ e, (J e : ℝ) * x b e) / (2 * cosh β) ^ Fintype.card E := by
    simp_rw [ite_eq_exp_div_two_cosh]
    simp only [prod_div_distrib, ← exp_sum, ← mul_sum, prod_const, card_univ]
  simp_rw [h]
  rw [← sum_div, div_div_div_cancel_right₀]
  exact pow_ne_zero _ (mul_pos two_pos (cosh_pos β)).ne'

/-- **The reconstruction threshold**: for `c > 1` and `β ≥ 0`, `c tanh² β = 1` exactly when
`β = artanh (1 / √c)`. -/
theorem mul_tanh_sq_eq_one_iff {c β : ℝ} (hc : 1 < c) (hβ : 0 ≤ β) :
    c * tanh β ^ 2 = 1 ↔ β = artanh (√c)⁻¹ := by
  have hs : 1 < √c := by
    rwa [lt_sqrt zero_le_one, one_pow]
  have hmem : (√c)⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [inv_nonneg.2 (sqrt_nonneg c)], inv_lt_one_of_one_lt₀ hs⟩
  have h0 : 0 ≤ tanh β := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 hβ) (cosh_pos β).le
  have hiff : c * tanh β ^ 2 = 1 ↔ tanh β = (√c)⁻¹ := by
    have hsq : (√c)⁻¹ ^ 2 = c⁻¹ := by rw [inv_pow, sq_sqrt (by positivity)]
    rw [← sq_eq_sq₀ h0 (by positivity), hsq,
      ← mul_eq_one_iff_eq_inv₀ (by positivity : c ≠ 0), mul_comm]
  rw [hiff]
  constructor
  · intro h
    rw [← h, artanh_tanh]
  · intro h
    rw [h, tanh_artanh hmem]

/-- **The dense limit of the threshold** (11.30): `N tanh² (β / √N) → β²`. -/
theorem tendsto_mul_tanh_div_sqrt_sq (β : ℝ) :
    Tendsto (fun x : ℝ => x * tanh (β / √x) ^ 2) atTop (𝓝 (β ^ 2)) := by
  have hd : HasDerivAt (fun t => tanh (β * t)) β 0 := by
    have h := (hasDerivAt_tanh_one_sub_sq (β * 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_mul β)
    simpa [Function.comp_def] using h
  have h0 : Tendsto (fun x : ℝ => (√x)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact inv_ne_zero (sqrt_pos.2 hx).ne'
  refine ((hd.tendsto_slope_zero.comp h0).pow 2).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply, zero_add, mul_zero, tanh_zero, sub_zero, smul_eq_mul, inv_inv,
    mul_pow, sq_sqrt hx, div_eq_mul_inv]

end BinarySymmetric
