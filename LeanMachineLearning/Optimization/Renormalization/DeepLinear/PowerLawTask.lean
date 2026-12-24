/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanMachineLearning.ForMathlib.Analysis.PowerLawSum
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The squared loss for data with power laws

A linear predictor `θ` in `ℓ²` has the loss `f θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2`. The numbers
`μ i` are the eigenvalues of the input covariance and `β i` are the coefficients of the target. The
sequence `β` need not be square summable. The index `i` starts at `0`, so the power laws have the
form `(i + 1) ^ (-a)` for the eigenvalues and `(i + 1) ^ (-b)` for the coefficients.

The file finds the order of the infimum of `f` over the ball of radius `R`. This is the input that
`BalancedFlowRate` needs. The order is `R ^ (-q)` with `q = 2 * (a + 2 * b - 1) / (1 - 2 * b)`, for
`1 < a + 2 * b` and `b < 1 / 2`. Both conditions together imply `0 < a`. With
`p = (a + 2 * b - 1) / a` and `0 < a` they say `0 < p` and `p < 1`, and `q = 2 * p / (1 - p)`.

* `exists_squaredLoss_le_rpow`, `exists_rpow_le_squaredLoss`: the two bounds. Each uses the power
  laws only from one side.
* `not_eventually_rpow_le_squaredLoss`: for `1 / 2 ≤ b`, that is `1 ≤ p`, the infimum is smaller
  than every power of `R`.
* `squaredLoss_single_lt`: when a predictor with one coordinate is better than the zero predictor.
* `differentiable_squaredLoss`, `isConvex_squaredLoss`, `exists_gradient_squaredLoss_sub_le`: the
  loss is differentiable and convex, and its gradient is Lipschitz.

The gradient is the one of a least-squares loss. Tau Ceti has it as
`ContinuousLinearMap.hasGradientAt_leastSquares`; the private lemma here repeats its short proof.
-/

public section

open Set Filter Real ConvexOpt
open Finset (range)
open scoped RealInnerProductSpace ENNReal Topology

namespace NeuralNetwork

section SquaredLoss

variable {ι : Type*} {f : lp (fun _ : ι => ℝ) 2 → ℝ} {μ β : ι → ℝ} {K : ℝ}

/-- The weighted squared loss is a least-squares loss on `ℓ²`. -/
private theorem exists_hasSum_norm_sub_sq (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) :
    ∃ (A : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2) (w : lp (fun _ : ι => ℝ) 2),
      ∀ θ, HasSum (fun i => μ i * (β i - θ i) ^ 2) (‖A θ - w‖ ^ 2) := by
  have hw : Memℓp (fun i => √(μ i) * β i) 2 := by
    refine memℓp_gen (hs.congr fun i => ?_)
    simp [mul_pow, sq_sqrt (hμ0 i)]
  have hA (i : ι) : ‖(√(μ i) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ √K := by
    rw [norm_smul, norm_of_nonneg (sqrt_nonneg _), ContinuousLinearMap.norm_id, mul_one]
    exact sqrt_le_sqrt (hμK i)
  refine ⟨lp.mapCLM 2 (fun i => √(μ i) • ContinuousLinearMap.id ℝ ℝ) (sqrt_nonneg K) hA, ⟨_, hw⟩,
    fun θ => ?_⟩
  have h := lp.hasSum_norm (p := 2) (by simp)
    (lp.mapCLM 2 (fun i => √(μ i) • ContinuousLinearMap.id ℝ ℝ) (sqrt_nonneg K) hA θ - ⟨_, hw⟩)
  simp only [ENNReal.toReal_ofNat, rpow_ofNat] at h
  refine h.congr_fun fun i => ?_
  have h1 : μ i * (β i - θ i) ^ 2 = (√(μ i) * θ i - √(μ i) * β i) ^ 2 := by
    rw [← mul_sub, mul_pow, sq_sqrt (hμ0 i)]
    ring
  simpa using h1

variable (hf : ∀ θ, f θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2)
include hf

/-- The gradient of the weighted squared loss is that of least squares. -/
private theorem exists_hasGradientAt (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) :
    ∃ (A : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2) (w : lp (fun _ : ι => ℝ) 2),
      ∀ θ, f θ = 2⁻¹ * ‖A θ - w‖ ^ 2 ∧ HasGradientAt f (A.adjoint (A θ - w)) θ := by
  obtain ⟨A, w, h⟩ := exists_hasSum_norm_sub_sq hμ0 hμK hs
  have hfA (θ) : f θ = 2⁻¹ * ‖A θ - w‖ ^ 2 := by rw [hf, (h θ).tsum_eq]
  refine ⟨A, w, fun θ => ⟨hfA θ, ?_⟩⟩
  rw [funext hfA, hasGradientAt_iff_hasFDerivAt]
  refine (((A.hasFDerivAt.sub_const w).norm_sq).const_mul (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]

/-- The weighted squared loss on `ℓ²` is differentiable. -/
theorem differentiable_squaredLoss (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) : Differentiable ℝ f := by
  obtain ⟨A, w, h⟩ := exists_hasGradientAt hf hμ0 hμK hs
  exact fun x => (h x).2.differentiableAt

/-- The weighted squared loss on `ℓ²` is convex. -/
theorem isConvex_squaredLoss (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) : IsConvex f := by
  obtain ⟨A, w, h⟩ := exists_hasGradientAt hf hμ0 hμK hs
  intro x y
  have h1 : A y - w = (A x - w) + A (y - x) := by rw [map_sub]; abel
  rw [(h x).1, (h y).1, h1, norm_add_sq_real]
  rw [(h x).2.gradient, ContinuousLinearMap.adjoint_inner_left]
  linarith [sq_nonneg ‖A (y - x)‖]

/-- The weighted squared loss on `ℓ²` has a Lipschitz gradient. -/
theorem exists_gradient_squaredLoss_sub_le (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ M * ‖x - y‖ := by
  obtain ⟨A, w, h⟩ := exists_hasGradientAt hf hμ0 hμK hs
  refine ⟨‖A.adjoint‖ * ‖A‖, by positivity, fun x y => ?_⟩
  have h1 : A.adjoint (A x - w) - A.adjoint (A y - w) = A.adjoint (A (x - y)) := by simp
  rw [(h x).2.gradient, (h y).2.gradient, h1, mul_assoc]
  exact (A.adjoint.le_opNorm _).trans (by gcongr; exact A.le_opNorm _)

/-- The predictor `s • eᵢ`, with a single coordinate, has a smaller loss than the zero predictor if
and only if `s` lies strictly between `0` and `2 * β i`. -/
theorem squaredLoss_single_lt [DecidableEq ι] (hμ0 : ∀ i, 0 ≤ μ i) (hμK : ∀ i, μ i ≤ K)
    (hs : Summable fun i => μ i * β i ^ 2) {i : ι} (hi : 0 < μ i) {s : ℝ} :
    f (lp.single 2 i s) < f 0 ↔ 0 < s * β i ∧ |s| < 2 * |β i| := by
  obtain ⟨A, w, h⟩ := exists_hasSum_norm_sub_sq hμ0 hμK hs
  have h1 : f (lp.single 2 i s) - f 0 = 2⁻¹ * (μ i * (s * (s - 2 * β i))) := by
    rw [hf, hf, ← mul_sub, ← (h _).summable.tsum_sub (h 0).summable]
    rw [tsum_eq_single i]
    · simp only [lp.single_apply_self, FunLike.coe_zero, Pi.zero_apply]
      ring
    · intro j hj
      simp [lp.single_apply_ne _ _ _ hj]
  have h2 : 2⁻¹ * (μ i * (s * (s - 2 * β i))) < 0 ↔ s * (s - 2 * β i) < 0 := by
    rw [← mul_assoc]
    exact ⟨fun h => neg_of_mul_neg_right h (by positivity), mul_neg_of_pos_of_neg (by positivity)⟩
  rw [← sub_neg, h1, h2]
  constructor
  · intro h2
    have h3 : 0 < s * β i := by nlinarith [sq_nonneg s]
    refine ⟨h3, ?_⟩
    have h4 : |s| * |s| < |s| * (2 * |β i|) := by
      rw [abs_mul_abs_self, mul_left_comm, ← abs_mul, abs_of_pos h3]
      linarith
    exact lt_of_mul_lt_mul_left h4 (abs_nonneg s)
  · rintro ⟨h2, h3⟩
    have hs0 : 0 < |s| := abs_pos.2 (left_ne_zero_of_mul h2.ne')
    have h4 : |s| * |s| < |s| * (2 * |β i|) := by gcongr
    rw [abs_mul_abs_self, mul_left_comm, ← abs_mul, abs_of_pos h2] at h4
    linarith

end SquaredLoss

/-! ### Sums over power laws -/

/-- The sum `∑ i < N, (i + 1) ^ (-s)` is at most of order `N ^ (1 - s)`, for `s < 1`. -/
private theorem exists_sum_range_rpow_le {s : ℝ} (hs : s < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∑ i ∈ range N, ((i : ℝ) + 1) ^ (-s) ≤ C * (N : ℝ) ^ (1 - s) := by
  have hs' : 0 < 1 - s := by linarith
  refine ⟨2 ^ |s| * (2 ^ (1 - s) / (1 - s)), by positivity, fun N hN => ?_⟩
  refine (sum_range_rpow_neg_le_mul_integral s N).trans ?_
  rw [mul_assoc, add_comm (N : ℝ)]
  gcongr
  exact integral_rpow_neg_le_of_lt_one hs (by exact_mod_cast hN)

/-- The sum `∑ i < N, (i + 1) ^ (-s)` is at least of order `N ^ (1 - s)`, for every `s`. -/
private theorem exists_le_sum_range_rpow (s : ℝ) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ (1 - s) ≤ ∑ i ∈ range N, ((i : ℝ) + 1) ^ (-s) := by
  refine ⟨(2 ^ (|s| + 1) * 2 ^ |s|)⁻¹, by positivity, fun N hN => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
  refine (rpow_one_sub_le_mul_integral_rpow_neg s (by exact_mod_cast hN)).trans ?_
  rw [add_comm (1 : ℝ) N]
  gcongr
  exact integral_rpow_neg_le_mul_sum_range s N

/-- Powers of `(R ^ 2 / C) ^ (1 / e)`. This is the number of coordinates that belongs to the radius
`R`. -/
private theorem rpow_sq_div_rpow {C e R : ℝ} (hC : 0 < C) (hR : 0 < R) (s : ℝ) :
    ((R ^ 2 / C) ^ (1 / e)) ^ s = C ^ (-(s / e)) * R ^ (2 * s / e) := by
  have h : (R ^ 2) ^ (s / e) = R ^ (2 * s / e) := by
    rw [← rpow_natCast_mul hR.le, mul_div_assoc, Nat.cast_ofNat]
  rw [← rpow_mul (by positivity), one_div_mul_eq_div, div_rpow (by positivity) hC.le, h]
  rw [rpow_neg hC.le]
  exact div_eq_inv_mul _ _

/-- The number of coordinates `x = (R ^ 2 / C) ^ (1 / e)` solves `C * x ^ e = R ^ 2`. -/
private theorem mul_rpow_sq_div_rpow {C e : ℝ} (hC : 0 < C) (he : e ≠ 0) (R : ℝ) :
    C * ((R ^ 2 / C) ^ (1 / e)) ^ e = R ^ 2 := by
  rw [← rpow_mul (by positivity), one_div_mul_cancel he, rpow_one, mul_div_cancel₀ _ hC.ne']

private theorem tendsto_rpow_sq_div {C e : ℝ} (hC : 0 < C) (he : 0 < e) :
    Tendsto (fun R : ℝ => (R ^ 2 / C) ^ (1 / e)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const hC)

section PowerLaw

variable {f : lp (fun _ : ℕ => ℝ) 2 → ℝ} {μ β : ℕ → ℝ} {a b k K d D : ℝ}

/-- The upper bounds of `μ` and `β` give bounds for `β i ^ 2` and for the terms of the loss of the
zero predictor. -/
private theorem mul_sq_le_rpow (hμ : ∀ i : ℕ, μ i ∈ Icc 0 (K * ((i : ℝ) + 1) ^ (-a)))
    (hβ : ∀ i : ℕ, |β i| ≤ D * ((i : ℝ) + 1) ^ (-b)) (i : ℕ) :
    β i ^ 2 ≤ D ^ 2 * ((i : ℝ) + 1) ^ (-(2 * b)) ∧
      μ i * β i ^ 2 ≤ K * D ^ 2 * ((i : ℝ) + 1) ^ (-(a + 2 * b)) := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : β i ^ 2 ≤ D ^ 2 * ((i : ℝ) + 1) ^ (-(2 * b)) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hβ i) 2).trans_eq ?_
    rw [mul_pow, ← rpow_mul_natCast hi.le]
    ring_nf
  refine ⟨h1, (mul_le_mul (hμ i).2 h1 (sq_nonneg _) ((hμ i).1.trans (hμ i).2)).trans_eq ?_⟩
  rw [neg_add, rpow_add hi]
  ring

private theorem summable_rpow_neg_natCast_add_one {s : ℝ} (hs : 1 < s) :
    Summable fun i : ℕ => ((i : ℝ) + 1) ^ (-s) := by
  simpa using (summable_nat_add_iff 1).2 (summable_nat_rpow.2 (by linarith : -s < -1))

/-- The zero predictor has a finite loss if `1 < a + 2 * b`. -/
theorem summable_mul_sq_of_le_rpow (hμ : ∀ i : ℕ, μ i ∈ Icc 0 (K * ((i : ℝ) + 1) ^ (-a)))
    (hβ : ∀ i : ℕ, |β i| ≤ D * ((i : ℝ) + 1) ^ (-b)) (hab : 1 < a + 2 * b) :
    Summable fun i => μ i * β i ^ 2 :=
  ((summable_rpow_neg_natCast_add_one hab).mul_left (K * D ^ 2)).of_nonneg_of_le
    (fun i => mul_nonneg (hμ i).1 (sq_nonneg _)) fun i => (mul_sq_le_rpow hμ hβ i).2

variable (hf : ∀ θ, f θ = 2⁻¹ * ∑' i, μ i * (β i - θ i) ^ 2)
include hf

/-- The predictor that agrees with `β` in the first `N` coordinates and is zero in the others: its
norm, and a bound for its loss by the tail of a power series. -/
private theorem exists_truncation (hμ : ∀ i : ℕ, μ i ∈ Icc 0 (K * ((i : ℝ) + 1) ^ (-a)))
    (hβ : ∀ i : ℕ, |β i| ≤ D * ((i : ℝ) + 1) ^ (-b)) (hab : 1 < a + 2 * b) (N : ℕ) :
    ∃ u : lp (fun _ : ℕ => ℝ) 2, ‖u‖ ^ 2 = ∑ i ∈ range N, β i ^ 2 ∧
      f u ≤ 2⁻¹ * (K * D ^ 2 * ∑' i : ℕ, ((i : ℝ) + N + 1) ^ (-(a + 2 * b))) := by
  refine ⟨∑ i ∈ range N, lp.single 2 i (β i), ?_, ?_⟩
  · simpa using lp.norm_sum_single (p := 2) (by simp) β (range N)
  have hu (i : ℕ) : (∑ j ∈ range N, lp.single 2 j (β j) : lp (fun _ : ℕ => ℝ) 2) i =
      if i < N then β i else 0 := by
    simp [Finset.sum_pi_single]
  have hs := summable_mul_sq_of_le_rpow hμ hβ hab
  have hsum : Summable fun i : ℕ => ((i : ℝ) + N + 1) ^ (-(a + 2 * b)) := by
    simpa using (summable_nat_add_iff N).2 (summable_rpow_neg_natCast_add_one hab)
  have h1 : Summable fun i => μ i * (β i - if i < N then β i else 0) ^ 2 :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (hμ i).1 (sq_nonneg _)) fun i => by
      split_ifs <;> simp [mul_nonneg (hμ i).1 (sq_nonneg _)]
  rw [hf, ← tsum_mul_left (a := K * D ^ 2)]
  simp only [hu]
  rw [← h1.sum_add_tsum_nat_add N, Finset.sum_eq_zero fun i hi => by
    simp [Finset.mem_range.1 hi], zero_add]
  gcongr ?_ * ?_
  refine ((summable_nat_add_iff N).2 h1).tsum_le_tsum (fun i => ?_) (hsum.mul_left _)
  simpa using (mul_sq_le_rpow hμ hβ (i + N)).2

/-- **The infimum of the loss over balls, upper bound.** Suppose that the eigenvalues are at most of
order `i ^ (-a)` and the target coefficients at most of order `i ^ (-b)`, with `1 < a + 2 * b` and
`b < 1 / 2`. Then a ball of large radius `R` contains a predictor with loss at most
`C * R ^ (-q)`, where `q = 2 * (a + 2 * b - 1) / (1 - 2 * b)`. -/
theorem exists_squaredLoss_le_rpow (hμ : ∀ i : ℕ, μ i ∈ Icc 0 (K * ((i : ℝ) + 1) ^ (-a)))
    (hβ : ∀ i : ℕ, |β i| ≤ D * ((i : ℝ) + 1) ^ (-b)) (hab : 1 < a + 2 * b) (hb : b < 1 / 2) :
    ∃ C, ∀ᶠ R in atTop, ∃ u, ‖u‖ ≤ R ∧ f u ≤ C * R ^ (-(2 * (a + 2 * b - 1) / (1 - 2 * b))) := by
  have he : 0 < 1 - 2 * b := by linarith
  have hg : 0 < a + 2 * b - 1 := by linarith
  have hK : 0 ≤ K := by simpa using (hμ 0).1.trans (hμ 0).2
  obtain ⟨C₀, hC₀, h0⟩ := exists_sum_range_rpow_le (s := 2 * b) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = (D ^ 2 + 1) * C₀ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨2⁻¹ * (K * D ^ 2 * (2 ^ (a + 2 * b) * (2 ^ (a + 2 * b - 1) *
    C ^ ((a + 2 * b - 1) / (1 - 2 * b)) / (a + 2 * b - 1)))), ?_⟩
  filter_upwards [(tendsto_rpow_sq_div hC0 he).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with R hx hR
  obtain ⟨x, hxdef⟩ : ∃ x, x = (R ^ 2 / C) ^ (1 / (1 - 2 * b)) := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hN : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.2 hx
  have hN1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x / 2 ≤ ⌊x⌋₊ := by linarith [Nat.lt_floor_add_one x]
  obtain ⟨u, hu, hfu⟩ := exists_truncation hf hμ hβ hab ⌊x⌋₊
  refine ⟨u, le_of_sq_le_sq ?_ hR.le, hfu.trans ?_⟩
  · calc ‖u‖ ^ 2 ≤ ∑ i ∈ range ⌊x⌋₊, D ^ 2 * ((i : ℝ) + 1) ^ (-(2 * b)) :=
          hu.trans_le (Finset.sum_le_sum fun i _ => (mul_sq_le_rpow hμ hβ i).1)
      _ ≤ (D ^ 2 + 1) * (C₀ * (⌊x⌋₊ : ℝ) ^ (1 - 2 * b)) := by
          rw [← Finset.mul_sum]
          have := h0 _ hN
          gcongr
          linarith
      _ ≤ C * x ^ (1 - 2 * b) := by rw [← mul_assoc, ← hC]; gcongr
      _ = R ^ 2 := by rw [hxdef, mul_rpow_sq_div_rpow hC0 he.ne']
  · have h1 := tsum_rpow_neg_add_le (p := a + 2 * b) hab (X := x / 2) (by linarith)
      (N := ⌊x⌋₊) (by linarith)
    have h2 : (x / 2) ^ (1 - (a + 2 * b)) = 2 ^ (a + 2 * b - 1) *
        C ^ ((a + 2 * b - 1) / (1 - 2 * b)) * R ^ (-(2 * (a + 2 * b - 1) / (1 - 2 * b))) := by
      rw [← neg_sub, div_rpow (by linarith) two_pos.le, hxdef, rpow_sq_div_rpow hC0 hR]
      rw [rpow_neg two_pos.le, div_inv_eq_mul]
      ring_nf
    rw [h2] at h1
    calc _ ≤ 2⁻¹ * (K * D ^ 2 * (2 ^ (a + 2 * b) * (2 ^ (a + 2 * b - 1) *
        C ^ ((a + 2 * b - 1) / (1 - 2 * b)) *
          R ^ (-(2 * (a + 2 * b - 1) / (1 - 2 * b))) / (a + 2 * b - 1)))) := by gcongr
      _ = _ := by ring

/-- **No power law for `b ≥ 1 / 2`.** If the target coefficients are at most of order `i ^ (-b)`
with `1 / 2 ≤ b`, then the infimum of the loss over the ball of radius `R` is smaller than every
power of `R`. So the lower bound of `exists_rpow_le_squaredLoss` fails for every exponent. -/
theorem not_eventually_rpow_le_squaredLoss (hμ : ∀ i : ℕ, μ i ∈ Icc 0 (K * ((i : ℝ) + 1) ^ (-a)))
    (hβ : ∀ i : ℕ, |β i| ≤ D * ((i : ℝ) + 1) ^ (-b)) (ha : 0 < a) (hb : 1 / 2 ≤ b) {c : ℝ}
    (hc : 0 < c) (q : ℝ) : ¬ ∀ᶠ R in atTop, ∀ θ, ‖θ‖ ≤ R → c * R ^ (-q) ≤ f θ := by
  intro h
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (hβ 0)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a / (|q| + 3) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδa : a = δ * (|q| + 3) := by rw [hδ]; field_simp
  obtain ⟨C, hC⟩ := exists_squaredLoss_le_rpow (b := 1 / 2 - δ) (D := D) hf hμ
    (fun i => (hβ i).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left i.cast_nonneg) (by linarith)) hD))
    (by nlinarith [abs_nonneg q]) (by linarith)
  have hq : 2 * (a + 2 * (1 / 2 - δ) - 1) / (1 - 2 * (1 / 2 - δ)) = |q| + 1 := by
    rw [hδa]
    field_simp
    ring
  rw [hq] at hC
  have hlim : Tendsto (fun R : ℝ => C * R ^ (-(|q| + 1 - q))) atTop (𝓝 0) := by
    have hq' : 0 < |q| + 1 - q := by linarith [le_abs_self q]
    simpa using (tendsto_rpow_neg_atTop hq').const_mul C
  obtain ⟨R, ⟨h1, u, hu, h2⟩, h3, hR⟩ :=
    ((h.and hC).and ((hlim.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0))).exists
  have h4 : C * R ^ (-(|q| + 1)) = C * R ^ (-(|q| + 1 - q)) * R ^ (-q) := by
    rw [mul_assoc, ← rpow_add hR]
    ring_nf
  have h5 := (h1 u hu).trans h2
  rw [h4] at h5
  exact h3.not_ge (le_of_mul_le_mul_right h5 (by positivity))

omit hf in
/-- Lower bound for the squared norm of the first `N` target coefficients. -/
private theorem exists_rpow_le_sum_sq (hd : 0 < d)
    (hβ : ∀ i : ℕ, d * ((i : ℝ) + 1) ^ (-b) ≤ |β i|) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ (1 - 2 * b) ≤ ∑ i ∈ range N, β i ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_le_sum_range_rpow (2 * b)
  refine ⟨d ^ 2 * c, by positivity, fun N hN => ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h N hN) (sq_nonneg d)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs (β i)]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (hβ i) 2)
  rw [mul_pow, ← rpow_mul_natCast (by positivity)]
  ring_nf

/-- **The infimum of the loss over balls, lower bound.** Suppose that the eigenvalues are at least
of order `i ^ (-a)` and the target coefficients at least of order `i ^ (-b)`, with `b < 1 / 2`. Then
every predictor in a ball of large radius `R` has loss at least `c * R ^ (-q)`, where
`q = 2 * (a + 2 * b - 1) / (1 - 2 * b)`. -/
theorem exists_rpow_le_squaredLoss (hk : 0 < k) (hd : 0 < d) (ha : 0 ≤ a) (hb : b < 1 / 2)
    (hμ : ∀ i : ℕ, μ i ∈ Icc (k * ((i : ℝ) + 1) ^ (-a)) K)
    (hβ : ∀ i : ℕ, d * ((i : ℝ) + 1) ^ (-b) ≤ |β i|)
    (hs : Summable fun i => μ i * β i ^ 2) :
    ∃ c > 0, ∀ᶠ R in atTop, ∀ θ, ‖θ‖ ≤ R →
      c * R ^ (-(2 * (a + 2 * b - 1) / (1 - 2 * b))) ≤ f θ := by
  have he : 0 < 1 - 2 * b := by linarith
  have hμ0 (i) : 0 ≤ μ i := le_trans (by positivity) (hμ i).1
  obtain ⟨c₀, hc₀, h0⟩ := exists_rpow_le_sum_sq hd hβ
  obtain ⟨c, hc0, rfl⟩ : ∃ c > 0, c₀ = 4 * c := ⟨c₀ / 4, by positivity, by ring⟩
  refine ⟨2⁻¹ * (k * (2 ^ (-a) * c ^ (a / (1 - 2 * b)))), by positivity, ?_⟩
  filter_upwards [(tendsto_rpow_sq_div hc0 he).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with R hx hR θ hθ
  obtain ⟨x, hxdef⟩ : ∃ x, x = (R ^ 2 / c) ^ (1 / (1 - 2 * b)) := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hxN : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hN : 1 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans hxN
  have hNx : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  have hθR : ∑ i ∈ range ⌈x⌉₊, θ i ^ 2 ≤ R ^ 2 := by
    have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by simp) θ (range ⌈x⌉₊)
    simp only [ENNReal.toReal_ofNat, rpow_ofNat, norm_eq_abs, sq_abs] at h1
    exact h1.trans (by gcongr)
  have hβR : 4 * R ^ 2 ≤ ∑ i ∈ range ⌈x⌉₊, β i ^ 2 := by
    calc 4 * R ^ 2 = 4 * c * x ^ (1 - 2 * b) := by
          rw [← mul_rpow_sq_div_rpow hc0 he.ne' R, ← hxdef, mul_assoc]
      _ ≤ 4 * c * (⌈x⌉₊ : ℝ) ^ (1 - 2 * b) := by gcongr
      _ ≤ _ := h0 _ hN
  have h1 : R ^ 2 ≤ ∑ i ∈ range ⌈x⌉₊, (β i - θ i) ^ 2 := by
    have h2 : ∑ i ∈ range ⌈x⌉₊, (β i ^ 2 / 2 - θ i ^ 2) ≤ ∑ i ∈ range ⌈x⌉₊, (β i - θ i) ^ 2 :=
      Finset.sum_le_sum fun i _ => by linarith [sq_nonneg (β i - 2 * θ i)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h2
    linarith
  obtain ⟨A, w, h⟩ := exists_hasSum_norm_sub_sq hμ0 (fun i => (hμ i).2) hs
  have hq : -(2 * (a + 2 * b - 1) / (1 - 2 * b)) = 2 * -a / (1 - 2 * b) + (2 : ℕ) := by
    field_simp
    push_cast
    ring
  calc _ = 2⁻¹ * (k * (2 * x) ^ (-a) * R ^ 2) := by
        rw [mul_rpow two_pos.le (by linarith), hxdef, rpow_sq_div_rpow hc0 hR]
        rw [hq, rpow_add hR, rpow_natCast]
        ring_nf
    _ ≤ 2⁻¹ * ∑ i ∈ range ⌈x⌉₊, μ i * (β i - θ i) ^ 2 := by
        gcongr
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        gcongr
        refine le_trans ?_ (hμ i).1
        gcongr k * ?_
        refine rpow_le_rpow_of_nonpos (by positivity) (le_trans ?_ hNx) (by linarith)
        exact_mod_cast Finset.mem_range.1 hi
    _ ≤ f θ := by
        rw [hf]
        gcongr
        exact (h θ).summable.sum_le_tsum _ fun i _ => mul_nonneg (hμ0 i) (sq_nonneg _)

end PowerLaw

end NeuralNetwork
