/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init

/-!
# Differentiation of a series up to the boundary of its domain

Mathlib differentiates a series of functions on an open set (`hasDerivAt_tsum_of_isPreconnected`).
For a power series this gives the derivative inside the disc of convergence. If the differentiated
series converges absolutely on the boundary, the formula also holds there, for the derivative within
the closed interval.

The proof is short for any set `s`: if the functions `f n` are Lipschitz on `s` with summable
constants, then their difference quotients are dominated, so the limit of the difference quotient of
the sum is the sum of the limits.

For a power series with nonnegative coefficients the file also gives the tangent line inequality on
`[0, 1]`, and a lower bound on `[-1, 0]`, where the function need not be convex. These are the
properties of the function `ξ(x) = ∑ p, β p ^ 2 * x ^ p` of the mixed `p`-spin model that are used
in Guerra's interpolation.

## Main declarations

* `hasDerivWithinAt_tsum_of_norm_sub_le`: the derivative within `s` of a series of functions that
  are Lipschitz on `s` with summable constants.
* `hasDerivWithinAt_tsum_mul_pow`, `continuousOn_tsum_mul_pow`: power series on `[-1, 1]`.
* `abs_tsum_mul_pow_le`, `abs_tsum_mul_pow_sub_tsum_mul_pow_le`: bounds and Lipschitz constants on
  `[-1, 1]` that are uniform in the coefficients.
* `tsum_mul_pow_add_mul_sub_le`: the tangent line inequality on `[0, ∞)` where the series converge.
-/

@[expose] public section

open Filter Set Topology

/-- **The derivative of a series within a set.**  If the functions `f n` are Lipschitz on `s` with
constants `u n` that have a finite sum, and `f n` has the derivative `f' n` within `s` at `x`, then
`∑ n, f n` has the derivative `∑ n, f' n` within `s` at `x`. The set does not have to be open, so
`x` can be on the boundary of the domain of convergence. -/
theorem hasDerivWithinAt_tsum_of_norm_sub_le {α 𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : α → 𝕜 → F} {f' : α → F}
    {u : α → ℝ} {s : Set 𝕜} {x : 𝕜} (hu : Summable u)
    (hf : ∀ n, HasDerivWithinAt (f n) (f' n) s x)
    (hlip : ∀ n, ∀ y ∈ s, ‖f n y - f n x‖ ≤ u n * ‖y - x‖) (hx : Summable fun n => f n x) :
    HasDerivWithinAt (fun y => ∑' n, f n y) (∑' n, f' n) s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs : ∀ᶠ y in 𝓝[s \ {x}] x, y ∈ s \ {x} := self_mem_nhdsWithin
  have hlim : Tendsto (fun y => ∑' n, slope (f n) x y) (𝓝[s \ {x}] x) (𝓝 (∑' n, f' n)) := by
    refine tendsto_tsum_of_dominated_convergence hu
      (fun n => hasDerivWithinAt_iff_tendsto_slope.1 (hf n)) (hs.mono fun y hy n => ?_)
    rw [slope_def_module, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hy.2)), mul_comm]
    exact hlip n y hy.1
  refine hlim.congr' (hs.mono fun y hy => ?_)
  have hd : Summable fun n => f n y - f n x :=
    .of_norm_bounded (hu.mul_right ‖y - x‖) fun n => hlip n y hy.1
  have hy' : Summable fun n => f n y := by simpa using hd.add hx
  simp only [slope_def_module]
  rw [hd.tsum_const_smul, hy'.tsum_sub hx]

section PowerSeries

variable {a : ℕ → ℝ}

/-- If `∑ p, p |a p|` is finite, then so is `∑ p, |a p|`. -/
theorem summable_of_summable_natCast_mul_abs (ha : Summable fun p : ℕ => (p : ℝ) * |a p|) :
    Summable a := by
  refine .of_norm_bounded_eventually_nat ha ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 hp)

/-- If `a p ≥ 0` and `∑ p, p a p` is finite, then so is `∑ p, a p`. -/
theorem summable_of_summable_natCast_mul (ha0 : ∀ p, 0 ≤ a p)
    (ha : Summable fun p : ℕ => (p : ℝ) * a p) : Summable a :=
  summable_of_summable_natCast_mul_abs (by simpa only [abs_of_nonneg (ha0 _)] using ha)

/-- A power series with absolutely summable coefficients converges on `[-1, 1]`. -/
theorem summable_mul_pow_of_mem_Icc (ha : Summable fun p => |a p|) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (m : ℕ → ℕ) : Summable fun p => a p * x ^ m p :=
  .of_norm_bounded ha fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2 hx))

/-- The sum of a power series after a change of one coefficient. -/
theorem tsum_update_mul_pow {x : ℝ} (h : Summable fun q => a q * x ^ q) (p : ℕ)
    (s : ℝ) : ∑' q, Function.update a p s q * x ^ q = (s - a p) * x ^ p + ∑' q, a q * x ^ q := by
  rw [funext (Function.apply_update (fun q y => y * x ^ q) a p s), (h.hasSum.update p _).tsum_eq,
    sub_mul]

/-- The coefficient of order `p` of a power series can be added as a separate term. -/
theorem tsum_update_zero_mul_pow_add {x : ℝ} (h : Summable fun q => a q * x ^ q) (p : ℕ) (s : ℝ) :
    ∑' q, Function.update a p 0 q * x ^ q + s * x ^ p =
      ∑' q, Function.update a p s q * x ^ q := by
  rw [tsum_update_mul_pow h, tsum_update_mul_pow h]
  ring

/-- **The derivative of a power series on the closed interval `[-1, 1]`,** including the end points,
if `∑ p, p |a p|` is finite. -/
theorem hasDerivWithinAt_tsum_mul_pow (ha : Summable fun p : ℕ => (p : ℝ) * |a p|) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun y => ∑' p, a p * y ^ p) (∑' p : ℕ, p * a p * x ^ (p - 1))
      (Icc (-1) 1) x := by
  refine hasDerivWithinAt_tsum_of_norm_sub_le ha (fun p => ?_) (fun p y hy => ?_)
    (summable_mul_pow_of_mem_Icc (summable_of_summable_natCast_mul_abs ha).abs hx id)
  · exact ((hasDerivAt_pow p x).const_mul (a p)).hasDerivWithinAt.congr_deriv (by ring)
  · rw [← mul_sub, norm_mul, mul_comm (p : ℝ), mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le_of_abs_le_one p (abs_le.2 hy) (abs_le.2 hx))
      (abs_nonneg _)

/-- A power series with absolutely summable coefficients is continuous on `[-1, 1]`; the exponents
can be arbitrary, which covers the derivative of a power series. -/
theorem continuousOn_tsum_mul_pow (ha : Summable fun p => |a p|) (m : ℕ → ℕ) :
    ContinuousOn (fun x : ℝ => ∑' p, a p * x ^ m p) (Icc (-1) 1) :=
  continuousOn_tsum (fun p => (continuous_const.mul (continuous_pow _)).continuousOn) ha
    fun p x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2 hx))

/-- A power series is Lipschitz on `[-1, 1]` with the constant `∑ p, u p`, if `u p` bounds the
product of the exponent and the coefficient. -/
theorem abs_tsum_mul_pow_sub_tsum_mul_pow_le {u : ℕ → ℝ} {m : ℕ → ℕ} (hu : Summable u)
    (ha : ∀ p, (m p : ℝ) * |a p| ≤ u p) (hs : Summable fun p => |a p|) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |∑' p, a p * x ^ m p - ∑' p, a p * y ^ m p| ≤ (∑' p, u p) * |x - y| := by
  rw [← (summable_mul_pow_of_mem_Icc hs hx m).tsum_sub (summable_mul_pow_of_mem_Icc hs hy m),
    ← tsum_mul_right, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hu.mul_right _).hasSum fun p => ?_
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a p| * |x ^ m p - y ^ m p| ≤ |a p| * (m p * |x - y|) := mul_le_mul_of_nonneg_left
        (abs_pow_sub_pow_le_of_abs_le_one _ (abs_le.2 hx) (abs_le.2 hy)) (abs_nonneg _)
    _ = m p * |a p| * |x - y| := by ring
    _ ≤ u p * |x - y| := mul_le_mul_of_nonneg_right (ha p) (abs_nonneg _)

/-- If `∑ p² a p` converges, with `a p ≥ 0`, then `∑ p a p` converges. -/
theorem summable_natCast_mul_of_summable_sq_mul {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hs : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p) : Summable fun p : ℕ => (p : ℝ) * a p :=
  .of_nonneg_of_le (fun p => mul_nonneg p.cast_nonneg (ha p)) (fun p =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow two_ne_zero p) (ha p)) hs

/-- The derivative `∑ p a p x^(p - 1)` of a power series with nonnegative coefficients is Lipschitz
on `[-1, 1]` with the constant `∑ p² a p`. -/
theorem abs_tsum_natCast_mul_pow_pred_sub_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hs : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    |∑' p : ℕ, p * a p * x ^ (p - 1) - ∑' p : ℕ, p * a p * y ^ (p - 1)| ≤
      (∑' p : ℕ, (p : ℝ) ^ 2 * a p) * |x - y| := by
  refine abs_tsum_mul_pow_sub_tsum_mul_pow_le hs (fun p => ?_)
    (summable_natCast_mul_of_summable_sq_mul ha hs).abs hx hy
  rw [abs_of_nonneg (mul_nonneg p.cast_nonneg (ha p)), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le p 1))
    (mul_nonneg p.cast_nonneg (ha p))

/-- A power series is bounded on `[-1, 1]` by the sum of the absolute values of its coefficients. -/
theorem abs_tsum_mul_pow_le {u : ℕ → ℝ} (m : ℕ → ℕ) (hu : Summable u) (ha : ∀ p, |a p| ≤ u p)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |∑' p, a p * x ^ m p| ≤ ∑' p, u p := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hu.hasSum fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (abs_le.2 hx))).trans (ha p)

/-- The tangent line inequality for `x ↦ x ^ p` on `[0, ∞)`. -/
theorem pow_add_mul_pow_mul_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    y ^ p + p * y ^ (p - 1) * (x - y) ≤ x ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rcases p with _ | p
    · simp
    · have h := mul_le_mul_of_nonneg_left ih hx
      have h2 : 0 ≤ (p + 1) * y ^ p * (x - y) ^ 2 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at h ⊢
      nlinarith

/-- **The tangent line inequality for a power series with nonnegative coefficients** at two points
of `[0, 1]`, if `∑ p, p a p` is finite. -/
theorem tsum_mul_pow_add_mul_sub_le (ha0 : ∀ p, 0 ≤ a p) (ha : Summable fun p : ℕ => (p : ℝ) * a p)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∑' p, a p * y ^ p + (∑' p : ℕ, p * a p * y ^ (p - 1)) * (x - y) ≤ ∑' p, a p * x ^ p := by
  have hs : Summable fun p => |a p| := (summable_of_summable_natCast_mul_abs (a := a)
    (by simpa only [abs_of_nonneg (ha0 _)] using ha)).abs
  have hs' : Summable fun p : ℕ => |(p : ℝ) * a p| := ha.abs
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1], ht.2⟩
  have h1 := summable_mul_pow_of_mem_Icc hs (hI hy) id
  have h2 := summable_mul_pow_of_mem_Icc hs' (hI hy) fun p => p - 1
  rw [← tsum_mul_right]
  refine (h1.tsum_add (h2.mul_right (x - y))).symm.trans_le ((h1.add (h2.mul_right _)).tsum_le_tsum
    (fun p => ?_) (summable_mul_pow_of_mem_Icc hs (hI hx) id))
  have := mul_le_mul_of_nonneg_left (pow_add_mul_pow_mul_sub_le hx.1 hy.1 p) (ha0 p)
  simp only [id]
  linarith

/-- A power series with nonnegative coefficients and without constant term is at least `ξ(1) x` at
`x ∈ [-1, 0]`. -/
theorem tsum_mul_le_tsum_mul_pow (ha0 : ∀ p, 0 ≤ a p) (ha : Summable a) (h0 : a 0 = 0) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 0) : (∑' p, a p) * x ≤ ∑' p, a p * x ^ p := by
  rw [← tsum_mul_right]
  refine (ha.mul_right x).tsum_le_tsum (fun p => ?_)
    (summable_mul_pow_of_mem_Icc ha.abs ⟨hx.1, hx.2.trans zero_le_one⟩ id)
  rcases p with _ | p
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ (ha0 _)
    have h := neg_abs_le (x ^ (p + 1))
    rw [abs_pow, pow_succ, abs_of_nonpos hx.2] at h
    have h1 : (-x) ^ p ≤ 1 := pow_le_one₀ (neg_nonneg.2 hx.2) (by linarith [hx.1])
    nlinarith [hx.2]

end PowerSeries
