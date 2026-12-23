/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Stability of weighted empirical averages

Averages `(card ι)⁻¹ * ∑ i, a i * φ i` with weights `a` bounded in mean square do not move in the
limit when the terms `φ i` are replaced by nearby ones: either uniformly close values
(`tendsto_average_smul_sub_of_tendstoUniformly`), or Lipschitz functions of arguments that are
close in normalised Euclidean norm (`tendsto_average_mul_sub_of_lipschitzWith`). The index type
may change along the limit.
-/

@[expose] public section

open Filter Finset
open scoped NNReal Topology

variable {β : Type*} {l : Filter β} {ι : β → Type*} [∀ n, Fintype (ι n)]

/-- Replacing a function by a uniform limit does not change the limit of averages whose weights
are bounded in mean square. -/
theorem tendsto_average_smul_sub_of_tendstoUniformly {α E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {G : β → α → E} {g : α → E} (h : TendstoUniformly G g l)
    {a : ∀ n, ι n → ℝ} {z : ∀ n, ι n → α} {C : ℝ}
    (ha : ∀ᶠ n in l, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, a n i ^ 2 ≤ C) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ • ∑ i, a n i • (G n (z n i) - g (z n i)))
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (2 + |C|) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 h δ hδ0, ha] with n hn hC
  set N : ℝ := (Fintype.card (ι n) : ℝ) with hN
  have hN0 : 0 ≤ N⁻¹ := by positivity
  have hb (i : ι n) : ‖a n i • (G n (z n i) - g (z n i))‖ ≤ (1 + a n i ^ 2) / 2 * δ := by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
    refine mul_le_mul ?_ (hn _).le dist_nonneg (by positivity)
    nlinarith [sq_nonneg (|a n i| - 1), sq_abs (a n i)]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hN0]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => hb i) hN0).trans_lt ?_
  have h1 : N⁻¹ * ∑ _i : ι n, (1 : ℝ) ≤ 1 := inv_card_mul_sum_le zero_le_one fun _ => le_rfl
  have h2 : N⁻¹ * ∑ i, (1 + a n i ^ 2) / 2 * δ =
      (N⁻¹ * ∑ _i : ι n, (1 : ℝ) + N⁻¹ * ∑ i, a n i ^ 2) / 2 * δ := by
    rw [← sum_mul, ← sum_div, sum_add_distrib]
    ring
  rw [h2]
  calc _ ≤ (1 + |C|) / 2 * δ := by
        gcongr
        exact hC.trans (le_abs_self C)
    _ < (2 + |C|) * δ := by
        refine mul_lt_mul_of_pos_right ?_ hδ0
        linarith [abs_nonneg C]
    _ = ε := by rw [hδ]; field_simp

/-- The weighted average of the differences of Lipschitz functions of two families of arguments
is at most a sum of products of root mean squares. -/
theorem abs_average_mul_sub_le_of_lipschitzWith {κ A : Type*} [Fintype κ] [Fintype A]
    {Φ : κ → (A → ℝ) → ℝ} {L : ℝ≥0} (hΦ : ∀ i, LipschitzWith L (Φ i)) (w : κ → ℝ)
    (u v : A → κ → ℝ) {C : ℝ} (hw : (Fintype.card κ : ℝ)⁻¹ * ∑ i, w i ^ 2 ≤ C) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i, w i * (Φ i (fun a => u a i) - Φ i (fun a => v a i))| ≤
      ∑ a, √C * L * √((Fintype.card κ : ℝ)⁻¹ * ∑ i, (u a i - v a i) ^ 2) := by
  have hn0 : (0 : ℝ) ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  have h1 : |∑ i, w i * (Φ i (fun a => u a i) - Φ i (fun a => v a i))| ≤
      ∑ a, L * ∑ i, |w i| * |u a i - v a i| := by
    simp only [mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    simp only [mul_left_comm (L : ℝ), ← mul_sum]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine ((hΦ i).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    refine (dist_pi_le_iff (sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => ?_
    exact single_le_sum (f := fun a => |u a i - v a i|) (fun _ _ => abs_nonneg _) (mem_univ a)
  rw [abs_mul, abs_of_nonneg hn0]
  refine (mul_le_mul_of_nonneg_left h1 hn0).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |w i|) fun i => |u a i - v a i|
  simp only [sq_abs] at h2
  have h3 : (Fintype.card κ : ℝ)⁻¹ * ∑ i, |w i| * |u a i - v a i| ≤
      √((Fintype.card κ : ℝ)⁻¹ * ∑ i, w i ^ 2) *
        √((Fintype.card κ : ℝ)⁻¹ * ∑ i, (u a i - v a i) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left h2 hn0).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hn0, Real.sqrt_mul hn0, mul_mul_mul_comm, Real.mul_self_sqrt hn0]
  rw [mul_left_comm, mul_comm √C, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h3.trans ?_) L.coe_nonneg
  gcongr

/-- Lipschitz functions of arguments that are close in normalised Euclidean norm have the same
limiting weighted averages, when the weights are bounded in mean square. -/
theorem tendsto_average_mul_sub_of_lipschitzWith {A : Type*} [Fintype A]
    {Φ : ∀ n, ι n → (A → ℝ) → ℝ} {L : ℝ≥0} (hΦ : ∀ n i, LipschitzWith L (Φ n i))
    {w : ∀ n, ι n → ℝ} {u v : A → ∀ n, ι n → ℝ}
    (huv : ∀ a, Tendsto (fun n => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (u a n i - v a n i) ^ 2))
      l (𝓝 0)) {C : ℝ} (hw : ∀ᶠ n in l, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, w n i ^ 2 ≤ C) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i, w n i * (Φ n i (fun a => u a n i) - Φ n i (fun a => v a n i))) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n => ∑ a, √C * L *
    √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (u a n i - v a n i) ^ 2)) ?_ ?_
  · filter_upwards [hw] with n hn
    exact abs_average_mul_sub_le_of_lipschitzWith (hΦ n) (w n) (fun a => u a n)
      (fun a => v a n) hn
  · simpa only [mul_zero, sum_const_zero] using
      tendsto_finsetSum univ fun a _ => (huv a).const_mul (√C * L)
