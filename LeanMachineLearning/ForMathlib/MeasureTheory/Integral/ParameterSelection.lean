/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TsumNonneg
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Choosing parameters at which averaged statements hold

A statement that holds on average over a random parameter `x` holds for some value of `x`. If one
function `A` has to stay near its mean and another function `Δ ≥ 0` has to be small, the first
moment method for `A + r Δ` gives one value of `x` for both. The sequence version treats countably
many functions at once.

## Main declarations

* `MeasureTheory.exists_le_integral_add_mul_and_le`: one function `Δ`.
* `MeasureTheory.exists_forall_tendsto_of_tendsto_integral_abs`: a sequence of probability spaces
  and countably many functions whose absolute means tend to zero.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Lemma 3.3.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- **A choice of parameters, one function.**  Let `A` be bounded below by `m`, let `Δ ≥ 0`, and let
`p` hold almost surely.  For every weight `r > 0` there is a point `x` with `p x` at which `A` is at
most `𝔼 A + r 𝔼 Δ` and `Δ` is at most `𝔼 Δ + (𝔼 A - m) / r`. -/
theorem exists_le_integral_add_mul_and_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A Δ : X → ℝ} (hA : Integrable A μ) (hΔ : Integrable Δ μ)
    (hΔ0 : ∀ x, 0 ≤ Δ x) {m : ℝ} (hm : ∀ x, m ≤ A x) {r : ℝ} (hr : 0 < r) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) :
    ∃ x, p x ∧ A x ≤ (∫ y, A y ∂μ) + r * ∫ y, Δ y ∂μ ∧
      Δ x ≤ (∫ y, Δ y ∂μ) + ((∫ y, A y ∂μ) - m) / r := by
  have hint : Integrable (fun x => A x + r * Δ x) μ := hA.add (hΔ.const_mul r)
  have hpos := measure_le_integral_pos (μ := μ) hint
  obtain ⟨x, hx, hpx⟩ := ((frequently_ae_iff.2 hpos.ne').and_eventually hp).exists
  rw [integral_add hA (hΔ.const_mul r), integral_const_mul] at hx
  refine ⟨x, hpx, by linarith [mul_nonneg hr.le (hΔ0 x)], ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith [hm x]

/-- **A choice of parameters, countably many functions** (Panchenko, Lemma 3.3).  For every `k` let
`A k` be a function on a probability space `X k`, bounded below by `m` and with mean at most `M`, and
let the means of `|D j k|` tend to `0` as `k → ∞`, for every `j`.  Then there are points `x k` at
which `A k` exceeds its mean by at most `δ k → 0` and at which `D j k (x k) → 0` for every `j`.  The
points can be chosen in sets `{x | p k x}` of full measure. -/
theorem exists_forall_tendsto_of_tendsto_integral_abs {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    {μ : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (μ k)] {A : ∀ k, X k → ℝ}
    (hA : ∀ k, Integrable (A k) (μ k)) {m M : ℝ} (hm : ∀ k x, m ≤ A k x)
    (hM : ∀ k, ∫ x, A k x ∂μ k ≤ M) {D : ℕ → ∀ k, X k → ℝ}
    (hD : ∀ j k, Integrable (D j k) (μ k))
    (hlim : ∀ j, Tendsto (fun k => ∫ x, |D j k x| ∂μ k) atTop (𝓝 0)) {p : ∀ k, X k → Prop}
    (hp : ∀ k, ∀ᵐ x ∂μ k, p k x) :
    ∃ (x : ∀ k, X k) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      (∀ k, p k (x k) ∧ A k (x k) ≤ (∫ y, A k y ∂μ k) + δ k) ∧
      ∀ j, Tendsto (fun k => D j k (x k)) atTop (𝓝 0) := by
  -- one function `S k` controls all the functions `D j k`
  let F : ℕ → ∀ k, X k → ℝ := fun j k x => (1 / 2) ^ j * min 1 |D j k x|
  have hF0 : ∀ j k x, 0 ≤ F j k x := fun j k x => by positivity
  have hF1 : ∀ j k x, F j k x ≤ (1 / 2) ^ j := fun j k x =>
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hgeo : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j := summable_geometric_two
  have hFs : ∀ k x, Summable fun j => F j k x := fun k x =>
    .of_nonneg_of_le (fun j => hF0 j k x) (fun j => hF1 j k x) hgeo
  have hFi : ∀ j k, Integrable (F j k) (μ k) := fun j k =>
    (((integrable_const (1 : ℝ)).inf (hD j k).abs)).const_mul _
  have hFl : ∀ j k, ∫ x, F j k x ∂μ k ≤ (1 / 2) ^ j := fun j k =>
    (integral_mono (hFi j k) (integrable_const _) (hF1 j k)).trans_eq (by simp)
  have hsum : ∀ k, Summable fun j => ∫ x, ‖F j k x‖ ∂μ k := fun k => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 _ _ _)]
    exact .of_nonneg_of_le (fun j => integral_nonneg (hF0 j k)) (fun j => hFl j k) hgeo
  have hS : ∀ k, Integrable (fun x => ∑' j, F j k x) (μ k) := fun k =>
    (ae_summable_and_integrable_tsum_of_summable_integral_norm (fun j => hFi j k) (hsum k)).2
  have hSint : ∀ k, ∫ x, ∑' j, F j k x ∂μ k = ∑' j, ∫ x, F j k x ∂μ k := fun k =>
    (integral_tsum_of_summable_integral_norm (fun j => hFi j k) (hsum k)).symm
  have hSlim : Tendsto (fun k => ∫ x, ∑' j, F j k x ∂μ k) atTop (𝓝 0) := by
    simp only [hSint]
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    refine tendsto_tsum_of_dominated_convergence hgeo (fun j => ?_) (.of_forall fun k j => ?_)
    · refine squeeze_zero (fun k => integral_nonneg (hF0 j k)) (fun k => integral_mono (hFi j k)
        (hD j k).abs fun x => ?_) (hlim j)
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (min_le_right _ _)
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hF0 j k))]
      exact hFl j k
  set ε : ℕ → ℝ := fun k => ∫ x, ∑' j, F j k x ∂μ k
  have hε0 : ∀ k, 0 ≤ ε k := fun k => integral_nonneg fun x => tsum_nonneg fun j => hF0 j k x
  let δ : ℕ → ℝ := fun k => √(ε k + 1 / ((k : ℝ) + 1))
  have hpos : ∀ k, 0 < ε k + 1 / ((k : ℝ) + 1) := fun k =>
    add_pos_of_nonneg_of_pos (hε0 k) (by positivity)
  have hδ0 : ∀ k, 0 < δ k := fun k => Real.sqrt_pos.2 (hpos k)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := (hSlim.add tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
    rwa [add_zero, Real.sqrt_zero] at this
  choose x hpx hx1 hx2 using fun k => exists_le_integral_add_mul_and_le (hA k) (hS k)
    (fun x => tsum_nonneg fun j => hF0 j k x) (hm k) (inv_pos.2 (hδ0 k)) (hp k)
  refine ⟨x, δ, hδ, fun k => ⟨hpx k, (hx1 k).trans ?_⟩, fun j => ?_⟩
  · gcongr
    rw [inv_mul_le_iff₀ (hδ0 k), ← sq, Real.sq_sqrt (hpos k).le]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  · have hSx : Tendsto (fun k => ∑' j, F j k (x k)) atTop (𝓝 0) := by
      have hlim' := hSlim.add (hδ.const_mul (M - m))
      rw [mul_zero, add_zero] at hlim'
      refine squeeze_zero (fun k => tsum_nonneg fun j => hF0 j k _) (fun k => ?_) hlim'
      have h := hx2 k
      rw [div_inv_eq_mul] at h
      have := mul_le_mul_of_nonneg_right (sub_le_sub_right (hM k) m) (hδ0 k).le
      exact h.trans (by gcongr)
    have h1 : Tendsto (fun k => min 1 |D j k (x k)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        (by simpa using hSx.const_mul ((2 : ℝ) ^ j))
      have := (hFs k (x k)).le_tsum j fun i _ => hF0 i k _
      calc min 1 |D j k (x k)| = 2 ^ j * F j k (x k) := by
            simp only [F, ← mul_assoc, ← mul_pow]
            norm_num
        _ ≤ _ := by gcongr
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h1.congr' ?_)
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with k hk
    exact min_eq_right ((min_lt_iff.1 hk).resolve_left (lt_irrefl _)).le

end MeasureTheory
