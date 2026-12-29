/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.SymmetricHalfspaces
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.CriticalDensity
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

/-!
# The spherical perceptron with threshold zero: the exact count

For the threshold `τ = 0` the probability that `M` Gaussian half-spaces in dimension `N` have a
common point other than the origin is known exactly for all `M ≥ 1` and `N` (Wendel, Cover). It is
`2 ^ (-(M - 1)) ∑ k < N, (M - 1).choose k`. This file deduces that it tends to one for `M / N → α`
with `α < 2`, and to zero for `α > 2`, and that it is equal to `1 / 2` for `M = 2 N`. The value `2`
is the critical density `gardnerCriticalDensity 0` of the replica-symmetric formula.

## Main results

* `SpinGlasses.measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq`: the formula.
* `SpinGlasses.measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq_half`: the value at
  `M = 2 N`.
* `SpinGlasses.tendsto_measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_one` and
  `SpinGlasses.tendsto_measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_zero`: the
  limits below and above the critical density.

## References

* J. G. Wendel, *A problem in geometric probability*, Math. Scand. 11 (1962), 109-111.
* T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition*, IEEE Trans. Electronic Computers 14 (1965), 326-334.
* E. Gardner, *The space of interactions in neural network models*, J. Phys. A 21 (1988), 257-270.
-/

public section

open Filter MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- **Wendel's theorem for Gaussian half-spaces.** With probability `2 ^ (-n) ∑ k < N, n.choose k`,
the closed half-spaces of `n + 1` independent standard Gaussian vectors in dimension `N` have a
common point other than the origin. -/
theorem measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => stdGaussian E).real
        {g | ∃ y ≠ 0, ∀ k, 0 ≤ ⟪g k, y⟫} =
      (∑ k ∈ Finset.range (finrank ℝ E), n.choose k : ℕ) / 2 ^ n := by
  have hac : stdGaussian E ≪ volume := by
    have h := map_inv_sqrt_smul_stdGaussian_eq_tilted_volume (E := E) one_pos
    simp only [Real.sqrt_one, inv_one, one_smul, Measure.map_id'] at h
    exact h ▸ tilted_absolutelyContinuous _ _
  have hnull (W : Submodule ℝ E) (hW : W ≠ ⊤) : stdGaussian E W = 0 :=
    hac (Measure.addHaar_submodule volume W hW)
  have hneg : (stdGaussian E).map (fun x => -x) = stdGaussian E := by
    simp
  rw [← measureReal_pi_exists_forall_inner_pos_eq (fun _ : Fin (n + 1) => stdGaussian E)
    (fun _ => hneg) fun _ => hnull]
  refine measureReal_congr ?_
  filter_upwards [ae_pi_linearIndepOn (fun _ : Fin (n + 1) => stdGaussian E) fun _ => hnull]
    with g hg
  refine ⟨fun ⟨y, hy, h⟩ => exists_forall_inner_pos_of_forall_inner_nonneg hg hy h,
    fun ⟨y, h⟩ => ⟨y, ?_, fun k => (h k).le⟩⟩
  rintro rfl
  simpa using h 0

/-- With `2 N` half-spaces in dimension `N`, the probability is exactly `1 / 2`. -/
theorem measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq_half {N : ℕ}
    (hN : 0 < N) :
    (Measure.pi fun _ : Fin (2 * N) => stdGaussian (ℝ^N)).real
      {g | ∃ y ≠ 0, ∀ k, 0 ≤ ⟪g k, y⟫} = 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h := measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq
    (E := ℝ^(m + 1)) (2 * m + 1)
  rw [finrank_euclideanSpace_fin, Nat.sum_range_choose_halfway] at h
  refine h.trans ?_
  rw [pow_succ, pow_mul]
  norm_num
  field_simp

variable {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {α : ℝ}

/-- **Above the critical density `2` there is no solution.** If `M / N` tends to `α > 2`, the
probability that the `M` half-spaces have a common point other than the origin tends to zero. -/
theorem tendsto_measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_zero
    (hN : Tendsto N l atTop) (hα : gardnerCriticalDensity 0 < α)
    (hM : Tendsto (fun j => (M j : ℝ) / N j) l (𝓝 α)) :
    Tendsto (fun j => (Measure.pi fun _ : Fin (M j) => stdGaussian (ℝ^(N j))).real
      {g | ∃ y ≠ 0, ∀ k, 0 ≤ ⟪g k, y⟫}) l (𝓝 0) := by
  rw [gardnerCriticalDensity_zero] at hα
  obtain ⟨a, ha, haα⟩ : ∃ a : ℝ, 0 < a ∧ 2 + 2 * a < α :=
    ⟨(α - 2) / 4, by linarith only [hα], by linarith only [hα]⟩
  have hNr : Tendsto (fun j => (N j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (g := fun j =>
    Real.exp (-(a ^ 2 / (2 * (a + 2)) * N j))) ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hNr.const_mul_atTop (by positivity)))
  filter_upwards [hM.eventually (lt_mem_nhds haα), hNr.eventually (eventually_ge_atTop (1 / a)),
    hN.eventually (eventually_gt_atTop 0)] with j hj hj2 hj0
  have hN0 : (0 : ℝ) < N j := by exact_mod_cast hj0
  rw [lt_div_iff₀ hN0] at hj
  rw [div_le_iff₀ ha] at hj2
  obtain ⟨n, hn⟩ : ∃ n, M j = n + 1 := ⟨M j - 1, by
    have : (0 : ℝ) < M j := lt_trans (by positivity) hj
    have : 0 < M j := by exact_mod_cast this
    omega⟩
  rw [hn] at hj ⊢
  push_cast at hj
  have hx : a * N j ≤ n - 2 * N j := by linarith only [hj, hj2]
  have haN : 0 < a * N j := mul_pos ha hN0
  have h2N : 2 * N j ≤ n := by
    have : (2 : ℝ) * N j ≤ n := by linarith only [hx, haN]
    exact_mod_cast this
  rw [measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq, finrank_euclideanSpace_fin]
  refine (Nat.sum_range_choose_div_two_pow_le h2N).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hn0 : (0 : ℝ) < n := by linarith only [hx, haN, hN0]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set x : ℝ := n - 2 * N j with hxdef
  have hnx : (n : ℝ) = x + 2 * N j := by rw [hxdef]; ring
  have hx0 : 0 < x := haN.trans_le hx
  rw [hnx]
  have h1 := mul_le_mul hx hx haN.le hx0.le
  have h2 := mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le hx0.le)
  nlinarith only [h1, h2]

/-- **Below the critical density `2` there are solutions.** If `M / N` tends to `α < 2`, the
probability that the `M` half-spaces have a common point other than the origin tends to one. -/
theorem tendsto_measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_one
    (hN : Tendsto N l atTop) (hα : α < gardnerCriticalDensity 0)
    (hM : Tendsto (fun j => (M j : ℝ) / N j) l (𝓝 α)) :
    Tendsto (fun j => (Measure.pi fun _ : Fin (M j) => stdGaussian (ℝ^(N j))).real
      {g | ∃ y ≠ 0, ∀ k, 0 ≤ ⟪g k, y⟫}) l (𝓝 1) := by
  rw [gardnerCriticalDensity_zero] at hα
  obtain ⟨a, ha, haα⟩ : ∃ a : ℝ, 0 < a ∧ α < 2 - 2 * a :=
    ⟨(2 - α) / 4, by linarith only [hα], by linarith only [hα]⟩
  have hNr : Tendsto (fun j => (N j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlim : Tendsto (fun j => 1 - Real.exp (-(a ^ 2 / 4 * N j))) l (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hNr.const_mul_atTop (by positivity : 0 < a ^ 2 / 4))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => measureReal_le_one)
  filter_upwards [hM.eventually (gt_mem_nhds haα), hNr.eventually (eventually_ge_atTop (1 / a)),
    hN.eventually (eventually_gt_atTop 0)] with j hj hj2 hj0
  have hN0 : (0 : ℝ) < N j := by exact_mod_cast hj0
  have hexp : 0 < Real.exp (-(a ^ 2 / 4 * N j)) := Real.exp_pos _
  rw [div_lt_iff₀ hN0] at hj
  rw [div_le_iff₀ ha] at hj2
  rcases Nat.eq_zero_or_pos (M j) with h0 | h0
  · have : Nonempty (Fin (N j)) := ⟨⟨0, hj0⟩⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : ℝ^(N j))
    have huniv : {g : Fin (M j) → ℝ^(N j) | ∃ y ≠ 0, ∀ k, 0 ≤ ⟪g k, y⟫} = Set.univ :=
      Set.eq_univ_of_forall fun g => ⟨y, hy, fun k => absurd k.isLt (by omega)⟩
    rw [huniv, probReal_univ]
    linarith only [hexp]
  obtain ⟨n, hn⟩ : ∃ n, M j = n + 1 := ⟨M j - 1, by omega⟩
  rw [hn] at hj ⊢
  push_cast at hj
  rw [measureReal_pi_stdGaussian_exists_ne_zero_forall_inner_nonneg_eq, finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨m, hm⟩ : ∃ m, N j = m + 1 := ⟨N j - 1, by omega⟩
    rw [hm, Finset.sum_range_succ', ← hm]
    simpa using hexp.le
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have haN : 0 < a * N j := mul_pos ha hN0
  have hy : a * N j ≤ 2 * N j - 2 - n := by linarith only [hj, hj2]
  rcases le_or_gt (N j) (n + 1) with hNn | hNn
  · have h1 := Nat.one_sub_sum_range_choose_div_two_pow_le (n := n) (N := N j) (by
      have : (n : ℝ) + 2 ≤ 2 * N j := by linarith only [hy, haN]
      exact_mod_cast this) hNn
    have h2 : a ^ 2 / 4 * N j ≤ (2 * N j - 2 - n) ^ 2 / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul hy hy haN.le (haN.le.trans hy)
      have h4 : (n : ℝ) ≤ 2 * N j := by linarith only [hy, haN]
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg a) hN0.le)
      nlinarith only [h3, h5]
    linarith only [h1, Real.exp_le_exp.2 (neg_le_neg h2)]
  · have h1 : (2 : ℕ) ^ n ≤ ∑ k ∈ Finset.range (N j), n.choose k := by
      rw [← Nat.sum_range_choose]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hNn.le)
    have h2 : (1 : ℝ) ≤ (∑ k ∈ Finset.range (N j), n.choose k : ℕ) / 2 ^ n :=
      (one_le_div (by positivity)).2 (by exact_mod_cast h1)
    linarith only [h2, hexp]

end SpinGlasses
