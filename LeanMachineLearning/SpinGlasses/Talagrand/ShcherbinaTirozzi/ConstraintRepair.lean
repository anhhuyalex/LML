/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.Combinatorics.IntegerVectorCount

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianAffineCover
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Repairing slightly violated half-space constraints

Let `g k`, `k < M`, be vectors of `ℝ^N` and write `S k y = N^{-1/2} ⟪g k, y⟫`. Suppose that the
constraints `t k ≤ S k y` can be solved with some room: for every small vector `v` there is `ρ` of
norm at most `R √N` with `t k + δ + v k ≤ S k ρ` for all `k`. If a point `y` violates the
constraints only slightly, in the sense that `∑ k, (t k - S k y)₊²` is at most a small multiple of
`N`, then a convex combination `(1 - l) y + l ρ` with a small `l` satisfies all of them.

After rounding, only `exp (o(N))` different points `ρ` are needed. The set of the slightly
violating points is therefore covered by few affine copies of the set of the solutions, and its
Gaussian measure exceeds that of the solutions by a small exponential factor at most.

The argument uses the convexity of the constraints. It replaces the comparison of soft and hard
constraints in Section 8.3 of Talagrand's book.

## Main results

* `SpinGlasses.exists_repair_of_sum_violation_sq_le`: the points `ρ`, indexed by vectors of natural
  numbers with a small sum.
* `SpinGlasses.exists_exp_neg_mul_stdGaussian_real_le_of_sum_violation_sq_le`: comparison of the
  Gaussian measures.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- One repaired constraint: if `x` is below the threshold `t` by at most `l (δ + v)`, then a convex
combination with a value `s ≥ t + δ + v` reaches the threshold. -/
private theorem le_convex_combination {l δ v t x s : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hx : t - x ≤ l * (δ + v)) (hv : 0 ≤ l * (δ + v)) (hs : t + δ + v ≤ s) :
    t ≤ (1 - l) * x + l * s := by
  have h1 := mul_le_mul_of_nonneg_left hs hl
  have h2 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hl1)
  have h3 := mul_nonneg hl hv
  linarith only [h1, h2, h3]

/-- **Repair of slightly violated constraints.** Suppose that for every `v` with
`∑ k, v k ^ 2 ≤ c² N` some `ρ` with `‖ρ‖² ≤ R² N` satisfies `t k + δ + v k ≤ N^{-1/2} ⟪g k, ρ⟫`.
Then there are points `r n` with `‖r n‖² ≤ R² N`, indexed by the vectors `n` of natural numbers,
such that every `y` with `∑ k, (t k - N^{-1/2} ⟪g k, y⟫)₊² ≤ η N` satisfies all the constraints
after a move to `(1 - l) y + l r n`, for some `n` with `∑ k, n k ≤ θ N`. Here `η ≤ θ (l δ)²` and
`η ≤ (l c)²`. -/
theorem exists_repair_of_sum_violation_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 ≤ N) {l δ c R η θ : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hδ : 0 < δ) (hη : η ≤ θ * (l * δ) ^ 2) (hη' : η ≤ (l * c) ^ 2)
    (t : ι → ℝ) (g : ι → E)
    (hsolve : ∀ v : ι → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * N →
      ∃ ρ : E, ‖ρ‖ ^ 2 ≤ R ^ 2 * N ∧ ∀ k, t k + δ + v k ≤ (Real.sqrt N)⁻¹ * ⟪g k, ρ⟫) :
    ∃ r : (ι → ℕ) → E, (∀ n, ‖r n‖ ^ 2 ≤ R ^ 2 * N) ∧
      ∀ y : E, ∑ k, max (t k - (Real.sqrt N)⁻¹ * ⟪g k, y⟫) 0 ^ 2 ≤ η * N →
        ∃ n : ι → ℕ, ((∑ k, n k : ℕ) : ℝ) ≤ θ * N ∧
          ∀ k, t k ≤ (Real.sqrt N)⁻¹ * ⟪g k, (1 - l) • y + l • r n⟫ := by
  have hex (n : ι → ℕ) : ∃ ρ : E, ‖ρ‖ ^ 2 ≤ R ^ 2 * N ∧ (∑ k, (δ * n k) ^ 2 ≤ c ^ 2 * N →
      ∀ k, t k + δ + δ * n k ≤ (Real.sqrt N)⁻¹ * ⟪g k, ρ⟫) := by
    by_cases h : ∑ k, (δ * n k) ^ 2 ≤ c ^ 2 * N
    · obtain ⟨ρ, h1, h2⟩ := hsolve (fun k => δ * n k) h
      exact ⟨ρ, h1, fun _ => h2⟩
    · exact ⟨0, by simpa using mul_nonneg (sq_nonneg R) hN, fun h' => absurd h' h⟩
  choose r hr hr' using hex
  refine ⟨r, hr, fun y hy => ?_⟩
  set a : ι → ℝ := fun k => max (t k - (Real.sqrt N)⁻¹ * ⟪g k, y⟫) 0 with ha
  have hlδ : 0 < l * δ := mul_pos hl hδ
  have ha0 (k : ι) : 0 ≤ a k := le_max_right _ _
  set n : ι → ℕ := fun k => ⌊a k / (l * δ)⌋₊ with hn
  have hn1 (k : ι) : l * (δ * n k) ≤ a k := by
    have := (le_div_iff₀ hlδ).1 (Nat.floor_le (div_nonneg (ha0 k) hlδ.le))
    linarith only [this]
  have hn2 (k : ι) : a k ≤ l * (δ + δ * n k) := by
    have := (div_lt_iff₀ hlδ).1 (Nat.lt_floor_add_one (a k / (l * δ)))
    linarith only [this]
  have hsq : l ^ 2 * ∑ k, (δ * n k) ^ 2 ≤ η * N := by
    refine le_trans ?_ hy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hn1 k) 2
  refine ⟨n, ?_, fun k => ?_⟩
  · have h1 : ((∑ k, n k : ℕ) : ℝ) ≤ ∑ k, (n k : ℝ) ^ 2 := by
      push_cast
      exact Finset.sum_le_sum fun k _ => by exact_mod_cast Nat.le_self_pow two_ne_zero (n k)
    have h2 : (l * δ) ^ 2 * ∑ k, (n k : ℝ) ^ 2 ≤ (l * δ) ^ 2 * (θ * N) := by
      have h3 : ∑ k, (δ * n k) ^ 2 = δ ^ 2 * ∑ k, (n k : ℝ) ^ 2 := by
        simp only [mul_pow, Finset.mul_sum]
      rw [h3] at hsq
      have h4 := mul_le_mul_of_nonneg_right hη hN
      linarith only [hsq, h4]
    exact h1.trans (le_of_mul_le_mul_left h2 (by positivity))
  · have h1 : ∑ k, (δ * n k) ^ 2 ≤ c ^ 2 * N := by
      have h4 := mul_le_mul_of_nonneg_right hη' hN
      exact le_of_mul_le_mul_left (a := l ^ 2) (by linarith only [hsq, h4]) (by positivity)
    have h2 := le_convex_combination hl.le hl1
      (((le_max_left _ _).trans (hn2 k) : t k - (Real.sqrt N)⁻¹ * ⟪g k, y⟫ ≤ _))
      (by positivity) (hr' n h1 k)
    refine h2.trans_eq ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring

/-- The choice of the constants: the proportion `l` of the move, the bound `θ` for the sum of the
integer vector, and the parameter `z` of the count. -/
private theorem exists_repair_constants (α₀ W : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l θ z : ℝ, 0 < l ∧ l < 1 ∧ 0 < θ ∧ 0 < z ∧ z < 1 ∧
      -Real.log (1 - l) + l * W / 2 - θ * Real.log z - α₀ * Real.log (1 - z) ≤ ε := by
  have hlog : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ => Real.log (1 - x)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ => -Real.log (1 - x) + x * W / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlog.neg.add ((hid.mul_const W).div_const 2)
  have h2 : Tendsto (fun x : ℝ => -(α₀ * Real.log (1 - x))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlog.const_mul α₀).neg
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨l, hl, hl1, hl0⟩ := ((h1.eventually (Iio_mem_nhds hε3)).and
    (hsmall.and self_mem_nhdsWithin)).exists
  obtain ⟨z, hz, hz1, hz0⟩ := ((h2.eventually (Iio_mem_nhds hε3)).and
    (hsmall.and self_mem_nhdsWithin)).exists
  have hz0' : (0 : ℝ) < z := hz0
  have hzlog : Real.log z < 0 := Real.log_neg hz0' hz1
  refine ⟨l, ε / 3 / -Real.log z, z, hl0, hl1, div_pos hε3 (neg_pos.2 hzlog), hz0', hz1, ?_⟩
  have h3 : ε / 3 / -Real.log z * Real.log z = -(ε / 3) := by
    have := hzlog.ne
    field_simp
  linarith only [hl, hz, h3]

/-- With the constants of `exists_repair_constants`, the losses of the comparison have the
exponential rate `ε`. -/
private theorem exp_neg_le_repair_factors {α₀ W ε l θ z : ℝ} (hl1 : l < 1) (hθ : 0 ≤ θ)
    (hz : 0 < z) (hz1 : z < 1)
    (h : -Real.log (1 - l) + l * W / 2 - θ * Real.log z - α₀ * Real.log (1 - z) ≤ ε) {N M : ℕ}
    (hM : (M : ℝ) ≤ α₀ * N) :
    Real.exp (-(ε * N)) ≤ (1 - l) ^ N * Real.exp (-(l * (W * N) / 2)) *
      (z ^ ⌊θ * N⌋₊ * (1 - z) ^ M) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h1l : 0 < 1 - l := sub_pos.2 hl1
  have h1z : 0 < 1 - z := sub_pos.2 hz1
  simp only [← Real.exp_natCast_mul_log h1l, ← Real.exp_natCast_mul_log hz,
    ← Real.exp_natCast_mul_log h1z, ← Real.exp_add, Real.exp_le_exp]
  have e1 := mul_le_mul_of_nonneg_left h hN
  have e2 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hθ hN))
    (neg_nonneg.2 (Real.log_neg hz hz1).le)
  have e3 := mul_le_mul_of_nonneg_right hM
    (neg_nonneg.2 (Real.log_nonpos h1z.le (sub_le_self _ hz.le)))
  linarith only [e1, e2, e3]

/-- The norm of the points towards which the slightly violating points are moved. -/
private theorem norm_sq_repair_point_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l b B R A N : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hb : 0 < b) (hbB : b⁻¹ ≤ B) (hN : 0 ≤ N)
    {r m m' : E} (hr : ‖r‖ ^ 2 ≤ R ^ 2 * N) (hm : ‖m‖ ^ 2 ≤ A * N)
    (hmm' : ‖m' - m‖ ^ 2 ≤ l ^ 2 * N) :
    ‖b⁻¹ • r - m + ((1 - l) / l) • (m' - m)‖ ^ 2 ≤ 3 * (B ^ 2 * R ^ 2 + A + 1) * N := by
  have h1 : ‖b⁻¹ • r - m + ((1 - l) / l) • (m' - m)‖ ≤
      ‖b⁻¹ • r‖ + ‖m‖ + ‖((1 - l) / l) • (m' - m)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖b⁻¹ • r‖ ^ 2 ≤ B ^ 2 * (R ^ 2 * N) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hb.le)]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hb.le) hbB 2) hr (sq_nonneg _) (sq_nonneg _)
  have h4 : ‖((1 - l) / l) • (m' - m)‖ ^ 2 ≤ N := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hl1) hl.le)]
    calc ((1 - l) / l) ^ 2 * ‖m' - m‖ ^ 2 ≤ ((1 - l) / l) ^ 2 * (l ^ 2 * N) :=
          mul_le_mul_of_nonneg_left hmm' (sq_nonneg _)
      _ = (1 - l) ^ 2 * N := by field_simp
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (sub_nonneg.2 hl1) (sub_le_self _ hl.le)) hN
      _ = N := one_mul N
  have h5 := sq_nonneg (‖b⁻¹ • r‖ - ‖m‖)
  have h6 := sq_nonneg (‖b⁻¹ • r‖ - ‖((1 - l) / l) • (m' - m)‖)
  have h7 := sq_nonneg (‖m‖ - ‖((1 - l) / l) • (m' - m)‖)
  linarith only [h2, h3, h4, h5, h6, h7, hm]

/-- **The slightly violating points have little more Gaussian measure than the solutions.** Fix
bounds `α₀, R, δ, c, A, B` and `ε > 0`. There are `0 < l < 1` and `η > 0`, depending only on them,
with the following property. Let `M ≤ α₀ N`, `b⁻¹ ≤ B`, `‖m‖² ≤ A N` and `‖m' - m‖² ≤ l² N`, and
suppose that the constraints `t k ≤ N^{-1/2} ⟪g k, y⟫` can be solved with margin `δ`, uniformly
over shifts of norm at most `c √N`, by points of norm at most `R √N`. If every point `x` of the
measurable set `D` violates the constraints at `y = b (x + m')` by at most `η N` in the sum of the
squares, then `exp (-ε N) γ(D) ≤ γ {x | ∀ k, t k ≤ N^{-1/2} ⟪g k, b (x + m)⟫}`. -/
theorem exists_exp_neg_mul_stdGaussian_real_le_of_sum_violation_sq_le {α₀ δ c R A B ε : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ l η : ℝ, 0 < l ∧ l < 1 ∧ 0 < η ∧ ∀ (N M : ℕ) (t : Fin M → ℝ) (g : Fin M → ℝ^N) (b : ℝ)
      (m m' : ℝ^N) (D : Set (ℝ^N)), (M : ℝ) ≤ α₀ * N → 0 < b → b⁻¹ ≤ B → ‖m‖ ^ 2 ≤ A * N →
      ‖m' - m‖ ^ 2 ≤ l ^ 2 * N →
      (∀ v : Fin M → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * N →
        ∃ ρ : ℝ^N, ‖ρ‖ ^ 2 ≤ R ^ 2 * N ∧ ∀ k, t k + δ + v k ≤ (Real.sqrt N)⁻¹ * ⟪g k, ρ⟫) →
      MeasurableSet D →
      (∀ x ∈ D, ∑ k, max (t k - (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m')⟫) 0 ^ 2 ≤ η * N) →
      Real.exp (-(ε * N)) * (stdGaussian (ℝ^N)).real D ≤
        (stdGaussian (ℝ^N)).real {x | ∀ k, t k ≤ (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫} := by
  set W : ℝ := 3 * (B ^ 2 * R ^ 2 + A + 1) with hW
  obtain ⟨l, θ, z, hl, hl1, hθ, hz, hz1, hconst⟩ := exists_repair_constants α₀ W hε
  refine ⟨l, min (θ * (l * δ) ^ 2) ((l * c) ^ 2), hl, hl1, by positivity,
    fun N M t g b m m' D hM hb hbB hm hmm' hsolve hD hviol => ?_⟩
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  obtain ⟨r, hr, hrep⟩ := exists_repair_of_sum_violation_sq_le hN hl hl1.le hδ (min_le_left _ _)
    (min_le_right _ _) t g hsolve
  set H : Set (ℝ^N) := {x | ∀ k, t k ≤ (Real.sqrt N)⁻¹ * ⟪g k, b • (x + m)⟫} with hH
  have hHm : MeasurableSet H := by
    simp only [hH, ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  set J := (Finset.range (⌊θ * N⌋₊ + 1)).biUnion (Finset.piAntidiag (Finset.univ : Finset (Fin M)))
    with hJ
  have hcover := mul_stdGaussian_real_le_card_mul_of_affine_cover (W := W * N) hl.le hl1 J
    (w := fun n => b⁻¹ • r n - m + ((1 - l) / l) • (m' - m))
    (fun n _ => norm_sq_repair_point_le hl hl1.le hb hbB hN (hr n) hm hmm') hD hHm
    fun x hx => by
      obtain ⟨n, hn, hn'⟩ := hrep _ (hviol x hx)
      refine ⟨n, Finset.mem_biUnion.2 ⟨∑ k, n k, Finset.mem_range.2 (Nat.lt_succ_iff.2
        (Nat.le_floor hn)), Finset.mem_piAntidiag.2 ⟨rfl, fun _ _ => Finset.mem_univ _⟩⟩,
        fun k => (hn' k).trans_eq ?_⟩
      congr 2
      have h1 : l * ((1 - l) / l) = 1 - l := mul_div_cancel₀ _ hl.ne'
      have h2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
      match_scalars
      · ring
      · linear_combination (-b) * h1
      · linear_combination (-l) * h2
      · linear_combination b * h1
  rw [finrank_euclideanSpace_fin] at hcover
  have hcount := Finset.card_biUnion_piAntidiag_mul_pow_le (ι := Fin M) ⌊θ * N⌋₊ hz.le hz1
  rw [← hJ, Fintype.card_fin] at hcount
  have h1l : 0 < 1 - l := sub_pos.2 hl1
  have h1z : 0 < 1 - z := sub_pos.2 hz1
  have hrate := exp_neg_le_repair_factors hl1 hθ.le hz hz1 hconst hM
  have hz2 : 0 < z ^ ⌊θ * N⌋₊ * (1 - z) ^ M := by positivity
  calc Real.exp (-(ε * N)) * (stdGaussian (ℝ^N)).real D
      ≤ (1 - l) ^ N * Real.exp (-(l * (W * N) / 2)) * (z ^ ⌊θ * N⌋₊ * (1 - z) ^ M) *
          (stdGaussian (ℝ^N)).real D := mul_le_mul_of_nonneg_right hrate measureReal_nonneg
    _ ≤ J.card * (stdGaussian (ℝ^N)).real H * (z ^ ⌊θ * N⌋₊ * (1 - z) ^ M) := by
        have := mul_le_mul_of_nonneg_right hcover hz2.le
        linarith only [this]
    _ ≤ 1 * (stdGaussian (ℝ^N)).real H := by
        have := mul_le_mul_of_nonneg_right hcount (measureReal_nonneg (μ := stdGaussian (ℝ^N))
          (s := H))
        linarith only [this]
    _ = (stdGaussian (ℝ^N)).real H := one_mul _

end SpinGlasses
