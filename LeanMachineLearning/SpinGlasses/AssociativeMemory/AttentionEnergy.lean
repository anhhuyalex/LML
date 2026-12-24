/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
public import TauCeti.Analysis.SpecialFunctions.Softmax.Attention

/-!
# The energy of a dense associative memory and the attention map

A memory with the patterns `ξ μ` in a real inner product space has the energy
`E x = ‖x‖² / 2 - (1 / λ) log ∑ μ, exp (λ ⟪ξ μ, x⟫)`. The update `T x` is the average of the
patterns with the softmax weights of the numbers `λ ⟪ξ μ, x⟫`. In coordinates this is one row of the
attention map of a transformer, in which the patterns are the keys and the values.

The gradient of the energy is `x - T x`. So `T` is a gradient step of size one, and its fixed points
are the critical points of the energy. The logarithm of the exponential sum is convex, so a step
lowers the energy by at least `‖T x - x‖² / 2`. The energy is bounded below, so the lengths of the
steps are square summable. This is the discrete time dynamics of Ramsauer et al. and of Lucibello
and Mézard. The proof does not use the concave-convex procedure.

## Main definitions

* `SpinGlasses.attentionEnergy`: the energy.
* `SpinGlasses.attentionUpdate`: the update.

## Main results

* `SpinGlasses.hasFDerivAt_attentionEnergy`: the gradient of the energy is `x - T x`.
* `SpinGlasses.attentionEnergy_attentionUpdate_le`: the energy decreases along the update.
* `SpinGlasses.summable_norm_sq_attentionUpdate_sub`: the steps are square summable.
* `SpinGlasses.norm_attentionUpdate_sub_le`: the update is close to a pattern if its softmax weight
  is close to one.
* `SpinGlasses.measureReal_exists_lt_norm_attentionUpdate_sub_le`: for random patterns, the
  probability that a step misses a pattern is at most the probability of a small softmax weight.
* `SpinGlasses.attention_eq_attentionUpdate`: the update is a row of the attention map.

## References

* H. Ramsauer et al., *Hopfield networks is all you need*, ICLR 2021.
* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.
-/

@[expose] public section

open Finset Filter MeasureTheory Real TauCeti
open scoped Topology RealInnerProductSpace

namespace SpinGlasses

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy `‖x‖² / 2 - (1 / λ) log ∑ μ, exp (λ ⟪ξ μ, x⟫)` of a dense associative memory with
the patterns `ξ μ`. -/
noncomputable def attentionEnergy (lam : ℝ) (ξ : κ → E) (x : E) : ℝ :=
  ‖x‖ ^ 2 / 2 - lam⁻¹ * log (∑ μ, exp (lam * ⟪ξ μ, x⟫))

theorem attentionEnergy_def (lam : ℝ) (ξ : κ → E) (x : E) :
    attentionEnergy lam ξ x = ‖x‖ ^ 2 / 2 - lam⁻¹ * log (∑ μ, exp (lam * ⟪ξ μ, x⟫)) := rfl

/-- The update of a dense associative memory: the average of the patterns `ξ μ` with the softmax
weights of `λ ⟪ξ μ, x⟫`. -/
noncomputable def attentionUpdate (lam : ℝ) (ξ : κ → E) (x : E) : E :=
  ∑ μ, softmax (fun μ => lam * ⟪ξ μ, x⟫) μ • ξ μ

theorem attentionUpdate_def (lam : ℝ) (ξ : κ → E) (x : E) :
    attentionUpdate lam ξ x = ∑ μ, softmax (fun μ => lam * ⟪ξ μ, x⟫) μ • ξ μ := rfl

/-- **The gradient of the energy** at `x` is `x - T x`, where `T` is the update. -/
theorem hasFDerivAt_attentionEnergy [Nonempty κ] {lam : ℝ} (hlam : lam ≠ 0) (ξ : κ → E) (x : E) :
    HasFDerivAt (attentionEnergy lam ξ) (innerSL ℝ (x - attentionUpdate lam ξ x)) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ)
  have h2 := (hasFDerivAt_log_sum_exp_inner (0 : κ → ℝ) (fun μ => lam • ξ μ) x).const_mul lam⁻¹
  simp only [Pi.zero_apply, zero_add, real_inner_smul_left] at h2
  refine ((h1.sub h2).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => by
    simp only [attentionEnergy_def, div_eq_mul_inv, Pi.sub_apply])
  have h3 : innerSL ℝ (attentionUpdate lam ξ x) = lam⁻¹ • ∑ μ, (exp (lam * ⟪ξ μ, x⟫) /
      ∑ μ, exp (lam * ⟪ξ μ, x⟫)) • innerSL ℝ (lam • ξ μ) := by
    ext y
    simp only [attentionUpdate_def, softmax_apply, coe_innerSL_apply, sum_inner,
      real_inner_smul_left, smul_apply, sum_apply,
      smul_eq_mul, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    field_simp
  rw [map_sub, h3]
  congr 1
  ext y
  simp

/-- A point is fixed by the update if and only if the derivative of the energy vanishes there. -/
theorem attentionUpdate_eq_self_iff [Nonempty κ] {lam : ℝ} (hlam : lam ≠ 0) (ξ : κ → E) (x : E) :
    attentionUpdate lam ξ x = x ↔ fderiv ℝ (attentionEnergy lam ξ) x = 0 := by
  rw [(hasFDerivAt_attentionEnergy hlam ξ x).fderiv, ← norm_eq_zero, innerSL_apply_norm,
    norm_eq_zero, sub_eq_zero, eq_comm]

/-- The energy at `y` is at most the value at `y` of a quadratic function that has the same value
and the same gradient at `x`. -/
theorem attentionEnergy_le_add [Nonempty κ] {lam : ℝ} (hlam : 0 < lam) (ξ : κ → E) (x y : E) :
    attentionEnergy lam ξ y ≤ attentionEnergy lam ξ x + (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 -
      ⟪attentionUpdate lam ξ x, y - x⟫ := by
  set p := softmax fun μ => lam * ⟪ξ μ, x⟫ with hp
  have hZ (z : E) : 0 < ∑ μ, exp (lam * ⟪ξ μ, z⟫) := by positivity
  have h1 : exp (∑ μ, p μ • (lam * ⟪ξ μ, y - x⟫)) ≤ ∑ μ, p μ • exp (lam * ⟪ξ μ, y - x⟫) :=
    convexOn_exp.map_sum_le (fun μ _ => (softmax_pos _ μ).le) (sum_softmax _)
      fun _ _ => Set.mem_univ _
  have h2 : ∑ μ, p μ • exp (lam * ⟪ξ μ, y - x⟫) =
      (∑ μ, exp (lam * ⟪ξ μ, y⟫)) / ∑ μ, exp (lam * ⟪ξ μ, x⟫) := by
    rw [sum_div]
    refine sum_congr rfl fun μ _ => ?_
    rw [hp, softmax_apply, smul_eq_mul, div_mul_eq_mul_div, ← exp_add, inner_sub_right]
    ring_nf
  have h3 : ∑ μ, p μ • (lam * ⟪ξ μ, y - x⟫) = lam * ⟪attentionUpdate lam ξ x, y - x⟫ := by
    rw [attentionUpdate_def, sum_inner, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [real_inner_smul_left, smul_eq_mul]
    ring
  rw [h2, h3, ← le_log_iff_exp_le (div_pos (hZ y) (hZ x)), log_div (hZ y).ne' (hZ x).ne'] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hlam).le
  rw [inv_mul_cancel_left₀ hlam.ne', mul_sub] at h4
  rw [attentionEnergy_def, attentionEnergy_def]
  linarith

/-- **The energy decreases along the update**, by at least half of the squared length of the
step. -/
theorem attentionEnergy_attentionUpdate_le [Nonempty κ] {lam : ℝ} (hlam : 0 < lam) (ξ : κ → E)
    (x : E) :
    attentionEnergy lam ξ (attentionUpdate lam ξ x) ≤
      attentionEnergy lam ξ x - ‖attentionUpdate lam ξ x - x‖ ^ 2 / 2 := by
  refine (attentionEnergy_le_add hlam ξ x (attentionUpdate lam ξ x)).trans_eq ?_
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- The energy is bounded below. -/
theorem neg_le_attentionEnergy [Nonempty κ] {lam C : ℝ} (hlam : 0 < lam) {ξ : κ → E}
    (hξ : ∀ μ, ‖ξ μ‖ ≤ C) (x : E) :
    -(C ^ 2 / 2 + lam⁻¹ * log (Fintype.card κ)) ≤ attentionEnergy lam ξ x := by
  have h1 : log (∑ μ, exp (lam * ⟪ξ μ, x⟫)) ≤ log (Fintype.card κ) + lam * (C * ‖x‖) := by
    rw [log_le_iff_le_exp (by positivity), exp_add, exp_log (Nat.cast_pos.2 Fintype.card_pos)]
    refine (sum_le_card_nsmul univ _ (exp (lam * (C * ‖x‖))) fun μ _ => ?_).trans_eq (by
      rw [card_univ, nsmul_eq_mul])
    gcongr
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hξ μ) (norm_nonneg x))
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hlam).le
  rw [mul_add, inv_mul_cancel_left₀ hlam.ne'] at h2
  rw [attentionEnergy_def]
  nlinarith [sq_nonneg (‖x‖ - C)]

/-- **The steps of the iterated update are square summable.** -/
theorem summable_norm_sq_attentionUpdate_sub [Nonempty κ] {lam : ℝ} (hlam : 0 < lam) (ξ : κ → E)
    (x : E) :
    Summable fun k : ℕ =>
      ‖(attentionUpdate lam ξ)^[k + 1] x - (attentionUpdate lam ξ)^[k] x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun μ => ‖ξ μ‖).bddAbove
  have hC' (μ : κ) : ‖ξ μ‖ ≤ C := hC (Set.mem_range_self μ)
  set y : ℕ → E := fun k => (attentionUpdate lam ξ)^[k] x with hy
  have hstep (k : ℕ) : ‖y (k + 1) - y k‖ ^ 2 ≤
      2 * (attentionEnergy lam ξ (y k) - attentionEnergy lam ξ (y (k + 1))) := by
    have h := attentionEnergy_attentionUpdate_le hlam ξ (y k)
    rw [← Function.iterate_succ_apply' (attentionUpdate lam ξ) k x] at h
    linarith
  refine summable_of_sum_range_le (c := 2 * (attentionEnergy lam ξ (y 0) +
    (C ^ 2 / 2 + lam⁻¹ * log (Fintype.card κ)))) (fun _ => sq_nonneg _) fun n => ?_
  refine (sum_le_sum fun k _ => hstep k).trans ?_
  rw [← mul_sum, sum_range_sub' (fun k => attentionEnergy lam ξ (y k))]
  linarith [neg_le_attentionEnergy hlam hC' (y n)]

/-- The lengths of the steps of the iterated update tend to zero. -/
theorem tendsto_norm_attentionUpdate_sub [Nonempty κ] {lam : ℝ} (hlam : 0 < lam) (ξ : κ → E)
    (x : E) :
    Tendsto (fun k : ℕ => ‖(attentionUpdate lam ξ)^[k + 1] x - (attentionUpdate lam ξ)^[k] x‖)
      atTop (𝓝 0) := by
  have h := (summable_norm_sq_attentionUpdate_sub hlam ξ x).tendsto_atTop_zero.sqrt
  simpa only [sqrt_sq (norm_nonneg _), sqrt_zero] using h

/-- If the softmax weight of the pattern `ν` is close to one, then the update is close to `ν`. -/
theorem norm_attentionUpdate_sub_le [Nonempty κ] (lam : ℝ) {ξ : κ → E} {C : ℝ}
    (hξ : ∀ μ, ‖ξ μ‖ ≤ C) (x : E) (ν : κ) :
    ‖attentionUpdate lam ξ x - ξ ν‖ ≤ 2 * C * (1 - softmax (fun μ => lam * ⟪ξ μ, x⟫) ν) := by
  classical
  set p := softmax fun μ => lam * ⟪ξ μ, x⟫
  have hp : ∑ μ, p μ = 1 := sum_softmax _
  have h1 : attentionUpdate lam ξ x - ξ ν = ∑ μ, p μ • (ξ μ - ξ ν) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul, attentionUpdate_def, p]
  have h2 := add_sum_erase univ p (mem_univ ν)
  rw [h1, ← add_sum_erase univ _ (mem_univ ν), sub_self, smul_zero, zero_add]
  calc ‖∑ μ ∈ univ.erase ν, p μ • (ξ μ - ξ ν)‖ ≤ ∑ μ ∈ univ.erase ν, p μ * (2 * C) := by
        refine norm_sum_le_of_le _ fun μ _ => ?_
        rw [norm_smul, norm_of_nonneg (softmax_pos _ μ).le]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (softmax_pos _ μ).le
        linarith [hξ μ, hξ ν]
    _ = 2 * C * (1 - p ν) := by
        rw [← sum_mul, show ∑ μ ∈ univ.erase ν, p μ = 1 - p ν by linarith]
        ring

/-- **Retrieval by one step of the attention map.** Let the patterns and the queries `x ω ν` be
random, and let the norms of the patterns be at most `C`. The update of the query `x ω ν` has a
distance larger than `2 C δ` from the pattern `ν` only if the softmax weight of this pattern is
smaller than `1 - δ`. So the bounds for the softmax weights, for example
`measureReal_pi_exists_softmax_le`, are bounds for the error of one step. -/
theorem measureReal_exists_lt_norm_attentionUpdate_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (lam : ℝ) {ξ x : Ω → κ → E} {C : ℝ}
    (hξ : ∀ᵐ ω ∂P, ∀ μ, ‖ξ ω μ‖ ≤ C) (A : Finset κ) (δ : ℝ) :
    P.real {ω | ∃ ν ∈ A, 2 * C * δ < ‖attentionUpdate lam (ξ ω) (x ω ν) - ξ ω ν‖} ≤
      P.real {ω | ∃ ν ∈ A, softmax (fun μ => lam * ⟪ξ ω μ, x ω ν⟫) ν ≤ 1 - δ} := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hξ] with ω hω
  rintro ⟨ν, hA, hν⟩
  have := Nonempty.intro ν
  refine ⟨ν, hA, not_lt.1 fun h => hν.not_ge ?_⟩
  exact (norm_attentionUpdate_sub_le lam hω (x ω ν) ν).trans
    (mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg zero_le_two ((norm_nonneg _).trans (hω ν))))

/-- **The update is a row of the attention map** of `TauCeti.attention`, for which the query is
`λ √d x` and the patterns are the keys and the values. The factor `√d` cancels the scale of the
scores. -/
theorem attention_eq_attentionUpdate {d : Type*} [Fintype d] [Nonempty d] (lam : ℝ)
    (ξ : κ → EuclideanSpace ℝ d) (x : EuclideanSpace ℝ d) {n : Type*} (i : n) :
    attention (fun _ => (lam * √(Fintype.card d)) • x.ofLp) (fun μ => (ξ μ).ofLp)
      (fun μ => (ξ μ).ofLp) i = (attentionUpdate lam ξ x).ofLp := by
  have hd : √(Fintype.card d : ℝ) ≠ 0 := by positivity
  have h : attentionScores (fun _ : n => (lam * √(Fintype.card d)) • x.ofLp)
      (fun μ => (ξ μ).ofLp) i = fun μ => lam * ⟪ξ μ, x⟫ := by
    ext μ
    rw [attentionScores_apply, smul_dotProduct, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    field_simp
  rw [attention_def, attentionProbs_def, h, attentionUpdate_def, WithLp.ofLp_sum]
  rfl

end SpinGlasses
