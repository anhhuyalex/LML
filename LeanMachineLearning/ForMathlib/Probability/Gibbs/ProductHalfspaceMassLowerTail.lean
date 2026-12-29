/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceMassLowerTail
import LeanMachineLearning.ForMathlib.Probability.Concentration.ProductSmallBall
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection

/-!
# The mass of a random half-space for measures with a density with respect to a product measure

Let `G` be a probability measure on `ι → ℝ` with `G ≤ (∏ i, π i) / b`, where the probability
measures `π i` have bounded densities and Gaussian tails, and `b ≥ exp (-κ n)` for `n = |ι|`. For
example, `G` is a Gibbs measure whose energy is bounded by `κ n`. Let `x` have independent
coordinates with mean `0`. This file bounds the probability that the mass
`G {σ | τ ≤ n ^ (-1/2) σ ⬝ᵥ x}` is smaller than `exp (-l)`, for `K ≤ l ≤ n / K`. The number `K` does
not depend on `G`, `n` and the law of `x`.

The general bounds for the lower tail need a bound for the norm of `σ` and a bound for the
probability that two independent points of `G` are close. Both follow from the bounds for the
product measure, which are exponentially small with any given rate.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_halfspace_pi_le_rpow`: a polynomial tail, for third
  absolute moments at most `m` and variance `1`.
* `ProbabilityTheory.exists_forall_measureReal_halfspace_pi_le_exp_of_hasSubgaussianMGF`: an
  exponential tail, for sub-Gaussian coordinates.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- The bound for small balls of truncated normalized points, from the bound for small balls. -/
private theorem measureReal_sum_sq_clip_sub_le {ι : Type*} [Fintype ι] {π : ι → Measure ℝ}
    {R θ B N : ℝ} (hN : 0 < N) {I : Finset ι} (t : ι → ℝ)
    (h : ∀ c : ι → ℝ, (Measure.pi π).real
      {w | ∑ i ∈ I, (max (-R) (min R (w i)) - c i) ^ 2 ≤ θ * N ^ 2} ≤ B) :
    (Measure.pi π).real {w | ∑ i ∈ I, (max (-(R / N)) (min (R / N) (N⁻¹ * t i)) -
      max (-(R / N)) (min (R / N) (N⁻¹ * w i))) ^ 2 ≤ θ} ≤ B := by
  have e (y : ℝ) : max (-(R / N)) (min (R / N) (N⁻¹ * y)) = N⁻¹ * max (-R) (min R y) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hN.le), mul_min_of_nonneg _ _ (inv_nonneg.2 hN.le)]
    ring_nf
  refine (congrArg _ (congrArg _ (funext fun w => propext ?_))).trans_le
    (h fun i => max (-R) (min R (t i)))
  have h1 : ∑ i ∈ I, (N⁻¹ * max (-R) (min R (t i)) - N⁻¹ * max (-R) (min R (w i))) ^ 2 =
      (∑ i ∈ I, (max (-R) (min R (w i)) - max (-R) (min R (t i))) ^ 2) / N ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  simp only [e, h1, div_le_iff₀ (pow_pos hN 2)]

/-- **The two conditions of the bounds for the lower tail.** For every probability measure
`G ≤ (∏ i, π i) / b`, the normalized point `n ^ (-1/2) σ` has a bounded norm, and the truncations of
two independent normalized points are not close on any set of at least `n / 2` coordinates, outside
events of probability at most `exp (-n)`. -/
private theorem exists_forall_norm_and_small_ball_le {s : ℝ} (C : ℝ) (D : ℝ≥0) (κ : ℝ)
    (hs : 0 < s) : ∃ d θ R : ℝ, 0 < d ∧ 0 < θ ∧ ∀ {ι : Type*} [Fintype ι] {π : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] {b : ℝ} {G : Measure (ι → ℝ)} [IsProbabilityMeasure G],
      0 < Fintype.card ι → (∀ i, π i ≤ D • volume) →
      (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) → 0 < b → -Real.log b ≤ κ * Fintype.card ι →
      (∀ S, G.real S ≤ (Measure.pi π).real S / b) →
      G.real {σ | d < ((√(Fintype.card ι))⁻¹ • σ) ⬝ᵥ ((√(Fintype.card ι))⁻¹ • σ)} ≤
        Real.exp (-(1 * Fintype.card ι)) ∧
      (∀ x y, |max (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι)) x) -
        max (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι)) y)| ≤
          2 * (R / √(Fintype.card ι))) ∧
      ∀ I : Finset ι, (1 - 1 / 2 : ℝ) * Fintype.card ι ≤ I.card →
        (G.prod G).real {q | ∑ i ∈ I,
          (max (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι))
              (((√(Fintype.card ι))⁻¹ • q.1) i)) -
            max (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι))
              (((√(Fintype.card ι))⁻¹ • q.2) i))) ^ 2 ≤ θ} ≤
          Real.exp (-(1 * Fintype.card ι)) := by
  obtain ⟨p, hp, θ, hθ, hball⟩ := exists_forall_measureReal_sum_sq_sub_le_mul_card_le
    (ρ := 1 / 2) D (κ + 1) (by norm_num)
  obtain ⟨R, hR0, hR⟩ := exists_forall_measureReal_lt_abs_le_of_integral_exp_sq C hs hp
  refine ⟨max 1 ((κ + 1 + C) / s), θ, R, by positivity, hθ, ?_⟩
  intro ι _ π _ b G _ hn hD hi hC hb hbκ hG
  have hn1 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  have hbe : Real.exp (-((κ + 1) * Fintype.card ι)) / b ≤ Real.exp (-(1 * Fintype.card ι)) := by
    rw [div_le_iff₀ hb]
    calc _ ≤ Real.exp (-(1 * Fintype.card ι) + Real.log b) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hb]
  have hN : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hn1
  have hsq : √(Fintype.card ι : ℝ) ^ 2 = Fintype.card ι := Real.sq_sqrt hn1.le
  refine ⟨((hG _).trans (div_le_div_of_nonneg_right ((measureReal_mono fun σ hσ => ?_).trans
    (measureReal_mul_card_le_sum_sq_le hs hi hC (κ + 1))) hb.le)).trans hbe, fun x y => ?_,
    fun I hI => measureReal_prod_le_of_forall_measureReal_le ?_ fun t =>
      ((hG _).trans (div_le_div_of_nonneg_right (measureReal_sum_sq_clip_sub_le hN t fun c => ?_)
        hb.le)).trans hbe⟩
  · rw [mem_ofPred_eq] at hσ
    have h1 := (le_max_right 1 _).trans_lt hσ
    have e : (√(Fintype.card ι : ℝ))⁻¹ * (√(Fintype.card ι : ℝ))⁻¹ = (Fintype.card ι : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, hsq]
    rw [smul_dotProduct, dotProduct_smul, smul_smul, e] at h1
    replace h1 := (lt_inv_mul_iff₀ hn1).1 h1
    rw [mul_comm] at h1
    simpa only [mem_ofPred_eq, dotProduct, ← sq] using h1.le
  · have hr : 0 ≤ R / √(Fintype.card ι) := by positivity
    have h1 (z : ℝ) := le_max_left (-(R / √(Fintype.card ι))) (min (R / √(Fintype.card ι)) z)
    have h2 (z : ℝ) := max_le (neg_le_self hr) (min_le_left (R / √(Fintype.card ι)) z)
    exact abs_le.2 ⟨by linarith [h1 x, h2 y], by linarith [h1 y, h2 x]⟩
  · refine measurableSet_le (Finset.measurable_fun_sum _ fun i _ => ?_) measurable_const
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  · rw [hsq]
    refine hball hD (fun _ => measurable_const.max (measurable_const.min measurable_id))
      (fun i => (measureReal_mono fun x hx => ?_).trans (hR (hi i) (hC i))) c I hI
    rw [mem_ofPred_eq] at hx ⊢
    by_contra hxR
    obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 hxR)
    exact hx (by rw [id_eq, min_eq_right h2, max_eq_right h1])

/-- If there is a number in `[K, n / K]` for a `K ≥ 1`, then `n > 0`. -/
private theorem card_pos_of_mem_Icc {K l : ℝ} {n : ℕ} (hK : 1 ≤ K) (hl : l ∈ Icc K (n / K)) :
    0 < n := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := hl.1.trans hl.2
  rw [h, Nat.cast_zero, zero_div] at h1
  linarith

/-- **A polynomial bound of the lower tail of the mass of a random half-space**, for all probability
measures `G ≤ (∏ i, π i) / b` with `b ≥ exp (-κ n)`. The `π i` have densities of at most `D`, and
`E exp (s σ_i ^ 2) ≤ C`. The coordinates of the normal vector are independent with mean `0`,
variance `1` and third absolute moments at most `m`, and their laws may differ. -/
theorem exists_forall_measureReal_halfspace_pi_le_rpow {s : ℝ} (C : ℝ) (D : ℝ≥0) (τ m κ : ℝ)
    (hs : 0 < s) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type*} [Fintype ι] {π μ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (π i)] [∀ i, IsProbabilityMeasure (μ i)] {b : ℝ}
      {G : Measure (ι → ℝ)} [IsProbabilityMeasure G], (∀ i, π i ≤ D • volume) →
      (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) → 0 < b → -Real.log b ≤ κ * Fintype.card ι →
      (∀ S, G.real S ≤ (Measure.pi π).real S / b) →
      (∀ i, Integrable (fun x => |x| ^ 3) (μ i)) → (∀ i, ∫ x, x ∂μ i = 0) →
      (∀ i, ∫ x, x ^ 2 ∂μ i = 1) → (∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {σ | τ ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x)} ≤
          Real.exp (-l)} ≤ K * l ^ (-(3 / 2) : ℝ) := by
  obtain ⟨d, θ, R, hd, hθ, h⟩ := exists_forall_norm_and_small_ball_le C D κ hs
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_le_rpow (δ := 1) (ρ := 1 / 2) τ R m hd
    hθ one_pos (by norm_num)
  refine ⟨K, hK1, ?_⟩
  intro ι _ π μ _ _ b G _ hD hi hC hb hbκ hG hμ hμ1 hμ2 hμ3 l hl
  obtain ⟨h1, h2, h3⟩ := h (card_pos_of_mem_Icc hK1 hl) hD hi hC hb hbκ hG
  simpa only [smul_dotProduct, smul_eq_mul] using
    hK (a := fun σ => (√(Fintype.card ι : ℝ))⁻¹ • σ) (measurable_const_smul _) h1
      (fun _ => (LipschitzWith.id.const_min _).const_max _) (fun _ => h2) h3 hμ hμ1
      (fun i => (hμ2 i).ge) hμ3 l hl

/-- **An exponential bound of the lower tail of the mass of a random half-space**, for all
probability measures `G ≤ (∏ i, π i) / b` with `b ≥ exp (-κ n)`. The `π i` have densities of at most
`D`, and `E exp (s σ_i ^ 2) ≤ C`. The coordinates of the normal vector are independent and
sub-Gaussian with variance proxy `V`, and their second moments are at least `v > 0`. By Hoeffding's
lemma, bounded coordinates with mean `0` and `|x| ≤ B` satisfy this with `V = B ^ 2`. -/
theorem exists_forall_measureReal_halfspace_pi_le_exp_of_hasSubgaussianMGF {s v : ℝ} (C : ℝ)
    (D V : ℝ≥0) (τ κ : ℝ) (hs : 0 < s) (hv : 0 < v) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type*} [Fintype ι]
      {π μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (π i)] [∀ i, IsProbabilityMeasure (μ i)]
      {b : ℝ} {G : Measure (ι → ℝ)} [IsProbabilityMeasure G], (∀ i, π i ≤ D • volume) →
      (∀ i, Integrable (fun x => Real.exp (s * x ^ 2)) (π i)) →
      (∀ i, ∫ x, Real.exp (s * x ^ 2) ∂π i ≤ C) → 0 < b → -Real.log b ≤ κ * Fintype.card ι →
      (∀ S, G.real S ≤ (Measure.pi π).real S / b) →
      (∀ i, HasSubgaussianMGF id V (μ i)) → (∀ i, v ≤ ∫ x, x ^ 2 ∂μ i) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {σ | τ ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x)} ≤
          Real.exp (-l)} ≤ K * Real.exp (-(l / K)) := by
  obtain ⟨d, θ, R, hd, hθ, h⟩ := exists_forall_norm_and_small_ball_le C D κ hs
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_le_exp_of_hasSubgaussianMGF (δ := 1)
    (ρ := 1 / 2) τ R V hd hθ one_pos (by norm_num) hv
  refine ⟨K, hK1, ?_⟩
  intro ι _ π μ _ _ b G _ hD hi hC hb hbκ hG hμ hμ2 l hl
  obtain ⟨h1, h2, h3⟩ := h (card_pos_of_mem_Icc hK1 hl) hD hi hC hb hbκ hG
  simpa only [smul_dotProduct, smul_eq_mul] using
    hK (a := fun σ => (√(Fintype.card ι : ℝ))⁻¹ • σ) (measurable_const_smul _) h1
      (fun _ => (LipschitzWith.id.const_min _).const_max _) (fun _ => h2) h3 hμ hμ2 l hl

end ProbabilityTheory
