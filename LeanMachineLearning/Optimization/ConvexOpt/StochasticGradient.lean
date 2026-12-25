/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.ConvexOpt.Basic
public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Moments.Azuma

/-!
# Stochastic gradient descent (§7.9)

This file formalizes the SGD analysis from §7.9 of the deep learning theory notes (Telgarsky 2021).

The information available before the `i`-th oracle call is the σ-algebra `ℱ i`. The oracle `gᵢ`
uses fresh randomness, so it is `ℱ (i + 1)`-measurable with `E[gᵢ | ℱ i] = ∇f(wᵢ)`, and the
iterates satisfy `w_{i+1} = wᵢ - η gᵢ`. Both parts matter. If `gᵢ` were `ℱ i`-measurable, it would
equal `∇f(wᵢ)`; and without the recursion the bounds fail already for `f w = w²/2` and iterates
that stay at `1`.

Tau Ceti's `TauCeti.IsSGD` is a related structure for square integrable oracles with bounded
conditional variance; here the oracle is bounded, as in the source.

## Main results

| Name | Statement |
|------|-----------|
| `ConvexOpt.sum_sub_le_of_approxGD` | the summed potential bound for approximate gradient steps |
| `ConvexOpt.approxGD_convergence` | Lemma 7.2: average convergence with noise term |
| `ConvexOpt.noise_is_martingale_diff` | the noise `εᵢ` has conditional mean zero |
| `ConvexOpt.azuma_hoeffding` | Theorem 7.8: Azuma–Hoeffding inequality |
| `ConvexOpt.sgd_convergence_expectation` | the bound in expectation (Remark 7.17) |
| `ConvexOpt.sgd_high_prob_convergence_average` | Lemma 7.3: high-probability bound, average value |
| `ConvexOpt.sgd_high_prob_convergence` | Lemma 7.3: high-probability bound, average iterate |

-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set Finset

namespace ConvexOpt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Approximate GD convergence (Lemma 7.2) -/

/-- **Jensen's inequality** for the first-order notion of convexity. -/
theorem IsConvex.map_average_le {f : E → ℝ} (hcvx : IsConvex f) (w : ℕ → E) {t : ℕ} (ht : 0 < t) :
    f ((1 / (t : ℝ)) • ∑ i ∈ range t, w i) ≤ 1 / (t : ℝ) * ∑ i ∈ range t, f (w i) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  set m := (1 / (t : ℝ)) • ∑ i ∈ range t, w i with hm
  have h := Finset.sum_le_sum fun i (_ : i ∈ range t) => hcvx m (w i)
  have h0 : ∑ i ∈ range t, (w i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range]
    rw [hm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [mul_one_div_cancel ht'.ne', one_smul, sub_self]
  rw [sum_add_distrib, ← inner_sum, h0, inner_zero_right] at h
  rw [add_zero, sum_const, card_range, nsmul_eq_mul] at h
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht']
  linarith

/-- The derivation before Lemma 7.2 (Telgarsky 2021, §7.9): if `w_{i+1} = wᵢ - η gᵢ` for `i < t`
with `η ≥ 0`, then for every reference point `z`
`2η ∑_{i<t} (f(wᵢ) - f(z)) + ‖wₜ - z‖² ≤ ‖w₀ - z‖² + ∑_{i<t} (2η εᵢ + η² ‖gᵢ‖²)`,
where `εᵢ = ⟪gᵢ - ∇f(wᵢ), z - wᵢ⟫`. -/
theorem sum_sub_le_of_approxGD {f : E → ℝ} (hcvx : IsConvex f) {η : ℝ} (hη : 0 ≤ η)
    {w g : ℕ → E} {t : ℕ} (hstep : ∀ i < t, w (i + 1) = w i - η • g i) (z : E) :
    2 * η * ∑ i ∈ range t, (f (w i) - f z) + ‖w t - z‖ ^ 2 ≤
      ‖w 0 - z‖ ^ 2 + ∑ i ∈ range t, (2 * η * approxNoiseTerm f g w z i + η ^ 2 * ‖g i‖ ^ 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih fun i hi => hstep i (hi.trans t.lt_succ_self)
    have hc := mul_le_mul_of_nonneg_left (hcvx (w t) z) (mul_nonneg zero_le_two hη)
    have hexp : ‖w (t + 1) - z‖ ^ 2 =
        ‖w t - z‖ ^ 2 + 2 * η * inner ℝ (g t) (z - w t) + η ^ 2 * ‖g t‖ ^ 2 := by
      rw [hstep t t.lt_succ_self, show w t - η • g t - z = -((z - w t) + η • g t) by abel, norm_neg]
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm]
      rw [norm_sub_rev, norm_smul, mul_pow]
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [sum_range_succ, sum_range_succ, hexp]
    rw [approxNoiseTerm, inner_sub_left]
    linarith

/-- Lemma 7.2 for any iterates with `w_{i+1} = wᵢ - (c/√t) gᵢ` and `‖gᵢ‖ ≤ G`, `i < t`. -/
theorem average_le_of_approxGD {f : E → ℝ} (hcvx : IsConvex f) {G c : ℝ} (hc : 0 < c)
    {w g : ℕ → E} {t : ℕ} (ht : 0 < t) (hstep : ∀ i < t, w (i + 1) = w i - (c / √t) • g i)
    (hgbound : ∀ i < t, ‖g i‖ ≤ G) (z : E) :
    1 / (t : ℝ) * ∑ i ∈ range t, f (w i) ≤
      f z + ‖w 0 - z‖ ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)
        + 1 / t * ∑ i ∈ range t, approxNoiseTerm f g w z i := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht'
  have h := sum_sub_le_of_approxGD hcvx (div_pos hc hs).le hstep z
  have hG : ∑ i ∈ range t, (c / √t) ^ 2 * ‖g i‖ ^ 2 ≤ c ^ 2 * G ^ 2 := by
    calc _ ≤ ∑ _i ∈ range t, (c / √t) ^ 2 * G ^ 2 := sum_le_sum fun i hi => by
          have := hgbound i (mem_range.1 hi)
          gcongr
      _ = c ^ 2 * G ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          rw [div_pow, Real.sq_sqrt ht'.le]
          field_simp
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h
  rw [sum_const, card_range, nsmul_eq_mul] at h
  set A := ∑ i ∈ range t, f (w i)
  set N := ∑ i ∈ range t, approxNoiseTerm f g w z i
  have h' : 2 * (c / √t) * (A - t * f z - N) ≤ ‖w 0 - z‖ ^ 2 + c ^ 2 * G ^ 2 := by
    linarith [sq_nonneg ‖w t - z‖]
  have hsq : √(t : ℝ) ^ 2 = t := Real.sq_sqrt ht'.le
  have key : 1 / (t : ℝ) * A - f z - 1 / t * N =
      2 * (c / √t) * (A - t * f z - N) / (2 * c * √t) := by
    field_simp
    rw [hsq, mul_comm]
  have := div_le_div_of_nonneg_right h' (by positivity : 0 ≤ 2 * c * √(t : ℝ))
  rw [← key, add_div] at this
  have e : c ^ 2 * G ^ 2 / (2 * c * √t) = c * G ^ 2 / (2 * √t) := by field_simp
  linarith

/-- **Lemma 7.2** (Telgarsky 2021). For a convex function `f` and the approximate gradient
iterates `w_{i+1} = wᵢ - (c/√t) gᵢ` with `‖gᵢ‖ ≤ G`,
`(1/t) ∑_{i<t} f(wᵢ) ≤ f(z) + ‖w₀ - z‖²/(2c√t) + cG²/(2√t) + (1/t) ∑_{i<t} εᵢ`,
where `εᵢ = ⟪gᵢ - ∇f(wᵢ), z - wᵢ⟫`. The bound for `f` at the averaged iterate follows with
`IsConvex.map_average_le`. -/
theorem approxGD_convergence {f : E → ℝ} (hcvx : IsConvex f)
    {G : ℝ} (c : ℝ) (hc : 0 < c)
    (g : ℕ → E) (hgbound : ∀ i, ‖g i‖ ≤ G)
    (w₀ z : E) {t : ℕ} (ht : 0 < t) :
    (1 : ℝ) / t * ∑ i ∈ range t, f (approxGDIterate (c / √t) w₀ g i) ≤
      f z + ‖w₀ - z‖ ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)
        + 1 / t * ∑ i ∈ range t, approxNoiseTerm f g (approxGDIterate (c / √t) w₀ g) z i :=
  average_le_of_approxGD hcvx hc ht (fun _ _ => rfl) (fun i _ => hgbound i) z

/-! ### Martingale difference structure of the noise -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : E → ℝ} {w g : ℕ → Ω → E}
  {ℱ : Filtration ℕ mΩ}

namespace IsStochasticGradient

/-- A stochastic gradient oracle bounded by `G` has `‖∇f(wᵢ)‖ ≤ G` almost surely. -/
theorem ae_norm_gradient_le (hsgd : IsStochasticGradient f P w g ℱ) {i : ℕ}
    {G : ℝ} (hg : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) : ∀ᵐ ω ∂P, ‖gradient f (w i ω)‖ ≤ G := by
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ i) hg, hsgd.unbiased i] with ω h1 h2
  rwa [← h2]

/-- The gradient along the iterates is almost everywhere `ℱ i`-measurable. -/
theorem aestronglyMeasurable_gradient (hsgd : IsStochasticGradient f P w g ℱ) (i : ℕ) :
    AEStronglyMeasurable[ℱ i] (fun ω => gradient f (w i ω)) P :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr (hsgd.unbiased i)

end IsStochasticGradient

/-- Under a stochastic gradient oracle, the noise terms `εᵢ = ⟪gᵢ - ∇f(wᵢ), z - wᵢ⟫` satisfy
`E[εᵢ | ℱ i] = 0` (Telgarsky 2021, §7.9, the display after Theorem 7.8). The point `z` may be
random if it is `ℱ i`-measurable. -/
lemma noise_is_martingale_diff [IsFiniteMeasure P] (hsgd : IsStochasticGradient f P w g ℱ) {i : ℕ}
    (hg : Integrable (g i) P) {z : Ω → E} (hz : StronglyMeasurable[ℱ i] z)
    (hint : Integrable (fun ω => inner ℝ (g i ω - gradient f (w i ω)) (z ω - w i ω)) P) :
    P[fun ω => inner ℝ (g i ω - gradient f (w i ω)) (z ω - w i ω) | ℱ i] =ᵐ[P] 0 := by
  have hgrad : Integrable (fun ω => gradient f (w i ω)) P :=
    integrable_condExp.congr (hsgd.unbiased i)
  have h0 : P[fun ω => g i ω - gradient f (w i ω) | ℱ i] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hg hgrad (ℱ i), hsgd.unbiased i,
      condExp_congr_ae (m := ℱ i) (hsgd.unbiased i),
      condExp_condExp_of_le (f := g i) (μ := P) le_rfl (ℱ.le i)] with ω h1 h2 h3 h4
    refine h1.trans ?_
    rw [Pi.sub_apply, ← h3, h4]
    rw [sub_self, Pi.zero_apply]
  filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
    (hz.sub (hsgd.adapted_w i)) hint (hg.sub hgrad), h0] with ω h1 h2
  refine h1.trans ?_
  rw [h2]
  simp

/-! ### Azuma–Hoeffding inequality (Theorem 7.8) -/

/-- A sequence `Z` is a **martingale difference sequence** for the filtration `ℱ` under `P` if
`Z i` is `ℱ (i + 1)`-measurable and integrable, and `E[Z i | ℱ i] = 0`. This is the convention of
Tau Ceti's `IsMartingaleDiffArray`, for one sequence. -/
structure MartingaleDiff (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) : Prop where
  /-- `Z i` is known at time `i + 1`. -/
  stronglyMeasurable : ∀ i, StronglyMeasurable[ℱ (i + 1)] (Z i)
  /-- `Z i` is integrable. -/
  integrable : ∀ i, Integrable (Z i) P
  /-- `Z i` has conditional mean zero given the past. -/
  condExp_eq_zero : ∀ i, P[Z i | ℱ i] =ᵐ[P] 0

/-- **Theorem 7.8** (Azuma–Hoeffding, Telgarsky 2021). For a martingale difference sequence with
`|Zᵢ| ≤ R` almost surely for `i < t`, with probability at least `1 - δ`,
`∑_{i<t} Zᵢ ≤ R √(2t ln(1/δ))`.

The source assumes only `E|Zᵢ| ≤ R`, which is not enough: take `t = 1`, `R = 1`, `δ = 1/5`, and
`Z = 2, -2, 0` with probabilities `1/4, 1/4, 1/2`. -/
theorem azuma_hoeffding [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {R : ℝ}
    (hmds : MartingaleDiff Z ℱ P) {t : ℕ} (hbound : ∀ i < t, ∀ᵐ ω ∂P, |Z i ω| ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∑ i ∈ range t, Z i ω ≤ R * Real.sqrt (2 * (t : ℝ) * Real.log (1 / δ))} ≥
      1 - δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.2 hδ1).trans measureReal_nonneg
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ range t, |Z i ω| ≤ R :=
    (ae_ball_iff (range t).countable_toSet).2 fun i hi => hbound i (mem_range.1 hi)
  by_cases h0 : t = 0 ∨ R ≤ 0
  · -- The sum vanishes almost surely.
    have h1 : ∀ᵐ ω ∂P, ∑ i ∈ range t, Z i ω ≤ R * √(2 * (t : ℝ) * Real.log (1 / δ)) := by
      filter_upwards [hall] with ω hω
      rcases h0 with rfl | hR
      · simp
      · rcases t.eq_zero_or_pos with rfl | ht
        · simp
        have hR0 : R = 0 := hR.antisymm ((abs_nonneg _).trans (hω 0 (mem_range.2 ht)))
        rw [sum_eq_zero fun i hi => abs_nonpos_iff.1 ((hω i hi).trans hR), hR0, zero_mul]
    rw [measureReal_congr (eventuallyEqSet_univ.2 h1), probReal_univ]
    linarith
  push Not at h0
  obtain ⟨ht, hR⟩ := h0
  have ht' : (0 : ℝ) < t := by positivity
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).2 hδ1)
  set ε := R * √(2 * (t : ℝ) * Real.log (1 / δ)) with hε
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun i => ℱ (i + 1), fun _ _ h => ℱ.mono (Nat.add_le_add_right h 1), fun i => ℱ.le (i + 1)⟩
  have hmean0 : ∫ ω, Z 0 ω ∂P = 0 := by
    rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hmds.condExp_eq_zero 0)]
    simp
  have htail := TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
    (ℱ := 𝒢) (b := fun _ => ⟨R, hR.le⟩) hmds.stronglyMeasurable t hbound hmean0
    (fun i _ => hmds.condExp_eq_zero (i + 1)) (ε := ε) (by positivity)
  have hexp : rexp (-ε ^ 2 / (2 * ∑ _i ∈ range t, R ^ 2)) = δ := by
    have h : -(R ^ 2 * (2 * t * Real.log (1 / δ))) / (2 * (t * R ^ 2)) = Real.log δ := by
      rw [one_div, Real.log_inv]
      field_simp
    rw [sum_const, card_range, nsmul_eq_mul, hε]
    rw [mul_pow, Real.sq_sqrt (by positivity), h, Real.exp_log hδ]
  have hmeas : MeasurableSet {ω | ∑ i ∈ range t, Z i ω ≤ ε} :=
    measurableSet_le (Finset.measurable_fun_sum _ fun i _ =>
      ((hmds.stronglyMeasurable i).mono (ℱ.le _)).measurable) measurable_const
  have hcompl := probReal_compl_eq_one_sub (μ := P) hmeas
  have hss : {ω | ∑ i ∈ range t, Z i ω ≤ ε}ᶜ ⊆ {ω | ε ≤ ∑ i ∈ range t, Z i ω} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact hω.le
  have hsub : P.real {ω | ∑ i ∈ range t, Z i ω ≤ ε}ᶜ ≤ δ :=
    (measureReal_mono hss (measure_ne_top _ _)).trans (htail.trans_eq hexp)
  linarith

/-! ### The noise of a bounded oracle -/

/-- For an oracle bounded by `G` and an iterate with `‖wᵢ - z‖ ≤ D`, `|εᵢ| ≤ 2DG`
(Telgarsky 2021, §7.9, the display before Lemma 7.3). -/
theorem ae_abs_approxNoiseTerm_le (hsgd : IsStochasticGradient f P w g ℱ)
    {i : ℕ} {G D : ℝ} (hg : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) {z : E} (hD : ∀ᵐ ω ∂P, ‖w i ω - z‖ ≤ D) :
    ∀ᵐ ω ∂P, |approxNoiseTerm f (g · ω) (w · ω) z i| ≤ 2 * D * G := by
  filter_upwards [hg, hD, hsgd.ae_norm_gradient_le hg] with ω h1 h2 h3
  rw [← norm_sub_rev] at h2
  calc _ ≤ ‖g i ω - gradient f (w i ω)‖ * ‖z - w i ω‖ := abs_real_inner_le_norm _ _
    _ ≤ (G + G) * D := mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 h3)) h2
        (norm_nonneg _) (by linarith [norm_nonneg (g i ω)])
    _ = 2 * D * G := by ring

theorem IsStochasticGradient.integrable [IsFiniteMeasure P]
    (hsgd : IsStochasticGradient f P w g ℱ) {i : ℕ} {G : ℝ} (hg : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) :
    Integrable (g i) P :=
  .of_bound ((hsgd.measurable_g i).mono (ℱ.le _)).aestronglyMeasurable G hg

theorem IsStochasticGradient.aestronglyMeasurable_noise (hsgd : IsStochasticGradient f P w g ℱ)
    (z : E) (i : ℕ) :
    AEStronglyMeasurable (fun ω => approxNoiseTerm f (g · ω) (w · ω) z i) P :=
  (((hsgd.measurable_g i).mono (ℱ.le _)).aestronglyMeasurable.sub
    ((hsgd.aestronglyMeasurable_gradient i).mono (ℱ.le i))).inner
    (aestronglyMeasurable_const.sub ((hsgd.adapted_w i).mono (ℱ.le i)).aestronglyMeasurable)

/-! ### In-expectation SGD bound -/

/-- The iterates of SGD with a bounded oracle and square integrable `w₀` are square integrable. -/
theorem IsStochasticGradient.memLp_iterate [IsFiniteMeasure P]
    (hsgd : IsStochasticGradient f P w g ℱ) {G η : ℝ} {t : ℕ}
    (hstep : ∀ i < t, ∀ᵐ ω ∂P, w (i + 1) ω = w i ω - η • g i ω)
    (hgbound : ∀ i < t, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) (hw₀ : MemLp (w 0) 2 P) {i : ℕ} (hi : i ≤ t) :
    MemLp (w i) 2 P := by
  induction i with
  | zero => exact hw₀
  | succ i ih =>
    have hg : MemLp (g i) 2 P :=
      .of_bound ((hsgd.measurable_g i).mono (ℱ.le _)).aestronglyMeasurable G (hgbound i hi)
    exact ((ih (Nat.le_of_succ_le hi)).sub (hg.const_smul η)).ae_eq
      ((hstep i hi).mono fun ω h => h.symm)

/-- For a bounded oracle and a square integrable iterate, `f(wᵢ)` is integrable. -/
theorem IsStochasticGradient.integrable_apply [IsFiniteMeasure P]
    (hsgd : IsStochasticGradient f P w g ℱ) (hcvx : IsConvex f) (hf : Continuous f) {G : ℝ}
    {i : ℕ} (hg : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) (hw : MemLp (w i) 2 P) :
    Integrable (fun ω => f (w i ω)) P := by
  have hd : Integrable (fun ω => ‖w i ω‖) P := (hw.integrable one_le_two).norm
  have hb : Integrable (fun ω => |f 0| + (G + ‖gradient f 0‖) * ‖w i ω‖) P :=
    (integrable_const _).add (hd.const_mul _)
  refine Integrable.mono' hb (hf.comp_aestronglyMeasurable hw.aestronglyMeasurable) ?_
  filter_upwards [hsgd.ae_norm_gradient_le hg] with ω hω
  have h1 := hcvx (w i ω) 0
  have h2 := hcvx 0 (w i ω)
  rw [zero_sub, inner_neg_right] at h1
  rw [sub_zero] at h2
  have h3 := (real_inner_le_norm (gradient f (w i ω)) (w i ω)).trans
    (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f 0) (w i ω))
  have h5 := mul_nonneg (norm_nonneg (gradient f 0)) (norm_nonneg (w i ω))
  have h6 := mul_nonneg ((norm_nonneg _).trans hω) (norm_nonneg (w i ω))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (f 0), le_abs_self (f 0)]

/-- For a bounded oracle and a square integrable iterate, the noise term is integrable with mean
zero. -/
theorem IsStochasticGradient.integral_noise_eq_zero [IsFiniteMeasure P]
    (hsgd : IsStochasticGradient f P w g ℱ) {G : ℝ} {i : ℕ} (hg : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G)
    (hw : MemLp (w i) 2 P) (z : E) :
    Integrable (fun ω => approxNoiseTerm f (g · ω) (w · ω) z i) P ∧
      ∫ ω, approxNoiseTerm f (g · ω) (w · ω) z i ∂P = 0 := by
  have hint : Integrable (fun ω => approxNoiseTerm f (g · ω) (w · ω) z i) P := by
    have hd : Integrable (fun ω => ‖z - w i ω‖) P :=
      ((integrable_const z).sub (hw.integrable one_le_two)).norm
    refine Integrable.mono' (hd.const_mul (G + G)) (hsgd.aestronglyMeasurable_noise z i) ?_
    filter_upwards [hg, hsgd.ae_norm_gradient_le hg] with ω h1 h3
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add h1 h3)) (norm_nonneg _))
  refine ⟨hint, ?_⟩
  refine (integral_condExp (ℱ.le i)).symm.trans ((integral_congr_ae (noise_is_martingale_diff hsgd
    (hsgd.integrable hg) (z := fun _ => z) stronglyMeasurable_const hint)).trans ?_)
  simp

/-- The bound of Lemma 7.2 in expectation (Telgarsky 2021, Remark 7.17, where `c = 1` and `w₀` is
deterministic). Let `w_{i+1} = wᵢ - (c/√t) gᵢ` for `i < t`, where `g` is a stochastic gradient
oracle for the convex function `f` with `‖gᵢ‖ ≤ G`, and let `w₀` be square integrable. Then
`E[(1/t) ∑_{i<t} f(wᵢ)] ≤ f(z) + E‖w₀ - z‖²/(2c√t) + cG²/(2√t)`. -/
theorem sgd_convergence_expectation
    (hcvx : IsConvex f) (hf : Continuous f) {G : ℝ} (c : ℝ) (hc : 0 < c)
    [IsProbabilityMeasure P] (hsgd : IsStochasticGradient f P w g ℱ) {t : ℕ} (ht : 0 < t)
    (hstep : ∀ i < t, ∀ᵐ ω ∂P, w (i + 1) ω = w i ω - (c / √t) • g i ω)
    (hgbound : ∀ i < t, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) (hw₀ : MemLp (w 0) 2 P) (z : E) :
    ∫ ω, 1 / (t : ℝ) * ∑ i ∈ range t, f (w i ω) ∂P ≤
      f z + (∫ ω, ‖w 0 ω - z‖ ^ 2 ∂P) / (2 * c * √t) + c * G ^ 2 / (2 * √t) := by
  have hw : ∀ i ∈ range t, MemLp (w i) 2 P := fun i hi =>
    hsgd.memLp_iterate hstep hgbound hw₀ (mem_range.1 hi).le
  have hnoise := fun i (hi : i ∈ range t) =>
    hsgd.integral_noise_eq_zero (hgbound i (mem_range.1 hi)) (hw i hi) z
  have hw0 : Integrable (fun ω => ‖w 0 ω - z‖ ^ 2) P :=
    (hw₀.sub (memLp_const z)).integrable_norm_pow two_ne_zero
  have hN := (integrable_finsetSum _ fun i hi => (hnoise i hi).1).const_mul (1 / (t : ℝ))
  have hC : Integrable (fun ω => f z + ‖w 0 ω - z‖ ^ 2 / (2 * c * √t)) P :=
    (integrable_const _).add (hw0.div_const _)
  have hC' : Integrable (fun ω => f z + ‖w 0 ω - z‖ ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)) P :=
    hC.add (integrable_const _)
  have hle : ∀ᵐ ω ∂P, 1 / (t : ℝ) * ∑ i ∈ range t, f (w i ω) ≤
      f z + ‖w 0 ω - z‖ ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)
        + 1 / t * ∑ i ∈ range t, approxNoiseTerm f (g · ω) (w · ω) z i := by
    filter_upwards [(ae_ball_iff (Set.to_countable {i | i < t})).2 hstep,
      (ae_ball_iff (Set.to_countable {i | i < t})).2 hgbound] with ω h1 h2
    exact average_le_of_approxGD hcvx hc ht h1 h2 z
  refine (integral_mono_ae ((integrable_finsetSum _ fun i hi => hsgd.integrable_apply hcvx hf
    (hgbound i (mem_range.1 hi)) (hw i hi)).const_mul _)
    (hC'.add hN) hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hC' hN, integral_add hC (integrable_const _),
    integral_add (integrable_const _) (hw0.div_const _)]
  rw [integral_div, integral_const_mul, integral_finsetSum _ fun i hi => (hnoise i hi).1,
    sum_eq_zero fun i hi => (hnoise i hi).2]
  simp

/-! ### High-probability SGD bound (Lemma 7.3) -/

/-- The noise terms of a bounded oracle along bounded iterates, up to time `t`, agree almost surely
with a martingale difference sequence. -/
theorem IsStochasticGradient.exists_martingaleDiff [IsFiniteMeasure P]
    (hsgd : IsStochasticGradient f P w g ℱ) {G D : ℝ} {t : ℕ}
    (hgbound : ∀ i < t, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G) (z : E)
    (hdbound : ∀ i < t, ∀ᵐ ω ∂P, ‖w i ω - z‖ ≤ D) :
    ∃ Z : ℕ → Ω → ℝ, MartingaleDiff Z ℱ P ∧
      ∀ i < t, Z i =ᵐ[P] fun ω => approxNoiseTerm f (g · ω) (w · ω) z i := by
  have hZ : ∀ i, ∃ Y : Ω → ℝ, StronglyMeasurable[ℱ (i + 1)] Y ∧ Integrable Y P ∧
      P[Y | ℱ i] =ᵐ[P] 0 ∧ (i < t → Y =ᵐ[P] fun ω => approxNoiseTerm f (g · ω) (w · ω) z i) := by
    intro i
    by_cases hi : i < t
    · have hae : (fun ω => inner ℝ (g i ω - P[g i | ℱ i] ω) (z - w i ω)) =ᵐ[P]
          fun ω => approxNoiseTerm f (g · ω) (w · ω) z i :=
        (hsgd.unbiased i).mono fun ω h => by simp only [approxNoiseTerm, h]
      have hint : Integrable (fun ω => approxNoiseTerm f (g · ω) (w · ω) z i) P :=
        .of_bound (hsgd.aestronglyMeasurable_noise z i) _
          (ae_abs_approxNoiseTerm_le hsgd (hgbound i hi) (hdbound i hi))
      refine ⟨_, ((hsgd.measurable_g i).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono i.le_succ))).inner
        (stronglyMeasurable_const.sub ((hsgd.adapted_w i).mono (ℱ.mono i.le_succ))),
        hint.congr hae.symm, (condExp_congr_ae hae).trans (noise_is_martingale_diff hsgd
          (hsgd.integrable (hgbound i hi)) (z := fun _ => z) stronglyMeasurable_const hint),
        fun _ => hae⟩
    · exact ⟨0, stronglyMeasurable_zero, integrable_zero _ _ _, by rw [condExp_zero],
        fun h => absurd h hi⟩
  choose Z h1 h2 h3 h4 using hZ
  exact ⟨Z, ⟨h1, h2, h3⟩, h4⟩

/-- **Lemma 7.3** (Telgarsky 2021, where `c = 1`), for the average of the values. Let
`w_{i+1} = wᵢ - (c/√t) gᵢ` for `i < t`, where `g` is a stochastic gradient oracle for the convex
function `f`, with `‖gᵢ‖ ≤ G` and `‖wᵢ - z‖ ≤ D` for `i < t`. Then with probability at least
`1 - δ`,
`(1/t) ∑_{i<t} f(wᵢ) ≤ f(z) + D²/(2c√t) + cG²/(2√t) + 2DG√(2 ln(1/δ))/√t`. -/
theorem sgd_high_prob_convergence_average
    (hcvx : IsConvex f) {G D : ℝ} (c : ℝ) (hc : 0 < c)
    [IsProbabilityMeasure P] (hsgd : IsStochasticGradient f P w g ℱ) {t : ℕ} (ht : 0 < t)
    (hstep : ∀ i < t, ∀ᵐ ω ∂P, w (i + 1) ω = w i ω - (c / √t) • g i ω)
    (hgbound : ∀ i < t, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G)
    (z : E) (hdbound : ∀ i < t, ∀ᵐ ω ∂P, ‖w i ω - z‖ ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | 1 / (t : ℝ) * ∑ i ∈ range t, f (w i ω) ≤
      f z + D ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)
        + 2 * D * G * √(2 * Real.log (1 / δ)) / √t} ≥ 1 - δ := by
  obtain ⟨Z, hZ, hZeq⟩ := hsgd.exists_martingaleDiff hgbound z hdbound
  have hZb : ∀ i < t, ∀ᵐ ω ∂P, |Z i ω| ≤ 2 * D * G := fun i hi => by
    filter_upwards [hZeq i hi, ae_abs_approxNoiseTerm_le hsgd (hgbound i hi) (hdbound i hi)]
      with ω h1 h2
    rwa [h1]
  refine (azuma_hoeffding hZ hZb hδ).le.trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_))
  have hct := Set.to_countable {i | i < t}
  filter_upwards [(ae_ball_iff hct).2 hstep, (ae_ball_iff hct).2 hgbound, hdbound 0 ht,
    (ae_ball_iff hct).2 hZeq] with ω h1 h2 h3 h4 h5
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht'
  have h6 := average_le_of_approxGD (w := (w · ω)) (g := (g · ω)) hcvx hc ht h1 h2 z
  have h7 : ∑ i ∈ range t, approxNoiseTerm f (g · ω) (w · ω) z i ≤
      2 * D * G * √(2 * (t : ℝ) * Real.log (1 / δ)) := by
    rw [← sum_congr rfl fun i hi => h4 i (mem_range.1 hi)]
    exact h5
  have h8 : 1 / (t : ℝ) * (2 * D * G * √(2 * (t : ℝ) * Real.log (1 / δ))) =
      2 * D * G * √(2 * Real.log (1 / δ)) / √t := by
    rw [show 2 * (t : ℝ) * Real.log (1 / δ) = t * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul ht'.le]
    nth_rewrite 1 [← Real.mul_self_sqrt ht'.le]
    field_simp
  have h9 := mul_le_mul_of_nonneg_left h7 (one_div_pos.2 ht').le
  have h10 : ‖w 0 ω - z‖ ^ 2 / (2 * c * √t) ≤ D ^ 2 / (2 * c * √t) := by gcongr
  exact h6.trans (by linarith)

/-- **Lemma 7.3** (Telgarsky 2021, where `c = 1`), for the average iterate. Under the hypotheses of
`sgd_high_prob_convergence_average`, with probability at least `1 - δ`,
`f((1/t) ∑_{i<t} wᵢ) ≤ f(z) + D²/(2c√t) + cG²/(2√t) + 2DG√(2 ln(1/δ))/√t`. -/
theorem sgd_high_prob_convergence
    (hcvx : IsConvex f) {G D : ℝ} (c : ℝ) (hc : 0 < c)
    [IsProbabilityMeasure P] (hsgd : IsStochasticGradient f P w g ℱ) {t : ℕ} (ht : 0 < t)
    (hstep : ∀ i < t, ∀ᵐ ω ∂P, w (i + 1) ω = w i ω - (c / √t) • g i ω)
    (hgbound : ∀ i < t, ∀ᵐ ω ∂P, ‖g i ω‖ ≤ G)
    (z : E) (hdbound : ∀ i < t, ∀ᵐ ω ∂P, ‖w i ω - z‖ ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | f ((1 / (t : ℝ)) • ∑ i ∈ range t, w i ω) ≤
      f z + D ^ 2 / (2 * c * √t) + c * G ^ 2 / (2 * √t)
        + 2 * D * G * √(2 * Real.log (1 / δ)) / √t} ≥ 1 - δ :=
  (sgd_high_prob_convergence_average hcvx c hc hsgd ht hstep hgbound z hdbound hδ).trans
    (measureReal_mono fun ω h => (hcvx.map_average_le (w · ω) ht).trans h)

end ConvexOpt

end
