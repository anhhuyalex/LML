/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Localization
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The smoothed Gibbs mass of a region around a signed center

Talagrand, Section 4.3, proof of Theorem 4.3.2, (4.109)--(4.115). Write `N = |ι|`, `M = |κ|`
and `u = N ρ² m²`.

* `SpinGlasses.exists_const_measureReal_smoothedGibbs_le_exp_of_region`: for fixed rows of
  constant squared norm `dim E`, a center `c` with `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²` and a measurable set
  `A ⊆ closedBall c ρ`, the load `dim E ≤ u / L²`, the operator bound `‖∑ (η i ⊗ η i - id)‖ ≤
  N ρ m / L²` and the penalty bound `∑ min 1 ((⟪η i, z⟫² - m²)²) ≥ u / L` on `A` give
  `Ḡ A ≤ exp (-u / (4096 L))`. All numerical bookkeeping of (4.110)--(4.115) is in this lemma.

The rows are `S (η i)`, where `S = (ℝ ∙ e).orthogonalScaling s` fixes the pivot direction `e` and
multiplies its orthogonal complement by `s ∈ [0, 1]`; the conditions are on `S z` for `z ∈ A`. The
bounds have the additional factor `√(s² + (1 - s²) / a)`, `a = 1 - β (1 - m²)`, which is `1` for
`s = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open Submodule (orthogonalScaling)
open scoped InnerProductSpace RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- The factor `x ^ (d / 2)` of the Gaussian step costs at most half of the exponent
`u / (2048 L)` if `x ≤ (L / 4096)²` and `d ≤ u / L²`. A pure statement about real numbers. -/
private theorem rpow_half_mul_exp_neg_le {x L u d X : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hxL : x ≤ (L / 4096) ^ 2) (hd0 : 0 ≤ d) (hd : d ≤ u / L ^ 2) (hX : u / (2048 * L) ≤ X) :
    x ^ (d / 2) * Real.exp (-X) ≤ Real.exp (-(u / (4096 * L))) := by
  have hsq : √x ≤ L / 4096 := Real.sqrt_le_iff.2 ⟨by positivity, hxL⟩
  have h1 : √x ^ d ≤ Real.exp (√x * d) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg x)
      (by linarith [Real.add_one_le_exp √x]) hd0
  have h2 : √x * d ≤ L / 4096 * (u / L ^ 2) := mul_le_mul hsq hd hd0 (by positivity)
  have h3 : L / 4096 * (u / L ^ 2) = u / (2048 * L) - u / (4096 * L) := by field_simp; ring
  rw [Real.rpow_div_two_eq_sqrt _ hx]
  calc √x ^ d * Real.exp (-X) ≤ Real.exp (√x * d) * Real.exp (-X) := by gcongr
    _ = Real.exp (√x * d - X) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The three numerical conditions of the Gaussian step for a region with center of norm `c` and
radius `ρ`, with threshold `T = N ρ² m² / L`. A pure statement about real numbers. -/
private theorem region_conditions {N d m ρ c a L : ℝ} (hN : 0 ≤ N) (hL : 2048 ≤ L) (hm : 0 < m)
    (hρ : 0 < ρ) (hc : 0 ≤ c) (hcρ : c + ρ ≤ 2 * m) (ha : 2 / 3 * m ^ 2 ≤ a)
    (hd : d ≤ N * ρ ^ 2 * m ^ 2 / L ^ 2) :
    d ≤ N * m ^ 4 ∧
      N * ρ * m / L ^ 2 * (2 * c * ρ + ρ ^ 2) ≤ N * ρ ^ 2 * m ^ 2 / L / 512 ∧
      N * ρ ^ 2 * m ^ 2 / L ≤ 1024 * a * N * ρ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hu : 0 ≤ N * ρ ^ 2 * m ^ 2 := by positivity
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  refine ⟨hd.trans ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc N * ρ ^ 2 * m ^ 2 ≤ N * (2 * m) ^ 2 * m ^ 2 := by gcongr; linarith
      _ = N * m ^ 4 * 2 ^ 2 := by ring
      _ ≤ N * m ^ 4 * L ^ 2 := by gcongr; linarith
  · have h1 : 2 * c * ρ + ρ ^ 2 ≤ 4 * m * ρ := by
      linarith [mul_le_mul_of_nonneg_left hcρ hρ.le, sq_nonneg ρ]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (mul_nonneg hu hL0.le) (sub_nonneg.2 hL)]
  · refine (div_le_self hu (by linarith)).trans ?_
    linarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ N * ρ ^ 2),
      (by positivity : 0 ≤ N * ρ ^ 2 * a)]

/-- **The deterministic region estimate (4.110)--(4.115).** There is a universal `L ≥ 2 ^ 34` such
that the following holds. Let `η` be rows of constant squared norm `dim E` in a finite-dimensional
inner product space `E`, with a unit vector `e` with `⟪η i, e⟫ = 1`, let `β ≥ 1`, `h ≥ 0` and
`m = tanh (β m + h) > 0`. Let `c` be a center with `‖c‖ + ρ ≤ 2 m` and `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²`
(for `c = t eₖ` with sign rows this is an equality). Let `0 ≤ s ≤ 1`,
`S = (ℝ ∙ e).orthogonalScaling s`, and let `A` be a measurable set with `S z ∈ closedBall c ρ` for
`z ∈ A`. If `dim E ≤ N ρ² m² / L²`, the operator norm of `∑ i, (η i ⊗ η i - id)` is at most
`N ρ m / L²`, and the truncated penalty at `S z` is at least `N ρ² m² / L` for `z ∈ A`, then the
smoothed Gibbs measure for the rows `S (η i)` satisfies
`Ḡ A ≤ √(s² + (1 - s²) / a) exp (-(N ρ² m² / (4096 L)))`, `a = 1 - β (1 - m²)`. -/
theorem exists_const_measureReal_smoothedGibbs_le_exp_of_region :
    ∃ L : ℝ, 2 ^ 34 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m → (∀ i, ‖η i‖ ^ 2 = finrank ℝ E) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {c : E} {ρ : ℝ} {A : Set E}, MeasurableSet A →
      (∀ z ∈ A, (ℝ ∙ e).orthogonalScaling s z ∈ Metric.closedBall c ρ) → 0 < ρ →
      ‖c‖ + ρ ≤ 2 * m → ∑ i, ⟪η i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
        Fintype.card ι * ρ * m / L ^ 2 →
      (∀ z ∈ A, Fintype.card ι * ρ ^ 2 * m ^ 2 / L ≤
        ∑ i, min 1 ((⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => (ℝ ∙ e).orthogonalScaling s (η i)).real A ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) * Real.exp (-(Fintype.card ι * ρ ^ 2 * m ^ 2
            / (4096 * L))) := by
  obtain ⟨Lg, hLg0, hLg⟩ := exists_const_measureReal_scaledRows_le_of_opNorm_le.{u, v}
  set L : ℝ := 2 ^ 34 * (1 + Lg) with hL
  have hL34 : (2 : ℝ) ^ 34 ≤ L := by
    rw [hL]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨L, hL34, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hnorm s hs0 hs1 c ρ A hA hAB hρ hcρ hc
      hload
    hop hTz
  have hLgL : Lg ≤ L / 4096 ^ 2 := by rw [hL]; linarith
  clear_value L
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hL0 : 0 < L := by linarith
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have ha23 := Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot
  have ha1 : 1 - β * (1 - m ^ 2) ≤ m ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 (pow_le_one₀ hm.le hm1.le : m ^ 2 ≤ 1))]
  set N : ℝ := (Fintype.card ι : ℝ)
  set a : ℝ := 1 - β * (1 - m ^ 2)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha23
  obtain ⟨hrow2, hrow4⟩ := row_norm_conditions_of_norm_sq_eq_finrank η hnorm
  obtain ⟨hα, hθ, hTa⟩ := region_conditions hNr.le (by linarith) hm hρ (norm_nonneg c) hcρ ha23
    hload
  have hT0 : 0 < N * ρ ^ 2 * m ^ 2 / L := by positivity
  refine (hLg η hβ hN hh hm he hηe hroot hrow2 hrow4 hα hs0 hs1 hA hTa hAB hρ hT0 hc hop
    hθ hTz).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (rpow_half_mul_exp_neg_le (by positivity) hL0 ?_
    (Nat.cast_nonneg _) hload ?_) (Real.sqrt_nonneg _)
  · calc Lg * a * N * ρ ^ 2 / (N * ρ ^ 2 * m ^ 2 / L) = Lg * L * (a / m ^ 2) := by field_simp
      _ ≤ Lg * L := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ha1)
      _ ≤ L / 4096 ^ 2 * L := by gcongr
      _ = (L / 4096) ^ 2 := by ring
  · calc N * ρ ^ 2 * m ^ 2 / (2048 * L) = 1 * (N * ρ ^ 2 * m ^ 2 / L) / 2048 := by field_simp
      _ ≤ _ := by gcongr

/-- The scale relation `ρ ≤ 4 ξ m` turns the load unit `N ρ² m²` into the penalty rate
`N ξ² m⁴ / 3317760`, with a loss of the factor `16`. A pure statement about real numbers. -/
private theorem sq_mul_div_le_penalty_rate {N ρ m ξ : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ)
    (hρξ : ρ ≤ 4 * ξ * m) :
    N * ρ ^ 2 * m ^ 2 / (16 * 3317760) ≤ N * (ξ ^ 2 * m ^ 4) / 3317760 := by
  have h1 : ρ ^ 2 ≤ (4 * ξ * m) ^ 2 := pow_le_pow_left₀ hρ.le hρξ 2
  have h2 : N * ρ ^ 2 * m ^ 2 ≤ N * (4 * ξ * m) ^ 2 * m ^ 2 := by gcongr
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith [show N * (4 * ξ * m) ^ 2 * m ^ 2 = 16 * (N * (ξ ^ 2 * m ^ 4)) by ring]

/-- The penalty threshold of Proposition 4.3.8 is at least `N ρ² m² / LD` at the load
`M ≤ N ρ² m² / (1280² LD⁴)`, `ρ ≤ 4 ξ m`, `LD ≥ 2 ^ 34`. A pure statement about real numbers. -/
private theorem penalty_threshold_ge {N M ρ m ξ LD : ℝ} (hLD : (2 : ℝ) ^ 34 ≤ LD) (hN : 0 < N)
    (hm : 0 < m) (hξ0 : 0 < ξ) (hρ : 0 < ρ) (hρξ : ρ ≤ 4 * ξ * m) (hM0 : 0 ≤ M)
    (hMu : M ≤ N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4)) :
    N * ρ ^ 2 * m ^ 2 / LD ≤
      N * (ξ ^ 2 * m ^ 4) / 3317760 - M * Real.log (1 + 3317760 * ρ / (ξ * m)) := by
  have hLD1 : (1 : ℝ) ≤ LD := le_trans (by norm_num) hLD
  have hLP4 : LD ^ 4 ≥ LD := le_self_pow₀ hLD1 (by norm_num)
  have hlog17 : Real.log (1 + 3317760 * ρ / (ξ * m)) ≤ 17 := by
    have hq : ρ / (ξ * m) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : 1 + 3317760 * ρ / (ξ * m) ≤ 2 ^ 24 := by
      rw [mul_div_assoc]; nlinarith
    calc Real.log (1 + 3317760 * ρ / (ξ * m)) ≤ Real.log (2 ^ 24) :=
          Real.log_le_log (by positivity) h1
      _ = 24 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 17 := by have := Real.log_two_lt_d9; linarith
  have hu0 : 0 < N * ρ ^ 2 * m ^ 2 := by positivity
  have hM17 : M * 17 ≤ N * ρ ^ 2 * m ^ 2 / (32 * 3317760) := by
    have h1 : N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) ≤
        N * ρ ^ 2 * m ^ 2 / (17 * (32 * 3317760)) :=
      div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
    nlinarith
  have f1 := sq_mul_div_le_penalty_rate hN.le hρ hρξ
  have f3 : N * ρ ^ 2 * m ^ 2 / LD ≤ N * ρ ^ 2 * m ^ 2 / (32 * 3317760) :=
    div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
  have f4 := mul_le_mul_of_nonneg_left hlog17 hM0
  linarith

/-- For sign rows, a center `t eₖ` has `⟪η i, t eₖ⟫² = t²` for every site `i`. -/
private theorem inner_sq_sign_row_smul_single {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ → ℤˣ) (t : ℝ) (k : κ) :
    ⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ),
      t • EuclideanSpace.single k (1 : ℝ)⟫ ^ 2 = t ^ 2 := by
  have : ((u k : ℤ) : ℝ) ^ 2 = 1 := Int.cast_units_sq _
  simp only [inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [mul_pow, this, mul_one]

/-- The three exceptional terms of (4.115) are at most `exp (-u / (1280² L⁴))` each. A pure
statement about real numbers. -/
private theorem sum_exp_neg_le {u r F L : ℝ} (hu : 0 ≤ u) (hL : (2 : ℝ) ^ 34 ≤ L) (hF : 0 ≤ F)
    (hr : u / (16 * 3317760) ≤ r) :
    4 * Real.exp (-(6 * (u / (1280 ^ 2 * L ^ 4)))) + Real.exp (-r) +
        F * Real.exp (-(u / (4096 * L))) ≤
      (5 + F) * Real.exp (-(u / (1280 ^ 2 * L ^ 4))) := by
  have hL4 : L ≤ L ^ 4 := le_self_pow₀ (le_trans (by norm_num) hL) (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have h : ∀ x, u / (1280 ^ 2 * L ^ 4) ≤ x →
      Real.exp (-x) ≤ Real.exp (-(u / (1280 ^ 2 * L ^ 4))) := fun x hx =>
    Real.exp_le_exp.2 (neg_le_neg hx)
  have e1 := h _ (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 6))
  have e2 := h r (le_trans (div_le_div_of_nonneg_left hu (by norm_num) (by linarith)) hr)
  have e3 := h _ (div_le_div_of_nonneg_left hu (by positivity)
    (by linarith : 4096 * L ≤ 1280 ^ 2 * L ^ 4))
  linarith [mul_le_mul_of_nonneg_left e3 hF]

/-- **The expected smoothed Gibbs mass of a region around a signed center, (4.109)--(4.115).**
There is a universal `L ≥ 1` such that the following holds. Let `ζ : ι × κ → Ω → ℤˣ` have
the first pattern `k₀` identically one and the other entries independent uniform signs, with
rows `η i ω = (ζ (i, k))ₖ`, `N = |ι|`, `M = |κ|`. Let `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h) > 0`. Let `c = t eₖ` with `|t| + ρ ≤ 2 m`, `0 < ρ ≤ 4 ξ m`, `0 < ξ ≤ 1`, and
`A ⊆ closedBall c ρ` measurable, all of whose points are at distance at least `ξ m` from every
`± m eₖ'`. Let `0 ≤ s ≤ 1`, let `S` fix `e_{k₀}` and multiply the other coordinates by `s`, and let
`a = 1 - β (1 - m²)`. If `M ≤ N ρ² m² / L`, then the smoothed Gibbs measure for the rows `S (η i)`
satisfies `E Ḡ {z | S z ∈ A} ≤ (5 + √(s² + (1 - s²) / a)) exp (-N ρ² m² / L)`. The book has `s = 1`,
where the constant is `6`. The large ball (4.109) is
`t = 0`, `ρ = 2 m`, `ξ = 1 / 2`; the
annulus (4.112) around `τ m eₖ` is `t = τ m`, `ρ = 2⁻ˡ m`, `ξ m = ρ / 2`. -/
theorem exists_const_integral_measureReal_smoothedGibbs_region_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → ∀ {ξ ρ t : ℝ} (k : κ), |t| + ρ ≤ 2 * m → 0 < ρ → 0 < ξ → ξ ≤ 1 →
      ρ ≤ 4 * ξ * m → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L →
      ∀ {A : Set (EuclideanSpace ℝ κ)}, MeasurableSet A →
      A ⊆ Metric.closedBall (t • EuclideanSpace.single k (1 : ℝ)) ρ →
      (∀ z ∈ A, ∀ k', ξ * m ≤ ‖z - m • EuclideanSpace.single k' (1 : ℝ)‖ ∧
        ξ * m ≤ ‖z + m • EuclideanSpace.single k' (1 : ℝ)‖) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]).real
          (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A) ∂P ≤
        (5 + √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2)))) * Real.exp (-(Fintype.card ι * ρ ^ 2 *
            m ^ 2 / L)) := by
  obtain ⟨LD, hLD34, hD⟩ := exists_const_measureReal_smoothedGibbs_le_exp_of_region.{u, v}
  refine ⟨1280 ^ 2 * LD ^ 4, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ LD ^ 4 := one_le_pow₀ (le_trans (by norm_num) hLD34)
    linarith
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ β h m hβ hh hm hroot hN ξ ρ t k hcρ hρ hξ0 hξ1 hρξ
    hload A hA hAB hAz s hs0 hs1
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hLD1 : (1 : ℝ) ≤ LD := le_trans (by norm_num) hLD34
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hcn : ‖t • EuclideanSpace.single k (1 : ℝ)‖ = |t| := by simp [norm_smul]
  have hr : ∀ z ∈ Metric.closedBall (t • EuclideanSpace.single k (1 : ℝ)) ρ, ‖z‖ ≤ 2 * m :=
    fun z hz => (norm_le_norm_add_const_of_dist_le hz).trans (by rwa [hcn])
  have hTbound := penalty_threshold_ge hLD34 hNr hm hξ0 hρ hρξ (Nat.cast_nonneg _) hload
  set N : ℝ := (Fintype.card ι : ℝ)
  have hu0 : 0 < N * ρ ^ 2 * m ^ 2 := by positivity
  have hLD2 : LD ^ 2 ≤ 1280 ^ 2 * LD ^ 4 := by
    linarith [pow_le_pow_right₀ hLD1 (by norm_num : 2 ≤ 4), (by positivity : 0 ≤ LD ^ 4)]
  -- the scale of the exceptional events
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ρ * m / (1280 * LD ^ 2) := ⟨_, rfl⟩
  have ha1 : a ≤ 1 / 1280 := by
    have h1 : ρ * m ≤ 2 * 1 := mul_le_mul (by linarith [abs_nonneg t]) hm1.le hm.le (by norm_num)
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow_le_pow_left₀ (by norm_num) hLD34 2]
  have hNa : N * a ^ 2 = N * ρ ^ 2 * m ^ 2 / (1280 ^ 2 * LD ^ 4) := by rw [ha]; field_simp
  have hAS : MeasurableSet (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s ⁻¹' A) :=
    hA.preimage (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s).continuous.measurable
  refine (integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add (P := P)
    (aemeasurable_pivot_array k₀ hζ.apply_pivot hζ.aemeasurable) hβ0
    hN (fun _ => h) (fun a i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hAS
    (δ := √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
      Real.exp (-(N * ρ ^ 2 * m ^ 2 / (4096 * LD)))) (by positivity)).trans ?_
  refine le_trans (add_le_add_left (measureReal_le_of_forall_exists_penalty_lt k₀ hζ
    hm hm1.le hξ0 hξ1 hρ.le _ hr hAB hAz (a := a) (by rw [ha]; positivity) ha1 (by rwa [hNa])
    fun ω hω hop => ?_) _) ?_
  · by_contra! hlow
    obtain ⟨hnorm, -, -, hηe⟩ := sign_rows_conditions (fun i k => ζ (i, k) ω) (hζ.apply_pivot · ω)
      patternRows[ζ, ω] fun i => rfl
    refine absurd hω (not_lt.2 (hD _ hβ hN hh hm (by simp) hηe hroot hnorm hs0 hs1 hAS
      (fun z hz => hAB hz) hρ (by rwa [hcn]) ?_ ?_ (hop.trans_eq ?_)
      fun z hz => hTbound.trans (hlow _ hz)))
    · simp [inner_sq_sign_row_smul_single, hcn]
    · rw [finrank_euclideanSpace]
      exact hload.trans (div_le_div_of_nonneg_left hu0.le (by positivity) hLD2)
    · rw [ha]; field_simp
  · rw [hNa]
    exact sum_exp_neg_le hu0.le hLD34 (Real.sqrt_nonneg _)
      (sq_mul_div_le_penalty_rate hNr.le hρ hρξ)

end SpinGlasses
