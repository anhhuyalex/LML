/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanLeTail
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Localization

/-!
# The smoothed Gibbs mass of a region around a signed center

Talagrand, Section 4.3, proof of Theorem 4.3.2, (4.109)--(4.115). Write `N = |ι|`, `M = |κ|`
and `u = N ρ² m²`.

* `SpinGlasses.exists_const_measureReal_smoothedGibbs_le_exp_of_region`: for fixed rows of
  constant squared norm `dim E`, a center `c` with `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²` and a measurable set
  `A ⊆ closedBall c ρ`, the load `dim E ≤ u / L²`, the operator bound `‖∑ (η i ⊗ η i - id)‖ ≤
  N ρ m / L²` and the penalty bound `∑ min 1 ((⟪η i, z⟫² - m²)²) ≥ u / L` on `A` give
  `Ḡ A ≤ exp (-u / (4096 L))`. All numerical bookkeeping of (4.110)--(4.115) is in this lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- **The deterministic region estimate (4.110)--(4.115).** There is a universal `L ≥ 2 ^ 34` such
that the following holds. Let `η` be rows of constant squared norm `dim E` in a finite-dimensional
inner product space `E`, with a unit vector `e` with `⟪η i, e⟫ = 1`, let `β ≥ 1`, `h ≥ 0` and
`m = tanh (β m + h) > 0`. Let `c` be a center with `‖c‖ + ρ ≤ 2 m` and `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²`
(for `c = t eₖ` with sign rows this is an equality), and `A ⊆ closedBall c ρ` measurable. If
`dim E ≤ N ρ² m² / L²`, the operator norm of `∑ i, (η i ⊗ η i - id)` is at most `N ρ m / L²`, and
the truncated penalty is at least `N ρ² m² / L` on `A`, then
`Ḡ A ≤ exp (-(N ρ² m² / (4096 L)))`. -/
theorem exists_const_measureReal_smoothedGibbs_le_exp_of_region :
    ∃ L : ℝ, 2 ^ 34 ≤ L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m → (∀ i, ‖η i‖ ^ 2 = finrank ℝ E) →
      ∀ {c : E} {ρ : ℝ} {A : Set E}, MeasurableSet A → A ⊆ Metric.closedBall c ρ → 0 < ρ →
      ‖c‖ + ρ ≤ 2 * m → ∑ i, ⟪η i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * ρ ^ 2 * m ^ 2 / L ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤
        Fintype.card ι * ρ * m / L ^ 2 →
      (∀ z ∈ A, Fintype.card ι * ρ ^ 2 * m ^ 2 / L ≤
        ∑ i, min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) η).real A ≤
        Real.exp (-(Fintype.card ι * ρ ^ 2 * m ^ 2 / (4096 * L))) := by
  obtain ⟨Lg, hLg0, hLg⟩ := exists_const_measureReal_smoothedGibbs_le_of_opNorm_le.{u, v}
  set L : ℝ := 2 ^ 34 * (1 + Lg) with hL
  have hL34 : (2 : ℝ) ^ 34 ≤ L := by rw [hL]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) 34]
  refine ⟨L, hL34, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hnorm c ρ A hA hAB hρ hcρ hc hload
    hop hTz
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d₀ : ℝ := (finrank ℝ E : ℝ) with hd₀
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have hL1 : (1 : ℝ) ≤ L := le_trans (by norm_num) hL34
  have hL0 : 0 < L := by linarith
  have hL2048 : (2048 : ℝ) ≤ L := le_trans (by norm_num) hL34
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  have ha1 : a ≤ m ^ 2 := by
    rw [ha]; nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 (sq_le_one_iff_abs_le_one m |>.2
      (by rw [abs_of_pos hm]; exact hm1.le)))]
  obtain ⟨hrow2, hrow4⟩ := row_norm_conditions_of_norm_sq_eq_finrank η hnorm
  set u : ℝ := N * ρ ^ 2 * m ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hρ2 : ρ ≤ 2 * m := by have := norm_nonneg c; linarith
  have hd₀0 : 0 ≤ d₀ := Nat.cast_nonneg _
  have hα : d₀ ≤ N * m ^ 4 := by
    refine hload.trans ?_
    have h1 : N * ρ ^ 2 * m ^ 2 ≤ N * (2 * m) ^ 2 * m ^ 2 := by gcongr
    have h2 : u / L ^ 2 ≤ u / 4 := div_le_div_of_nonneg_left hu0.le (by norm_num)
      (by nlinarith)
    nlinarith
  set T : ℝ := u / L with hT
  have hT0 : 0 < T := by positivity
  have hθ : N * ρ * m / L ^ 2 * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ T / 512 := by
    have h1 : 2 * ‖c‖ * ρ + ρ ^ 2 ≤ 4 * m * ρ := by nlinarith [norm_nonneg c]
    have h2 : N * ρ * m / L ^ 2 * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ N * ρ * m / L ^ 2 * (4 * m * ρ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [hT, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : N * ρ * m * (4 * m * ρ) = 4 * u := by rw [hu]; ring
    rw [this]
    nlinarith [mul_pos hu0 hL0]
  have hmain := hLg η hβ hN hh hm he hηe hroot hrow2 hrow4 hα hA hAB hρ hT0 hc hop hθ hTz
  rw [← hd₀, ← ha] at hmain
  refine hmain.trans ?_
  -- the base is at most `B = 1024 Lg L`, the exponent absorbs it
  set B : ℝ := 1024 * Lg * L with hB
  have hB0 : 0 < B := by positivity
  have hbase : 1024 * Lg * a * N * ρ ^ 2 / T ≤ B := by
    have : 1024 * Lg * a * N * ρ ^ 2 / T = 1024 * Lg * L * (a / m ^ 2) := by
      rw [hT, hu]; field_simp
    rw [this, hB]
    have : a / m ^ 2 ≤ 1 := (div_le_one (by positivity)).2 ha1
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1024) hLg0) hL0, div_nonneg ha0.le
      (sq_nonneg m)]
  have hbase0 : 0 ≤ 1024 * Lg * a * N * ρ ^ 2 / T := by positivity
  have hsqrt : Real.sqrt B ≤ L / 4096 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hB, hL]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) 34, mul_pos hLg0 (pow_pos (two_pos : (0 : ℝ) < 2) 34)]
  have hlog : Real.log B ≤ 2 * Real.sqrt B := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hB0)
    rw [Real.log_sqrt hB0.le] at h1
    linarith
  have hM0 : 0 ≤ d₀ := hd₀0
  calc (1024 * Lg * a * N * ρ ^ 2 / T) ^ (d₀ / 2) * Real.exp (-(β * T / 2048))
      ≤ B ^ (d₀ / 2) * Real.exp (-(β * T / 2048)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase0 hbase (by positivity))
          (Real.exp_pos _).le
    _ = Real.exp (Real.log B * (d₀ / 2) + -(β * T / 2048)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hB0]
    _ ≤ Real.exp (-(N * ρ ^ 2 * m ^ 2 / (4096 * L))) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : Real.log B * (d₀ / 2) ≤ Real.sqrt B * d₀ := by nlinarith
        have h2 : Real.sqrt B * d₀ ≤ L / 4096 * (u / L ^ 2) :=
          mul_le_mul hsqrt hload hM0 (by positivity)
        have h3 : L / 4096 * (u / L ^ 2) = u / (4096 * L) := by field_simp
        have h4 : u / L ≤ β * T := by
          rw [hT]; nlinarith [div_nonneg hu0.le hL0.le]
        have h5 : u / (2048 * L) ≤ β * T / 2048 := by
          rw [show u / (2048 * L) = (u / L) / 2048 by field_simp]
          exact div_le_div_of_nonneg_right h4 (by norm_num)
        have h6 : u / (2048 * L) = 2 * (u / (4096 * L)) := by field_simp; ring
        rw [hu] at *
        linarith

end SpinGlasses
