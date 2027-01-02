/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.WeaklyCorrelatedCount
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TruncatedLogPartitionConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The mass of an intersection of random half-spaces

Let `ν` be a probability measure on a family of unit vectors `σ t` whose pairs are rarely
correlated, and let `g k`, `k < M`, be independent standard Gaussian vectors. This file bounds the
probability that `ν {t | ∀ k, τ ≤ ⟪σ t, g k⟫}` is exponentially small, with constants that do not
depend on the level `τ`.

## Main results

* `ProbabilityTheory.exists_forall_integral_max_measureReal_forall_inner_rpow_neg_le`: the `-12`-th
  moment of the truncated mass is at most `(C exp (C τ²))^M`.
* `ProbabilityTheory.exists_forall_measureReal_mass_forall_inner_le_exp`: the mass is at most
  `exp (-ε n)` with probability at most `L exp (-n / L)` if `L α (1 + τ²) ≤ 1` and `M ≤ α n`
  (Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 9.2.3 and (9.39)).
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

universe u v

/-- The step of the induction: the mean over the new half-space, with the other ones fixed. -/
private theorem integral_max_measureReal_forall_inner_cons_le {E T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν] {σ : T → E}
    (hσ : Measurable σ) {b τ A : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (h : ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
      Integrable (fun g => max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ)) (stdGaussian E) ∧
        ∫ g, max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ) ∂stdGaussian E ≤ A)
    {n : ℕ} (g : Fin n → E) :
    ∫ y, max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, (Fin.cons y g : Fin (n + 1) → E) k⟫}) ^ (-12 : ℝ)
        ∂stdGaussian E ≤ max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ) * A := by
  set S : Set T := {t | ∀ k, τ ≤ ⟪σ t, g k⟫} with hS
  have hSm : MeasurableSet S := by
    rw [hS, show {t | ∀ k, τ ≤ ⟪σ t, g k⟫} = ⋂ k, {t | τ ≤ ⟪σ t, g k⟫} by ext; simp]
    exact .iInter fun k => measurableSet_le measurable_const
      (continuous_inner.measurable2 hσ measurable_const)
  obtain ⟨G, hG, hGle, hstep⟩ := exists_isProbabilityMeasure_log_max_sub_le (ν := ν) (τ := τ)
    (W := S.indicator 1) (w := (Ici τ).indicator 1) hb hb1 (measurable_one.indicator hSm)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => indicator_le_self' (fun _ _ => zero_le_one) _)
    (measurable_one.indicator measurableSet_Ici)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ => indicator_le_self' (fun _ _ => zero_le_one) _) fun x hx => indicator_of_mem hx _
  obtain ⟨hGi, hGA⟩ := h G hG hGle
  refine (integral_mono_of_nonneg (.of_forall fun y =>
    Real.rpow_nonneg (le_max_of_le_left hb.le) _) (hGi.const_mul _) (.of_forall fun y => ?_)).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hGA
      (Real.rpow_nonneg (le_max_of_le_left hb.le) _)))
  have hum : Measurable fun t => ⟪σ t, y⟫ := continuous_inner.measurable2 hσ measurable_const
  have h2 := (hstep _ hum).2
  have hW : ∫ t, S.indicator (1 : T → ℝ) t ∂ν = ν.real S := integral_indicator_one hSm
  have hWw : ∫ t, S.indicator (1 : T → ℝ) t * (Ici τ).indicator (1 : ℝ → ℝ) ⟪σ t, y⟫ ∂ν =
      ν.real {t | ∀ k, τ ≤ ⟪σ t, (Fin.cons y g : Fin (n + 1) → E) k⟫} := by
    have hset : {t | ∀ k, τ ≤ ⟪σ t, (Fin.cons y g : Fin (n + 1) → E) k⟫} =
        S ∩ (fun t => ⟪σ t, y⟫) ⁻¹' Ici τ := by
      ext t
      simp [hS, Fin.forall_fin_succ, and_comm]
    rw [hset, ← integral_indicator_one (hSm.inter (hum measurableSet_Ici))]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rw [inter_indicator_one, Pi.mul_apply]
    rfl
  rw [hW, hWw] at h2
  dsimp only
  have hpos (x : ℝ) : 0 < max b x := lt_max_of_lt_left hb
  have h3 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 12))
  rw [Real.rpow_def_of_pos (hpos _), Real.rpow_def_of_pos (hpos _),
    Real.rpow_def_of_pos (hpos _), ← Real.exp_add, Real.exp_le_exp]
  have h4 := Real.exp_le_exp.1 h3
  linarith

/-- One more random half-space multiplies the `-12`-th moment of the truncated mass by at most `A`,
if `A` bounds this moment for one half-space under every measure with density at most `1 / b`. -/
private theorem integral_max_measureReal_forall_inner_rpow_neg_le_pow {E T : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν] {σ : T → E}
    (hσ : Measurable σ) {b τ A : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hA : 0 ≤ A)
    (h : ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
      Integrable (fun g => max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ)) (stdGaussian E) ∧
        ∫ g, max b (G.real {t | τ ≤ ⟪σ t, g⟫}) ^ (-12 : ℝ) ∂stdGaussian E ≤ A) (M : ℕ) :
    Integrable (fun g : Fin M → E => max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ))
        (Measure.pi fun _ => stdGaussian E) ∧
      ∫ g : Fin M → E, max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ)
        ∂(Measure.pi fun _ => stdGaussian E) ≤ A ^ M := by
  have hint (n : ℕ) : Integrable (fun g : Fin n → E =>
      max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ))
      (Measure.pi fun _ => stdGaussian E) := by
    have hS : MeasurableSet {p : (Fin n → E) × T | ∀ k, τ ≤ ⟪σ p.2, p.1 k⟫} := by
      rw [show {p : (Fin n → E) × T | ∀ k, τ ≤ ⟪σ p.2, p.1 k⟫} =
        ⋂ k, {p | τ ≤ ⟪σ p.2, p.1 k⟫} by ext; simp]
      exact .iInter fun k => measurableSet_le measurable_const
        (continuous_inner.measurable2 (hσ.comp measurable_snd)
          ((measurable_pi_apply k).comp measurable_fst))
    have hm : Measurable fun g : Fin n → E => ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫} :=
      (measurable_measure_prodMk_left hS).ennreal_toReal
    refine .of_bound ((measurable_const.max hm).pow_const _).aestronglyMeasurable
      (b ^ (-12 : ℝ)) (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_of_le_left hb.le) _)]
    exact Real.rpow_le_rpow_of_nonpos hb (le_max_left _ _) (by norm_num)
  refine ⟨hint M, ?_⟩
  induction M with
  | zero => simp [max_eq_right hb1]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stdGaussian E) 0).symm
    have hi := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (hint (n + 1))
    refine (hmp.integral_comp' _).symm.trans_le ?_
    refine (integral_prod_symm _ hi).trans_le ?_
    rw [pow_succ]
    refine (integral_mono hi.integral_prod_right ((hint n).mul_const A) fun g => ?_).trans ?_
    · simpa only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero'] using
        integral_max_measureReal_forall_inner_cons_le hσ hb hb1 h g
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ih hA

/-- A measure with density at most `1 / b` has a product at most `1 / b²` times the product. -/
private theorem prod_real_le_of_forall_real_le_div {T : Type*} [MeasurableSpace T]
    {ν G : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure G] {b : ℝ} (hb : 0 < b)
    (h : ∀ S, G.real S ≤ ν.real S / b) (A : Set (T × T)) :
    (G.prod G).real A ≤ (ν.prod ν).real A / b ^ 2 := by
  have hle : G ≤ ENNReal.ofReal b⁻¹ • ν := Measure.le_iff.2 fun S _ => by
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hb.le), inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (h S)
  have h2 := Measure.prod_mono hle hle A
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hb.le)] at h2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) h2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  ring

/-- A probability bound by one is a bound `L exp (-n / L)` for bounded `n`. -/
private theorem one_le_mul_exp_neg_div {L n : ℝ} (hL : 3 ≤ L) (hn : n ≤ L) :
    1 ≤ L * Real.exp (-(n / L)) := by
  have h1 : n / L ≤ 1 := (div_le_one (by linarith)).2 hn
  rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
  exact (Real.exp_le_exp.2 h1).trans (Real.exp_one_lt_d9.le.trans (le_trans (by norm_num) hL))

/-- The arithmetic of Markov's inequality for the mass of the intersection. -/
private theorem pow_div_rpow_le_mul_exp_neg_div {C κ L α τ n b : ℝ} {M : ℕ} (hC : 1 ≤ C)
    (hκ : 0 < κ) (hL : 0 < L) (hb : b = Real.exp (-(κ * n))) (hn : 0 ≤ n) (hM : (M : ℝ) ≤ α * n)
    (hα : 0 ≤ α) (hsmall : L * α * (1 + τ ^ 2) ≤ 1) (hL1 : (Real.log C + C) / (6 * κ) ≤ L)
    (hL2 : 1 / (6 * κ) ≤ L) (hL3 : 1 ≤ L) :
    (C * Real.exp (C * τ ^ 2)) ^ M / b ^ (-12 : ℝ) ≤ L * Real.exp (-(n / L)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hbase : C * Real.exp (C * τ ^ 2) ≤ Real.exp ((Real.log C + C) * (1 + τ ^ 2)) := by
    rw [show (Real.log C + C) * (1 + τ ^ 2) =
      Real.log C + (C * τ ^ 2 + (C + Real.log C * τ ^ 2)) by ring, Real.exp_add, Real.exp_log hC0]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))) hC0.le
  have hMle : (M : ℝ) * ((Real.log C + C) * (1 + τ ^ 2)) ≤ 6 * κ * n := by
    rw [div_le_iff₀ (by positivity)] at hL1
    have h1 : α * (1 + τ ^ 2) ≤ 1 / L := by
      rw [le_div_iff₀ hL]
      linarith
    calc (M : ℝ) * ((Real.log C + C) * (1 + τ ^ 2))
        ≤ α * n * ((Real.log C + C) * (1 + τ ^ 2)) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = n * (Real.log C + C) * (α * (1 + τ ^ 2)) := by ring
      _ ≤ n * (L * (6 * κ)) * (1 / L) := by
          have h0 : 0 ≤ α * (1 + τ ^ 2) := mul_nonneg hα (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hL1 hn) h1 h0 (by positivity)
      _ = 6 * κ * n := by field_simp
  have h6 : n / L ≤ 6 * κ * n := by
    rw [div_le_iff₀ (by positivity)] at hL2
    rw [div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hn]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (hb ▸ Real.exp_pos _) _), hb, ← Real.exp_mul]
  refine (pow_le_pow_left₀ (by positivity) hbase M).trans ?_
  rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hL3)
  linarith

/-- **The negative moment of the mass of an intersection of random half-spaces.** There are
universal `c > 0` and `C` such that, if pairs of the unit vectors `σ t` have correlation above `c`
with probability at most `η`, `C η ≤ b⁴` and `0 < b ≤ 1`, then the `-12`-th moment of
`max b (ν {t | ∀ k < M, τ ≤ ⟪σ t, g k⟫})` is at most `(C exp (C τ²)) ^ M`. -/
theorem exists_forall_integral_max_measureReal_forall_inner_rpow_neg_le :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 1 ≤ C ∧ ∀ (E : Type u) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (T : Type v) [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν] (σ : T → E)
      (η b τ : ℝ) (M : ℕ), Measurable σ → (∀ t, ‖σ t‖ = 1) →
      (ν.prod ν).real {q | c < ⟪σ q.1, σ q.2⟫} ≤ η → C * η ≤ b ^ 4 → 0 < b → b ≤ 1 →
      Integrable (fun g : Fin M → E =>
          max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ))
          (Measure.pi fun _ => stdGaussian E) ∧
        ∫ g : Fin M → E, max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ)
          ∂(Measure.pi fun _ => stdGaussian E) ≤ (C * Real.exp (C * τ ^ 2)) ^ M := by
  obtain ⟨c, C, hc, hc2, hC, H⟩ :=
    exists_forall_integral_max_measureReal_inner_rpow_neg_le.{u, v}
  refine ⟨c, max C 1, hc, hc2, le_max_right _ _,
    fun E _ _ _ _ _ T _ ν _ σ η b τ M hσ hσ1 hov hη hb hb1 => ?_⟩
  refine integral_max_measureReal_forall_inner_rpow_neg_le_pow hσ hb hb1 (by positivity)
    (fun G _ hG => ?_) M
  have hη0 : 0 ≤ η := measureReal_nonneg.trans hov
  have hG2 := (prod_real_le_of_forall_real_le_div hb hG _).trans
    (div_le_div_of_nonneg_right hov (sq_nonneg b))
  have hCη : C * (η / b ^ 2) ≤ b ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_add]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0).trans hη
  obtain ⟨hi, hle⟩ := H E T G σ _ b τ hσ hσ1 hG2 hCη hb
  refine ⟨hi, hle.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) (Real.exp_pos _).le
    (by positivity))⟩

/-- **The mass of an intersection of random half-spaces is rarely exponentially small**
(Talagrand, Volume II, Theorem 9.2.3 and the event (9.39)). There is a universal `c > 0` such
that for all `δ, ε > 0` there is `L` with the following property. Let pairs of the unit vectors
`σ t` have correlation above `c` with probability at most `exp (-δ n)`, and let `M ≤ α n`, `0 ≤ α`,
`L α (1 + τ²) ≤ 1`. Then `ν {t | ∀ k < M, τ ≤ ⟪σ t, g k⟫} ≤ exp (-ε n)` with probability at most
`L exp (-n / L)`. The constant `L` does not depend on `τ`, `α`, `n` or `M`. -/
theorem exists_forall_measureReal_mass_forall_inner_le_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (T : Type v) [MeasurableSpace T] (ν : Measure T)
      [IsProbabilityMeasure ν] (σ : T → E) (α τ n : ℝ) (M : ℕ), Measurable σ → (∀ t, ‖σ t‖ = 1) →
      (ν.prod ν).real {q | c < ⟪σ q.1, σ q.2⟫} ≤ Real.exp (-(δ * n)) → 0 ≤ n → (M : ℝ) ≤ α * n →
      0 ≤ α → L * α * (1 + τ ^ 2) ≤ 1 →
      (Measure.pi fun _ : Fin M => stdGaussian E).real
          {g | ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫} ≤ Real.exp (-(ε * n))} ≤
        L * Real.exp (-(n / L)) := by
  obtain ⟨c, C, hc, -, hC, H⟩ :=
    exists_forall_integral_max_measureReal_forall_inner_rpow_neg_le.{u, v}
  refine ⟨c, hc, fun δ ε hδ hε => ?_⟩
  set κ := min ε (δ / 8) with hκ
  have hκ0 : 0 < κ := lt_min hε (by positivity)
  set L := max (max 3 (2 * Real.log C / δ)) (max ((Real.log C + C) / (6 * κ)) (1 / (6 * κ)))
    with hL
  have hL3 : 3 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL0 : 0 < L := by linarith
  refine ⟨L, hL0, fun E _ _ _ _ _ T _ ν _ σ α τ n M hσ hσ1 hov hn hM hα hsmall => ?_⟩
  rcases lt_or_ge n (2 * Real.log C / δ) with hn0 | hn0
  · refine measureReal_le_one.trans (one_le_mul_exp_neg_div hL3 ?_)
    exact hn0.le.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCn : C * Real.exp (-(δ * n)) ≤ Real.exp (-(κ * n)) ^ 4 := by
    have h1 : Real.log C ≤ δ * n / 2 := by
      rw [div_le_iff₀ hδ] at hn0
      linarith
    conv_lhs => rw [← Real.exp_log (zero_lt_one.trans_le hC), ← Real.exp_add]
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right ε (δ / 8)) hn]
  set b := Real.exp (-(κ * n)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  obtain ⟨hi, hle⟩ := H E T ν σ _ b τ M hσ hσ1 hov hCn hb0
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hsub : {g : Fin M → E | ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫} ≤ Real.exp (-(ε * n))} ⊆
      {g | b ^ (-12 : ℝ) ≤ max b (ν.real {t | ∀ k, τ ≤ ⟪σ t, g k⟫}) ^ (-12 : ℝ)} := fun g hg => by
    refine Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hb0) (max_le le_rfl (le_trans hg ?_))
      (by norm_num)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn))
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun g =>
    Real.rpow_nonneg (le_max_of_le_left hb0.le) _) hi (b ^ (-12 : ℝ))).trans hle
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos hb0 _)] at hmarkov
  refine (measureReal_mono hsub).trans (hmarkov.trans ?_)
  exact pow_div_rpow_le_mul_exp_neg_div hC hκ0 hL0 hb hn hM hα hsmall
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (by linarith)

end ProbabilityTheory
