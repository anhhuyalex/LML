/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentFactorReplacement
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.TruncatedTailMean
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialIndependentVariables
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein

/-!
# Concentration of a truncated log-partition function with independent factors

Consider `X = log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν))`, where the variables `x j` are
independent, `W` and the `w j` have values in `[0, 1]`, and `w j = 1` on `[τ, ∞)`. The removal of
the factor `j` increases `X` by at most `log (max b (G {τ ≤ u j}))⁻¹`, where `G ≤ ν / b` is a
probability measure that does not depend on `x j`. If the lower tail of the mass `G {τ ≤ u j}` is
small on the scale `n`, for all such `G`, then `X / n` is close to its mean.

## Main results

* `ProbabilityTheory.measureReal_lt_exp_le_of_abs_log_max_sub_le` and
  `ProbabilityTheory.measureReal_exp_le_le_of_abs_log_max_sub_le`: bounds for a variable `Z` in
  probability, from the mean and the concentration of its truncated logarithm.
* `ProbabilityTheory.exists_isProbabilityMeasure_log_max_sub_le`: the removal of one factor.
* `ProbabilityTheory.hasSubexponentialMGF_log_max_sub_integral_pi`: the truncated logarithm is
  sub-exponential, if the mass of a random half-space has a small negative moment.
* `ProbabilityTheory.exists_forall_integral_sq_log_max_sub_integral_le_of_tail`: for a polynomial
  tail of an order larger than one, the variance of `X` is at most `η n` for every factor.
* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_sub_integral_le_of_tail`: hence `X`
  differs from its mean by at least `η n` with a small probability.
* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_sub_integral_le_exp_of_tail`: for an
  exponential tail, `X` differs from its mean by at least `η n` with probability at most
  `2 exp (-c n)`.
-/

public section

open MeasureTheory Set Function

namespace ProbabilityTheory

/-- **A lower bound in probability from the truncated logarithm.** Let `X = log (max (exp (-a)) Z)`
have a mean of at least `F - η`, and let `-a ≤ F - 2 η`. If `X` differs from its mean by at least
`η` with probability at most `p`, then `Z < exp (F - 2 η)` has a probability of at most `p`. -/
theorem measureReal_lt_exp_le_of_abs_log_max_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} {a E F η p : ℝ} (ha : -a ≤ F - 2 * η)
    (hE : F - η ≤ E)
    (hp : P.real {x | η ≤ |Real.log (max (Real.exp (-a)) (Z x)) - E|} ≤ p) :
    P.real {x | Z x < Real.exp (F - 2 * η)} ≤ p := by
  refine (measureReal_mono fun x hx => ?_).trans hp
  have h := (Real.log_le_iff_le_exp (lt_max_of_lt_left (Real.exp_pos (-a)))).2
    (max_le (Real.exp_le_exp.2 ha) (le_of_lt hx))
  exact (show η ≤ -(Real.log (max (Real.exp (-a)) (Z x)) - E) by linarith).trans (neg_le_abs _)

/-- **An upper bound in probability from the truncated logarithm.** Let
`X = log (max (exp (-a)) Z)` have a mean of at most `F + η`. If `X` differs from its mean by at
least `η` with probability at most `p`, then `exp (F + 2 η) ≤ Z` has a probability of at most `p`.
-/
theorem measureReal_exp_le_le_of_abs_log_max_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} {a E F η p : ℝ} (hE : E ≤ F + η)
    (hp : P.real {x | η ≤ |Real.log (max (Real.exp (-a)) (Z x)) - E|} ≤ p) :
    P.real {x | Real.exp (F + 2 * η) ≤ Z x} ≤ p := by
  refine (measureReal_mono fun x hx => ?_).trans hp
  have h := (Real.le_log_iff_exp_le (lt_max_of_lt_left (Real.exp_pos (-a)))).2
    (le_trans hx (le_max_right (Real.exp (-a)) (Z x)))
  exact (show η ≤ Real.log (max (Real.exp (-a)) (Z x)) - E by linarith).trans (le_abs_self _)

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]

/-- **The removal of one factor from a truncated logarithm.** Let `W` and `w` have values in
`[0, 1]`, with `w = 1` on `[τ, ∞)`. There is a probability measure `G ≤ ν / b`, which does not
depend on `u`, such that the removal of the factor `w (u t)` increases the logarithm by at most
`-log (max b (G {τ ≤ u}))`. -/
theorem exists_isProbabilityMeasure_log_max_sub_le {b τ : ℝ} {W : T → ℝ} {w : ℝ → ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w x = 1) :
    ∃ G : Measure T, IsProbabilityMeasure G ∧ (∀ S, G.real S ≤ ν.real S / b) ∧
      ∀ u : T → ℝ, Measurable u →
        0 ≤ Real.log (max b (∫ t, W t ∂ν)) - Real.log (max b (∫ t, W t * w (u t) ∂ν)) ∧
        Real.log (max b (∫ t, W t ∂ν)) - Real.log (max b (∫ t, W t * w (u t) ∂ν)) ≤
          -Real.log (max b (G.real {t | τ ≤ u t})) := by
  have hWi : Integrable W ν := .of_bound hW.aestronglyMeasurable 1
    (.of_forall fun t => by rw [Real.norm_of_nonneg (hW0 t)]; exact hW1 t)
  have hle (u : T → ℝ) : ∫ t, W t * w (u t) ∂ν ≤ ∫ t, W t ∂ν :=
    integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (hW0 t) (hw0 _)) hWi
      (.of_forall fun t => mul_le_of_le_one_right (hW0 t) (hw1 _))
  have hpos (x : ℝ) : 0 < max b x := hb.trans_le (le_max_left _ _)
  have h0 (u : T → ℝ) : 0 ≤ Real.log (max b (∫ t, W t ∂ν)) -
      Real.log (max b (∫ t, W t * w (u t) ∂ν)) :=
    sub_nonneg.2 (Real.log_le_log (hpos _) (max_le_max le_rfl (hle u)))
  rcases lt_or_ge (∫ t, W t ∂ν) b with hZb | hZb
  · refine ⟨ν, inferInstance, fun S => le_div_self measureReal_nonneg hb hb1,
      fun u _ => ⟨h0 u, ?_⟩⟩
    rw [max_eq_left hZb.le, max_eq_left ((hle u).trans hZb.le), sub_self]
    exact neg_nonneg.2 (Real.log_nonpos (hpos _).le (max_le hb1 measureReal_le_one))
  have hZ : 0 < ∫ t, W t ∂ν := hb.trans_le hZb
  have hZ1 : ∫ t, W t ∂ν ≤ 1 := (integral_mem_Icc_of_forall_mem_Icc hW0 hW1).2
  obtain ⟨G, hG, hGi, hG1, -⟩ := exists_isProbabilityMeasure_integral_eq_div hW hW0 hW1 hZ
  refine ⟨G, hG, fun S => (hG1 S).trans (div_le_div_of_nonneg_left measureReal_nonneg hb hZb),
    fun u hu => ⟨h0 u, ?_⟩⟩
  have h1 : G.real {t | τ ≤ u t} ≤ ∫ t, w (u t) ∂G := by
    rw [← integral_indicator_one (measurableSet_le measurable_const hu)]
    refine integral_mono_of_nonneg (.of_forall fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
      (.of_bound (hw.comp hu).aestronglyMeasurable 1 (.of_forall fun t => ?_))
      (.of_forall fun t => indicator_apply_le' (fun ht => (hwτ _ ht).ge) fun _ => hw0 _)
    rw [Real.norm_of_nonneg (hw0 _)]
    exact hw1 _
  have h2 : ∫ t, W t * w (u t) ∂ν = (∫ t, W t ∂ν) * ∫ t, w (u t) ∂G := by
    rw [hGi, mul_div_cancel₀ _ hZ.ne']
  have h3 : (∫ t, W t ∂ν) * max b (G.real {t | τ ≤ u t}) ≤ max b (∫ t, W t * w (u t) ∂ν) := by
    rw [mul_max_of_nonneg _ _ hZ.le, h2]
    exact max_le_max (mul_le_of_le_one_left hb.le hZ1) (mul_le_mul_of_nonneg_left h1 hZ.le)
  have h4 := Real.log_le_log (mul_pos hZ (hpos _)) h3
  rw [Real.log_mul hZ.ne' (hpos _).ne'] at h4
  rw [max_eq_right hZb]
  linarith

variable {J : Type*} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
  {u : ∀ j, T → Ω j → ℝ} {b τ : ℝ} {W : T → ℝ} {w : J → ℝ → ℝ}

/-- The truncated logarithm of the partition function is measurable and bounded. -/
private theorem measurable_log_max_and_abs_le (hb : 0 < b) (hb1 : b ≤ 1) (hW : Measurable W)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hu : ∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) (hw : ∀ j, Measurable (w j))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ j x, w j x ≤ 1) (s : Finset J) :
    (Measurable fun x : ∀ j, Ω j =>
        Real.log (max b (∫ t, W t * ∏ j ∈ s, w j (u j t (x j)) ∂ν))) ∧
      ∀ x : ∀ j, Ω j, |Real.log (max b (∫ t, W t * ∏ j ∈ s, w j (u j t (x j)) ∂ν))| ≤
        -Real.log b := by
  have hm : Measurable fun z : (∀ j, Ω j) × T => W z.2 * ∏ j ∈ s, w j (u j z.2 (z.1 j)) :=
    (hW.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun j _ => (hw j).comp
      ((hu j).comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))))
  refine ⟨(measurable_const.max hm.stronglyMeasurable.integral_prod_right'.measurable).log,
    fun x => abs_log_max_le hb hb1 (integral_mem_Icc_of_forall_mem_Icc
      (fun t => mul_nonneg (hW0 t) (Finset.prod_nonneg fun j _ => hw0 _ _)) fun t => ?_).2⟩
  exact (mul_le_of_le_one_right (hW0 t) (Finset.prod_le_one₀ (fun j _ => hw0 _ _)
    fun j _ => hw1 _ _)).trans (hW1 t)

/-- The removal of the factor `j`, for all values of the other variables. -/
private theorem exists_isProbabilityMeasure_log_max_erase_sub_le [Fintype J] [DecidableEq J]
    (hb : 0 < b) (hb1 : b ≤ 1) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hu : ∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) (hw : ∀ j, Measurable (w j))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ j x, w j x ≤ 1) (hwτ : ∀ j x, τ ≤ x → w j x = 1) (j : J)
    (x : ∀ j, Ω j) :
    ∃ G : Measure T, IsProbabilityMeasure G ∧ (∀ S, G.real S ≤ ν.real S / b) ∧ ∀ y : Ω j,
      |Real.log (max b (∫ t, W t * ∏ i, w i (u i t (update x j y i)) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν))| ≤
          -Real.log (max b (G.real {t | τ ≤ u j t y})) := by
  have hum (i : J) (y : Ω i) : Measurable fun t => u i t y := (hu i).comp measurable_prodMk_right
  obtain ⟨G, hG, hGν, h⟩ := exists_isProbabilityMeasure_log_max_sub_le (ν := ν) (τ := τ)
    (W := fun t => W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i))) hb hb1
    (hW.mul (Finset.measurable_fun_prod _ fun i _ => (hw i).comp (hum i _)))
    (fun t => mul_nonneg (hW0 t) (Finset.prod_nonneg fun i _ => hw0 _ _))
    (fun t => (mul_le_of_le_one_right (hW0 t) (Finset.prod_le_one₀ (fun i _ => hw0 _ _)
      fun i _ => hw1 _ _)).trans (hW1 t)) (hw j) (hw0 j) (hw1 j) (hwτ j)
  refine ⟨G, hG, hGν, fun y => ?_⟩
  have e (t : T) : W t * ∏ i, w i (u i t (update x j y i)) =
      W t * (∏ i ∈ Finset.univ.erase j, w i (u i t (x i))) * w j (u j t y) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), update_self, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [e]
  rw [abs_sub_comm, abs_of_nonneg (h _ (hum j y)).1]
  exact (h _ (hum j y)).2

/-- The negative logarithm of the mass of a random half-space, truncated: it is measurable, lies in
`[0, log b⁻¹]`, and its upper tail is the lower tail of the mass. -/
private theorem neg_log_max_measureReal_properties {Ω : Type*} [MeasurableSpace Ω]
    {u : T → Ω → ℝ} (hu : Measurable fun z : T × Ω => u z.1 z.2) (hb : 0 < b) (hb1 : b ≤ 1)
    (G : Measure T) [IsProbabilityMeasure G] :
    Measurable (fun y => -Real.log (max b (G.real {t | τ ≤ u t y}))) ∧
      (∀ y, 0 ≤ -Real.log (max b (G.real {t | τ ≤ u t y}))) ∧
      (∀ y, -Real.log (max b (G.real {t | τ ≤ u t y})) ≤ -Real.log b) ∧
      ∀ l, {y | l ≤ -Real.log (max b (G.real {t | τ ≤ u t y}))} ⊆
        {y | G.real {t | τ ≤ u t y} ≤ Real.exp (-l)} := by
  have hpos (x : ℝ) : 0 < max b x := hb.trans_le (le_max_left _ _)
  refine ⟨(measurable_const.max (measurable_measureReal_setOf_le hu τ)).log.neg,
    fun y => neg_nonneg.2 (Real.log_nonpos (hpos _).le (max_le hb1 measureReal_le_one)),
    fun y => neg_le_neg (Real.log_le_log hb (le_max_left _ _)), fun l y hy => ?_⟩
  exact (le_max_right b _).trans ((Real.log_le_iff_le_exp (hpos _)).1 (le_neg_of_le_neg hy))

/-- The second moment of the change for one factor, for a polynomial tail on the scale `n`. -/
private theorem exists_forall_integral_neg_log_max_sq_le_of_tail {K r η : ℝ} (κ : ℝ) (hK : 0 < K)
    (hr : 1 < r) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ {T : Type*} [MeasurableSpace T] {G : Measure T}
      [IsProbabilityMeasure G] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {u : T → Ω → ℝ} {b τ : ℝ} {n : ℕ}, n₀ ≤ n →
      (Measurable fun z : T × Ω => u z.1 z.2) → 0 < b → b ≤ 1 → -Real.log b ≤ κ * n →
      (∀ l ∈ Icc K (n / K), P.real {y | G.real {t | τ ≤ u t y} ≤ Real.exp (-l)} ≤ K * l ^ (-r)) →
      ∫ y, (-Real.log (max b (G.real {t | τ ≤ u t y}))) ^ 2 ∂P ≤ η * n := by
  have hη3 : 0 < η / 3 := by positivity
  have hpow : Filter.Tendsto (fun l : ℝ => l ^ (1 - r)) Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop (sub_pos.2 hr)
  have h1 := hpow.const_mul (|κ| * (K * (r / (r - 1))))
  have h2 := (hpow.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hK)).const_mul
    (|κ| ^ 2 * K ^ 2)
  rw [mul_zero] at h1 h2
  obtain ⟨L, hL1, hKL⟩ := ((h1.eventually_le_const hη3).and (Filter.eventually_ge_atTop K)).exists
  have hL0 : 0 < L := hK.trans_le hKL
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 ((h2.eventually_le_const hη3).and
    ((((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hK).eventually_ge_atTop L).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (L ^ 2 / (η / 3)))))
  refine ⟨n₀, ?_⟩
  intro T _ G hG Ω _ P _ u b τ n hn hu hb hb1 hbκ htail
  obtain ⟨hA1, hLA, hLn⟩ := hn₀ _ hn
  have hA0 : 0 < (n : ℝ) / K := hL0.trans_le hLA
  have hn0 : (0 : ℝ) < n := by
    have := mul_pos hA0 hK
    rwa [div_mul_cancel₀ _ hK.ne'] at this
  obtain ⟨hVm, hV0, hVb, hVt⟩ := neg_log_max_measureReal_properties (τ := τ) hu hb hb1 G
  have hκn : κ * n ≤ |κ| * n := mul_le_mul_of_nonneg_right (le_abs_self κ) hn0.le
  refine (integral_sq_le_of_tail_le (K := |κ| * n) (C := K) (T := n / K) hVm hV0
    (fun y => ((hVb y).trans hbκ).trans hκn) hK.le hL0 hLA hr fun l hl =>
    (measureReal_mono (hVt l)).trans (htail l ⟨hKL.trans hl.1, hl.2⟩)).trans ?_
  have e1 : |κ| * n * (|κ| * n * (K * (n / K : ℝ) ^ (-r))) =
      |κ| ^ 2 * K ^ 2 * (n / K : ℝ) ^ (1 - r) * n := by
    rw [show 1 - r = -r + 1 by ring, Real.rpow_add_one hA0.ne']
    field_simp
  have e2 : L ^ 2 ≤ η / 3 * n := by rwa [div_le_iff₀' hη3] at hLn
  have e3 := mul_le_mul_of_nonneg_right hA1 hn0.le
  have e4 := mul_le_mul_of_nonneg_right hL1 hn0.le
  rw [Function.comp_apply] at e3
  rw [mul_add, e1]
  linarith

/-- **The variance of a truncated log-partition function with independent factors.** Suppose that
for every `j` and every probability measure `G ≤ ν / b` the mass `G {τ ≤ u j}` is at most
`exp (-l)` with a probability of at most `K l ^ (-r)`, for `K ≤ l ≤ n / K`, where `r > 1` and
`b ≥ exp (-κ n)`. For every `η > 0` and all large `n`, the variance of the logarithm of the
partition function, truncated at `b`, is at most `η n` for every factor. The bound for `n` depends
only on `K`, `r`, `κ` and `η`. -/
theorem exists_forall_integral_sq_log_max_sub_integral_le_of_tail {K r η : ℝ} (κ : ℝ) (hK : 0 < K)
    (hr : 1 < r) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ {T : Type*} [MeasurableSpace T] {ν : Measure T}
      [IsProbabilityMeasure ν] {J : Type*} [Fintype J] {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]
      {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)] {u : ∀ j, T → Ω j → ℝ} {b τ : ℝ}
      {W : T → ℝ} {w : J → ℝ → ℝ} {X : (∀ j, Ω j) → ℝ} {n : ℕ}, n₀ ≤ n →
      (∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) → 0 < b → b ≤ 1 → -Real.log b ≤ κ * n →
      (∀ j, ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
        ∀ l ∈ Icc K (n / K),
          (P j).real {y | G.real {t | τ ≤ u j t y} ≤ Real.exp (-l)} ≤ K * l ^ (-r)) →
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) → Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      (∀ x, X x = Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν))) →
      ∫ x, (X x - ∫ y, X y ∂Measure.pi P) ^ 2 ∂Measure.pi P ≤ Fintype.card J * (η * n) := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_integral_neg_log_max_sq_le_of_tail κ hK hr hη
  refine ⟨n₀, ?_⟩
  intro T _ ν _ J _ Ω _ P _ u b τ W w X n hn hu hb hb1 hbκ htail hw hw0 hw1 hwτ hW hW0 hW1 hX
  classical
  obtain rfl : X = fun x => Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν)) := funext hX
  have hall := measurable_log_max_and_abs_le (ν := ν) hb hb1 hW hW0 hW1 hu hw hw0 hw1
  have hmem (s : Finset J) : MemLp (fun x : ∀ j, Ω j =>
      Real.log (max b (∫ t, W t * ∏ j ∈ s, w j (u j t (x j)) ∂ν))) 2 (Measure.pi P) :=
    .of_bound (hall s).1.aestronglyMeasurable (-Real.log b) (.of_forall (hall s).2)
  have hinv (j : J) (x : ∀ j, Ω j) (y : Ω j) :
      Real.log (max b (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (update x j y i)) ∂ν)) =
        Real.log (max b (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν)) := by
    congr! 5 with t
    exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  refine (integral_sq_sub_integral_le_sum_of_update_eq P (hmem Finset.univ)
    (ψ := fun j x => Real.log (max b
      (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν)))
    (fun j => hmem _) hinv).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (η * n) fun j _ => ?_).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul])
  refine (integral_sq_sub_le_add_of_update P (hmem Finset.univ).aestronglyMeasurable
    (hmem _).aestronglyMeasurable j MeasurableSet.univ
    (by simp) (hinv j) (c := η * n) (D := -Real.log b + -Real.log b) (by positivity)
    (fun x _ => ?_) fun x => (abs_sub _ _).trans
      (add_le_add ((hall _).2 x) ((hall _).2 x))).trans_eq (by simp)
  obtain ⟨G, hG, hGν, hGle⟩ := exists_isProbabilityMeasure_log_max_erase_sub_le (ν := ν) hb hb1
    hW hW0 hW1 hu hw hw0 hw1 hwτ j x
  obtain ⟨hVm, hV0, hVb, -⟩ := neg_log_max_measureReal_properties (τ := τ) (hu j) hb hb1 G
  refine le_trans (integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _)
    (.of_bound (hVm.pow_const 2).aestronglyMeasurable ((-Real.log b) ^ 2) (.of_forall fun y => ?_))
    (.of_forall fun y => sq_le_sq' (abs_le.1 (hGle y)).1 (abs_le.1 (hGle y)).2))
      (hn₀ hn (hu j) hb hb1 hbκ (htail j G hG hGν))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hV0 y) (hVb y) 2

/-- **The deviation of a truncated log-partition function from its mean, for a polynomial tail.**
Under the hypotheses of `exists_forall_integral_sq_log_max_sub_integral_le_of_tail` and for at most
`α n` factors, the logarithm of the partition function, truncated at `b`, differs from its mean by
at least `η n` with a probability of at most `p`, for all large `n`. -/
theorem exists_forall_measureReal_abs_log_max_sub_integral_le_of_tail {K r η p : ℝ} (κ α : ℝ)
    (hK : 0 < K) (hr : 1 < r) (hη : 0 < η) (hp : 0 < p) : ∃ n₀ : ℕ, ∀ {T : Type*}
      [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν] {J : Type*} [Fintype J]
      {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
      [∀ j, IsProbabilityMeasure (P j)] {u : ∀ j, T → Ω j → ℝ} {b τ : ℝ} {W : T → ℝ}
      {w : J → ℝ → ℝ} {X : (∀ j, Ω j) → ℝ} {n : ℕ}, n₀ ≤ n → (Fintype.card J : ℝ) ≤ α * n →
      (∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) → 0 < b → b ≤ 1 → -Real.log b ≤ κ * n →
      (∀ j, ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
        ∀ l ∈ Icc K (n / K),
          (P j).real {y | G.real {t | τ ≤ u j t y} ≤ Real.exp (-l)} ≤ K * l ^ (-r)) →
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) → Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      (∀ x, X x = Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν))) →
      (Measure.pi P).real {x | η * n ≤ |X x - ∫ y, X y ∂Measure.pi P|} ≤ p := by
  obtain ⟨n₀, h⟩ := exists_forall_integral_sq_log_max_sub_integral_le_of_tail
    (η := η ^ 2 * p / max α 1) κ hK hr (by positivity)
  refine ⟨max n₀ 1, ?_⟩
  intro T _ ν _ J _ Ω _ P _ u b τ W w X n hn hJ hu hb hb1 hbκ htail hw hw0 hw1 hwτ hW hW0 hW1 hX
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (le_trans (le_max_right _ _) hn)
  have hvar := h (le_trans (le_max_left _ _) hn) hu hb hb1 hbκ htail hw hw0 hw1 hwτ hW hW0 hW1 hX
  have hall := measurable_log_max_and_abs_le (ν := ν) hb hb1 hW hW0 hW1 hu hw hw0 hw1 Finset.univ
  rw [← funext hX] at hall
  have hint : Integrable (fun x => (X x - ∫ y, X y ∂Measure.pi P) ^ 2) (Measure.pi P) :=
    ((MemLp.of_bound hall.1.aestronglyMeasurable (-Real.log b)
      (.of_forall fun x => by rw [Real.norm_eq_abs, hX]; exact hall.2 x)).sub
        (memLp_const _)).integrable_sq
  have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sq_nonneg _) hint
    ((η * n) ^ 2)
  have hsub : (Measure.pi P).real {x | η * n ≤ |X x - ∫ y, X y ∂Measure.pi P|} ≤
      (Measure.pi P).real {x | (η * n) ^ 2 ≤ (X x - ∫ y, X y ∂Measure.pi P) ^ 2} :=
    measureReal_mono fun x hx => by
      rw [mem_ofPred_eq, ← sq_abs (X x - _)]
      exact pow_le_pow_left₀ (by positivity) hx 2
  have hle : (Fintype.card J : ℝ) * (η ^ 2 * p / max α 1 * n) ≤ (η * n) ^ 2 * p := by
    calc _ ≤ max α 1 * n * (η ^ 2 * p / max α 1 * n) := by
          gcongr
          exact hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le)
      _ = _ := by field_simp
  have hpos : 0 < (η * n) ^ 2 := by positivity
  exact hsub.trans (le_of_mul_le_mul_left (hmark.trans (hvar.trans hle)) hpos)

/-- An exponential tail for `K ≤ l ≤ n / K` of a variable with values in `[0, κ n]` holds for all
`l ≥ 0`, with other constants. -/
private theorem measureReal_le_mul_exp_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} {K κ : ℝ} {n : ℕ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hVκ : ∀ ω, V ω ≤ κ * n)
    (h : ∀ l ∈ Icc K (n / K), P.real {ω | l ≤ V ω} ≤ K * Real.exp (-(l / K))) {l : ℝ}
    (hl : 0 ≤ l) :
    P.real {ω | l ≤ V ω} ≤ 3 * K * Real.exp (-(l / (K + κ * K ^ 2))) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  set K' : ℝ := K + κ * K ^ 2 with hK'
  have hKK' : K ≤ K' := le_add_of_nonneg_right (by positivity)
  have hK'0 : 0 < K' := hK0.trans_le hKK'
  -- the bound is trivial for `l ≤ K'`
  have htriv (hlK : l ≤ K') : P.real {ω | l ≤ V ω} ≤ 3 * K * Real.exp (-(l / K')) := by
    refine measureReal_le_one.trans ?_
    have h1 : Real.exp (-1) ≤ Real.exp (-(l / K')) :=
      Real.exp_le_exp.2 (neg_le_neg ((div_le_one hK'0).2 hlK))
    have h2 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1), one_mul]
      exact Real.exp_one_lt_three.le
    nlinarith [Real.exp_pos (-1)]
  rcases le_or_gt l K' with hlK | hlK
  · exact htriv hlK
  rcases le_or_gt l (n / K) with hln | hln
  · refine (h l ⟨hKK'.trans hlK.le, hln⟩).trans ?_
    have h1 : Real.exp (-(l / K)) ≤ Real.exp (-(l / K')) :=
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hl hK0 hKK'))
    nlinarith [Real.exp_pos (-(l / K')), Real.exp_pos (-(l / K))]
  rcases le_or_gt l (κ * n) with hlκ | hlκ
  · have hKn : K ≤ n / K := by
      rw [le_div_iff₀ hK0]
      by_contra hcon
      have h1 : κ * n ≤ κ * K ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (not_le.1 hcon).le hκ
      linarith
    refine ((measureReal_mono fun ω hω => hln.le.trans hω).trans (h _ ⟨hKn, le_rfl⟩)).trans ?_
    have h1 : l / K' ≤ n / K / K := by
      rw [div_div, div_le_div_iff₀ hK'0 (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hlκ (mul_nonneg hK0.le hK0.le)
      nlinarith [mul_nonneg n.cast_nonneg hK0.le (α := ℝ)]
    have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
    nlinarith [Real.exp_pos (-(l / K')), Real.exp_pos (-(n / K / K) : ℝ)]
  · have h1 : {ω | l ≤ V ω} = ∅ := eq_empty_of_forall_notMem fun ω hω =>
      hlκ.not_ge (le_trans hω (hVκ ω))
    rw [h1, measureReal_empty]
    positivity

/-- The change of the truncated logarithm for one factor has the exponential moments of
`-log (max b (G {τ ≤ u j}))`, uniformly in the other variables. -/
private theorem integral_exp_abs_log_max_sub_erase_le [Fintype J] [DecidableEq J]
    {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)] {θ C : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b)
    (hb1 : b ≤ 1) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hu : ∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) (hw : ∀ j, Measurable (w j))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ j x, w j x ≤ 1) (hwτ : ∀ j x, τ ≤ x → w j x = 1)
    (h : ∀ j, ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
      ∫ y, Real.exp (θ * -Real.log (max b (G.real {t | τ ≤ u j t y}))) ∂P j ≤ C)
    (j : J) (x : ∀ j, Ω j) :
    ∫ y, Real.exp (θ * |Real.log (max b (∫ t, W t * ∏ i, w i (u i t (update x j y i)) ∂ν)) -
      Real.log (max b (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν))|) ∂P j ≤ C := by
  obtain ⟨G, hG, hGν, hGle⟩ := exists_isProbabilityMeasure_log_max_erase_sub_le (ν := ν) hb hb1
    hW hW0 hW1 hu hw hw0 hw1 hwτ j x
  obtain ⟨hVm, hV0, hVb, -⟩ := neg_log_max_measureReal_properties (τ := τ) (hu j) hb hb1 G
  have hint : Integrable (fun y =>
      Real.exp (θ * -Real.log (max b (G.real {t | τ ≤ u j t y})))) (P j) := by
    refine .of_bound (hVm.const_mul θ).exp.aestronglyMeasurable
      (Real.exp (θ * -Real.log b)) (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hVb y) hθ)
  exact (integral_mono_of_nonneg (.of_forall fun y => (Real.exp_pos _).le) hint
    (.of_forall fun y => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hGle y) hθ))).trans
    (h j G hG hGν)

/-- **A truncated log-partition function with independent factors is sub-exponential.** Suppose
that for every `j` and every probability measure `G ≤ ν / b` the mass `m = G {τ ≤ u j}` satisfies
`E exp (-θ log (max b m)) ≤ C`. Then the truncated logarithm minus its mean has a sub-exponential
moment generating function, with the variance proxy `8 C ^ 2 / θ ^ 2` for each factor. -/
theorem hasSubexponentialMGF_log_max_sub_integral_pi [Fintype J] {P : ∀ j, Measure (Ω j)}
    [∀ j, IsProbabilityMeasure (P j)] {θ C : ℝ} {X : (∀ j, Ω j) → ℝ} (hθ : 0 < θ) (hb : 0 < b)
    (hb1 : b ≤ 1) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hu : ∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) (hw : ∀ j, Measurable (w j))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ j x, w j x ≤ 1) (hwτ : ∀ j x, τ ≤ x → w j x = 1)
    (h : ∀ j, ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
      ∫ y, Real.exp (θ * -Real.log (max b (G.real {t | τ ≤ u j t y}))) ∂P j ≤ C)
    (hX : ∀ x, X x = Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν))) :
    HasSubexponentialMGF (fun x => X x - ∫ y, X y ∂Measure.pi P)
      (Fintype.card J * (8 * C ^ 2 / θ ^ 2)) (2 / θ) (Measure.pi P) := by
  classical
  obtain rfl : X = fun x => Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν)) := funext hX
  have hall := measurable_log_max_and_abs_le (ν := ν) hb hb1 hW hW0 hW1 hu hw hw0 hw1
  exact hasSubexponentialMGF_sub_integral_pi (ψ := fun j x => Real.log (max b
    (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν))) (hall Finset.univ).1
    (hall Finset.univ).2 (fun j => (hall _).1) (fun j => (hall _).2) hθ fun j x =>
    integral_exp_abs_log_max_sub_erase_le hθ.le hb hb1 hW hW0 hW1 hu hw hw0 hw1 hwτ h j x

/-- **The concentration of a truncated log-partition function with independent factors.** Suppose
that for every `j` and every probability measure `G ≤ ν / b` the mass `G {τ ≤ u j}` is at most
`exp (-l)` with a probability of at most `K exp (-l / K)`, for `K ≤ l ≤ n / K`, where
`b ≥ exp (-κ n)`. Let there be at most `α n` factors. For every `η > 0`, the logarithm of the
partition function, truncated at `b`, differs from its mean by at least `η n` with probability at
most `2 exp (-c n)`. The number `c > 0` depends only on `K`, `κ`, `α` and `η`. -/
theorem exists_forall_measureReal_abs_log_max_sub_integral_le_exp_of_tail {K κ η : ℝ} (α : ℝ)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ {T : Type*} [MeasurableSpace T]
      {ν : Measure T} [IsProbabilityMeasure ν] {J : Type*} [Fintype J] {Ω : J → Type*}
      [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
      {u : ∀ j, T → Ω j → ℝ} {b τ : ℝ} {W : T → ℝ} {w : J → ℝ → ℝ} {X : (∀ j, Ω j) → ℝ} {n : ℕ},
      (Fintype.card J : ℝ) ≤ α * n →
      (∀ j, Measurable fun z : T × Ω j => u j z.1 z.2) → 0 < b → b ≤ 1 → -Real.log b ≤ κ * n →
      (∀ j, ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
        ∀ l ∈ Icc K (n / K),
          (P j).real {y | G.real {t | τ ≤ u j t y} ≤ Real.exp (-l)} ≤ K * Real.exp (-(l / K))) →
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) → Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      (∀ x, X x = Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν))) →
      (Measure.pi P).real {x | η * n ≤ |X x - ∫ y, X y ∂Measure.pi P|} ≤
        2 * Real.exp (-(c * n)) := by
  set θ : ℝ := 1 / (2 * (K + κ * K ^ 2)) with hθ
  have hK0 : 0 < K := one_pos.trans_le hK
  have hθ0 : 0 < θ := by positivity
  obtain ⟨c, hc, h⟩ := exists_forall_measureReal_abs_sub_integral_pi_le_exp (1 + 3 * K) α hθ0 hη
  refine ⟨c, hc, ?_⟩
  intro T _ ν _ J _ Ω _ P _ u b τ W w X n hJ hu hb hb1 hbκ htail hw hw0 hw1 hwτ hW hW0 hW1 hX
  classical
  obtain rfl : X = fun x => Real.log (max b (∫ t, W t * ∏ j, w j (u j t (x j)) ∂ν)) := funext hX
  have hall := measurable_log_max_and_abs_le (ν := ν) hb hb1 hW hW0 hW1 hu hw hw0 hw1
  refine h hJ (hall Finset.univ).1 (hall Finset.univ).2 (ψ := fun j x => Real.log (max b
    (∫ t, W t * ∏ i ∈ Finset.univ.erase j, w i (u i t (x i)) ∂ν))) (fun j => (hall _).1)
    (fun j => (hall _).2) fun j x => ?_
  refine integral_exp_abs_log_max_sub_erase_le hθ0.le hb hb1 hW hW0 hW1 hu hw hw0 hw1 hwτ
    (fun j G hG hGν => ?_) j x
  obtain ⟨hVm, hV0, hVb, hVt⟩ := neg_log_max_measureReal_properties (τ := τ) (hu j) hb hb1 G
  refine (integral_exp_mul_le_of_measureReal_le (μ := P j) hVm.aemeasurable hθ0.le
    (by linarith : θ < 2 * θ) (C := 3 * K) fun l hl =>
      (measureReal_le_mul_exp_of_tail hK hκ (fun y => (hVb y).trans hbκ) (fun l hl =>
        (measureReal_mono (hVt l)).trans (htail j G hG hGν l hl)) hl.le).trans_eq (by
          rw [hθ]
          congr 3
          field_simp)).2.trans_eq ?_
  rw [probReal_univ]
  field

end ProbabilityTheory
