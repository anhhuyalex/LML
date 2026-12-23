/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment

/-!
# The mean of the logarithm of an exponential integral of a step, for a Gaussian process

Let `u` be a centred Gaussian process of variance `1`, and let `G` be a probability measure on its
index set for which two independent indices rarely have a covariance larger than a number `c < 1`.
Let `h` be a step of height `s ^ 2 / p` which is constant on `[s, ∞)`, where `p` is of the order
`(1 - c) ^ 2`. Then the mean of `log ∫ exp (h ∘ u) dG` is at least half of the height, up to a
constant. The bound follows from a negative moment of the mass of the half-space `{s ≤ u}`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.le_integral_log_integral_exp`: the lower bound.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 9.2.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {A p β s : ℝ}
  {h : ℝ → ℝ} {v : T → ℝ}

/-- The logarithm of the exponential integral of a function with values in `[0, A]` is in
`[0, A]`. -/
private theorem log_integral_exp_mem_Icc (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hv : Measurable v) : Integrable (fun t => Real.exp (h (v t))) G ∧
      1 ≤ ∫ t, Real.exp (h (v t)) ∂G ∧ Real.log (∫ t, Real.exp (h (v t)) ∂G) ∈ Icc 0 A := by
  have hi : Integrable (fun t => Real.exp (h (v t))) G :=
    .of_bound (hh.comp hv).exp.aestronglyMeasurable (Real.exp A) (.of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (h0 _).2)
  have h1 : 1 ≤ ∫ t, Real.exp (h (v t)) ∂G := by
    simpa using integral_mono (integrable_const 1) hi fun t => Real.one_le_exp (h0 (v t)).1
  refine ⟨hi, h1, Real.log_nonneg h1, ?_⟩
  rw [Real.log_le_iff_le_exp (one_pos.trans_le h1)]
  simpa using integral_mono hi (integrable_const (Real.exp A)) fun t => Real.exp_le_exp.2 (h0 _).2

/-- **A lower bound for the exponential integral.** If `h` has values in `[0, A]` and is `A` on
`[s, ∞)`, then `log ∫ exp (h ∘ v)` is at least `A + log (max β Y)`, where `Y` is the mass of
`{s ≤ v}` and `A ≤ -log β`. -/
private theorem add_log_max_le_log_integral_exp (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 A)
    (hs : ∀ y, s ≤ y → h y = A) (hv : Measurable v) (hβ : 0 < β) (hA : A ≤ -Real.log β) :
    A + Real.log (max β (G.real {t | s ≤ v t})) ≤ Real.log (∫ t, Real.exp (h (v t)) ∂G) := by
  obtain ⟨hi, h1, h2, -⟩ := log_integral_exp_mem_Icc (G := G) hh h0 hv
  rcases le_total (G.real {t | s ≤ v t}) β with hY | hY
  · rw [max_eq_left hY]
    linarith
  rw [max_eq_right hY, ← Real.log_exp A, ← Real.log_mul (Real.exp_pos _).ne' (hβ.trans_le hY).ne']
  have hm : MeasurableSet {t | s ≤ v t} := measurableSet_le measurable_const hv
  refine Real.log_le_log (mul_pos (Real.exp_pos _) (hβ.trans_le hY)) ?_
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono ((integrable_const _).indicator hm) hi fun t => ?_
  refine indicator_le' (g := fun t => Real.exp (h (v t))) (fun t ht => ?_)
    (fun _ _ => (Real.exp_pos _).le) t
  exact (congrArg Real.exp (hs _ ht)).ge

/-- **The mean for a Gaussian process.** Let `u` be a Gaussian process of variance `1` for which
two independent indices of law `G` rarely have a covariance larger than `c < 1`. If `h` has values
in `[0, s ^ 2 / p]` and is `s ^ 2 / p` on `[s, ∞)`, then the mean of `log ∫ exp (h ∘ u)` is at least
`s ^ 2 / (2 p) - 3 / p`. -/
theorem IsGaussianProcess.le_integral_log_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : T → Ω → ℝ} (hu : IsGaussianProcess u P)
    (hum : Measurable fun z : T × Ω => u z.1 z.2) (hu0 : ∀ t, ∫ ω, u t ω ∂P = 0)
    (hu1 : ∀ t, ∫ ω, u t ω ^ 2 ∂P = 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : (1 - c) ^ 2 = 1536 * p) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hcov : (G.prod G).real {q | c < ∫ ω, u q.1 ω * u q.2 ω ∂P} ≤ β ^ 12)
    (hh : Measurable h) (h0 : ∀ y, h y ∈ Icc 0 (s ^ 2 / p)) (hs : ∀ y, s ≤ y → h y = s ^ 2 / p)
    (hA : s ^ 2 / p ≤ -Real.log β) :
    s ^ 2 / (2 * p) - 3 / p ≤ ∫ ω, Real.log (∫ t, Real.exp (h (u t ω)) ∂G) ∂P := by
  have := hu.isProbabilityMeasure
  have hp0 : 0 < p := by nlinarith [pow_pos (sub_pos.2 hc1) 2]
  have huω (ω : Ω) : Measurable fun t => u t ω := hum.comp measurable_prodMk_right
  set M : Ω → ℝ := fun ω => max β (G.real {t | s ≤ u t ω}) with hM
  have hMm : Measurable M := measurable_const.max (measurable_measureReal_setOf_le hum s)
  have hMβ (ω : Ω) : β ≤ M ω := le_max_left _ _
  have hM0 (ω : Ω) : 0 < M ω := hβ.trans_le (hMβ ω)
  have hM1 (ω : Ω) : M ω ≤ 1 := max_le hβ1 measureReal_le_one
  have hiL : Integrable (fun ω => Real.log (M ω)) P :=
    .of_bound hMm.log.aestronglyMeasurable (-Real.log β) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hM0 ω).le (hM1 ω))]
      exact neg_le_neg (Real.log_le_log hβ (hMβ ω)))
  have hiR : Integrable (fun ω => M ω ^ (-p)) P :=
    .of_bound (hMm.pow_const _).aestronglyMeasurable (β ^ (-p)) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM0 ω).le _)]
      exact Real.rpow_le_rpow_of_nonpos hβ (hMβ ω) (neg_nonpos.2 hp0.le))
  have hiF : Integrable (fun ω => Real.log (∫ t, Real.exp (h (u t ω)) ∂G)) P :=
    .of_bound (((hh.comp hum).exp.comp
      measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable)
      (s ^ 2 / p) (.of_forall fun ω => by
        obtain ⟨-, -, h2⟩ := log_integral_exp_mem_Icc (G := G) hh h0 (huω ω)
        rw [Real.norm_of_nonneg h2.1]
        exact h2.2)
  have hneg := hu.integral_max_measureReal_rpow_neg_le (τ := s) hum hu0 hu1 hβ hc0 hc1 hp hcov
  set K : ℝ := 2 * Real.exp (2 + s ^ 2 / 2) with hK
  have hK0 : 0 < K := by positivity
  have hlK : Real.log K ≤ 3 + s ^ 2 / 2 := by
    rw [hK, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hpt (ω : Ω) : -p * Real.log (M ω) ≤ M ω ^ (-p) / K + (Real.log K - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hM0 ω) (-p)) hK0)
    rw [Real.log_div (Real.rpow_pos_of_pos (hM0 ω) _).ne' hK0.ne', Real.log_rpow (hM0 ω)] at h1
    linarith
  have h1 := integral_mono (hiL.const_mul (-p)) ((hiR.div_const K).add (integrable_const _)) hpt
  rw [integral_const_mul, integral_add' (hiR.div_const K) (integrable_const _), integral_div,
    integral_const, probReal_univ, one_smul] at h1
  have h2 := (div_le_one hK0).2 hneg
  have h3 := integral_mono ((integrable_const (s ^ 2 / p)).add hiL) hiF fun ω =>
    add_log_max_le_log_integral_exp (G := G) hh h0 hs (huω ω) hβ hA
  rw [integral_add' (integrable_const _) hiL, integral_const, probReal_univ, one_smul] at h3
  refine le_trans ?_ h3
  have h4 : -(3 + s ^ 2 / 2) / p ≤ ∫ ω, Real.log (M ω) ∂P := by
    rw [div_le_iff₀ hp0]
    linarith
  refine le_trans (le_of_eq ?_) (add_le_add_right h4 _)
  field_simp
  ring

end ProbabilityTheory
