/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second moment of the negative part of a real random variable

For a measure `μ` on `ℝ` with a second moment:

* `ProbabilityTheory.continuous_integral_min_sub_zero_sq`: `b ↦ ∫ (min (z - b) 0)² dμ` is
  continuous when `μ` is finite (Talagrand, *Spin Glasses*, Vol. I, Lemma 3.3.9);
* `ProbabilityTheory.integral_min_zero_sq_of_map_neg_eq`: if `μ` is symmetric,
  `∫ (min z 0)² dμ = (∫ z² dμ) / 2`;
* `ProbabilityTheory.neg_integral_id_mul_le_sqrt`: Cauchy–Schwarz on the negative half-line,
  `-∫ z V z dμ ≤ (∫ (min z 0)² dμ · ∫ V² dμ)^(1/2)` for `V ≥ 0` a.e.
-/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

/-- **Lemma 3.3.9:** `b ↦ ∫ (min (z - b) 0)² dμ`, that is `∫_{z ≤ b} (z - b)² dμ`, is continuous
for every finite measure with a second moment. -/
theorem continuous_integral_min_sub_zero_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) : Continuous fun b => ∫ z, min (z - b) 0 ^ 2 ∂μ := by
  refine continuous_iff_continuousAt.2 fun b₀ => ?_
  have hdom : Integrable (fun z => (|z| + (|b₀| + 1)) ^ 2) μ :=
    ((hμ.norm.add (memLp_const (|b₀| + 1))).integrable_sq).congr (ae_of_all _ fun z => rfl)
  refine continuousAt_of_dominated (Eventually.of_forall fun b => ?_) ?_ hdom
    (ae_of_all _ fun z => by fun_prop)
  · exact (by fun_prop : Continuous fun z : ℝ => min (z - b) 0 ^ 2).aestronglyMeasurable
  filter_upwards [Metric.ball_mem_nhds b₀ one_pos] with b hb
  refine ae_of_all _ fun z => ?_
  rw [Metric.mem_ball, Real.dist_eq] at hb
  have hb' : |b| ≤ |b₀| + 1 := by
    have := abs_sub_abs_le_abs_sub b b₀
    linarith
  have h1 : |min (z - b) 0| ≤ |z| + (|b₀| + 1) := by
    have h2 : |min (z - b) 0| ≤ |z - b| := by
      rcases le_total (z - b) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
    exact h2.trans ((abs_sub _ _).trans (add_le_add le_rfl hb'))
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- For a symmetric measure with a second moment, `∫_{z ≤ 0} z² = (1/2) ∫ z²`; for a standard
Gaussian the value is `1/2` (Talagrand, Eq. (3.143)). -/
theorem integral_min_zero_sq_of_map_neg_eq {μ : Measure ℝ} (hμ : MemLp id 2 μ)
    (hsym : μ.map Neg.neg = μ) :
    ∫ z, min z 0 ^ 2 ∂μ = (∫ z, z ^ 2 ∂μ) / 2 := by
  have hmin : ∀ f : ℝ → ℝ, (∀ z, |f z| ≤ |z|) → Continuous f →
      Integrable (fun z => f z ^ 2) μ := fun f hf hfc => by
    refine Integrable.mono' hμ.integrable_sq (hfc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_pow, Real.norm_eq_abs, id_eq, ← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
  have habs : ∀ z : ℝ, |min z 0| ≤ |z| := fun z => by
    rcases le_total z 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  have h1 := hmin (fun z => min z 0) habs (by fun_prop)
  have h2 := hmin (fun z => min (-z) 0) (fun z => (habs (-z)).trans_eq (abs_neg z)) (by fun_prop)
  have hflip : ∫ z, min (-z) 0 ^ 2 ∂μ = ∫ z, min z 0 ^ 2 ∂μ := by
    conv_rhs => rw [← hsym]
    rw [integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun z : ℝ => min z 0 ^ 2).aestronglyMeasurable]
  have hsum : ∫ z, z ^ 2 ∂μ = (∫ z, min z 0 ^ 2 ∂μ) + ∫ z, min (-z) 0 ^ 2 ∂μ := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rcases le_total z 0 with h | h
    · simp [min_eq_left h, min_eq_right (neg_nonneg.2 h)]
    · simp [min_eq_right h, min_eq_left (neg_nonpos.2 h)]
  rw [hsum, hflip]
  ring

/-- Cauchy--Schwarz on the negative half-line: for `V ≥ 0` almost everywhere,
`-∫ x V x dμ ≤ (∫ (min x 0)² dμ · ∫ V² dμ)^(1/2)`. -/
theorem neg_integral_id_mul_le_sqrt {μ : Measure ℝ} (hμ : MemLp id 2 μ) {V : ℝ → ℝ}
    (hV : MemLp V 2 μ) (hV0 : ∀ᵐ x ∂μ, 0 ≤ V x) :
    -∫ x, x * V x ∂μ ≤ Real.sqrt ((∫ x, min x 0 ^ 2 ∂μ) * ∫ x, V x ^ 2 ∂μ) := by
  have hm : MemLp (fun x : ℝ => -min x 0) 2 μ := by
    refine hμ.mono (by fun_prop : Measurable fun x : ℝ => -min x 0).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_neg, id_eq]
    rcases le_total x 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, norm_zero]; exact norm_nonneg _
  have hm0 : ∀ x : ℝ, 0 ≤ -min x 0 := fun x => neg_nonneg.2 (min_le_right _ _)
  have hxV : Integrable (fun x => x * V x) μ := hμ.integrable_mul hV
  have hle : -∫ x, x * V x ∂μ ≤ ∫ x, -min x 0 * V x ∂μ := by
    rw [← integral_neg]
    refine integral_mono_ae hxV.neg (hm.integrable_mul hV) (hV0.mono fun x hx => ?_)
    change -(x * V x) ≤ -min x 0 * V x
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx
  refine hle.trans ?_
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (f := fun x => -min x 0) (g := V) Real.HolderConjugate.two_two (ae_of_all _ hm0)
    hV0 (by simpa using hm) (by simpa using hV)
  simp only [Real.rpow_two, neg_sq] at hCS
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at hCS

end ProbabilityTheory
