/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Moments.Variance

/-!
# The part of a function of a sum that is not additive

Let `Y` and `Y'` be independent with the same law, and let `h (Y, Y')` be bounded and symmetric with
the projection `a y = 𝔼 h (y, Y')` and the mean `c`. Hoeffding's decomposition is
`h (y, y') = c + (a y - c) + (a y' - c) + r (y, y')` with orthogonal terms. So
`𝔼 h² + c² = 2 𝔼 a² + 𝔼 r²`.

For `h (y, y') = g (y + y')` the remainder `r` vanishes only if `g` is affine. A bounded odd
function with this property is `0`. This file proves the quantitative form for a sequence of
functions with a common Lipschitz constant: if `𝔼 r²` tends to `0`, the functions tend to `0`.

## Main results

* `MeasureTheory.integral_sq_add_sq_integral_eq`: the decomposition of the second moment.
* `MeasureTheory.integral_sq_comp_add_eq_of_odd`: the case of an odd function of a sum.
* `MeasureTheory.tendsto_zero_of_tendsto_integral_sq`: for functions with a common Lipschitz
  constant, convergence to `0` in mean square implies pointwise convergence.
* `MeasureTheory.tendsto_zero_of_tendsto_add_sub_sub`: bounded functions that are asymptotically
  additive tend to `0`.
* `MeasureTheory.tendsto_zero_of_tendsto_second_moment_remainder`: the same for odd functions that
  are asymptotically additive in mean square.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, 1948.
-/

public section

open Filter Topology Set

namespace MeasureTheory

/-- The expansion of the second moment of `h - A - B + c` for bounded functions. -/
private theorem integral_sq_sub_sub_add_eq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {h A B : β → ℝ} {C : ℝ} (hh : Measurable h) (hA : Measurable A)
    (hB : Measurable B) (hhC : ∀ z, |h z| ≤ C) (hAC : ∀ z, |A z| ≤ C) (hBC : ∀ z, |B z| ≤ C)
    (c : ℝ) :
    ∫ z, (h z - A z - B z + c) ^ 2 ∂ν = ∫ z, h z * h z ∂ν - 2 * ∫ z, h z * A z ∂ν -
      2 * ∫ z, h z * B z ∂ν + 2 * ∫ z, A z * B z ∂ν + ∫ z, A z * A z ∂ν + ∫ z, B z * B z ∂ν +
        2 * c * ∫ z, h z ∂ν - 2 * c * ∫ z, A z ∂ν - 2 * c * ∫ z, B z ∂ν + c ^ 2 := by
  have hb {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) (hfC : ∀ z, |f z| ≤ C)
      (hgC : ∀ z, |g z| ≤ C) : Integrable (fun z => f z * g z) ν :=
    Integrable.of_bound (hf.mul hg).aestronglyMeasurable (C * C) (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul (hfC z) (hgC z) (norm_nonneg _) ((abs_nonneg _).trans (hfC z)))
  have hi {f : β → ℝ} (hf : Measurable f) (hfC : ∀ z, |f z| ≤ C) : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have i1 := hb hh hh hhC hhC
  have i2 := (hb hh hA hhC hAC).const_mul 2
  have i3 := (hb hh hB hhC hBC).const_mul 2
  have i4 := (hb hA hB hAC hBC).const_mul 2
  have i5 := hb hA hA hAC hAC
  have i6 := hb hB hB hBC hBC
  have i7 := (hi hh hhC).const_mul (2 * c)
  have i8 := (hi hA hAC).const_mul (2 * c)
  have i9 := (hi hB hBC).const_mul (2 * c)
  have i10 : Integrable (fun _ : β => c ^ 2) ν := integrable_const _
  have e (z : β) : (h z - A z - B z + c) ^ 2 = h z * h z - 2 * (h z * A z) -
      2 * (h z * B z) + 2 * (A z * B z) + A z * A z + B z * B z +
        2 * c * h z - 2 * c * A z - 2 * c * B z + c ^ 2 := by ring
  simp only [e]
  rw [integral_add (by fun_prop) i10, integral_sub (by fun_prop) i9,
    integral_sub (by fun_prop) i8, integral_add (by fun_prop) i7, integral_add (by fun_prop) i6,
    integral_add (by fun_prop) i5, integral_add (by fun_prop) i4, integral_sub (by fun_prop) i3,
    integral_sub i1 i2]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Hoeffding's decomposition of the second moment** of a bounded symmetric function `h` of two
independent variables with the same law. -/
theorem integral_sq_add_sq_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h : α × α → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ z, |h z| ≤ C)
    (hs : ∀ x y, h (x, y) = h (y, x)) :
    ∫ z, h z ^ 2 ∂μ.prod μ + (∫ z, h z ∂μ.prod μ) ^ 2 =
      2 * ∫ x, (∫ y, h (x, y) ∂μ) ^ 2 ∂μ + ∫ z, (h z - ∫ y, h (z.1, y) ∂μ -
        ∫ y, h (z.2, y) ∂μ + ∫ z, h z ∂μ.prod μ) ^ 2 ∂μ.prod μ := by
  obtain ⟨a, ha⟩ : ∃ a : α → ℝ, a = fun x => ∫ y, h (x, y) ∂μ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, h z ∂μ.prod μ := ⟨_, rfl⟩
  have ham : Measurable a := ha ▸ hm.stronglyMeasurable.integral_prod_right'.measurable
  have haC (x : α) : |a x| ≤ C := by
    rw [ha]
    exact abs_integral_le_of_forall_abs_le _ fun y => hC (x, y)
  have hb {f g : α × α → ℝ} (hf : Measurable f) (hg : Measurable g) (hfC : ∀ z, |f z| ≤ C)
      (hgC : ∀ z, |g z| ≤ C) : Integrable (fun z => f z * g z) (μ.prod μ) :=
    Integrable.of_bound (hf.mul hg).aestronglyMeasurable (C * C) (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul (hfC z) (hgC z) (norm_nonneg _) ((abs_nonneg _).trans (hfC z)))
  have hm1 : Measurable fun z : α × α => a z.1 := ham.comp measurable_fst
  have hm2 : Measurable fun z : α × α => a z.2 := ham.comp measurable_snd
  have hC1 (z : α × α) : |a z.1| ≤ C := haC _
  have hC2 (z : α × α) : |a z.2| ≤ C := haC _
  have hi (f : α × α → ℝ) (hf : Measurable f) (hfC : ∀ z, |f z| ≤ C) : Integrable f (μ.prod μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have e1 : ∫ z, h z * a z.1 ∂μ.prod μ = ∫ x, a x ^ 2 ∂μ := by
    rw [integral_prod _ (hb hm hm1 hC hC1)]
    simp only [integral_mul_const, ha, sq]
  have e2 : ∫ z, h z * a z.2 ∂μ.prod μ = ∫ x, a x ^ 2 ∂μ := by
    rw [integral_prod_symm _ (hb hm hm2 hC hC2)]
    simp only [integral_mul_const, ha, sq, fun x y => hs x y]
  have e3 : ∫ x, a x ∂μ = c := by rw [hc, ha, integral_prod _ (hi h hm hC)]
  have e4 : ∫ z : α × α, a z.1 * a z.2 ∂μ.prod μ = c * c := by rw [integral_prod_mul, e3]
  have e5 : ∫ z : α × α, a z.1 ∂μ.prod μ = c := by
    rw [integral_fun_fst a, probReal_univ, one_smul, e3]
  have e6 : ∫ z : α × α, a z.2 ∂μ.prod μ = c := by
    rw [integral_fun_snd a, probReal_univ, one_smul, e3]
  have e7 : ∫ z : α × α, a z.1 * a z.1 ∂μ.prod μ = ∫ x, a x ^ 2 ∂μ := by
    simpa [sq] using integral_fun_fst (μ := μ) (ν := μ) fun x => a x * a x
  have e8 : ∫ z : α × α, a z.2 * a z.2 ∂μ.prod μ = ∫ x, a x ^ 2 ∂μ := by
    simpa [sq] using integral_fun_snd (μ := μ) (ν := μ) fun x => a x * a x
  have key := integral_sq_sub_sub_add_eq (ν := μ.prod μ) hm hm1 hm2 hC hC1 hC2 c
  rw [e1, e2, e4, e5, e6, e7, e8, ← hc] at key
  simp only [ha, ← hc] at key ⊢
  rw [key]
  simp only [sq]
  ring

section Odd

variable {γ : Measure ℝ} [IsProbabilityMeasure γ] (hγ : γ.map (fun y => -y) = γ) {g : ℝ → ℝ}
  (hg : Continuous g) (hodd : g.Odd)
include hγ hg hodd

omit [IsProbabilityMeasure γ] in
/-- The projection of an odd function of the sum of two independent symmetric variables is odd. -/
private theorem integral_comp_neg_add_of_odd (y : ℝ) :
    ∫ y', g (-y + y') ∂γ = -∫ y', g (y + y') ∂γ := by
  conv_lhs => rw [← hγ, integral_map (by fun_prop)
    (f := fun y' => g (-y + y')) (hg.comp (by fun_prop)).aestronglyMeasurable]
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y' => by simp only [← neg_add, hodd _])

/-- **Hoeffding's decomposition for an odd function of a sum** of two independent variables with the
same symmetric law. -/
theorem integral_sq_comp_add_eq_of_odd {D : ℝ} (hD : ∀ x, |g x| ≤ D) :
    ∫ z : ℝ × ℝ, g (z.1 + z.2) ^ 2 ∂γ.prod γ = 2 * ∫ y, (∫ y', g (y + y') ∂γ) ^ 2 ∂γ +
      ∫ z : ℝ × ℝ, (g (z.1 + z.2) - ∫ y, g (z.1 + y) ∂γ - ∫ y, g (z.2 + y) ∂γ) ^ 2 ∂γ.prod γ := by
  have hm : Continuous fun z : ℝ × ℝ => g (z.1 + z.2) := hg.comp (by fun_prop)
  have ha := hm.stronglyMeasurable.integral_prod_right' (ν := γ)
  have h0 : ∫ z : ℝ × ℝ, g (z.1 + z.2) ∂γ.prod γ = 0 := by
    rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable D (ae_of_all _ fun z => hD _))]
    have h1 : ∫ y, ∫ y', g (y + y') ∂γ ∂γ = -∫ y, ∫ y', g (y + y') ∂γ ∂γ := by
      conv_lhs => rw [← hγ, integral_map (by fun_prop) (f := fun y => ∫ y', g (y + y')
        ∂γ.map fun y => -y) (hγ.symm ▸ ha.aestronglyMeasurable)]
      simp only [hγ, integral_comp_neg_add_of_odd hγ hg hodd, integral_neg]
    linarith
  have key := integral_sq_add_sq_integral_eq γ hm.measurable (fun z => hD _)
    fun y y' => by rw [add_comm]
  simpa only [h0, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key

end Odd

/-- **Functions with a common Lipschitz constant that tend to `0` in mean square** tend to `0` at
every point, if every open set has positive measure. -/
theorem tendsto_zero_of_tendsto_integral_sq {α ι : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {l : Filter ι} {F : ι → α → ℝ} {K : NNReal} (hF : ∀ n, LipschitzWith K (F n))
    (hi : ∀ n, Integrable (fun x => F n x ^ 2) μ)
    (h : Tendsto (fun n => ∫ x, F n x ^ 2 ∂μ) l (𝓝 0)) (x : α) :
    Tendsto (fun n => F n x) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * (K + 1)) := by positivity
  have hB : 0 < μ.real (Metric.ball x (ε / (2 * (K + 1)))) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hδ⟩).ne'
      (measure_ne_top _ _)
  filter_upwards [h.eventually_lt_const (mul_pos (by positivity : 0 < (ε / 2) ^ 2) hB)] with n hn
  rw [Real.dist_0_eq_abs]
  by_contra hcon
  refine hn.not_ge ?_
  calc (ε / 2) ^ 2 * μ.real (Metric.ball x (ε / (2 * (K + 1))))
      ≤ ∫ y in Metric.ball x (ε / (2 * (K + 1))), F n y ^ 2 ∂μ := by
        refine setIntegral_ge_of_const_le_real measurableSet_ball (measure_ne_top _ _)
          (fun y hy => ?_) (hi n).integrableOn
        have h1 := (hF n).dist_le_mul x y
        rw [Real.dist_eq, dist_comm] at h1
        have h2 : K * dist y x ≤ ε / 2 := by
          calc (K : ℝ) * dist y x ≤ (K + 1) * (ε / (2 * (K + 1))) :=
                mul_le_mul (by linarith) (Metric.mem_ball.1 hy).le dist_nonneg (by positivity)
            _ = ε / 2 := by field_simp
        rw [← sq_abs (F n y)]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        linarith [not_lt.1 hcon, abs_sub_abs_le_abs_sub (F n x) (F n y)]
    _ ≤ _ := setIntegral_le_integral (hi n) (ae_of_all _ fun y => sq_nonneg _)

/-- Bounded functions that are asymptotically additive tend to `0`. -/
theorem tendsto_zero_of_tendsto_add_sub_sub {ι : Type*} {l : Filter ι} {h : ι → ℝ → ℝ} {D : ℝ}
    (hD : ∀ n x, |h n x| ≤ D)
    (hadd : ∀ y z, Tendsto (fun n => h n (y + z) - h n y - h n z) l (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => h n x) l (𝓝 0) := by
  have hmul (k : ℕ) : Tendsto (fun n => h n (k * x) - k * h n x) l (𝓝 0) := by
    induction k with
    | zero => simpa using (hadd 0 0).neg
    | succ k ih =>
      have := (hadd (k * x) x).add ih
      rw [add_zero] at this
      exact this.congr fun n => by push_cast; ring_nf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((D + 1) / ε)
  filter_upwards [(Metric.tendsto_nhds.1 (hmul k)) 1 one_pos] with n hn
  rw [Real.dist_0_eq_abs] at hn ⊢
  have h1 : k * |h n x| < D + 1 := by
    have h2 := abs_sub_abs_le_abs_sub (k * h n x) (h n (k * x))
    rw [abs_sub_comm, abs_mul, Nat.abs_cast] at h2
    linarith [hD n (k * x)]
  rw [div_lt_iff₀ hε] at hk
  exact lt_of_mul_lt_mul_left (h1.trans hk) k.cast_nonneg

/-- **Bounded odd functions that are asymptotically additive tend to `0`.** Let `h n` be odd
functions with the bound `D` and the Lipschitz constant `K`, and let `Y` and `Y'` be independent
with the same symmetric law of full support. If
`𝔼 (h n (Y + Y'))² - 2 𝔼 (𝔼 [h n (Y + Y') | Y])²` tends to `0`, then `h n` tends to `0` at every
point. -/
theorem tendsto_zero_of_tendsto_second_moment_remainder {ι : Type*} {l : Filter ι} {γ : Measure ℝ}
    [IsProbabilityMeasure γ] [γ.IsOpenPosMeasure] (hγ : γ.map (fun y => -y) = γ) {h : ι → ℝ → ℝ}
    {D : ℝ} {K : NNReal} (hodd : ∀ n, (h n).Odd) (hD : ∀ n x, |h n x| ≤ D)
    (hK : ∀ n, LipschitzWith K (h n))
    (hlim : Tendsto (fun n => ∫ z : ℝ × ℝ, h n (z.1 + z.2) ^ 2 ∂γ.prod γ -
      2 * ∫ y, (∫ y', h n (y + y') ∂γ) ^ 2 ∂γ) l (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => h n x) l (𝓝 0) := by
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ → ℝ, a = fun n y => ∫ y', h n (y + y') ∂γ := ⟨_, rfl⟩
  have hint (n : ι) (y : ℝ) : Integrable (fun y' => h n (y + y')) γ :=
    Integrable.of_bound ((hK n).continuous.comp (by fun_prop)).aestronglyMeasurable D
      (ae_of_all _ fun y' => hD n _)
  have haodd (n : ι) (y : ℝ) : a n (-y) = -a n y := by
    simpa only [ha] using integral_comp_neg_add_of_odd hγ (hK n).continuous (hodd n) y
  have ha0 (n : ι) : a n 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ haodd n 0]
  have haK (n : ι) : LipschitzWith K (a n) := LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq, ha, ← integral_sub (hint n y) (hint n z)]
    refine abs_integral_le_of_forall_abs_le _ fun y' => ?_
    rw [← Real.dist_eq, ← dist_add_right y z y']
    exact (hK n).dist_le_mul _ _
  have hsum (n : ι) : Continuous fun z : ℝ × ℝ => h n (z.1 + z.2) :=
    (hK n).continuous.comp (by fun_prop)
  have hr := tendsto_zero_of_tendsto_integral_sq (μ := γ.prod γ) (K := K * 2 + K + K)
    (F := fun n z => h n (z.1 + z.2) - a n z.1 - a n z.2) (fun n => ?_) (fun n => ?_)
    (hlim.congr fun n => ?_)
  · have hadd (y z : ℝ) : Tendsto (fun n => h n (y + z) - h n y - h n z) l (𝓝 0) := by
      have := ((hr (y, z)).sub (hr (y, 0))).sub (hr (z, 0))
      simp only [ha0, add_zero, sub_zero] at this
      exact this.congr fun n => by ring
    exact tendsto_zero_of_tendsto_add_sub_sub hD hadd x
  · refine (((hK n).comp (LipschitzWith.of_dist_le_mul (K := 2) fun z w => ?_)).sub
      ((haK n).comp LipschitzWith.prod_fst)).sub ((haK n).comp LipschitzWith.prod_snd) |>.weaken
        (by simp)
    rw [Real.dist_eq, show z.1 + z.2 - (w.1 + w.2) = (z.1 - w.1) + (z.2 - w.2) by ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : |z.1 - w.1| ≤ dist z w := le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := le_max_right _ _
    push_cast
    linarith
  · have haD (y : ℝ) : |a n y| ≤ D := by
      rw [ha]
      exact abs_integral_le_of_forall_abs_le _ fun y' => hD n (y + y')
    refine Integrable.of_bound (((hsum n).sub ((haK n).continuous.comp continuous_fst)).sub
      ((haK n).continuous.comp continuous_snd) |>.pow 2).aestronglyMeasurable ((D + D + D) ^ 2)
        (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hD n _) (haD _)))
      (haD _))
  · rw [integral_sq_comp_add_eq_of_odd hγ (hK n).continuous (hodd n) (hD n)]
    simp only [ha, add_sub_cancel_left]

end MeasureTheory
