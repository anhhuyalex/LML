/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightTangent
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The tangent of the recursion at a general weight function

For a convex terminal function `f` the value `V(q)` of the recursion at a monotone path `q` is a
convex function of the law of `q`. This file computes the tangent at every path. Let `w` and `w'` be
the distribution functions of the laws of the paths `q` and `q'` with values in `[0, T]`, and let
`G t` be the second moment of the derivative at the time `t` for the weight function `w`. Then
`V(q') ≥ V(q) + 1/2 ∫ (w' t - w t) * G t` over `[0, T]`, and the right side is the first variation.

For a path with one value the inequality is `SpinGlasses.oneJump_tangent_le_parisiRecursion`.

## Main results

* `SpinGlasses.tangent_sub_le_parisiRecursion_of_nonneg`: the inequality for finitely many levels,
  for all weights in `[0, 1]`.
* `SpinGlasses.IsMonotonePath.integral_measureReal_Iic_sub_mul_le`: the inequality for paths.
* `SpinGlasses.IsMonotonePath.tendsto_monotonePathRecursion_sub_div`: the first variation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ T : ℝ}

/-- **The tangent of the recursion in the weights,** for all weights in `[0, 1]`. The error is of
the order `∑ p, δ p ^ 4`. In contrast to `SpinGlasses.tangent_sub_le_parisiRecursion` the weights
can be `0`. The proof applies that inequality at the middle of the two families of weights. -/
theorem tangent_sub_le_parisiRecursion_of_nonneg (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hconv : ConvexOn ℝ univ f) {r : ℕ} {ζ ζ' : ℕ → ℝ}
    (δ : ℕ → ℝ) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hζ' : ∀ p < r, 0 ≤ ζ' p) (x : ℝ) :
    parisiRecursion f r ζ δ x + ∑ p ∈ Finset.range r,
        (ζ' p - ζ p) / 2 * δ p ^ 2 * parisiDerivSecondMoment f r ζ δ p x -
          2 * (D₂ + D ^ 2) ^ 2 * ∑ p ∈ Finset.range r, δ p ^ 4 ≤ parisiRecursion f r ζ' δ x := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  set S := fun p => parisiDerivSecondMoment f r ζ δ p x
  have hS (p : ℕ) : 0 ≤ S p := parisiDerivSecondMoment_nonneg _ _ _ _ _ _
  -- the inequality with `ζ' + ρ` in place of `ζ'`
  have key {ρ : ℝ} (hρ : 0 < ρ) : parisiRecursion f r ζ δ x + ∑ p ∈ Finset.range r,
      (ζ' p - ζ p) / 2 * δ p ^ 2 * S p - 2 * (D₂ + D ^ 2) ^ 2 * ∑ p ∈ Finset.range r, δ p ^ 4 ≤
        parisiRecursion f r (fun p => ζ' p + ρ) δ x := by
    have h1 := tangent_sub_le_parisiRecursion hf hD hf' hD₂ hconv
      (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) δ
      (ζ := fun p => (1 / 2 : ℝ) * ζ p + 1 / 2 * (ζ' p + ρ)) (ζ₀ := ζ)
      (fun p hp => by linarith [(hζ p hp).1, hζ' p hp]) hζ x x
    have h2 := (convexOn_parisiRecursion_weight hL hconv r δ).2 (x := (ζ, x))
      (fun p hp => (hζ p hp).1) (y := (fun p => ζ' p + ρ, x))
      (fun p hp => add_nonneg (hζ' p hp) hρ.le) one_half_pos.le one_half_pos.le (add_halves 1)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, add_halves, one_mul] at h2
    have h3 : (∑ p ∈ Finset.range r, (ζ' p - ζ p) / 2 * δ p ^ 2 * S p) / 2 ≤ ∑ p ∈ Finset.range r,
        ((1 / 2 : ℝ) * ζ p + 1 / 2 * (ζ' p + ρ) - ζ p) / 2 * δ p ^ 2 * S p := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p _ => ?_
      linarith [mul_nonneg hρ.le (mul_nonneg (sq_nonneg (δ p)) (hS p))]
    have h4 : ∑ p ∈ Finset.range r, ζ p ^ 2 / (2 * ((1 / 2 : ℝ) * ζ p + 1 / 2 * (ζ' p + ρ))) *
        (δ p ^ 4 * (D₂ + D ^ 2) ^ 2) ≤ (D₂ + D ^ 2) ^ 2 * ∑ p ∈ Finset.range r, δ p ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp := Finset.mem_range.1 hp
      have h5 := hζ p hp
      have h6 := hζ' p hp
      rw [mul_comm ((D₂ + D ^ 2) ^ 2)]
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith [h5.1])).2 ?_)
      have := mul_le_of_le_one_right h5.1 h5.2
      rw [pow_two]
      linarith
    have h7 : (fun p => (1 / 2 : ℝ) * ζ p + 1 / 2 * (ζ' p + ρ)) =
        (1 / 2 : ℝ) • ζ + (1 / 2 : ℝ) • fun p => ζ' p + ρ := rfl
    rw [← h7] at h2
    rw [sub_self, mul_zero, add_zero] at h1
    linarith
  -- the limit `ρ → 0`
  have hlim : Tendsto (fun ρ : ℝ => parisiRecursion f r (fun p => ζ' p + ρ) δ x) (𝓝[>] 0)
      (𝓝 (parisiRecursion f r ζ' δ x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ρ hρ => abs_parisiRecursion_sub_weight_le hL δ
        (fun p hp => add_nonneg (hζ' p hp) (mem_Ioi.1 hρ).le) hζ' x) ?_)
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ρ hρ => key hρ)

/-- **The tangent at a weight function,** for the limits `v` and `v'` of the recursions with `N`
levels of equal variance. -/
theorem integral_weight_sub_mul_le_of_tendsto (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hconv : ConvexOn ℝ univ f) (hT : 0 ≤ T)
    {w w' : ℝ → ℝ} (hw : MonotoneOn w (Icc 0 T)) (hw01 : MapsTo w (Icc 0 T) (Icc 0 1))
    (hw' : MonotoneOn w' (Icc 0 T)) (hw01' : MapsTo w' (Icc 0 T) (Icc 0 1)) {v v' : ℝ}
    (hv : Tendsto (fun N : ℕ => parisiRecursion f N (fun p => w (p * (T / N)))
      (fun _ => √(T / N)) 0) atTop (𝓝 v))
    (hv' : Tendsto (fun N : ℕ => parisiRecursion f N (fun p => w' (p * (T / N)))
      (fun _ => √(T / N)) 0) atTop (𝓝 v')) :
    (∫ t in 0..T, (w' t - w t) * parisiDerivSecondMomentOfWeight f T w t) / 2 ≤ v' - v := by
  have hu := (uIcc_of_le hT).le
  have hsum := tendsto_sum_mul_parisiDerivSecondMoment hf hD hf' hD₂ hT hw hw01
    (h := fun t => w' t - w t) (g := fun t => w' t + w t) (B := 1)
    (fun s hs => abs_le.2 ⟨by linarith [(hw01 hs).2, (hw01' hs).1],
      by linarith [(hw01 hs).1, (hw01' hs).2]⟩)
    ((hw'.mono hu).intervalIntegrable.sub (hw.mono hu).intervalIntegrable)
    fun s hs t ht hst => abs_le.2 ⟨by linarith [hw hs ht hst, hw' hs ht hst],
      by linarith [hw hs ht hst, hw' hs ht hst]⟩
  have herr : Tendsto (fun N : ℕ => 2 * (D₂ + D ^ 2) ^ 2 * (T * (T / N))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat T).const_mul T).const_mul
      (2 * (D₂ + D ^ 2) ^ 2)
  rw [← sub_zero ((∫ t in 0..T, _) / 2)]
  refine le_of_tendsto_of_tendsto ((hsum.div_const 2).sub herr) (hv'.sub hv) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hd : 0 ≤ T / N := by positivity
  have hNd : (N : ℝ) * (T / N) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN)
  have hmem {p : ℕ} (hp : p < N) : p * (T / N) ∈ Icc 0 T := by
    refine ⟨by positivity, le_of_le_of_eq ?_ hNd⟩
    gcongr
  have h := tangent_sub_le_parisiRecursion_of_nonneg hf hD hf' hD₂ hconv (fun _ => √(T / N))
    (r := N) (fun p hp => hw01 (hmem hp)) (fun p hp => (hw01' (hmem hp)).1) 0
  have h4 : ∑ _p ∈ Finset.range N, √(T / N) ^ 4 = T * (T / N) := by
    calc _ = N * (√(T / N) ^ 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_mul]
      _ = T * (T / N) := by rw [Real.sq_sqrt hd, sq, ← mul_assoc, hNd]
  have h5 : ∑ p ∈ Finset.range N, (w' (p * (T / N)) - w (p * (T / N))) / 2 * √(T / N) ^ 2 *
      parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N)) p 0 =
        (∑ p ∈ Finset.range N, (w' (p * (T / N)) - w (p * (T / N))) * (T / N) *
          parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N)) p 0) / 2 := by
    rw [Finset.sum_div, Real.sq_sqrt hd]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h4, h5] at h
  linarith

/-- The integral of a bounded function `h` against the second moment is continuous in the weight
function: it converges if the weight functions `W e` converge uniformly to `w` for `e → 0`. -/
theorem tendsto_integral_mul_parisiDerivSecondMomentOfWeight (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 ≤ T) {w h : ℝ → ℝ} (hw : MonotoneOn w (Icc 0 T))
    (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) (hh : IntervalIntegrable h volume 0 T) {B : ℝ}
    (hB : ∀ t ∈ Icc 0 T, |h t| ≤ B) {W : ℝ → ℝ → ℝ} (hW : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      MonotoneOn (W e) (Icc 0 T) ∧ MapsTo (W e) (Icc 0 T) (Icc 0 1) ∧
        ∀ t ∈ Icc 0 T, |w t - W e t| ≤ e) :
    Tendsto (fun e => ∫ t in 0..T, h t * parisiDerivSecondMomentOfWeight f T (W e) t) (𝓝[>] 0)
      (𝓝 (∫ t in 0..T, h t * parisiDerivSecondMomentOfWeight f T w t)) := by
  have hu := (uIcc_of_le hT).le
  have hB0 := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 hT))
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_parisiDerivSecondMomentOfWeight_sub_le hf hD hf' hD₂
  have hint {p : ℝ → ℝ} (hp : MonotoneOn p (Icc 0 T)) (hp' : MapsTo p (Icc 0 T) (Icc 0 1)) :
      IntervalIntegrable (fun t => h t * parisiDerivSecondMomentOfWeight f T p t) volume 0 T :=
    hh.mul_continuousOn ((continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hp hp').mono
      hu)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
      (f := fun e => B * (C * √(e * T)) * T) (by fun_prop) 0 0 (by simp))))
  filter_upwards [hW] with e he
  rw [← intervalIntegral.integral_sub (hint he.1 he.2.1) (hint hw hw01)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (C * √(e * T)))
    fun t ht => ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hT])
  have ht := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul (hB t ht) ((hC hw hw01 he.1 he.2.1 ht).trans ?_) (abs_nonneg _) hB0
  gcongr
  exact (intervalIntegral.integral_mono_on hT ((hw.mono hu).intervalIntegrable.sub
    (he.1.mono hu).intervalIntegrable).abs (intervalIntegrable_const (c := e)) he.2.2).trans_eq
      (by simp [mul_comm])

/-! ### Monotone paths -/

/-- The distribution function at the time `t` of the law of the path `q`. -/
local notation "𝔽[" q ", " t "]" =>
  Measure.real (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) (Iic t)

section Path

variable {q q' : ℝ → ℝ}

theorem monotone_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone fun t => μ.real (Iic t) := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

/-- **The tangent of the recursion at a monotone path.** The laws of the paths enter through their
distribution functions. The second moment is computed for the distribution function of `q`. -/
theorem IsMonotonePath.integral_measureReal_Iic_sub_mul_le (hq : IsMonotonePath T q)
    (hq' : IsMonotonePath T q') (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hconv : ConvexOn ℝ univ f) :
    (∫ t in 0..T, (𝔽[q', t] - 𝔽[q, t]) *
      parisiDerivSecondMomentOfWeight f T (fun s => 𝔽[q, s]) t) / 2 ≤
      monotonePathRecursion f T q' - monotonePathRecursion f T q := by
  have := hq.isProbabilityMeasure_map
  have := hq'.isProbabilityMeasure_map
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  exact integral_weight_sub_mul_le_of_tendsto hf hD hf' hD₂ hconv hq.nonneg_total
    ((monotone_measureReal_Iic _).monotoneOn _)
    (fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    ((monotone_measureReal_Iic _).monotoneOn _)
    (fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (hq.tendsto_parisiRecursion_measureReal_Iic hL) (hq'.tendsto_parisiRecursion_measureReal_Iic hL)

/-- **The first variation of the recursion at a monotone path.** The law of the path moves from the
law of `q` in the direction of the law of `q'`: the path `Q e` has the law
`(1 - e) * law(q) + e * law(q')`. -/
theorem IsMonotonePath.tendsto_monotonePathRecursion_sub_div (hq : IsMonotonePath T q)
    (hq' : IsMonotonePath T q') (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hconv : ConvexOn ℝ univ f) {Q : ℝ → ℝ → ℝ} (hQ : ∀ e ∈ Ioo (0 : ℝ) 1, IsMonotonePath T (Q e))
    (hlaw : ∀ e ∈ Ioo (0 : ℝ) 1, ∀ t, 𝔽[Q e, t] = (1 - e) * 𝔽[q, t] + e * 𝔽[q', t]) :
    Tendsto (fun e => (monotonePathRecursion f T (Q e) - monotonePathRecursion f T q) / e) (𝓝[>] 0)
      (𝓝 ((∫ t in 0..T, (𝔽[q', t] - 𝔽[q, t]) *
        parisiDerivSecondMomentOfWeight f T (fun s => 𝔽[q, s]) t) / 2)) := by
  have hT := hq.nonneg_total
  have hu := (uIcc_of_le hT).le
  have hw {p : ℝ → ℝ} (hp : IsMonotonePath T p) : MonotoneOn (fun t => 𝔽[p, t]) (Icc 0 T) ∧
      MapsTo (fun t => 𝔽[p, t]) (Icc 0 T) (Icc 0 1) := by
    have := hp.isProbabilityMeasure_map
    exact ⟨(monotone_measureReal_Iic _).monotoneOn _,
      fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hi : IntervalIntegrable (fun t => 𝔽[q', t] - 𝔽[q, t]) volume 0 T :=
    ((hw hq').1.mono hu).intervalIntegrable.sub ((hw hq).1.mono hu).intervalIntegrable
  have habs (t : ℝ) (ht : t ∈ Icc 0 T) : |𝔽[q', t] - 𝔽[q, t]| ≤ 1 :=
    abs_le.2 ⟨by linarith [((hw hq).2 ht).2, ((hw hq').2 ht).1],
      by linarith [((hw hq).2 ht).1, ((hw hq').2 ht).2]⟩
  set I := fun p => ∫ t in 0..T, (𝔽[q', t] - 𝔽[q, t]) *
    parisiDerivSecondMomentOfWeight f T (fun s => 𝔽[p, s]) t
  have hI : Tendsto (fun e => I (Q e)) (𝓝[>] 0) (𝓝 (I q)) := by
    refine tendsto_integral_mul_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hT (hw hq).1 (hw hq).2
      hi habs (W := fun e t => 𝔽[Q e, t]) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    refine ⟨(hw (hQ e he)).1, (hw (hQ e he)).2, fun t ht => ?_⟩
    have hdiff : 𝔽[q, t] - ((1 - e) * 𝔽[q, t] + e * 𝔽[q', t]) =
      -(e * (𝔽[q', t] - 𝔽[q, t])) := by ring
    simp only [hlaw e he, hdiff, abs_neg, abs_mul, abs_of_pos he.1]
    exact mul_le_of_le_one_right he.1.le (habs t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hI.div_const 2) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    have h := hq.integral_measureReal_Iic_sub_mul_le (hQ e he) hf hD hf' hD₂ hconv
    rw [le_div_iff₀ he.1]
    refine Eq.trans_le ?_ h
    rw [div_mul_eq_mul_div, mul_comm, ← intervalIntegral.integral_const_mul]
    congr 2 with t
    rw [hlaw e he]
    ring
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
    have h := (hQ e he).integral_measureReal_Iic_sub_mul_le hq hf hD hf' hD₂ hconv
    rw [div_le_iff₀ he.1]
    have e1 : (∫ t in 0..T, (𝔽[q, t] - 𝔽[Q e, t]) *
        parisiDerivSecondMomentOfWeight f T (fun s => 𝔽[Q e, s]) t) = -(e * I (Q e)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      congr 1 with t
      rw [hlaw e he]
      ring
    rw [e1] at h
    linarith

end Path

end SpinGlasses
