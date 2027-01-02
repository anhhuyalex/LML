/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverage
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint

/-!
# An improved Poincaré inequality from logarithmic Sobolev inequalities and martingale increments

Let `f` be a function on a product of probability measures `π i` on finite spaces. Write
`δ i f x = f x - ∫ f (update x i y) dπ i y`. Suppose that every factor satisfies the logarithmic
Sobolev inequality `α Ent (g²) ≤ Var g`. Then
`α Var f log (Var f / ∑ i, ‖δ i f‖₁²) ≤ ∑ i, ‖δ i f‖₂²`.
This improves on the Efron–Stein inequality `Var f ≤ ∑ i, ‖δ i f‖₂²` if the `L¹` norms are small.

The proof does not use hypercontractivity. The entropy satisfies
`Ent (g²) ≥ ‖g‖₂² log (‖g‖₂² / ‖g‖₁²)`. Decompose `f` into martingale increments, one for each
coordinate, and apply the logarithmic Sobolev inequality of the product to each of them. The
Dirichlet forms and the squares of the `L²` norms of the increments add up, and the logarithms are
combined by the log-sum inequality.

The theorem is stated for the distance of `f` to its average over an arbitrary set `s` of
coordinates; the variance is the case of all coordinates.

## Main results

* `MeasureTheory.integral_sq_mul_log_le_entropy_sq`: the lower bound for the entropy.
* `MeasureTheory.Measure.half_mul_entropy_sq_le_variance`: a fair bit satisfies the logarithmic
  Sobolev inequality with `α = 1 / 2`.
* `ProbabilityTheory.mul_entropy_sq_pi_le`: the logarithmic Sobolev inequality of a product.
* `ProbabilityTheory.mul_integral_sq_mul_log_le_sum_integral_sq`: the inequality for the average
  over some of the coordinates.
* `ProbabilityTheory.mul_variance_mul_log_le_sum_integral_sq`: the inequality for the variance.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.12.
* D. Falik and A. Samorodnitsky, *Edge-isoperimetric inequalities and influences*, Combinatorics,
  Probability and Computing 16 (2007), 693–712.
-/

public section

open Finset Function MeasureTheory
open Real (log)

/-- **The logarithmic Sobolev inequality of a fair bit**: if `ν` gives `true` the probability
`1 / 2`, then `1 / 2 * Ent (g²) ≤ Var g`. This is the case `p = 1 / 2` of
`MeasureTheory.Measure.twoPointConstant_mul_entropy_sq_le_variance`. -/
theorem MeasureTheory.Measure.half_mul_entropy_sq_le_variance {ν : Measure Bool}
    [IsProbabilityMeasure ν] (hν : ν.real {true} = 1 / 2) (g : Bool → ℝ) :
    1 / 2 * ν.entropy (fun x ↦ g x ^ 2) ≤ ProbabilityTheory.variance g ν := by
  have h := ν.twoPointConstant_mul_entropy_sq_le_variance g
  rw [measureReal_singleton_false, probReal_univ, hν, sub_half] at h
  rwa [Real.twoPointConstant_half] at h

/-- **The entropy of a square** is large if the `L¹` norm is much smaller than the `L²` norm
(van Handel, Problem 8.12(a)). The measure is arbitrary. -/
theorem MeasureTheory.integral_sq_mul_log_le_entropy_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (h1 : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ)
    (hlog : Integrable (fun x => f x ^ 2 * log (f x ^ 2)) μ) :
    (∫ x, f x ^ 2 ∂μ) * log ((∫ x, f x ^ 2 ∂μ) / (∫ x, |f x| ∂μ) ^ 2) ≤
      μ.entropy fun x => f x ^ 2 := by
  have heq (x : Ω) : f x ^ 2 * log (f x ^ 2) - f x ^ 2 * log |f x| =
      f x ^ 2 * log (f x ^ 2) / 2 := by
    rw [Real.log_abs, Real.log_pow]
    push_cast
    ring
  have h := Measure.integral_log_sum_le μ (f := fun x => f x ^ 2) (h := fun x => |f x|)
    (.of_forall fun x => sq_nonneg _) (.of_forall fun x => abs_nonneg _)
    (.of_forall fun x hx => by simp [abs_eq_zero.1 hx]) h2 h1.abs
    ((hlog.div_const 2).congr (.of_forall fun x => (heq x).symm))
  simp only [heq, integral_div] at h
  rw [Measure.entropy_def]
  rcases eq_or_ne (∫ x, f x ^ 2 ∂μ) 0 with hA | hA
  · rw [hA] at h ⊢
    linarith
  rcases eq_or_ne (∫ x, |f x| ∂μ) 0 with hB | hB
  · refine absurd ?_ hA
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) h1.abs).1 hB
    exact integral_eq_zero_of_ae (h0.mono fun x hx => by simp [abs_eq_zero.1 hx])
  rw [Real.log_div hA hB] at h
  rw [Real.log_div hA (pow_ne_zero 2 hB), Real.log_pow]
  push_cast
  linarith

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSingletonClass (T i)] [∀ i, Finite (T i)]
  (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]

/-- **The logarithmic Sobolev inequality of a product.** If every factor satisfies
`α Ent (g²) ≤ Var g`, then `α Ent (g²)` for the product is at most the sum of the squared `L²`
distances from `g` to its averages over the single coordinates. -/
theorem mul_entropy_sq_pi_le {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (g : (∀ i, T i) → ℝ) :
    α * (Measure.pi π).entropy (fun x => g x ^ 2) ≤
      ∑ i, ∫ x, (g x - coordAverage π i g x) ^ 2 ∂Measure.pi π := by
  refine (mul_le_mul_of_nonneg_left (TauCeti.entropy_pi_le_sum_integral π
    (.of_forall fun x => sq_nonneg (g x)) .of_discrete .of_finite) hα).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← integral_const_mul, integral_sub_coordAverage_sq]
  refine integral_mono .of_finite .of_finite fun x => ?_
  simpa only [TauCeti.entropyAlong_def] using h i fun t => g (update x i t)

/-- Pythagoras' theorem for the Dirichlet form and the average over a coordinate. -/
private theorem sum_integral_sub_coordAverage_sq (i : ι) (g : (∀ i, T i) → ℝ) :
    ∑ j, ∫ x, (g x - coordAverage π j g x) ^ 2 ∂Measure.pi π =
      ∑ j, ∫ x, (coordAverage π i g x - coordAverage π j (coordAverage π i g) x) ^ 2
        ∂Measure.pi π +
      ∑ j, ∫ x, ((g - coordAverage π i g) x - coordAverage π j (g - coordAverage π i g) x) ^ 2
        ∂Measure.pi π := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := integral_sq_eq_integral_coordAverage_sq_add π i (g - coordAverage π j g)
  simp only [map_sub, Pi.sub_apply, coordAverage_comm π j i] at h ⊢
  rw [h]
  congr 1
  exact integral_congr_ae (.of_forall fun x => by ring)

/-- **The martingale increments** when the coordinates in `s` are averaged one after the other. The
squares of their `L²` norms and their Dirichlet forms add up. -/
private theorem exists_increments (f : (∀ i, T i) → ℝ) (s : Finset ι) :
    ∃ Δ : ι → (∀ i, T i) → ℝ,
      (∀ i ∈ s, ∫ x, |Δ i x| ∂Measure.pi π ≤ ∫ x, |f x - coordAverage π i f x| ∂Measure.pi π) ∧
      ∑ i ∈ s, ∫ x, Δ i x ^ 2 ∂Measure.pi π =
        ∫ x, (f x - ∫ y, f (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π ∧
      ∑ i ∈ s, ∑ j, ∫ x, (Δ i x - coordAverage π j (Δ i) x) ^ 2 ∂Measure.pi π ≤
        ∑ j, ∫ x, (f x - coordAverage π j f x) ^ 2 ∂Measure.pi π := by
  suffices h : ∃ (Δ : ι → (∀ i, T i) → ℝ) (g : (∀ i, T i) → ℝ),
      (fun x => ∫ y, f (s.piecewise y x) ∂Measure.pi π) = g ∧
      (∀ i ∈ s, ∫ x, |Δ i x| ∂Measure.pi π ≤ ∫ x, |(f - coordAverage π i f) x| ∂Measure.pi π) ∧
      ∑ i ∈ s, ∫ x, Δ i x ^ 2 ∂Measure.pi π + ∫ x, g x ^ 2 ∂Measure.pi π =
        ∫ x, f x ^ 2 ∂Measure.pi π ∧
      ∑ i ∈ s, ∑ j, ∫ x, (Δ i x - coordAverage π j (Δ i) x) ^ 2 ∂Measure.pi π +
        ∑ j, ∫ x, (g x - coordAverage π j g x) ^ 2 ∂Measure.pi π =
          ∑ j, ∫ x, (f x - coordAverage π j f x) ^ 2 ∂Measure.pi π ∧
      ∀ i, ∫ x, |(g - coordAverage π i g) x| ∂Measure.pi π ≤
        ∫ x, |(f - coordAverage π i f) x| ∂Measure.pi π by
    obtain ⟨Δ, g, hg, h1, h2, h3, -⟩ := h
    refine ⟨Δ, h1, ?_, ?_⟩
    · rw [integral_sub_integral_piecewise_sq, ← h2]
      simp only [← hg, add_sub_cancel_right]
    · rw [← h3]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _)
  induction s using Finset.induction_on with
  | empty => exact ⟨0, f, by simp⟩
  | insert i s hi ih =>
    obtain ⟨Δ, g, hg, h1, h2, h3, h4⟩ := ih
    have hne {j : ι} (hj : j ∈ s) : j ≠ i := fun h => hi (h ▸ hj)
    refine ⟨update Δ i (g - coordAverage π i g), coordAverage π i g, ?_, ?_, ?_, ?_, fun j => ?_⟩
    · rw [integral_piecewise_insert π hi f, hg]
    · refine (forall_mem_insert ..).2 ⟨by simpa only [update_self] using h4 i, fun j hj => ?_⟩
      simpa only [update_of_ne (hne hj)] using h1 j hj
    · rw [sum_insert hi, sum_congr (s₁ := s) rfl fun j hj => by rw [update_of_ne (hne hj)]]
      rw [← h2, integral_sq_eq_integral_coordAverage_sq_add π i g, update_self]
      simp only [Pi.sub_apply]
      ring
    · rw [sum_insert hi, sum_congr (s₁ := s) rfl fun j hj => by rw [update_of_ne (hne hj)]]
      rw [← h3, sum_integral_sub_coordAverage_sq π i g, update_self]
      ring
    · rw [coordAverage_comm π j i, ← map_sub]
      exact (integral_abs_coordAverage_le π i _).trans (h4 j)

/-- **An improved Poincaré inequality** (van Handel, Problem 8.12(d)), for the average over the
coordinates in `s`. If every factor satisfies the logarithmic Sobolev inequality with constant `α`,
then the mean square distance `V` of `f` to its average over the coordinates in `s` satisfies
`α V log (V / b) ≤ ∑ i, ‖δ i f‖₂²` for every `b ≥ ∑ i ∈ s, ‖δ i f‖₁²`. -/
theorem mul_integral_sq_mul_log_le_sum_integral_sq {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (f : (∀ i, T i) → ℝ) {s : Finset ι} {b : ℝ}
    (hb : ∑ i ∈ s, (∫ x, |f x - ∫ t, f (update x i t) ∂π i| ∂Measure.pi π) ^ 2 ≤ b) :
    α * ((∫ x, (f x - ∫ y, f (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π) *
      log ((∫ x, (f x - ∫ y, f (s.piecewise y x) ∂Measure.pi π) ^ 2 ∂Measure.pi π) / b)) ≤
      ∑ i, ∫ x, (f x - ∫ t, f (update x i t) ∂π i) ^ 2 ∂Measure.pi π := by
  simp only [← coordAverage_apply] at hb ⊢
  obtain ⟨Δ, h1, h2, h3⟩ := exists_increments π f s
  rw [← h2]
  refine le_trans ?_ h3
  have hzero (i : ι) : (∫ x, |Δ i x| ∂Measure.pi π) ^ 2 = 0 →
      ∫ x, Δ i x ^ 2 ∂Measure.pi π = 0 := fun h0 => by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (Δ i x)) .of_finite).1
      (pow_eq_zero_iff two_ne_zero |>.1 h0)
    exact integral_eq_zero_of_ae (h0.mono fun x hx => by simp [abs_eq_zero.1 hx])
  have hnn (i : ι) : 0 ≤ ∫ x, Δ i x ^ 2 ∂Measure.pi π := integral_nonneg fun x => sq_nonneg _
  have hle : ∑ i ∈ s, (∫ x, |Δ i x| ∂Measure.pi π) ^ 2 ≤ b :=
    (sum_le_sum fun i hi =>
      pow_le_pow_left₀ (integral_nonneg fun x => abs_nonneg _) (h1 i hi) 2).trans hb
  calc _ ≤ α * ∑ i ∈ s, (Measure.pi π).entropy fun x => Δ i x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ <|
          (TauCeti.sum_mul_log_div_le_of_nonneg (s := s) (fun i _ => hnn i)
            (fun i _ => sq_nonneg (∫ x, |Δ i x| ∂Measure.pi π)) fun i _ => hzero i).trans <|
          sum_le_sum fun i _ => integral_sq_mul_log_le_entropy_sq .of_finite .of_finite
            .of_finite) hα
        rcases (sum_nonneg fun i (_ : i ∈ s) => hnn i).eq_or_lt with hV | hV
        · simp [← hV]
        have hpos : 0 < ∑ i ∈ s, (∫ x, |Δ i x| ∂Measure.pi π) ^ 2 := by
          refine (sum_nonneg fun i _ => sq_nonneg _).lt_of_ne' fun h0 => hV.ne' ?_
          exact sum_eq_zero fun i hi =>
            hzero i ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i hi)
        gcongr
        exact div_pos hV (hpos.trans_le hle)
    _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => mul_entropy_sq_pi_le π hα h (Δ i)

/-- **An improved Poincaré inequality** (van Handel, Problem 8.12(d)): if every factor of a product
satisfies the logarithmic Sobolev inequality with constant `α`, then
`α Var f log (Var f / b) ≤ ∑ i, ‖δ i f‖₂²` for every `b ≥ ∑ i, ‖δ i f‖₁²`. -/
theorem mul_variance_mul_log_le_sum_integral_sq {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ i (g : T i → ℝ), α * (π i).entropy (fun x => g x ^ 2) ≤ Var[g; π i])
    (f : (∀ i, T i) → ℝ) {b : ℝ}
    (hb : ∑ i, (∫ x, |f x - ∫ t, f (update x i t) ∂π i| ∂Measure.pi π) ^ 2 ≤ b) :
    α * (Var[f; Measure.pi π] * log (Var[f; Measure.pi π] / b)) ≤
      ∑ i, ∫ x, (f x - ∫ t, f (update x i t) ∂π i) ^ 2 ∂Measure.pi π := by
  have h := mul_integral_sq_mul_log_le_sum_integral_sq π hα h f (s := univ) hb
  simpa only [piecewise_univ, ← variance_eq_integral Measurable.of_discrete.aemeasurable] using h

end ProbabilityTheory
