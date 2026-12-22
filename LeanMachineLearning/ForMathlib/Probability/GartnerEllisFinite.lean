/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GartnerEllis

/-!
# The Gärtner–Ellis lower bound for finite sums of Gibbs weights

For finite sets of states `K i`, energies `E i` and a real observable `X i`, a differentiable limit
`P t` of the scaled log-partition functions of the energies `E i + a i t X i` gives an exponential
lower bound on the weight of the states whose observable lies in an open set.

## Main results

* `ProbabilityTheory.eventually_exp_le_sum_exp_filter_of_tendsto_log_sum_exp`

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, Theorem 2.3.6.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- **Gärtner–Ellis lower bound for Gibbs weights.** Let
`(a i)⁻¹ log ∑ₖ exp (E i k + a i t X i k) → P t` for every `t`, with `P` differentiable and
`a i → ∞`. If `c < c' ≤ P t - t x` for every `t` and `x` lies in the open set `G`, then eventually
`exp (a i c) ≤ ∑_{k : X i k ∈ G} exp (E i k)`. -/
theorem eventually_exp_le_sum_exp_filter_of_tendsto_log_sum_exp {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} (ha : Tendsto a l atTop) {K : ι → Type*} [∀ i, Fintype (K i)]
    [∀ i, Nonempty (K i)] (E X : ∀ i, K i → ℝ) {P : ℝ → ℝ} (hd : Differentiable ℝ P)
    (hP : ∀ t, Tendsto (fun i => (a i)⁻¹ * Real.log (∑ k, Real.exp (E i k + a i * t * X i k)))
      l (𝓝 (P t)))
    {G : Set ℝ} (hG : IsOpen G) [DecidablePred (· ∈ G)] {x c c' : ℝ} (hx : x ∈ G) (hc : c < c')
    (h : ∀ t, c' ≤ P t - t * x) :
    ∀ᶠ i in l, Real.exp (a i * c) ≤ ∑ k with X i k ∈ G, Real.exp (E i k) := by
  let _ (i : ι) : MeasurableSpace (K i) := ⊤
  set Z : ι → ℝ := fun i => ∑ k, Real.exp (E i k) with hZ
  have hZpos (i : ι) : 0 < Z i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hint (i : ι) : ∫ k, Real.exp (E i k) ∂Measure.count = Z i := by
    simp [integral_fintype .of_finite, hZ]
  set ρ : ∀ i, Measure (K i) := fun i => Measure.count.tilted (E i)
  set ν : ι → Measure ℝ := fun i => (ρ i).map (X i)
  have hprob (i : ι) : IsProbabilityMeasure (ν i) := by
    have : IsProbabilityMeasure (ρ i) := isProbabilityMeasure_tilted .of_finite
    exact (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).2 this
  have hmgf (i : ι) (s : ℝ) : mgf id (ν i) s = (∑ k, Real.exp (E i k + s * X i k)) / Z i := by
    rw [mgf_id_map measurable_from_top.aemeasurable, mgf, integral_tilted, hint,
      integral_fintype .of_finite, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.exp_add]
    simp [div_mul_eq_mul_div]
  have hcgf (t : ℝ) : Tendsto (fun i => (a i)⁻¹ * cgf id (ν i) (a i * t)) l
      (𝓝 (P t - P 0)) := by
    refine ((hP t).sub (hP 0)).congr fun i => ?_
    have hpos : 0 < ∑ k, Real.exp (E i k + a i * t * X i k) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    rw [cgf, hmgf, Real.log_div hpos.ne' (hZpos i).ne', mul_sub]
    simp [hZ]
  have hrate : (⨆ t : ℝ, ((t * x - (P t - P 0) : ℝ) : EReal)) <
      ((P 0 - (c + c') / 2 : ℝ) : EReal) := by
    refine lt_of_le_of_lt (iSup_le fun t => EReal.coe_le_coe_iff.2 ?_)
      (EReal.coe_lt_coe_iff.2 (show P 0 - c' < P 0 - (c + c') / 2 by linarith))
    linarith [h t]
  have hlow := eventually_exp_le_measure_isOpen_of_differentiable_cgf ha
    (Eventually.of_forall hprob) (fun t => Eventually.of_forall fun i =>
      (integrable_map_measure (by fun_prop) measurable_from_top.aemeasurable).2 .of_finite)
    hcgf (hd.sub_const _) hG hx hrate
  have hZlow : ∀ᶠ i in l, P 0 - (c' - c) / 2 < (a i)⁻¹ * Real.log (Z i) := by
    refine Tendsto.eventually_const_lt (show P 0 - (c' - c) / 2 < P 0 by linarith) ?_
    simpa [hZ] using hP 0
  filter_upwards [hlow, hZlow, ha.eventually_gt_atTop 0] with i hi hiZ hai
  have hmass : (ν i).real G = (∑ k with X i k ∈ G, Real.exp (E i k)) / Z i := by
    rw [map_measureReal_apply measurable_from_top hG.measurableSet,
      ← integral_indicator_one (by trivial), integral_tilted, hint,
      integral_fintype .of_finite, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : X i k ∈ G <;> simp [hk]
  have h1 : Real.exp (-(a i * (P 0 - (c + c') / 2))) ≤ (ν i).real G :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hi
  rw [hmass, le_div_iff₀ (hZpos i)] at h1
  refine le_trans ?_ h1
  have h2 : Real.exp (a i * (P 0 - (c' - c) / 2)) ≤ Z i := by
    rw [← Real.le_log_iff_exp_le (hZpos i)]
    have := mul_le_mul_of_nonneg_left hiZ.le hai.le
    rwa [mul_inv_cancel_left₀ hai.ne'] at this
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  rw [← Real.exp_add]
  ring_nf

end ProbabilityTheory
