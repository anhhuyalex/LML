/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.BrownianMotion.Integral.Stopping
import TauCeti.Probability.Process.TimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Itô integrals against a Brownian motion with drift

If `I = ∫ K dW`, then `I - ∫ K b ds` is the Itô integral of `K` against `W - ∫ b ds`. This is used
after a change of measure, where `W - ∫ H ds` is the Brownian motion: an integral `∫ K dW` with
finite energy under the new measure becomes there a martingale plus the drift `∫ K H ds`, so its
mean is `E ∫ K H ds`.

## Main results

* `TauCeti.Probability.IsItoIntegral.sub_integral_mul`: change of the driver.
* `TauCeti.Probability.IsItoIntegral.memLp_and_integral_sub_eq_zero`: if `W - ∫ H ds` is a Brownian
  motion up to time `T` and `K` has finite energy, then `∫ K dW - ∫ K H ds` has mean zero at `T`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W K I b H J : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Trading with a simple strategy against a time integral `∫ b` gives the time integral of
the holding times `b`. -/
theorem simpleGains_integral_timeMeasure {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Iic n)) {t : ℝ≥0} {ω : Ω} (hb : Integrable (b · ω) (timeMeasure t)) :
    Finance.simpleGains τ n a (fun t ω ↦ ∫ s, b s ω ∂timeMeasure t) t ω =
      ∫ s, Finance.simpleHolding τ n a s ω * b s ω ∂timeMeasure t := by
  simp only [Finance.simpleGains_def, Finance.simpleHolding_def, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    have h := integral_indicator_Ioc_timeMeasure (T := t) (g := (b · ω))
      (hτ hj.le (Nat.succ_le_of_lt hj) j.le_succ)
      (hb.mono_measure (timeMeasure_mono (min_le_right _ _)))
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
  · intro j _
    refine ((hb.const_mul (a j ω)).indicator (measurableSet_Ioc (a := τ j) (b := τ (j + 1)))).congr
      (.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]

/-- The holdings of a simple strategy along a fixed path lie in every `Lᵖ` space of a finite
measure, since they are a step function of the time. -/
theorem memLp_simpleHolding (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) {p : ℝ≥0∞}
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : MemLp (Finance.simpleHolding τ n a · ω) p μ := by
  simp only [Finance.simpleHolding_def]
  exact memLp_finsetSum _ fun j _ ↦
    MemLp.indicator measurableSet_Ioc.nullMeasurableSet (memLp_const (a j ω))

/-- The `L²` norm on `(0, t]` of the paths of a predictable process is a measurable function of the
path. -/
theorem _root_.TauCeti.LocallyBrownianIntegrable.aestronglyMeasurable_toReal_eLpNorm
    (hb : LocallyBrownianIntegrable ℱ P b) (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ (eLpNorm (b · ω) 2 (timeMeasure t)).toReal) P := by
  have hm : Measurable fun ω ↦ ∫⁻ s, ‖b s ω‖ₑ ^ 2 ∂timeMeasure t :=
    ((hb.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm.pow_const
      2).lintegral_prod_left'
  refine (hm.pow_const (1 / 2 : ℝ)).ennreal_toReal.aestronglyMeasurable.congr ?_
  filter_upwards [hb.ae_memLp_timeMeasure] with ω h
  rw [← eLpNorm_two_sq_eq_lintegral (h t).aestronglyMeasurable, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  simp

/-- **Itô integrals against a driver with drift.** If `I = ∫ K dW` and `b` is predictable with
square integrable paths, then `I - ∫ K b ds` is the Itô integral of `K` against `W - ∫ b ds`. -/
theorem IsItoIntegral.sub_integral_mul [IsFiniteMeasure P] (hI : IsItoIntegral ℱ P W K I)
    (hb : LocallyBrownianIntegrable ℱ P b) :
    IsItoIntegral ℱ P (fun t ω ↦ W t ω - ∫ s, b s ω ∂timeMeasure t) K
      (fun t ω ↦ I t ω - ∫ s, K s ω * b s ω ∂timeMeasure t) where
  isStronglyPredictable := hI.isStronglyPredictable
  ae_continuous := by
    filter_upwards [hI.ae_continuous, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure,
      hb.ae_memLp_timeMeasure] with ω h1 h2 h3
    exact h1.sub (continuous_integral_timeMeasure fun T ↦ (h2 T).integrable_mul (h3 T))
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    refine ⟨n, τ, a, hτ, ha, hE, ?_⟩
    let D (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := Finance.simpleHolding (τ k) (n k) (a k) s ω - K s ω
    have hhold (k : ℕ) (ω : Ω) : MemLp (Finance.simpleHolding (τ k) (n k) (a k) · ω) 2
        (timeMeasure t) := memLp_simpleHolding _ _ _ _ _
    have hD : ∀ᵐ ω ∂P, ∀ k, MemLp (D k · ω) 2 (timeMeasure t) := by
      filter_upwards [hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h k
      exact (hhold k ω).sub (h t)
    -- the `L²` errors tend to zero in probability
    have hr : TendstoInMeasure P (fun k ω ↦ (eLpNorm (D k · ω) 2 (timeMeasure t)).toReal) atTop
        fun _ ↦ 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hE (ENNReal.ofReal ε ^ 2) (by positivity)) (fun _ ↦ zero_le) fun k ↦ measure_mono_ae ?_
      filter_upwards [hD] with ω h (hω : ε ≤ _)
      rw [sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hω
      change _ ≤ ∫⁻ s, ‖D k s ω‖ₑ ^ 2 ∂timeMeasure t
      rw [← eLpNorm_two_sq_eq_lintegral (h k).aestronglyMeasurable]
      exact pow_le_pow_left (ENNReal.ofReal_le_of_le_toReal hω) 2
    have h0 : TendstoInMeasure P (fun k ω ↦ ∫ s, D k s ω * b s ω ∂timeMeasure t) atTop 0 := by
      refine TendstoInMeasure.of_norm_le_mul (K := 1) (g := fun k ω ↦
        (eLpNorm (D k · ω) 2 (timeMeasure t)).toReal * (eLpNorm (b · ω) 2 (timeMeasure t)).toReal)
        ?_ (.of_forall fun k ↦ ?_)
      · refine (hr.mul aestronglyMeasurable_const (hb.aestronglyMeasurable_toReal_eLpNorm t)
          (tendstoInMeasure_const _)).congr_right (.of_forall fun ω ↦ ?_)
        simp
      · filter_upwards [hD, hb.ae_memLp_timeMeasure] with ω h1 h2
        rw [one_mul, ← ENNReal.toReal_mul, ← toReal_eNorm]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (h1 k).eLpNorm_ne_top (h2 t).eLpNorm_ne_top)
          TauCeti.enorm_integral_mul_le
    refine ((hG.sub h0).sub (tendstoInMeasure_const fun ω ↦
      ∫ s, K s ω * b s ω ∂timeMeasure t)).congr (fun k ↦ ?_) (.of_forall fun ω ↦ by simp)
    filter_upwards [hI.locallyBrownianIntegrable.ae_memLp_timeMeasure, hb.ae_memLp_timeMeasure]
      with ω h1 h2
    have h3 := simpleGains_integral_timeMeasure (a := a k) (hτ k) ((h2 t).integrable one_le_two)
    have h4 : ∫ s, D k s ω * b s ω ∂timeMeasure t =
        (∫ s, Finance.simpleHolding (τ k) (n k) (a k) s ω * b s ω ∂timeMeasure t) -
          ∫ s, K s ω * b s ω ∂timeMeasure t := by
      simp only [D, sub_mul]
      exact integral_sub ((hhold k ω).integrable_mul (h2 t)) ((h1 t).integrable_mul (h2 t))
    simp only [h4, ← h3, Finance.simpleGains_def]
    rw [sub_sub, sub_add_cancel, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A predictable process with finite energy on `(0, T]`, stopped at `T`, has finite energy on
every horizon. -/
theorem brownianIntegrable_ite_le [SFinite P] (hK : IsStronglyPredictable ℱ K)
    (h : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 p.2) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P fun t ω ↦ if t ≤ T then K t ω else 0 where
  isStronglyPredictable := by
    simpa only [WithTop.coe_le_coe] using hK.ite_le (isStoppingTime_const ℱ T)
  memLp S := by
    suffices h2 : MemLp (Function.uncurry fun t ω ↦ if t ≤ T then K t ω else 0) 2
        ((timeMeasure S).prod P) by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc,
        timeMeasure_def] using h2
    have h1 : (Function.uncurry fun t ω ↦ if t ≤ T then K t ω else 0) =
        (Iic T ×ˢ univ).indicator fun p : ℝ≥0 × Ω ↦ K p.1 p.2 := by
      ext p
      by_cases hp : p.1 ≤ T <;> simp [Function.uncurry, hp]
    rw [h1, memLp_indicator_iff_restrict (measurableSet_Iic.prod .univ).nullMeasurableSet,
      ← Measure.prod_restrict]
    rw [timeMeasure_restrict_Iic, Measure.restrict_univ]
    exact h.mono_measure (Measure.prod_mono (timeMeasure_mono (min_le_left _ _)) le_rfl)

namespace IsItoIntegral

/-- If `W - ∫ H` is a Brownian motion up to `T`, then `∫ K dW - ∫ K H` is square integrable and has
mean zero at the time `T`. -/
theorem memLp_and_integral_sub_eq_zero [IsFiniteMeasure P] (hJ : IsItoIntegral ℱ P W K J)
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hB : IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T)) P)
    (hK : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 p.2) 2 ((timeMeasure T).prod P)) :
    MemLp (fun ω ↦ J T ω - ∫ s, K s ω * H s ω ∂timeMeasure T) 2 P ∧
      ∫ ω, (J T ω - ∫ s, K s ω * H s ω ∂timeMeasure T) ∂P = 0 := by
  have hK' := brownianIntegrable_ite_le hJ.isStronglyPredictable hK
  have hH' : LocallyBrownianIntegrable ℱ P fun t ω ↦ if t ≤ T then H t ω else 0 := by
    simpa only [WithTop.coe_le_coe] using hH.ite_le (isStoppingTime_const ℱ T)
  have h := (hJ.ite_le_const T).sub_integral_mul hH'
  simp only [integral_ite_le_timeMeasure, min_comm T] at h
  have e : (fun ω ↦ J T ω - ∫ s, K s ω * H s ω ∂timeMeasure T) = fun ω ↦ J (min T T) ω -
      ∫ s, (if s ≤ T then K s ω else 0) * (if s ≤ T then H s ω else 0) ∂timeMeasure T := by
    ext ω
    rw [min_self]
    congr 1
    refine integral_congr_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ ?_)
    simp [hs.2]
  rw [e]
  exact ⟨h.memLp hB hK' T, h.integral_eq_zero hB hK' T⟩

/-- The mean of `∫ K dW - 1/2 ∫ K²` if `W - ∫ H` is a Brownian motion and `K H = K²`. -/
theorem integrable_and_integral_sub_half [IsFiniteMeasure P] (hJ : IsItoIntegral ℱ P W K J)
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hB : IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T)) P)
    (hK : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 p.2) 2 ((timeMeasure T).prod P))
    (hKH : ∀ t ω, K t ω * H t ω = K t ω ^ 2) :
    Integrable (fun ω ↦ J T ω - (∫ s, K s ω ^ 2 ∂timeMeasure T) / 2) P ∧
      ∫ ω, (J T ω - (∫ s, K s ω ^ 2 ∂timeMeasure T) / 2) ∂P =
        (∫ p, K p.1 p.2 ^ 2 ∂(timeMeasure T).prod P) / 2 := by
  obtain ⟨h1, h2⟩ := hJ.memLp_and_integral_sub_eq_zero hH hB hK
  simp only [hKH] at h1 h2
  have h3 : Integrable (fun ω ↦ (∫ s, K s ω ^ 2 ∂timeMeasure T) / 2) P :=
    hK.integrable_sq.integral_prod_right.div_const 2
  have e : (fun ω ↦ J T ω - (∫ s, K s ω ^ 2 ∂timeMeasure T) / 2) = fun ω ↦
      (J T ω - ∫ s, K s ω ^ 2 ∂timeMeasure T) + (∫ s, K s ω ^ 2 ∂timeMeasure T) / 2 := by
    ext ω; ring
  rw [e]
  refine ⟨(h1.integrable one_le_two).add h3, ?_⟩
  rw [integral_add (h1.integrable one_le_two) h3, h2, zero_add]
  rw [integral_div, integral_prod_symm _ hK.integrable_sq]

end IsItoIntegral

end TauCeti.Probability
