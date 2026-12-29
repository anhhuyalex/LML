/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityApproximation
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.Drift
import LeanMachineLearning.ForMathlib.Probability.BrownianMotion.Ito.Girsanov
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Energy

/-!
# Relative entropy of a change of drift

Let `Q` have the density `ℰ = exp (∫ H dW - 1 / 2 ∫ H² ds)` at time `T` with respect to `P`, where
`W` is a Brownian motion under `P` and `ℰ` has mean one. Under `Q` the process `W` is a Brownian
motion with the drift `∫ H ds`, and the relative entropy of `Q` is half the mean energy of the
drift. No integrability of `H` is assumed: both sides may be infinite.

The same computation for two stochastic exponentials shows that the energy of the difference of the
integrands is twice the relative entropy of the densities, so densities that are close have
integrands that are close.

## Main results

* `TauCeti.Probability.IsItoIntegral.klDiv_withDensity_stochasticExponential`: the entropy.
* `TauCeti.Probability.IsItoIntegral.lintegral_enorm_sub_sq_withDensity`: two exponentials.
* `TauCeti.Probability.IsItoIntegral.withDensity_energy_sub_ge_le`: close densities have close
  integrands, with a bound in probability.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016,
  Problem 4.11 (d), for the entropy.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory InformationTheory TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H H' I I' : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The integral of the square of a real function in `L²`, with values in `[0, ∞]`. -/
private theorem ofReal_integral_sq {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ENNReal.ofReal (∫ a, f a ^ 2 ∂μ) = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  rw [integral_sq_eq_toReal_lintegral_enorm hf.aestronglyMeasurable, ENNReal.ofReal_toReal
    (hf.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 hf).ne]

private theorem ofReal_integral_sq_div_two {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal ((∫ a, f a ^ 2 ∂μ) / 2) = (∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ) / 2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ofReal_integral_sq hf, ENNReal.ofReal_ofNat]

/-- The integral of `(f - g)²` for `f` and `g` in `L²`. -/
private theorem integral_sub_sq_eq {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, (f a - g a) ^ 2 ∂μ =
      (∫ a, f a * f a ∂μ) - 2 * (∫ a, g a * f a ∂μ) + ∫ a, g a ^ 2 ∂μ := by
  have i1 : Integrable (fun a ↦ f a * f a) μ := hf.integrable_mul hf
  have i2 : Integrable (fun a ↦ 2 * (g a * f a)) μ := (hg.integrable_mul hf).const_mul 2
  rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_add
    (f := fun a ↦ f a * f a - 2 * (g a * f a)) (i1.sub i2) hg.integrable_sq]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp only
  ring

namespace IsItoIntegral

/-- The relative entropy of a stochastic exponential whose integrand has finite energy under the new
measure. -/
private theorem klDiv_withDensity_stochasticExponential_of_memLp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1)
    (hH2 : MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)))) :
    letI Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
    klDiv Q P = (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod Q) / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun ω ↦ (stochasticExponential_pos _ _ _ _).le) h1
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hB := hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1
  have hHQ := hI.locallyBrownianIntegrable.mono_ac hQP
  have hHm : Measurable fun p : ℝ≥0 × Ω ↦ H p.1 p.2 :=
    (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
  obtain ⟨h2, h3⟩ := (hI.mono_ac hQP).integrable_and_integral_sub_half hHQ hB hH2
    fun t ω ↦ (sq _).symm
  have hllr : llr Q P =ᵐ[Q] fun ω ↦ I T ω - (∫ s, H s ω ^ 2 ∂timeMeasure T) / 2 := by
    have hm : AEMeasurable (fun ω ↦ I T ω - (∫ s, H s ω ^ 2 ∂timeMeasure T) / 2) P :=
      (hI.aestronglyMeasurable hW.adapted T).aemeasurable.sub
        (((hHm.pow_const 2).stronglyMeasurable.integral_prod_left').measurable.div_const
          2).aemeasurable
    have h := llr_withDensity_exp hm
    simp only [← stochasticExponential_def] at h ⊢
    exact hQP.ae_le h
  rw [klDiv_of_ac_of_integrable hQP (h2.congr hllr.symm), integral_congr_ae hllr, h3]
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, ofReal_integral_sq_div_two hH2]

/-- Half the energy of the integrand is at most the relative entropy: use the variational formula
for the entropy with the logarithms of the stochastic exponentials of the truncated integrands. -/
private theorem lintegral_enorm_sq_div_two_le_klDiv (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    letI Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
    (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod Q) / 2 ≤ klDiv Q P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun ω ↦ (stochasticExponential_pos _ _ _ _).le) h1
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hB := hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1
  have hHQ := hI.locallyBrownianIntegrable.mono_ac hQP
  have hHm : Measurable fun p : ℝ≥0 × Ω ↦ H p.1 p.2 :=
    (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
  obtain ⟨J, hJ, _⟩ := hI.exists_isItoIntegral_truncation hW T
  let G (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := (Icc (-n : ℝ) n).indicator id (H t ω)
  have hGm (n : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ G n p.1 p.2 :=
    (measurable_id.indicator measurableSet_Icc).comp hHm
  have hGn (n : ℕ) (p : ℝ≥0 × Ω) : |G n p.1 p.2| ≤ n := by
    by_cases hp : H p.1 p.2 ∈ Icc (-n : ℝ) n
    · simpa [G, hp] using abs_le.2 hp
    · simp [G, hp]
  have hG2 (n : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ G n p.1 p.2) 2 ((timeMeasure T).prod Q) :=
    .of_bound (hGm n).aestronglyMeasurable n (.of_forall (hGn n))
  have hle (n : ℕ) : (∫⁻ p, ‖G n p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod Q) / 2 ≤ klDiv Q P := by
    obtain ⟨h2, h3⟩ := ((hJ n).mono_ac hQP).integrable_and_integral_sub_half hHQ hB (hG2 n)
      fun t ω ↦ by by_cases hp : H t ω ∈ Icc (-n : ℝ) n <;> simp [hp, sq]
    have h4 := (hJ n).integral_stochasticExponential hW (T := T)
      (.of_forall (hGn n))
    have h5 := ((hJ n).memLp_two_stochasticExponential hW (T := T)
      (.of_forall (hGn n))).integrable one_le_two
    rw [show stochasticExponential (J n) _ T = _ from funext fun ω ↦
      stochasticExponential_def (J n) (G n) T ω] at h4 h5
    have h := ofReal_integral_sub_log_integral_exp_le_klDiv h2 h5
    rw [h3, h4, Real.log_one, sub_zero] at h
    rwa [ofReal_integral_sq_div_two (hG2 n)] at h
  refine le_of_tendsto' (ENNReal.Tendsto.div_const (lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ ((hGm n).eNorm.pow_const 2).aemeasurable) (.of_forall fun p m n hmn ↦ ?_)
    (.of_forall fun p ↦ ?_)) (.inr two_ne_zero)) hle
  · refine pow_le_pow_left ?_ 2
    have hc : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    by_cases hp : H p.1 p.2 ∈ Icc (-m : ℝ) m
    · simp [G, hp, show H p.1 p.2 ∈ Icc (-n : ℝ) n from
        Icc_subset_Icc (neg_le_neg hc) hc hp]
    · simp [G, hp]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|H p.1 p.2|⌉₊] with n hn
    have hp : H p.1 p.2 ∈ Icc (-n : ℝ) n :=
      abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    simp [G, hp]

/-- **The relative entropy of a change of drift.** Let `Q` have the density
`exp (∫ H dW - 1 / 2 ∫ H² ds)`, with mean one, with respect to `P`. Then
`D (Q ‖ P) = 1 / 2 E_Q ∫₀ᵀ H² ds`, where both sides may be infinite. -/
theorem klDiv_withDensity_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    letI Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)
    klDiv Q P = (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod Q) / 2 := by
  have hHm : Measurable fun p : ℝ≥0 × Ω ↦ H p.1 p.2 :=
    (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
  by_cases h : MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)))
  · exact hI.klDiv_withDensity_stochasticExponential_of_memLp hW h1 h
  · refine le_antisymm ?_ (hI.lintegral_enorm_sq_div_two_le_klDiv hW h1)
    rw [hHm.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top, not_lt_top_iff] at h
    rw [h, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top

/-- **Energy of the difference of two drifts.** Under the measure `Q` with the bounded density
`ℰ(I, H)_T`, the energy of `H - H'` is twice the mean of the logarithm of the quotient of the two
stochastic exponentials. -/
theorem lintegral_enorm_sub_sq_withDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hI' : IsItoIntegral ℱ P W H' I')
    (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1)
    (hH : MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod P))
    (hH' : MemLp (fun p : ℝ≥0 × Ω ↦ H' p.1 p.2) 2 ((timeMeasure T).prod P)) {b : ℝ}
    (hb : ∀ᵐ ω ∂P, stochasticExponential I H T ω ≤ b) :
    ∫⁻ p, ‖H p.1 p.2 - H' p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod
        (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) =
      ENNReal.ofReal (2 * ∫ ω, stochasticExponential I H T ω *
        (Real.log (stochasticExponential I H T ω) -
          Real.log (stochasticExponential I' H' T ω)) ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω) with hQ
  have hint : Integrable (stochasticExponential I H T) P := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hint.2
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hle : Q ≤ ENNReal.ofReal b • P := by
    rw [← withDensity_const]
    exact withDensity_mono (hb.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
  have hQ2 {K : ℝ≥0 → Ω → ℝ} (hK : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 p.2) 2
      ((timeMeasure T).prod P)) : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 p.2) 2
        ((timeMeasure T).prod Q) := by
    refine (hK.smul_measure (c := ENNReal.ofReal b) ENNReal.ofReal_ne_top).mono_measure ?_
    rw [← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hle
  have hB := hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1
  have hHQ := hI.locallyBrownianIntegrable.mono_ac hQP
  obtain ⟨h2, h3⟩ := (hI.mono_ac hQP).memLp_and_integral_sub_eq_zero hHQ hB (hQ2 hH)
  obtain ⟨h4, h5⟩ := (hI'.mono_ac hQP).memLp_and_integral_sub_eq_zero hHQ hB (hQ2 hH')
  have hd : MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 - H' p.1 p.2) 2 ((timeMeasure T).prod Q) :=
    (hQ2 hH).sub (hQ2 hH')
  have h6 : ∫ ω, (Real.log (stochasticExponential I H T ω) -
      Real.log (stochasticExponential I' H' T ω)) ∂Q =
        (∫ p, (H p.1 p.2 - H' p.1 p.2) ^ 2 ∂(timeMeasure T).prod Q) / 2 := by
    rw [integral_prod_symm _ hd.integrable_sq, ← integral_div]
    have h7 : Integrable (fun ω ↦ (∫ s, (H s ω - H' s ω) ^ 2 ∂timeMeasure T) / 2) Q :=
      hd.integrable_sq.integral_prod_right.div_const 2
    have h8 := integral_add ((h2.integrable one_le_two).sub (h4.integrable one_le_two)) h7
    rw [integral_sub' (h2.integrable one_le_two) (h4.integrable one_le_two), h3, h5] at h8
    rw [sub_self, zero_add] at h8
    rw [← h8]
    refine integral_congr_ae ?_
    filter_upwards [hHQ.ae_memLp_timeMeasure,
      (hI'.locallyBrownianIntegrable.mono_ac hQP).ae_memLp_timeMeasure] with ω h9 h10
    simp only [stochasticExponential_def, Real.log_exp, Pi.sub_apply,
      integral_sub_sq_eq (h9 T) (h10 T)]
    simp only [sq]
    ring
  have h12 : ∫ ω, stochasticExponential I H T ω * (Real.log (stochasticExponential I H T ω) -
      Real.log (stochasticExponential I' H' T ω)) ∂P =
        ∫ ω, (Real.log (stochasticExponential I H T ω) -
          Real.log (stochasticExponential I' H' T ω)) ∂Q := by
    rw [hQ, TauCeti.MeasureTheory.integral_withDensity_ofReal hint.aemeasurable
      (.of_forall fun ω ↦ (stochasticExponential_pos _ _ _ _).le)]
    rfl
  rw [h12, h6, mul_div_cancel₀ _ two_ne_zero]
  exact (ofReal_integral_sq hd).symm

/-- **Close densities have close integrands.** If the relative entropy of `ℰ(∫ H dW)` with respect
to `ℰ(∫ H' dW)` is at most `2 r²` and the density `η` is within `r²` of `ℰ(∫ H dW)` in `L¹`, then
under `η P` the energy of `H - H'` is at least `r` with probability at most `4 r + r²`. -/
theorem withDensity_energy_sub_ge_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI' : IsItoIntegral ℱ P W H' I')
    (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1)
    (hH : MemLp (fun p : ℝ≥0 × Ω ↦ H p.1 p.2) 2 ((timeMeasure T).prod P))
    (hH' : MemLp (fun p : ℝ≥0 × Ω ↦ H' p.1 p.2) 2 ((timeMeasure T).prod P)) {b : ℝ}
    (hb : ∀ᵐ ω ∂P, stochasticExponential I H T ω ≤ b) {η : Ω → ℝ} (hη : Integrable η P) {r : ℝ}
    (hr : 0 < r) (hent : ∫ ω, stochasticExponential I H T ω *
      (Real.log (stochasticExponential I H T ω) -
        Real.log (stochasticExponential I' H' T ω)) ∂P ≤ 2 * r ^ 2)
    (hL1 : ∫ ω, |stochasticExponential I H T ω - η ω| ∂P ≤ r ^ 2) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (η ω))
        {ω | ENNReal.ofReal r ≤ ∫⁻ s, ‖H s ω - H' s ω‖ₑ ^ 2 ∂timeMeasure T} ≤
      ENNReal.ofReal (4 * r + r ^ 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint : Integrable (stochasticExponential I H T) P := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2 - H' p.1 p.2‖ₑ ^ 2 :=
    ((hI.isStronglyPredictable.mono (Filtration.predictable_le_prod _)).measurable.sub
      (hI'.isStronglyPredictable.mono
        (Filtration.predictable_le_prod _)).measurable).eNorm.pow_const 2
  have hE : Measurable fun ω ↦ ∫⁻ s, ‖H s ω - H' s ω‖ₑ ^ 2 ∂timeMeasure T :=
    hm.lintegral_prod_left'
  refine (withDensity_ofReal_apply_le_add_integral_abs_sub hη hint
    (measurableSet_le measurable_const hE)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hL1)
  have h := hI.lintegral_enorm_sub_sq_withDensity hW hI' h1 hH hH' hb
  rw [lintegral_prod_symm _ hm.aemeasurable] at h
  refine (meas_ge_le_lintegral_div hE.aemeasurable (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_of_le_mul ?_)
  rw [h, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hent])

end IsItoIntegral

end TauCeti.Probability
