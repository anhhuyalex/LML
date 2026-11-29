/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogApproximation

/-! # Approximating hard Gaussian log tails with soft cutoffs -/

@[expose] public section

open MeasureTheory Set Filter

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

local notation "tail(" x ")" => Measure.real (gaussianReal 0 1) (Ici x)

/-- If the weight is one above the threshold and at most δ below the shifted threshold,
its Gaussian average is between the hard tail and the shifted tail plus δ. -/
theorem measureReal_gaussianReal_Ici_le_integral_exp_comp_add_le {u : ℝ → ℝ}
    (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) {τ δ c : ℝ} (hc : 0 < c)
    (hδ : 0 ≤ δ) (hu_top : ∀ x, τ ≤ x → u x = 0)
    (hu_low : ∀ x, x ≤ τ - δ → Real.exp (u x) ≤ δ) (y : ℝ) :
    let A := ∫ ξ, Real.exp (u (y + c * ξ)) ∂γ
    tail((τ - y) / c) ≤ A ∧ A ≤ 1 ∧
      A ≤ tail((τ - δ - y) / c) + δ := by
  dsimp only
  let f (x : ℝ) := Real.exp (u (y + c * x))
  have hfi : Integrable f γ := integrable_exp_comp_add_gaussianReal hu hu0 y c
  have hI (t : ℝ) : Integrable ((Ici t).indicator (1 : ℝ → ℝ)) γ :=
    (integrable_const 1).indicator measurableSet_Ici
  have hIeq (t : ℝ) : ∫ x, (Ici t).indicator (1 : ℝ → ℝ) x ∂γ = tail(t) :=
    integral_indicator_one measurableSet_Ici
  refine ⟨?_, ?_, ?_⟩
  · rw [← hIeq]
    refine integral_mono (hI _) hfi fun x => ?_
    by_cases hx : x ∈ Ici ((τ - y) / c)
    · have hx' : τ ≤ y + c * x := by
        have := (div_le_iff₀ hc).1 hx
        linarith
      simp [Set.indicator_of_mem hx, hu_top (y + c * x) hx']
    · rw [Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  · calc
      ∫ x, f x ∂γ ≤ ∫ _ : ℝ, (1 : ℝ) ∂γ :=
        integral_mono hfi (integrable_const 1) fun x => Real.exp_le_one_iff.2 (hu0 _)
      _ = 1 := by simp
  · let s := (τ - δ - y) / c
    change (∫ x, f x ∂γ) ≤ tail(s) + δ
    calc
      _ ≤ ∫ x, (Ici s).indicator (1 : ℝ → ℝ) x + δ ∂γ := ?_
      _ = _ := by rw [integral_add (hI s) (integrable_const δ), hIeq]; simp
    refine integral_mono hfi ((hI s).add (integrable_const δ)) fun x => ?_
    by_cases hx : x ∈ Ici s
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact (Real.exp_le_one_iff.2 (hu0 _)).trans (le_add_of_nonneg_right hδ)
    · rw [Set.indicator_of_notMem hx, zero_add]
      have hx' : (x : ℝ) < (τ - δ - y) / c := lt_of_not_ge hx
      have := (lt_div_iff₀ hc).1 hx'
      exact hu_low _ (by linarith)

/-- A Gaussian smoothed cutoff approximates the hard log tail uniformly for all shifts
dominated by a fixed square-integrable function and scales bounded away from zero. -/
theorem exists_integral_log_integral_exp_sub_log_gaussianTail_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 μ)
    [IsFiniteMeasure μ] (τ : ℝ) {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ}, Measurable u → (∀ x, u x ≤ 0) →
      (∀ x, τ ≤ x → u x = 0) → (∀ x, x ≤ τ - δ → Real.exp (u x) ≤ δ) →
      ∀ {Y : Ω → ℝ}, Measurable Y → (∀ᵐ z ∂μ, |Y z| ≤ |X z|) →
        ∀ {c : ℝ}, c₀ ≤ c →
        let a z := tail((τ - Y z) / c)
        let b z := ∫ ξ, Real.exp (u (Y z + c * ξ)) ∂γ
        Integrable (fun z => Real.log (a z)) μ ∧ Integrable (fun z => Real.log (b z)) μ ∧
        0 ≤ (∫ z, Real.log (b z) ∂μ) - ∫ z, Real.log (a z) ∂μ ∧
        (∫ z, Real.log (b z) ∂μ) - ∫ z, Real.log (a z) ∂μ ≤ ε := by
  have ht : Continuous fun x : ℝ => tail(x) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_measureReal_gaussianReal_Ici x).continuousAt
  let W (z : Ω) : ℝ := (|τ| + |X z|) / c₀
  let p (z : Ω) : ℝ := tail(W z)
  have hW : MemLp W 2 μ :=
    (((memLp_const |τ|).add hX.abs).const_mul c₀⁻¹).ae_eq
      (ae_of_all _ fun z => (div_eq_inv_mul _ _).symm)
  have hp : AEMeasurable p μ := ht.measurable.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable
  have hp0 := ae_of_all μ fun z => measureReal_gaussianReal_Ici_pos (W z)
  obtain ⟨C, -, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  have hW0 (z : Ω) : 0 ≤ W z := by dsimp only [W]; positivity
  have hpi : Integrable (fun z => Real.log (p z)) μ := by
    refine (((memLp_const 1).add hW).integrable_sq.const_mul C).mono'
      hp.log.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change |Real.log (p z)| ≤ C * (1 + W z) ^ 2
    simpa only [abs_of_nonneg (hW0 z)] using hC (W z)
  obtain ⟨η, hη, hlog⟩ := exists_integral_log_sub_le_of_ae_le_of_ae_sub_le hp hp0 hpi hε
  let B : ℝ := 1 + c₀⁻¹
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨η / B, div_pos hη hB, ?_⟩
  intro u hu hu0 hut hul Y hYm hY c hcc a b
  have hc := hc₀.trans_le hcc
  have hδ := (div_pos hη hB).le
  have ha : Measurable a := ht.measurable.comp ((measurable_const.sub hYm).div_const c)
  have hb : Measurable b := by
    simpa only [one_mul] using measurable_integral_mul_exp_comp_add_gaussianReal
      hu (f := fun _ => 1) measurable_const hYm c
  refine hlog ha.aemeasurable hb.aemeasurable ?_
  filter_upwards [hY] with z hz
  obtain ⟨hab, hb1, hshift⟩ := measureReal_gaussianReal_Ici_le_integral_exp_comp_add_le
    hu hu0 hc hδ hut hul (Y z)
  refine ⟨?_, hab, hb1, ?_⟩
  · have hnum : τ - Y z ≤ |τ| + |X z| :=
      sub_le_iff_le_add'.2 (by linarith [le_abs_self τ, neg_le_abs (Y z)])
    have harg : (τ - Y z) / c ≤ W z :=
      (div_le_div_of_nonneg_right hnum hc.le).trans
        (div_le_div_of_nonneg_left (by positivity) hc₀ hcc)
    exact measureReal_mono (Ici_subset_Ici.2 harg)
  have hdiff := le_abs_self (tail((τ - η / B - Y z) / c) - a z)
  have hLip := abs_sub_measureReal_gaussianReal_Ici_le_abs_sub ((τ - η / B - Y z) / c)
    ((τ - Y z) / c)
  change |tail((τ - η / B - Y z) / c) - a z| ≤ _ at hLip
  rw [← sub_div, show τ - η / B - Y z - (τ - Y z) = -(η / B) by ring,
    abs_div, abs_neg, abs_of_nonneg hδ, abs_of_pos hc] at hLip
  calc
    b z - a z ≤ tail((τ - η / B - Y z) / c) - a z + η / B := by
      change b z ≤ _ at hshift
      linarith
    _ ≤ η / B / c + η / B := add_le_add (hdiff.trans hLip) le_rfl
    _ ≤ η / B / c₀ + η / B :=
      add_le_add (div_le_div_of_nonneg_left hδ hc₀ hcc) le_rfl
    _ = (η / B) * B := by
      rw [div_eq_mul_inv (η / B) c₀]
      change (η / B) * c₀⁻¹ + η / B = (η / B) * (1 + c₀⁻¹)
      ring
    _ = η := div_mul_cancel₀ _ hB.ne'

end ProbabilityTheory
