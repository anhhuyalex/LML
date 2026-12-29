/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DensityBounds

/-! # Approximating hard Gaussian log tails with soft cutoffs -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

local notation "tail(" x ")" => Measure.real (gaussianReal 0 1) (Ici x)

/-- A smoothed cutoff approximates the upper log tail of any probability law on `ℝ` with a
bounded density and positive upper tails, uniformly for shifts dominated by an `X` whose lower
envelope has an integrable logarithm. -/
theorem exists_integral_log_integral_sub_log_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ≥0} (hν : ν ≤ C • volume)
    (hpos : ∀ x, 0 < ν.real (Ici x)) {X : Ω → ℝ} (hX : AEMeasurable X μ) (τ : ℝ) {c₀ ε : ℝ}
    (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hlog : Integrable (fun z => Real.log (ν.real (Ici ((|τ| + |X z|) / c₀)))) μ) :
    ∃ δ > 0, ∀ {w : ℝ → ℝ}, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, τ ≤ x → 1 ≤ w x) → (∀ x, x ≤ τ - δ → w x ≤ δ) →
      ∀ {Y : Ω → ℝ}, Measurable Y → (∀ᵐ z ∂μ, |Y z| ≤ |X z|) → ∀ {c : ℝ}, c₀ ≤ c →
        Integrable (fun z => Real.log (ν.real (Ici ((τ - Y z) / c)))) μ ∧
        Integrable (fun z => Real.log (∫ ξ, w (Y z + c * ξ) ∂ν)) μ ∧
        (∫ z, Real.log (∫ ξ, w (Y z + c * ξ) ∂ν) ∂μ) -
          ∫ z, Real.log (ν.real (Ici ((τ - Y z) / c))) ∂μ ∈ Icc 0 ε := by
  have ht : Measurable fun x : ℝ => ν.real (Ici x) :=
    (show Antitone fun x : ℝ => ν.real (Ici x) from
      fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)).measurable
  let W (z : Ω) : ℝ := (|τ| + |X z|) / c₀
  let p (z : Ω) : ℝ := ν.real (Ici (W z))
  have hW : AEMeasurable W μ := (hX.norm.const_add |τ|).div_const c₀
  obtain ⟨η, hη, happ⟩ := exists_integral_log_sub_le_of_envelopes
    (ae_of_all μ fun z => hpos (W z)) (ae_of_all μ fun z => measureReal_le_one)
    hlog (by simp) hε
  let B : ℝ := C / c₀ + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨η / B, div_pos hη hB, ?_⟩
  intro w hw hw0 hw1 hwt hwl Y hYm hY c hcc
  let a (z : Ω) : ℝ := ν.real (Ici ((τ - Y z) / c))
  let b (z : Ω) : ℝ := ∫ ξ, w (Y z + c * ξ) ∂ν
  have hc := hc₀.trans_le hcc
  have hδ := (div_pos hη hB).le
  have ha : Measurable a := ht.comp ((measurable_const.sub hYm).div_const c)
  have hb : Measurable b :=
    ((hw.comp ((hYm.comp measurable_fst).add
      (measurable_snd.const_mul c))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  refine happ ha.aemeasurable hb.aemeasurable ?_
  filter_upwards [hY] with z hz
  have hfm : Measurable fun ξ => w (Y z + c * ξ) := by fun_prop
  have hfi : Integrable (fun ξ => w (Y z + c * ξ)) ν :=
    (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
      (ae_of_all _ fun ξ => (Real.norm_of_nonneg (hw0 _)).trans_le (hw1 _))
  obtain ⟨hab, hb1, hshift⟩ := measureReal_le_integral_le_measureReal_add hfi
    (s := Ici ((τ - Y z) / c)) (t := Ici ((τ - η / B - Y z) / c))
    (ae_of_all _ fun ξ => hw0 (Y z + c * ξ)) (ae_of_all _ fun ξ => hw1 (Y z + c * ξ))
    measurableSet_Ici
    (fun ξ hξ => hwt _ (by have := (div_le_iff₀ hc).1 hξ; linarith))
    hδ
    (fun ξ hξ => hwl _ (by have := (lt_div_iff₀ hc).1 (lt_of_not_ge hξ); linarith))
  refine ⟨?_, hab, by simpa using hb1, ?_⟩
  · have hnum : τ - Y z ≤ |τ| + |X z| :=
      sub_le_iff_le_add'.2 (by linarith [le_abs_self τ, neg_le_abs (Y z)])
    exact measureReal_mono (Ici_subset_Ici.2 ((div_le_div_of_nonneg_right hnum hc.le).trans
      (div_le_div_of_nonneg_left (by positivity) hc₀ hcc)))
  have hLip := (le_abs_self _).trans
    (abs_measureReal_Ici_sub_le hν ((τ - η / B - Y z) / c) ((τ - Y z) / c))
  rw [← sub_div, show τ - η / B - Y z - (τ - Y z) = -(η / B) by ring,
    abs_div, abs_neg, abs_of_nonneg hδ, abs_of_pos hc] at hLip
  simp only [probReal_univ, mul_one] at hshift
  calc
    b z - a z ≤ ν.real (Ici ((τ - η / B - Y z) / c)) - a z + η / B := by linarith
    _ ≤ C * (η / B / c₀) + η / B := add_le_add (hLip.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hδ hc₀ hcc) C.coe_nonneg)) le_rfl
    _ = (η / B) * B := by dsimp only [B]; ring
    _ = η := div_mul_cancel₀ _ hB.ne'

/-- A Gaussian smoothed cutoff approximates the hard log tail uniformly for all shifts
dominated by a fixed square-integrable function and scales bounded away from zero. -/
theorem exists_integral_log_integral_exp_sub_log_gaussianTail_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 μ)
    [IsFiniteMeasure μ] (τ : ℝ) {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ}, Measurable u → (∀ x, u x ≤ 0) →
      (∀ x, τ ≤ x → u x = 0) → (∀ x, x ≤ τ - δ → Real.exp (u x) ≤ δ) →
      ∀ {Y : Ω → ℝ}, Measurable Y → (∀ᵐ z ∂μ, |Y z| ≤ |X z|) →
        ∀ {c : ℝ}, c₀ ≤ c →
        Integrable (fun z => Real.log (tail((τ - Y z) / c))) μ ∧
        Integrable (fun z => Real.log (∫ ξ, Real.exp (u (Y z + c * ξ)) ∂γ)) μ ∧
        (∫ z, Real.log (∫ ξ, Real.exp (u (Y z + c * ξ)) ∂γ) ∂μ) -
          ∫ z, Real.log (tail((τ - Y z) / c)) ∂μ ∈ Icc 0 ε := by
  have hW : MemLp (fun z => (|τ| + |X z|) / c₀) 2 μ :=
    (((memLp_const |τ|).add hX.abs).const_mul c₀⁻¹).ae_eq
      (ae_of_all _ fun z => (div_eq_inv_mul _ _).symm)
  obtain ⟨C, -, hC⟩ := exists_abs_log_measureReal_gaussianReal_Ici_le
  have hm : Measurable fun x : ℝ => Real.log (tail(x)) :=
    (show Antitone fun x : ℝ => tail(x) from
      fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)).measurable.log
  have hlog : Integrable (fun z => Real.log (tail((|τ| + |X z|) / c₀))) μ :=
    integrable_of_norm_le_one_add_norm_pow hW (C := C)
      (hm.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun z => by
        have h0 : 0 ≤ (|τ| + |X z|) / c₀ := by positivity
        change |Real.log _| ≤ C * (1 + ‖(|τ| + |X z|) / c₀‖) ^ 2
        simpa only [Real.norm_of_nonneg h0, abs_of_nonneg h0] using hC ((|τ| + |X z|) / c₀))
  obtain ⟨δ, hδ, H⟩ := exists_integral_log_integral_sub_log_tail_le
    (gaussianReal_le_smul_volume 0 one_ne_zero) measureReal_gaussianReal_Ici_pos
    hX.aestronglyMeasurable.aemeasurable τ hc₀ hε hlog
  refine ⟨δ, hδ, fun {u} hu hu0 hut hul {Y} hY hYX {c} hc => ?_⟩
  exact H (Real.measurable_exp.comp hu) (fun _ => (Real.exp_pos _).le)
    (fun x => Real.exp_le_one_iff.2 (hu0 x)) (fun x hx => by simp [hut x hx]) hul hY hYX hc

/-- The estimate of `exists_integral_log_integral_exp_sub_log_gaussianTail_le` for the two
independent parts `√q z` and `√(ρ - q) ξ` of a Gaussian variable of variance `ρ`, uniformly for
`q ≤ Q` and `ρ - q ≥ g`. -/
theorem exists_abs_integral_log_integral_exp_overlap_sub_log_gaussianTail_le (τ Q : ℝ) {g ε : ℝ}
    (hg : 0 < g) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ}, Measurable u → (∀ x, u x ≤ 0) → (∀ x, τ ≤ x → u x = 0) →
      (∀ x, x ≤ τ - δ → Real.exp (u x) ≤ δ) → ∀ {q ρ : ℝ}, q ≤ Q → g ≤ ρ - q →
      |(∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂γ) ∂γ) -
        ∫ z, Real.log (tail((τ - Real.sqrt q * z) / Real.sqrt (ρ - q))) ∂γ| ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := exists_integral_log_integral_exp_sub_log_gaussianTail_le
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (Real.sqrt Q)) τ (Real.sqrt_pos.2 hg) hε
  refine ⟨δ, hδ, fun {u} hu hu0 hut hδu {q ρ} hq hgap => ?_⟩
  obtain ⟨-, -, h0, h1⟩ := H hu hu0 hut hδu (measurable_id.const_mul (Real.sqrt q))
    (ae_of_all _ fun z => by
      simp only [id_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr) (Real.sqrt_le_sqrt hgap)
  exact (abs_of_nonneg h0).trans_le h1

end ProbabilityTheory
