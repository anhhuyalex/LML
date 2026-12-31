/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Integrability of countable suprema

## Main results

* `MeasureTheory.integrable_iSup_of_abs_le`: the supremum of a countable family of real functions
  with a common integrable envelope is integrable.
* `MeasureTheory.integrable_iSup_of_finite`: the supremum of a finite family of integrable functions
  is integrable.
* `MeasureTheory.integrable_iSup_of_le`: an integrable upper bound suffices if one of the functions
  is integrable.
* `MeasureTheory.measurable_iSup_sum_pi`: measurability of the suprema of sums of functions of the
  coordinates.
* `MeasureTheory.integrable_iSup_sum` and `MeasureTheory.integrable_iSup_abs_sum`: the suprema of
  finite sums, if each term has an integrable envelope.
* `MeasureTheory.lintegral_iSup_enorm_eq_ofReal_integral`: with an integrable envelope, the mean of
  the supremum of the norms is the same in `ℝ≥0∞` and as a real integral.
-/

public section

namespace MeasureTheory

variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The supremum of a countable family of real functions with a common integrable envelope is
integrable. -/
theorem integrable_iSup_of_abs_le {f : ι → Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ) {B : Ω → ℝ}
    (hB : Integrable B μ) (h : ∀ᵐ ω ∂μ, ∀ i, |f i ω| ≤ B ω) :
    Integrable (fun ω => ⨆ i, f i ω) μ := by
  refine hB.norm.mono' (AEMeasurable.iSup hf).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  simp only [Real.norm_eq_abs]
  cases isEmpty_or_nonempty ι
  · simp
  · exact abs_iSup_le fun i => (hω i).trans (le_abs_self _)

omit [Countable ι] in
/-- The supremum of a finite family of integrable real functions is integrable. -/
theorem integrable_iSup_of_finite [Finite ι] {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => ⨆ i, f i ω) μ := by
  have := Fintype.ofFinite ι
  exact integrable_iSup_of_abs_le (fun i ↦ (hf i).aemeasurable)
    (integrable_finsetSum Finset.univ fun i _ ↦ (hf i).abs) (ae_of_all _ fun ω i ↦
      Finset.single_le_sum (f := fun i ↦ |f i ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- The supremum of a countable family of real functions with a common integrable upper bound is
integrable if one of the functions is integrable. -/
theorem integrable_iSup_of_le {f : ι → Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ) {i₀ : ι}
    (h0 : Integrable (f i₀) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (h : ∀ᵐ ω ∂μ, ∀ i, f i ω ≤ B ω) : Integrable (fun ω => ⨆ i, f i ω) μ := by
  have := Nonempty.intro i₀
  refine Integrable.mono' (g := fun ω => |f i₀ ω| + |B ω|) (h0.abs.add hB.abs)
    (AEMeasurable.iSup hf).aestronglyMeasurable ?_
  filter_upwards [h] with ω hω
  have h1 : f i₀ ω ≤ ⨆ i, f i ω := le_ciSup ⟨B ω, Set.forall_mem_range.2 hω⟩ i₀
  have h2 : ⨆ i, f i ω ≤ B ω := ciSup_le hω
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [h1, neg_abs_le (f i₀ ω), abs_nonneg (B ω)]
  · linarith only [h2, le_abs_self (B ω), abs_nonneg (f i₀ ω)]

/-- The supremum of a countable family of sums of functions of the coordinates is measurable. -/
theorem measurable_iSup_sum_pi {κ : Type*} {α : κ → Type*} [∀ i, MeasurableSpace (α i)]
    {f : ι → ∀ i, α i → ℝ} (hf : ∀ t i, Measurable (f t i)) (s : Finset κ) :
    Measurable fun x : ∀ i, α i ↦ ⨆ t, ∑ i ∈ s, f t i (x i) :=
  .iSup fun t ↦ Finset.measurable_fun_sum s fun i _ ↦ (hf t i).comp (measurable_pi_apply i)

section Sum

variable {κ : Type*} {s : Finset κ} {g : ι → κ → Ω → ℝ} {F : κ → Ω → ℝ}

omit [Countable ι] in
/-- Sums of functions with envelopes are bounded by the sum of the envelopes. -/
theorem ae_abs_sum_le_sum (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∀ t, |g t i ω| ≤ F i ω) :
    ∀ᵐ ω ∂μ, ∀ t, |∑ i ∈ s, g t i ω| ≤ ∑ i ∈ s, F i ω := by
  filter_upwards [(Filter.eventually_all_finset s).2 h] with ω hω t
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ hω i hi t)

/-- The supremum of a countable family of finite sums is integrable if each term has an integrable
envelope. -/
theorem integrable_iSup_sum (hg : ∀ t, ∀ i ∈ s, AEMeasurable (g t i) μ)
    (hF : ∀ i ∈ s, Integrable (F i) μ) (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∀ t, |g t i ω| ≤ F i ω) :
    Integrable (fun ω ↦ ⨆ t, ∑ i ∈ s, g t i ω) μ :=
  integrable_iSup_of_abs_le (fun t ↦ Finset.aemeasurable_fun_sum s (hg t))
    (integrable_finsetSum s hF) (ae_abs_sum_le_sum h)

/-- The supremum of the absolute values of a countable family of finite sums is integrable if each
term has an integrable envelope. -/
theorem integrable_iSup_abs_sum (hg : ∀ t, ∀ i ∈ s, AEMeasurable (g t i) μ)
    (hF : ∀ i ∈ s, Integrable (F i) μ) (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, ∀ t, |g t i ω| ≤ F i ω) :
    Integrable (fun ω ↦ ⨆ t, |∑ i ∈ s, g t i ω|) μ :=
  integrable_iSup_of_abs_le
    (fun t ↦ continuous_abs.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum s (hg t)))
    (integrable_finsetSum s hF) (by simpa only [abs_abs] using ae_abs_sum_le_sum h)

end Sum

/-- With an integrable envelope, the mean of the supremum of the absolute values in `ℝ≥0∞` is the
real integral of the supremum. -/
theorem lintegral_iSup_enorm_eq_ofReal_integral {f : ι → Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ)
    {B : Ω → ℝ} (hB : Integrable B μ) (h : ∀ᵐ ω ∂μ, ∀ i, |f i ω| ≤ B ω) :
    ∫⁻ ω, ⨆ i, ‖f i ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ⨆ i, |f i ω| ∂μ) := by
  have hi : Integrable (fun ω ↦ ⨆ i, |f i ω|) μ := integrable_iSup_of_abs_le
    (fun i ↦ continuous_abs.measurable.comp_aemeasurable (hf i)) hB
    (by simpa only [abs_abs] using h)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun ω ↦ Real.iSup_nonneg fun i ↦ abs_nonneg _)]
  refine lintegral_congr_ae (h.mono fun ω hω ↦ ?_)
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.iSup_ofReal_of_bddAbove ⟨_, Set.forall_mem_range.2 hω⟩

end MeasureTheory
