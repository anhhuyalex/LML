/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.DudleyEntropyIntegral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The expected supremum of a process

The expected supremum of a real process `X` over a set `A` of indices is defined as the supremum of
the expected maxima over the finite nonempty subsets of `A`. This needs no assumption on the paths,
no measurability of the supremum and no countable subset of the indices, and it is `∞` when the
expected maxima are unbounded.

For a centred process with integrable increments it is bounded by the integrals of
`sup_t (X t - X t₀)`, in which form chaining bounds are proved.

## Main definitions

* `ProbabilityTheory.expectedSup X μ A`: the expected supremum of the process `X` over `A`.

## Main results

* `ProbabilityTheory.expectedSup_mono`: it is monotone in `A`.
* `ProbabilityTheory.expectedSup_image`: the expected supremum over an image.
* `ProbabilityTheory.expectedSup_const_mul`: a constant factor comes out.
* `ProbabilityTheory.expectedSup_convexHull`: the convex hull has the same expected supremum.
* `ProbabilityTheory.integral_sup'_sub_of_integral_eq_zero`: subtracting a centred variable does
  not change an expected maximum.
* `ProbabilityTheory.ofReal_integral_sup'_le_lintegral_iSup_sub`: the expected maximum of a
  centred process is at most the integral of the maximal increment from a point.
* `ProbabilityTheory.expectedSup_le_lintegral_sqrt_log_externalCoveringNumber`: Dudley's
  inequality for the expected supremum.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Chapters 5 and 6.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- **The expected supremum** of a real process over a set `A` of indices: the supremum of the
expected maxima over the finite nonempty subsets of `A`. No measurability or separability of the
process is needed. -/
noncomputable def expectedSup (X : T → Ω → ℝ) (μ : Measure Ω) (A : Set T) : ℝ≥0∞ :=
  ⨆ (F : Finset T) (hF : F.Nonempty) (_ : (F : Set T) ⊆ A),
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ)

theorem expectedSup_def (X : T → Ω → ℝ) (μ : Measure Ω) (A : Set T) : expectedSup X μ A =
    ⨆ (F : Finset T) (hF : F.Nonempty) (_ : (F : Set T) ⊆ A),
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) := rfl

theorem expectedSup_mono : Monotone (expectedSup X μ) := fun _ _ hAB =>
  iSup₂_mono fun _ _ => iSup_mono' fun h => ⟨h.trans hAB, le_rfl⟩

/-- The expected supremum over the image of a map of index sets. -/
theorem expectedSup_image {T' : Type*} (f : T' → T) (A : Set T') :
    expectedSup X μ (f '' A) = expectedSup (fun t => X (f t)) μ A := by
  classical
  refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hFA => ?_)
    (iSup₂_le fun F hF => iSup_le fun hFA => ?_)
  · obtain ⟨G, hGA, rfl⟩ := Finset.subset_set_image_iff.1 hFA
    have hG : G.Nonempty := Finset.image_nonempty.1 hF
    refine le_iSup₂_of_le G hG (le_iSup_of_le hGA (le_of_eq ?_))
    simp only [Finset.sup'_image, Function.comp_def]
  · refine le_iSup₂_of_le (F.image f) (hF.image f) (le_iSup_of_le ?_ (le_of_eq ?_))
    · rw [Finset.coe_image]
      exact image_mono hFA
    · simp only [Finset.sup'_image, Function.comp_def]

/-- A nonnegative constant factor comes out of the expected supremum. -/
theorem expectedSup_const_mul {c : ℝ} (hc : 0 ≤ c) (A : Set T) :
    expectedSup (fun t ω => c * X t ω) μ A = ENNReal.ofReal c * expectedSup X μ A := by
  simp only [expectedSup_def, ENNReal.mul_iSup, ← ENNReal.ofReal_mul hc, ← integral_const_mul,
    Finset.mul₀_sup' hc]

/-- **The convex hull has the same expected supremum**, for a process whose paths are convex on the
hull and whose variables are integrable. -/
theorem expectedSup_convexHull [AddCommGroup T] [Module ℝ T] {A : Set T}
    (hX : ∀ t ∈ convexHull ℝ A, Integrable (X t) μ)
    (hconv : ∀ᵐ ω ∂μ, ConvexOn ℝ (convexHull ℝ A) fun t => X t ω) :
    expectedSup X μ (convexHull ℝ A) = expectedSup X μ A := by
  classical
  refine le_antisymm (iSup₂_le fun F hF => iSup_le fun hFA => ?_)
    (expectedSup_mono (subset_convexHull ℝ A))
  have hG (t : T) (ht : t ∈ F) : ∃ G : Finset T, (G : Set T) ⊆ A ∧
      t ∈ convexHull ℝ (G : Set T) := by
    have := hFA ht
    rw [convexHull_eq_union_convexHull_finite_subsets] at this
    simpa using this
  choose! G hGA hG using hG
  have hUA : ((F.biUnion G : Finset T) : Set T) ⊆ A := by
    simpa using hGA
  have hmem {t : T} (ht : t ∈ F) : t ∈ convexHull ℝ ((F.biUnion G : Finset T) : Set T) :=
    convexHull_mono (by exact_mod_cast Finset.subset_biUnion_of_mem G ht) (hG t ht)
  have hne : (F.biUnion G).Nonempty := by
    obtain ⟨t, ht⟩ := hF
    exact_mod_cast convexHull_nonempty_iff.1 ⟨t, hmem ht⟩
  refine le_iSup₂_of_le _ hne (le_iSup_of_le hUA (ENNReal.ofReal_le_ofReal ?_))
  refine integral_mono_ae (integrable_finset_sup' hF fun t ht => hX t (hFA ht))
    (integrable_finset_sup' hne fun t ht => hX t (subset_convexHull ℝ A (hUA ht))) ?_
  filter_upwards [hconv] with ω hω
  exact Finset.sup'_le _ _ fun t ht =>
    hω.le_sup_of_mem_convexHull (hUA.trans (subset_convexHull ℝ A)) (hmem ht)

/-- Subtracting a centred variable does not change the expectation of a finite maximum. -/
theorem integral_sup'_sub_of_integral_eq_zero {F : Finset T} (hF : F.Nonempty)
    (hX : ∀ t ∈ F, Integrable (X t) μ) {Y : Ω → ℝ} (hY : Integrable Y μ) (h0 : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, F.sup' hF (fun t => X t ω - Y ω) ∂μ = ∫ ω, F.sup' hF (fun t => X t ω) ∂μ := by
  have h (ω : Ω) : F.sup' hF (fun t => X t ω - Y ω) = F.sup' hF (fun t => X t ω) - Y ω := by
    simp only [sub_eq_add_neg]
    rw [Finset.sup'_add]
  simp only [h]
  rw [integral_sub (integrable_finset_sup' hF hX) hY, h0, sub_zero]

/-- The expected maximum of a centred process with integrable increments is at most the integral of
the largest increment from any fixed point. The variables themselves need not be integrable: the
integral of a function that is not integrable is `0`. -/
theorem ofReal_integral_sup'_le_lintegral_iSup_sub {F : Finset T} (hF : F.Nonempty) {t₀ : T}
    (h : ∀ t ∈ F, Integrable (fun ω => X t ω - X t₀ ω) μ) (h0 : ∫ ω, X t₀ ω ∂μ = 0) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) ≤
      ∫⁻ ω, ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ := by
  have hsub (ω : Ω) : F.sup' hF (fun t => X t ω) =
      F.sup' hF (fun t => X t ω - X t₀ ω) + X t₀ ω := by
    rw [Finset.sup'_add]
    simp
  have hint : Integrable (fun ω => F.sup' hF fun t => X t ω - X t₀ ω) μ :=
    integrable_finset_sup' hF h
  have hle : ∫ ω, F.sup' hF (fun t => X t ω) ∂μ ≤
      max (∫ ω, F.sup' hF (fun t => X t ω - X t₀ ω) ∂μ) 0 := by
    simp only [hsub]
    by_cases hi : Integrable (X t₀) μ
    · rw [integral_add hint hi, h0, add_zero]
      exact le_max_left _ _
    · have hundef : ¬ Integrable (fun ω => F.sup' hF (fun t => X t ω - X t₀ ω) + X t₀ ω) μ :=
        fun h1 => hi ((integrable_add_iff_integrable_right hint).1 h1)
      rw [integral_undef hundef]
      exact le_max_right _ _
  calc _ ≤ ENNReal.ofReal (max (∫ ω, F.sup' hF (fun t => X t ω - X t₀ ω) ∂μ) 0) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X t₀ ω) ∂μ) := by simp
    _ ≤ ∫⁻ ω, ENNReal.ofReal (F.sup' hF fun t => X t ω - X t₀ ω) ∂μ :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ _ := by
        refine lintegral_mono fun ω => ?_
        obtain ⟨t, ht, htmax⟩ := F.exists_mem_eq_sup' hF fun t => X t ω - X t₀ ω
        rw [htmax]
        exact le_iSup₂ (f := fun t (_ : t ∈ F) => ENNReal.ofReal (X t ω - X t₀ ω)) t ht

/-- **Dudley's inequality** (van Handel, Corollary 5.25) for the expected supremum of a centred
process whose increments are sub-Gaussian for the distance of the index space. -/
theorem expectedSup_le_lintegral_sqrt_log_externalCoveringNumber [PseudoMetricSpace T]
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ 100 * ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (Metric.externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^
        (2⁻¹ : ℝ) := by
  refine iSup₂_le fun F hF => iSup_le fun hFA => ?_
  obtain ⟨t₀, ht₀⟩ := id hF
  refine (ofReal_integral_sup'_le_lintegral_iSup_sub hF
    (fun t _ => (h t t₀).integrable) (h0 t₀)).trans ?_
  refine (lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber F.countable_toSet
    (Finset.mem_coe.2 ht₀) h).trans ?_
  gcongr
  exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono
    (Metric.externalCoveringNumber_mono_set hFA)))

end ProbabilityTheory

end
