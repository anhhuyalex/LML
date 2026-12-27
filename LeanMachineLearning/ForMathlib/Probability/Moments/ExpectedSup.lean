/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralCountableSup
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum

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
* `ProbabilityTheory.expectedSup_ne_top_of_finite`: it is finite if `A` is finite.
* `ProbabilityTheory.expectedSup_image`: the expected supremum over an image.
* `ProbabilityTheory.expectedSup_congr`: almost surely equal processes.
* `ProbabilityTheory.expectedSup_comp_measurePreserving`: it depends only on the law.
* `ProbabilityTheory.expectedSup_const_mul`: a constant factor comes out.
* `ProbabilityTheory.expectedSup_convexHull`: the convex hull has the same expected supremum.
* `ProbabilityTheory.integral_sup'_sub_of_integral_eq_zero`: subtracting a centred variable does
  not change an expected maximum.
* `ProbabilityTheory.ofReal_integral_sup'_le_lintegral_iSup_sub`: the expected maximum of a
  centred process is at most the integral of the maximal increment from a point.
* `ProbabilityTheory.lintegral_iSup_ofReal_sub_eq_expectedSup`: over a countable set, the integral
  of the largest increment from a point of the set is an expected supremum.
* `ProbabilityTheory.expectedSup_le_sqrt_log_of_encard_le`: the maximal inequality for sub-Gaussian
  variables.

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

/-- The expected maximum over a finite subset is at most the expected supremum. -/
theorem ofReal_integral_sup'_le_expectedSup {F : Finset T} (hF : F.Nonempty) {A : Set T}
    (hFA : (F : Set T) ⊆ A) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) ≤ expectedSup X μ A :=
  le_iSup₂_of_le F hF (le_iSup_of_le hFA le_rfl)

theorem expectedSup_mono : Monotone (expectedSup X μ) := fun _ _ hAB =>
  iSup₂_mono fun _ _ => iSup_mono' fun h => ⟨h.trans hAB, le_rfl⟩

/-- The expected supremum over the empty set is `0`. -/
@[simp]
theorem expectedSup_empty : expectedSup X μ ∅ = 0 :=
  nonpos_iff_eq_zero.1 <| iSup₂_le fun _ hF => iSup_le fun hFA =>
    absurd (Finset.coe_eq_empty.1 (subset_empty_iff.1 hFA)) hF.ne_empty

/-- The expected supremum over a finite set is finite. -/
theorem expectedSup_ne_top_of_finite {A : Set T} (hA : A.Finite) : expectedSup X μ A ≠ ∞ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun F _ => ?_ :
    ∑ F ∈ hA.toFinset.powerset, (if hF : F.Nonempty then
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) else 0) ≠ ∞)
    (iSup₂_le fun F hF => iSup_le fun hFA => ?_)
  · split_ifs
    exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_powerset.2 fun t ht => hA.mem_toFinset.2 (hFA ht)))
    rw [dite_eq_left hF]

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

/-- Processes with almost surely equal values have the same expected supremum. -/
theorem expectedSup_congr {Y : T → Ω → ℝ} {A : Set T} (h : ∀ t ∈ A, X t =ᵐ[μ] Y t) :
    expectedSup X μ A = expectedSup Y μ A := by
  refine iSup_congr fun F => iSup_congr fun hF => iSup_congr fun hFA => congrArg ENNReal.ofReal
    (integral_congr_ae ?_)
  filter_upwards [(Finset.eventually_all F).2 fun t ht => h t (hFA ht)] with ω hω
  exact Finset.sup'_congr hF rfl hω

/-- A measure-preserving map does not change the expected supremum. -/
theorem expectedSup_comp_measurePreserving {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ν : Measure Ω'} {φ : Ω' → Ω} (hφ : MeasurePreserving φ ν μ) {A : Set T}
    (hX : ∀ t ∈ A, AEStronglyMeasurable (X t) μ) :
    expectedSup (fun t ω => X t (φ ω)) ν A = expectedSup X μ A := by
  refine iSup_congr fun F => iSup_congr fun hF => iSup_congr fun hFA => congrArg ENNReal.ofReal ?_
  have h : AEStronglyMeasurable (F.sup' hF X) μ :=
    F.sup'_induction hF X (p := (AEStronglyMeasurable · μ)) (fun _ h _ h' => h.sup h')
      fun t ht => hX t (hFA ht)
  have h' : F.sup' hF X = fun ω => F.sup' hF fun t => X t ω :=
    funext fun ω => Finset.sup'_apply hF X ω
  rw [h'] at h
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ h)]

/-- The expected supremum is at most the mean of the largest absolute value. -/
theorem expectedSup_le_ofReal_integral_iSup_abs {A : Set T}
    (hb : ∀ ω, BddAbove (range fun t : A => |X t ω|))
    (hint : Integrable (fun ω => ⨆ t : A, |X t ω|) μ) :
    expectedSup X μ A ≤ ENNReal.ofReal (∫ ω, ⨆ t : A, |X t ω| ∂μ) := by
  refine iSup₂_le fun F hF => iSup_le fun hFA => ENNReal.ofReal_le_ofReal ?_
  by_cases h : Integrable (fun ω => F.sup' hF fun t => X t ω) μ
  · exact integral_mono h hint fun ω => Finset.sup'_le hF _ fun t ht =>
      (le_abs_self _).trans (le_ciSup (hb ω) ⟨t, hFA ht⟩)
  · rw [integral_undef h]
    exact integral_nonneg fun ω => Real.iSup_nonneg fun t => abs_nonneg _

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

/-- The expected maximum of a centred process with integrable increments is at most the expected
maximum of the increments from any fixed point. The variables themselves need not be integrable: the
integral of a function that is not integrable is `0`. -/
theorem ofReal_integral_sup'_le_ofReal_integral_sup'_sub {F : Finset T} (hF : F.Nonempty) {t₀ : T}
    (h : ∀ t ∈ F, Integrable (fun ω => X t ω - X t₀ ω) μ) (h0 : ∫ ω, X t₀ ω ∂μ = 0) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) ≤
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X t₀ ω) ∂μ) := by
  have hsub (ω : Ω) : F.sup' hF (fun t => X t ω) =
      F.sup' hF (fun t => X t ω - X t₀ ω) + X t₀ ω := by
    rw [Finset.sup'_add]
    simp
  have hint : Integrable (fun ω => F.sup' hF fun t => X t ω - X t₀ ω) μ :=
    integrable_finset_sup' hF h
  simp only [hsub]
  by_cases hi : Integrable (X t₀) μ
  · rw [integral_add hint hi, h0, add_zero]
  · have hundef : ¬ Integrable (fun ω => F.sup' hF (fun t => X t ω - X t₀ ω) + X t₀ ω) μ :=
      fun h1 => hi ((integrable_add_iff_integrable_right hint).1 h1)
    rw [integral_undef hundef, ENNReal.ofReal_zero]
    exact zero_le

/-- An expected maximum of increments is at most the integral of the largest positive part. -/
private lemma ofReal_integral_sup'_sub_le_lintegral_iSup {F : Finset T} (hF : F.Nonempty)
    {t₀ : T} :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X t₀ ω) ∂μ) ≤
      ∫⁻ ω, ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ := by
  refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono fun ω => ?_)
  obtain ⟨t, ht, htmax⟩ := F.exists_mem_eq_sup' hF fun t => X t ω - X t₀ ω
  rw [htmax]
  exact le_iSup₂ (f := fun t (_ : t ∈ F) => ENNReal.ofReal (X t ω - X t₀ ω)) t ht

/-- The expected maximum of a centred process with integrable increments is at most the integral of
the largest increment from any fixed point. -/
theorem ofReal_integral_sup'_le_lintegral_iSup_sub {F : Finset T} (hF : F.Nonempty) {t₀ : T}
    (h : ∀ t ∈ F, Integrable (fun ω => X t ω - X t₀ ω) μ) (h0 : ∫ ω, X t₀ ω ∂μ = 0) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂μ) ≤
      ∫⁻ ω, ⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ :=
  (ofReal_integral_sup'_le_ofReal_integral_sup'_sub hF h h0).trans
    (ofReal_integral_sup'_sub_le_lintegral_iSup hF)

/-- Subtracting a centred variable from the process does not make the expected supremum smaller.
Only the increments need to be integrable. -/
theorem expectedSup_le_expectedSup_sub {A : Set T} {t₀ : T}
    (h : ∀ t ∈ A, Integrable (fun ω => X t ω - X t₀ ω) μ) (h0 : ∫ ω, X t₀ ω ∂μ = 0) :
    expectedSup X μ A ≤ expectedSup (fun t ω => X t ω - X t₀ ω) μ A :=
  iSup₂_mono fun _ hF => iSup_mono fun hFA =>
    ofReal_integral_sup'_le_ofReal_integral_sup'_sub hF (fun t ht => h t (hFA ht)) h0

/-- **The expected supremum over a countable set** of the increments from a point of the set is the
integral of the largest increment. -/
theorem lintegral_iSup_ofReal_sub_eq_expectedSup {A : Set T} (hA : A.Countable) {t₀ : T}
    (ht₀ : t₀ ∈ A) (h : ∀ t ∈ A, Integrable (fun ω => X t ω - X t₀ ω) μ) :
    ∫⁻ ω, ⨆ t ∈ A, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ =
      expectedSup (fun t ω => X t ω - X t₀ ω) μ A := by
  classical
  refine le_antisymm (lintegral_biSup_le_of_forall_finset hA
    (fun t ht => (h t ht).aemeasurable.ennreal_ofReal) fun F hFA => ?_)
    (iSup₂_le fun F hF => iSup_le fun hFA => ?_)
  · have hG : (insert t₀ F).Nonempty := Finset.insert_nonempty _ _
    have hGA : ((insert t₀ F : Finset T) : Set T) ⊆ A := by
      rw [Finset.coe_insert]
      exact insert_subset ht₀ hFA
    refine le_trans ?_ (ofReal_integral_sup'_le_expectedSup hG hGA)
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finset_sup' hG fun t ht => h t (hGA ht))]
    · refine lintegral_mono fun ω => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
      exact Finset.le_sup' (fun t => X t ω - X t₀ ω) (Finset.mem_insert_of_mem ht)
    · refine ae_of_all _ fun ω => ?_
      exact (sub_self _).ge.trans
        (Finset.le_sup' (fun t => X t ω - X t₀ ω) (Finset.mem_insert_self t₀ F))
  · refine (ofReal_integral_sup'_sub_le_lintegral_iSup hF).trans (lintegral_mono fun ω => ?_)
    exact biSup_mono fun t ht => hFA ht

/-- **The maximal inequality for the expected supremum** (van Handel, Lemma 5.1, for sub-Gaussian
variables): if `X t` is sub-Gaussian with variance proxy `σ2` for `t ∈ A`, and `A` has at most `n`
elements, then `𝔼 sup_{t ∈ A} X t ≤ √(2 σ2 log n)`. No independence is assumed. Here `n` may be `∞`,
and then the bound is `0` if `σ2 = 0`. -/
theorem expectedSup_le_sqrt_log_of_encard_le [IsZeroOrProbabilityMeasure μ] {A : Set T}
    {σ2 : ℝ≥0} (h : ∀ t ∈ A, HasSubgaussianMGF (X t) σ2 μ) {n : ℕ∞} (hn : A.encard ≤ n) :
    expectedSup X μ A ≤ (2 * σ2 * (ENNReal.log (n : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) := by
  refine iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ?_
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hlog : ENNReal.ofReal (Real.log F.card) ≤ (ENNReal.log (n : ℝ≥0∞)).toENNReal := by
    have h1 : ENNReal.log (ENNReal.ofReal F.card) = (Real.log F.card : EReal) :=
      ENNReal.log_ofReal_of_pos (by linarith)
    rw [← EReal.real_coe_toENNReal, ← h1, ENNReal.ofReal_natCast]
    refine EReal.toENNReal_le_toENNReal (ENNReal.log_le_log ?_)
    have h2 : (F.card : ℕ∞) ≤ n :=
      (Set.encard_coe_eq_coe_finsetCard F).ge.trans ((encard_le_encard hFA).trans hn)
    exact_mod_cast ENat.toENNReal_mono h2
  calc ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω) ∂μ)
      ≤ ENNReal.ofReal (√(2 * σ2 * Real.log F.card)) :=
        ENNReal.ofReal_le_ofReal
          (TauCeti.integral_sup'_le_of_hasSubgaussianMGF hF fun t ht ↦ h t (hFA ht))
    _ = (2 * σ2 * ENNReal.ofReal (Real.log F.card)) ^ (2⁻¹ : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, ← ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (by positivity) (Real.log_nonneg hF1)) (by norm_num)]
        congr 1
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
        simp
    _ ≤ _ := by gcongr

end ProbabilityTheory

end
