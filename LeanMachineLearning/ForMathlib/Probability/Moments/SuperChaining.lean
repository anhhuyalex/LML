/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SumInvSq
import LeanMachineLearning.ForMathlib.Probability.Moments.GenericChaining
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.RandomField.GaussianField.BorellTIS

/-!
# The expected supremum over a union

The expected supremum of a process over a union `⋃ i, A i` is compared with the expected suprema
over the pieces. If the suprema over the pieces are concentrated about their means at the scale `σ`,
then each piece can be given its own level `a i`, and

`E sup_{⋃ A i} X ≤ sup_i (σ (a i) + E sup_{A i} X) + σ √(π / 2) ∑ i, exp (-(a i)² / 2)`.

Any injective numbering `ℓ` of the pieces gives the levels `a i = 2 √(log (ℓ i + 1))`, for which the
sum is bounded. So a piece with a large expected supremum can have a small number, and pays a small
price. This is the upper bound which matches the super-Sudakov inequality with sorted remainders,
`Metric.HasSeparatedGrowthAt.exists_equiv_fin`.

## Main results

* `ProbabilityTheory.lintegral_iSup_ofReal_div_sub_sqrt_log_le`: the largest excess of numbered
  sub-Gaussian variables over the levels `2 √(log (ℓ i + 1))`.
* `ProbabilityTheory.expectedSup_iUnion_le`: the bound for a union, with any levels.
* `ProbabilityTheory.IsGaussianProcess.expectedSup_iUnion_le_iSup_sqrt_log`: **super-chaining** for
  Gaussian processes.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Proposition 6.18 and Lemma 6.19.
-/

open MeasureTheory Set
open Real (exp log)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω T ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- The Gaussian weights of the levels `2 √(log (ℓ i + 1))` have sum at most `2`. -/
private lemma tsum_exp_sqrt_log_le {ℓ : ι → ℕ} (hℓ : Function.Injective ℓ) :
    ∑' i, ENNReal.ofReal (exp (-((2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal : ℝ≥0) : ℝ)
      ^ 2 / 2)) ≤ 2 := by
  obtain ⟨hs, hs2⟩ := summable_and_tsum_inv_add_one_sq_le_two
  have h (i : ι) : exp (-((2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal : ℝ≥0) : ℝ) ^ 2 / 2) =
      (((ℓ i : ℝ) + 1) ^ 2)⁻¹ := by
    rw [NNReal.coe_mul, Real.coe_sqrt, Real.coe_toNNReal _ (Real.log_natCast_nonneg _)]
    rw [NNReal.coe_ofNat, exp_neg_sq_two_mul_sqrt_log_div_two (Nat.succ_ne_zero _), Nat.cast_succ]
  simp only [h]
  refine (tsum_comp_le_tsum_of_injective hℓ
    fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1) ^ 2)⁻¹).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact (ENNReal.ofReal_le_ofReal hs2).trans_eq (by simp)

private lemma ofReal_sqrt_pi_div_two_mul_two_le : ENNReal.ofReal √(Real.pi / 2) * 2 ≤ 3 := by
  have hπ : √(Real.pi / 2) ≤ 3 / 2 := Real.sqrt_le_iff.2
    ⟨by norm_num, by norm_num; linarith [Real.pi_lt_d2]⟩
  calc _ ≤ ENNReal.ofReal (3 / 2) * ENNReal.ofReal 2 := by
        rw [ENNReal.ofReal_ofNat]
        gcongr
    _ = 3 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- **The excess of numbered sub-Gaussian variables** (van Handel, Lemma 6.19): if the variables
`Y i` have variance proxies `(σ i)²` and different numbers `ℓ i`, then the expected value of
`sup_i (Y i / σ i - 2 √(log (ℓ i + 1)))₊` is at most `3`. No independence is assumed. -/
theorem lintegral_iSup_ofReal_div_sub_sqrt_log_le {Y : ι → Ω → ℝ} {σ : ι → ℝ≥0} {ℓ : ι → ℕ}
    (hℓ : Function.Injective ℓ) (h : ∀ i, HasSubgaussianMGF (Y i) (σ i ^ 2) μ) :
    ∫⁻ ω, ⨆ i, ENNReal.ofReal (Y i ω / σ i - 2 * √(log ((ℓ i + 1 : ℕ) : ℝ))) ∂μ ≤ 3 := by
  have := hℓ.countable
  have key := (lintegral_iSup_ofReal_div_sub_le
    (a := fun i => 2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal) h).trans
      ((mul_le_mul_right (tsum_exp_sqrt_log_le hℓ) _).trans ofReal_sqrt_pi_div_two_mul_two_le)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt,
    Real.coe_toNNReal _ (Real.log_natCast_nonneg _)] using key

/-- **The expected supremum over a union.** Let the maxima of the increments `X t - X t₀` over the
finite subsets of the pieces `A i` be sub-Gaussian about their means with variance proxy `σ²`. Then
for any levels `a i ≥ 0`

`E sup_{⋃ A i} X ≤ sup_i (σ (a i) + E sup_{A i} X) + σ √(π / 2) ∑ i, exp (-(a i)² / 2)`. -/
theorem expectedSup_iUnion_le {A : ι → Set T} {t₀ : T} {σ : ℝ≥0} (a : ι → ℝ≥0)
    (hX : ∀ t, Integrable (X t) μ) (h0 : ∫ ω, X t₀ ω ∂μ = 0)
    (h : ∀ i, ∀ F : Finset T, ∀ hF : F.Nonempty, (F : Set T) ⊆ A i →
      HasSubgaussianMGF (fun ω => F.sup' hF (fun t => X t ω - X t₀ ω) -
        ∫ ω', F.sup' hF (fun t => X t ω' - X t₀ ω') ∂μ) (σ ^ 2) μ) :
    expectedSup X μ (⋃ i, A i) ≤ (⨆ i, (σ * a i + expectedSup X μ (A i))) +
      σ * (ENNReal.ofReal √(Real.pi / 2) * ∑' i, ENNReal.ofReal (exp (-(a i : ℝ) ^ 2 / 2))) := by
  classical
  rw [expectedSup_def]
  refine iSup₂_le fun F hF => iSup_le fun hFA => ?_
  have hlab : ∀ t ∈ F, ∃ i, t ∈ A i := fun t ht => mem_iUnion.1 (hFA ht)
  have : Nonempty ι := (hlab _ hF.choose_spec).nonempty
  choose! i hi using hlab
  set G : F.image i → Finset T := fun k => F.filter fun t => i t = k with hG
  have hGne (k : F.image i) : (G k).Nonempty := by
    obtain ⟨t, ht, htk⟩ := Finset.mem_image.1 k.property
    exact ⟨t, Finset.mem_filter.2 ⟨ht, htk⟩⟩
  have hGA (k : F.image i) : (G k : Set T) ⊆ A k := fun t ht => by
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    exact ht2 ▸ hi t ht1
  set M : F.image i → Ω → ℝ := fun k ω => (G k).sup' (hGne k) fun t => X t ω - X t₀ ω with hM
  set m : F.image i → ℝ := fun k => ∫ ω, M k ω ∂μ with hm
  have hsub (k : F.image i) : HasSubgaussianMGF (fun ω => M k ω - m k) (σ ^ 2) μ :=
    h k (G k) (hGne k) (hGA k)
  have hmle (k : F.image i) : ENNReal.ofReal (m k) ≤ expectedSup X μ (A k) := by
    have h1 : m k = ∫ ω, (G k).sup' (hGne k) (fun t => X t ω) ∂μ :=
      integral_sup'_sub_of_integral_eq_zero (hGne k) (fun t _ => hX t) (hX t₀) h0
    rw [h1]
    exact le_iSup₂_of_le (G k) (hGne k) (le_iSup_of_le (hGA k) le_rfl)
  set B := ⨆ i, (σ * a i + expectedSup X μ (A i)) with hB
  set Z : Ω → ℝ≥0∞ := fun ω => ⨆ k : F.image i, ENNReal.ofReal ((M k ω - m k) / σ - a k) with hZ
  have hZm : AEMeasurable Z μ := AEMeasurable.iSup fun k =>
    (((hsub k).aemeasurable.div_const _).sub_const _).ennreal_ofReal
  have hle : ∀ᵐ ω ∂μ, (⨆ t ∈ F, ENNReal.ofReal (X t ω - X t₀ ω)) ≤ B + σ * Z ω := by
    filter_upwards [ae_forall_ofReal_le_mul_add (σ := fun _ => σ)
      (a := fun k : F.image i => a k) hsub]
      with ω hω
    refine iSup₂_le fun t ht => ?_
    let k : F.image i := ⟨i t, Finset.mem_image_of_mem i ht⟩
    have h1 : X t ω - X t₀ ω ≤ m k + (M k ω - m k) := by
      rw [add_sub_cancel]
      exact Finset.le_sup' (fun t => X t ω - X t₀ ω)
        (show t ∈ G k from Finset.mem_filter.2 ⟨ht, rfl⟩)
    calc _ ≤ ENNReal.ofReal (m k) + ENNReal.ofReal (M k ω - m k) :=
          (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
      _ ≤ expectedSup X μ (A k) + (σ * a k + σ * Z ω) := add_le_add (hmle k) (hω k)
      _ = σ * a k + expectedSup X μ (A k) + σ * Z ω := by ring
      _ ≤ _ := add_le_add (le_iSup (fun i => σ * a i + expectedSup X μ (A i)) (k : ι)) le_rfl
  refine (ofReal_integral_sup'_le_lintegral_iSup_sub hF (fun t _ => (hX t).sub (hX t₀)) h0).trans
    ((lintegral_mono_ae hle).trans ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul'' _ hZm]
  have hμ : μ univ ≤ 1 := (hsub ⟨_, Finset.mem_image_of_mem i hF.choose_spec⟩).measure_univ_le_one
  refine add_le_add (mul_le_of_le_one_right' hμ) (mul_le_mul_right ?_ _)
  exact (lintegral_iSup_ofReal_div_sub_le hsub).trans (mul_le_mul_right
    (tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun i => ENNReal.ofReal (exp (-(a i : ℝ) ^ 2 / 2))) _)

/-- **Super-chaining** (van Handel, Proposition 6.18). Let `X` be a centred Gaussian process whose
increments `X t - X t₀` have variance at most `σ²` on the union of the sets `A i`, and let `ℓ` be
any injective numbering of these sets. Then

`E sup_{⋃ A i} X ≤ sup_i (3 σ (1 + √(log (ℓ i + 1))) + E sup_{A i} X)`. -/
theorem IsGaussianProcess.expectedSup_iUnion_le_iSup_sqrt_log (hX : IsGaussianProcess X μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) {A : ι → Set T} {t₀ : T} {σ : ℝ≥0}
    (hσ : ∀ i, ∀ t ∈ A i, Var[fun ω => X t ω - X t₀ ω; μ] ≤ σ ^ 2) {ℓ : ι → ℕ}
    (hℓ : Function.Injective ℓ) :
    expectedSup X μ (⋃ i, A i) ≤ ⨆ i, (ENNReal.ofReal
      (3 * σ * (1 + √(log ((ℓ i + 1 : ℕ) : ℝ)))) + expectedSup X μ (A i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : ∀ F : Finset T, F.Nonempty → ¬ (F : Set T) ⊆ ∅ := fun F hF hF0 =>
      hF.ne_empty (Finset.coe_eq_empty.1 (subset_empty_iff.1 hF0))
    simp +contextual [expectedSup_def, h1]
  refine (expectedSup_iUnion_le (σ := σ)
    (fun i => 2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal)
    (fun t => (hX.hasGaussianLaw_eval t).integrable) (h0 t₀) fun i F hF hFA => ?_).trans ?_
  · refine ((hX.sub_comp id fun _ => t₀).hasSubgaussianMGF_sup'_sub_integral hF).mono ?_
    rw [Real.toNNReal_le_iff_le_coe]
    exact Finset.sup'_le _ _ fun t ht => by simpa using hσ i t (hFA ht)
  · rw [ENNReal.iSup_add]
    refine iSup_mono fun i => ?_
    have h2 : (σ : ℝ≥0∞) * (ENNReal.ofReal √(Real.pi / 2) * ∑' i, ENNReal.ofReal (exp
        (-((2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal : ℝ≥0) : ℝ) ^ 2 / 2))) ≤ σ * 3 :=
      mul_le_mul_right ((mul_le_mul_right (tsum_exp_sqrt_log_le hℓ) _).trans
        ofReal_sqrt_pi_div_two_mul_two_le) _
    refine (add_le_add le_rfl h2).trans ?_
    rw [add_right_comm]
    refine add_le_add ?_ le_rfl
    have h3 : (σ : ℝ≥0∞) * (2 * NNReal.sqrt (log ((ℓ i + 1 : ℕ) : ℝ)).toNNReal : ℝ≥0) + σ * 3 =
        ENNReal.ofReal (2 * σ * √(log ((ℓ i + 1 : ℕ) : ℝ)) + 3 * σ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_comm (3 : ℝ), mul_comm (2 : ℝ)]
      rw [mul_assoc, ENNReal.ofReal_mul σ.coe_nonneg, ENNReal.ofReal_mul σ.coe_nonneg]
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal (p := 2 * _)]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_sqrt,
        Real.coe_toNNReal _ (Real.log_natCast_nonneg _)]
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg σ.coe_nonneg (Real.sqrt_nonneg (log ((ℓ i + 1 : ℕ) : ℝ)))]

end ProbabilityTheory

end
