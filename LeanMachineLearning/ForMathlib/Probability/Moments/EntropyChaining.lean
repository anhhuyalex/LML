/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import LeanMachineLearning.ForMathlib.Probability.Moments.CumulantMaximum
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Chaining with a maximal inequality for the increments

Let `X t`, `t : T`, be a centred process over a pseudometric space, and let the expected maximum of
`m` increments `X t - X (π t)` of length at most `r` be at most `r Φ(m)`. Then
`𝔼 sup_{t ∈ A} X t ≤ 6 ∫₀^∞ Φ(N(ε)) dε`, where `N(ε)` is the external covering number of `A`.
Nothing else is assumed on the tails of the increments.

The proof links a point of the net of radius `ε` to one point of the net of radius `2 ε`, at
distance at most `3 ε`. So there are only `N(ε)` links at this level, and not `N(ε) N(2 ε)`.

Two cases are stated. For sub-Gaussian increments `Φ(m) = √(2 log m)`, which gives Dudley's
inequality with the constant `9`. If the cumulant generating functions of the increments are at most
`ψ (l · dist s t)`, then `Φ(m)` is the infimum of `(log m + ψ l) / l` over `l > 0`, which is the
inverse function of the Legendre dual of `ψ` at `log m`.

## Main results

* `ProbabilityTheory.expectedSup_le_lintegral_externalCoveringNumber`: the general bound.
* `ProbabilityTheory.exists_finset_cover_expectedSup_le`: chaining down to a positive scale.
* `ProbabilityTheory.expectedSup_le_lintegral_sqrt_log_externalCoveringNumber`,
  `ProbabilityTheory.lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber`: Dudley's inequality.
* `ProbabilityTheory.expectedSup_le_lintegral_iInf_log_externalCoveringNumber`: increments with a
  given bound on the cumulant generating function.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Corollary 5.25 and Problem 5.10.
* R. M. Dudley, *The sizes of compact subsets of Hilbert space and continuity of Gaussian
  processes*, J. Functional Analysis 1 (1967).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- **One link of a chain**: if the map `π` sends the finite set `F` into the finite set `P`, then
the expected supremum over `F` is at most the one over `P` plus the expected maximum of the
increments `X t - X (π t)`. -/
theorem expectedSup_le_expectedSup_add_of_mapsTo {F P : Finset T} {π : T → T}
    (hF : F.Nonempty) (hX : ∀ t, Integrable (X t) μ) (hπ : ∀ t ∈ F, π t ∈ P) :
    expectedSup X μ F ≤ expectedSup X μ P +
      ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X (π t) ω) ∂μ) := by
  refine iSup₂_le fun G hG ↦ iSup_le fun hGF ↦ ?_
  have hP : P.Nonempty := hF.imp' π hπ
  have hle (ω : Ω) : G.sup' hG (fun t ↦ X t ω) ≤
      P.sup' hP (fun t ↦ X t ω) + F.sup' hF (fun t ↦ X t ω - X (π t) ω) :=
    Finset.sup'_le _ _ fun t ht ↦ by
      have h1 := P.le_sup' (fun t ↦ X t ω) (hπ t (hGF ht))
      have h2 := F.le_sup' (fun t ↦ X t ω - X (π t) ω) (hGF ht)
      linarith
  have hiP := integrable_finset_sup' hP fun t _ ↦ hX t
  have hiF := integrable_finset_sup' hF fun t _ ↦ (hX t).sub (hX (π t))
  refine (ENNReal.ofReal_le_ofReal ((integral_mono (integrable_finset_sup' hG fun t _ ↦ hX t)
    (hiP.add hiF) hle).trans_eq (integral_add hiP hiF))).trans (ENNReal.ofReal_add_le.trans ?_)
  exact add_le_add_left (ofReal_integral_sup'_le_expectedSup hP subset_rfl) _

variable [PseudoMetricSpace T] {Φ : ℕ∞ → ℝ≥0∞} {F : Finset T}

/-- A smallest net of a finite set, without points that are far from the set. -/
private lemma exists_net (F : Finset T) (ε : ℝ≥0) :
    ∃ P : Finset T, (P.card : ℕ∞) ≤ externalCoveringNumber ε (F : Set T) ∧
      (∀ t ∈ F, ∃ p ∈ P, nnDist t p ≤ ε) ∧ ∀ p ∈ P, ∃ t ∈ F, nnDist t p ≤ ε := by
  have htop : externalCoveringNumber ε (F : Set T) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (externalCoveringNumber_le_encard_self (F : Set T))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨C, hCm, hC⟩ := exists_finset_cover_of_externalCoveringNumber_le hm.ge
  refine ⟨C.filter fun c ↦ ∃ t ∈ F, nnDist t c ≤ ε, ?_, fun t ht ↦ ?_, fun p hp ↦
    (Finset.mem_filter.1 hp).2⟩
  · rw [← hm]
    exact_mod_cast (Finset.card_filter_le _ _).trans hCm
  · obtain ⟨c, hc, htc⟩ := hC t ht
    exact ⟨c, Finset.mem_filter.2 ⟨hc, t, ht, htc⟩, htc⟩

/-- The value at the right end point bounds the integral of a decreasing function of the covering
number over `(ε / 2, ε]` from below. -/
private lemma mul_le_setLIntegral_Ioc (hΦ : Monotone Φ) (A : Set T) (ε : ℝ≥0) :
    3 * ε * Φ (externalCoveringNumber ε A) ≤
      6 * ∫⁻ x in Ioc (ε / 2 : ℝ) ε, Φ (externalCoveringNumber x.toNNReal A) := by
  have hvol : volume (Ioc (ε / 2 : ℝ) ε) = ε / 2 := by
    rw [Real.volume_Ioc, sub_half, ENNReal.ofReal_div_of_pos two_pos]
    simp
  have h : (ε / 2 : ℝ≥0∞) * Φ (externalCoveringNumber ε A) ≤
      ∫⁻ x in Ioc (ε / 2 : ℝ) ε, Φ (externalCoveringNumber x.toNNReal A) := by
    have hanti : Antitone fun x : ℝ ↦ Φ (externalCoveringNumber x.toNNReal A) :=
      fun x y hxy ↦ hΦ (externalCoveringNumber_anti (Real.toNNReal_mono hxy))
    simpa only [hvol, Real.toNNReal_coe] using
      (hanti.antitoneOn (Ioc (ε / 2 : ℝ) ε)).measure_Ioc_mul_le_setLIntegral volume
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h 6)
  rw [← mul_assoc, show (6 : ℝ≥0∞) = 3 * 2 by norm_num, mul_assoc 3 2,
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The chain from a net of radius `ε` up to a net of one point. -/
private lemma expectedSup_net_le (hΦ : Monotone Φ) (hX : ∀ t, Integrable (X t) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hmax : ∀ r : ℝ≥0, 0 < r → ∀ (F : Finset T) (hF : F.Nonempty) (π : T → T),
      (∀ t ∈ F, nnDist t (π t) ≤ r) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X (π t) ω) ∂μ) ≤ r * Φ F.card)
    {t₀ : T} (K : ℕ) : ∀ (ε : ℝ≥0) (P : Finset T), 0 < ε →
      (P.card : ℕ∞) ≤ externalCoveringNumber ε (F : Set T) →
      (∀ p ∈ P, ∃ t ∈ F, nnDist t p ≤ ε) → (∀ t ∈ F, nnDist t t₀ ≤ ε * 2 ^ K) →
      expectedSup X μ P ≤
        6 * ∫⁻ x in Ioi (ε / 2 : ℝ), Φ (externalCoveringNumber x.toNNReal (F : Set T)) := by
  induction K with
  | zero =>
    intro ε P _ hP _ hR
    have hcov : IsCover ε (F : Set T) {t₀} := fun t ht ↦ ⟨t₀, rfl, by
      change edist t t₀ ≤ ε
      rw [eDist_nnDist, ENNReal.coe_le_coe]
      exact (hR t ht).trans_eq (by rw [pow_zero, mul_one])⟩
    have h1 : externalCoveringNumber ε (F : Set T) ≤ 1 :=
      hcov.externalCoveringNumber_le_encard.trans_eq (encard_singleton t₀)
    refine iSup₂_le fun G hG ↦ iSup_le fun hGP ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c, G = {c} := Finset.card_eq_one.1 (le_antisymm
      ((Finset.card_le_card (by exact_mod_cast hGP)).trans (by exact_mod_cast hP.trans h1))
      hG.card_pos)
    simp [h0]
  | succ K ih =>
    intro ε P hε hP hPF hR
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · refine iSup₂_le fun G hG ↦ iSup_le fun hGP ↦ ?_
      exact absurd (hGP hG.choose_spec) (by simp)
    obtain ⟨Q, hQ, hFQ, hQF⟩ := exists_net F (2 * ε)
    have hlink (p : T) (hp : p ∈ P) : ∃ q ∈ Q, nnDist p q ≤ 3 * ε := by
      obtain ⟨t, ht, htp⟩ := hPF p hp
      obtain ⟨q, hq, htq⟩ := hFQ t ht
      exact ⟨q, hq, (nnDist_triangle_left p q t).trans
        ((add_le_add htp htq).trans_eq (by ring))⟩
    choose! π hπQ hπ using hlink
    have hup := ih (2 * ε) Q (by positivity) hQ hQF fun t ht ↦
      (hR t ht).trans_eq (by ring)
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hup
    have hsplit : Ioi (ε / 2 : ℝ) = Ioc (ε / 2 : ℝ) ε ∪ Ioi (ε : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi (half_le_self ε.coe_nonneg)).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), mul_add, add_comm]
    refine (expectedSup_le_expectedSup_add_of_mapsTo hPne hX hπQ).trans (add_le_add hup ?_)
    refine ((hmax (3 * ε) (by positivity) P hPne π hπ).trans ?_).trans
      (mul_le_setLIntegral_Ioc hΦ _ ε)
    push_cast
    gcongr
    exact hΦ hP

/-- **Chaining down to a positive scale**: a finite set `F` has a finite net of radius `2 δ` whose
expected supremum is at most `6 ∫_δ^∞ Φ(N(ε)) dε`, where `N(ε)` is the external covering number of
`F`. Here `r Φ(m)` bounds the expected maximum of `m` increments of length at most `r`. -/
theorem exists_finset_cover_expectedSup_le (hΦ : Monotone Φ) (hX : ∀ t, Integrable (X t) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hmax : ∀ r : ℝ≥0, 0 < r → ∀ (F : Finset T) (hF : F.Nonempty) (π : T → T),
      (∀ t ∈ F, nnDist t (π t) ≤ r) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X (π t) ω) ∂μ) ≤ r * Φ F.card)
    (F : Finset T) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ P : Finset T, (∀ t ∈ F, ∃ p ∈ P, nnDist t p ≤ 2 * δ) ∧ expectedSup X μ P ≤
      6 * ∫⁻ ε in Ioi (δ : ℝ), Φ (externalCoveringNumber ε.toNNReal (F : Set T)) := by
  obtain ⟨P, hP, hFP, hPF⟩ := exists_net F (2 * δ)
  refine ⟨P, hFP, ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, -⟩
  · refine iSup₂_le fun G hG ↦ iSup_le fun hGP ↦ ?_
    obtain ⟨t, ht, -⟩ := hPF _ (hGP hG.choose_spec)
    exact absurd ht (Finset.notMem_empty t)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (F.sup (fun t ↦ nnDist t t₀) / (2 * δ))
    (one_lt_two : (1 : ℝ≥0) < 2)
  have h := expectedSup_net_le hΦ hX h0 hmax (t₀ := t₀) K (2 * δ) P (by positivity) hP hPF
    fun t ht ↦ (Finset.le_sup (f := fun t ↦ nnDist t t₀) ht).trans
      ((div_le_iff₀' (by positivity)).1 hK.le)
  rwa [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h

/-- **Chaining with a maximal inequality for the increments**: let `X` be a centred process over a
pseudometric space, and let the expected maximum of `m` increments of length at most `r` be at most
`r Φ(m)`. Then `𝔼 sup_{t ∈ A} X t ≤ 6 ∫₀^∞ Φ(N(ε)) dε`, where `N(ε)` is the external covering number
of `A`. -/
theorem expectedSup_le_lintegral_externalCoveringNumber (hΦ : Monotone Φ)
    (hΦtop : ∀ n : ℕ, Φ n ≠ ∞) (hX : ∀ t, Integrable (X t) μ) (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hmax : ∀ r : ℝ≥0, 0 < r → ∀ (F : Finset T) (hF : F.Nonempty) (π : T → T),
      (∀ t ∈ F, nnDist t (π t) ≤ r) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X (π t) ω) ∂μ) ≤ r * Φ F.card)
    (A : Set T) :
    expectedSup X μ A ≤ 6 * ∫⁻ ε in Ioi (0 : ℝ), Φ (externalCoveringNumber ε.toNNReal A) := by
  refine iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ((2 * δ : ℝ≥0) : ℝ≥0∞) * Φ F.card ≤ η := by
    refine ⟨η / (2 * ((Φ F.card).toNNReal + 1)), by positivity, ?_⟩
    rw [← ENNReal.coe_toNNReal (hΦtop F.card), ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc 2 * (η / (2 * ((Φ F.card).toNNReal + 1))) * (Φ F.card).toNNReal
        = η * ((Φ F.card).toNNReal / ((Φ F.card).toNNReal + 1)) := by field_simp
      _ ≤ η := mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add zero_le)
  obtain ⟨P, hFP, hP⟩ := exists_finset_cover_expectedSup_le hΦ hX h0 hmax F hδ
  choose! π hπP hπ using hFP
  refine (ofReal_integral_sup'_le_expectedSup hF subset_rfl).trans
    ((expectedSup_le_expectedSup_add_of_mapsTo hF hX hπP).trans (add_le_add (hP.trans ?_)
      ((hmax _ (by positivity) F hF π hπ).trans hδη)))
  refine mul_le_mul_right ((lintegral_mono fun ε ↦ hΦ (externalCoveringNumber_mono_set hFA)).trans
    (lintegral_mono_set (Ioi_subset_Ioi δ.coe_nonneg))) _

/-! ### Sub-Gaussian increments -/

/-- The value of `√(2 log N)` at a finite number is finite. -/
theorem two_mul_log_natCast_rpow_ne_top (n : ℕ) :
    (2 * (ENNReal.log ((n : ℕ∞) : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) ≠ ∞ := by
  simp [ENNReal.mul_eq_top]

/-- The maximal inequality for sub-Gaussian increments of length at most `r`. -/
theorem ofReal_integral_sup'_sub_le_mul_sqrt_log [IsZeroOrProbabilityMeasure μ]
    (h : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (nnDist s t ^ 2) μ) {r : ℝ≥0}
    {F : Finset T} (hF : F.Nonempty) {π : T → T} (hπ : ∀ t ∈ F, nnDist t (π t) ≤ r) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω - X (π t) ω) ∂μ) ≤
      r * (2 * (ENNReal.log ((F.card : ℕ∞) : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) := by
  refine (ofReal_integral_sup'_le_expectedSup (X := fun t ω ↦ X t ω - X (π t) ω) hF
    subset_rfl).trans ((expectedSup_le_sqrt_log_of_encard_le (σ2 := r ^ 2)
      (fun t ht ↦ (h t (π t)).mono (pow_le_pow_left₀ zero_le (hπ t ht) 2))
      (encard_coe_eq_coe_finsetCard F).le).trans_eq ?_)
  rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The function `N ↦ √(2 log N)` of the covering number is increasing. -/
theorem monotone_two_mul_log_rpow :
    Monotone fun n : ℕ∞ ↦ (2 * (ENNReal.log (n : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) := fun a b hab ↦ by
  have := EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono hab))
  dsimp only
  gcongr

/-- `6 √2 ≤ 9`, under the integral. -/
theorem six_mul_lintegral_two_mul_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (g : α → ℝ≥0∞) :
    6 * ∫⁻ x, (2 * g x) ^ (2⁻¹ : ℝ) ∂ν ≤ 9 * ∫⁻ x, g x ^ (2⁻¹ : ℝ) ∂ν := by
  have h2 : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 3 / 2 := by
    rw [ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two,
      show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
    exact_mod_cast show (2 : ℝ≥0) ≤ (3 / 2) ^ 2 by rw [← NNReal.coe_le_coe]; norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 zero_le_two)]
  rw [lintegral_const_mul' _ _ (by simp), ← mul_assoc]
  gcongr
  refine (mul_le_mul_right h2 6).trans_eq ?_
  rw [show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
  exact_mod_cast show (6 : ℝ≥0) * (3 / 2) = 9 by norm_num

/-- **Dudley's inequality** (van Handel, Corollary 5.25) for the expected supremum of a centred
process whose increments are sub-Gaussian for the distance of the index space. The variables
themselves need not be integrable. -/
theorem expectedSup_le_lintegral_sqrt_log_externalCoveringNumber [IsZeroOrProbabilityMeasure μ]
    (h : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) (nnDist s t ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0) (A : Set T) :
    expectedSup X μ A ≤ 9 * ∫⁻ ε in Ioi (0 : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ absurd (hFA hF.choose_spec) (notMem_empty _)
  refine (expectedSup_le_expectedSup_sub (fun t _ ↦ (h t t₀).integrable) (h0 t₀)).trans ?_
  refine (expectedSup_le_lintegral_externalCoveringNumber monotone_two_mul_log_rpow
    two_mul_log_natCast_rpow_ne_top
    (fun t ↦ (h t t₀).integrable) (fun t ↦ (h t t₀).integral_eq_zero) (fun r _ F hF π hπ ↦ ?_)
    A).trans (six_mul_lintegral_two_mul_rpow_le _ _)
  · exact ofReal_integral_sup'_sub_le_mul_sqrt_log (X := fun t ω ↦ X t ω - X t₀ ω)
      (fun s t ↦ by simpa only [sub_sub_sub_cancel_right] using h s t) hF hπ

/-- **Dudley's entropy integral** (van Handel, Corollary 5.25 and Section 6.4) on a pseudometric
space: if the increments `X s - X t` are sub-Gaussian with variance proxy `dist s t ^ 2`, then for
a countable set `s` of points containing `t₀`, the expected supremum of `X t - X t₀` over `t ∈ s`
is at most `9 ∫ √(log N(ε)) dε`, where `N(ε)` is the external covering number of `s`. -/
theorem lintegral_iSup_ofReal_sub_le_lintegral_coveringNumber [IsZeroOrProbabilityMeasure μ]
    {s : Set T} (hs : s.Countable) {t₀ : T} (ht₀ : t₀ ∈ s)
    (h : ∀ a b, HasSubgaussianMGF (fun ω ↦ X a ω - X b ω) (nnDist a b ^ 2) μ) :
    ∫⁻ ω, ⨆ t ∈ s, ENNReal.ofReal (X t ω - X t₀ ω) ∂μ ≤
      9 * ∫⁻ ε in Ioi (0 : ℝ),
        (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  rw [lintegral_iSup_ofReal_sub_eq_expectedSup hs ht₀ fun t _ ↦ (h t t₀).integrable]
  exact expectedSup_le_lintegral_sqrt_log_externalCoveringNumber
    (fun a b ↦ by simpa only [sub_sub_sub_cancel_right] using h a b)
    (fun t ↦ (h t t₀).integral_eq_zero) s

/-! ### Increments with a bound on the cumulant generating function -/

/-- **Chaining with arbitrary tails** (van Handel, Problem 5.10): let `X` be a centred process with
`log 𝔼 exp (l (X s - X t)) ≤ ψ (l · dist s t)` for `l > 0`, where `ψ` is increasing on `[0, ∞)`.
Then the expected supremum over `A` is at most `6 ∫₀^∞ inf_{l > 0} (log N(ε) + ψ l) / l dε`. The
integrand is the inverse function of the Legendre dual of `ψ` at `log N(ε)`. -/
theorem expectedSup_le_lintegral_iInf_log_externalCoveringNumber [IsProbabilityMeasure μ]
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Ici 0)) (hX : ∀ t, Integrable (X t) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hexp : ∀ s t, ∀ l, 0 < l → Integrable (fun ω ↦ Real.exp (l * (X s ω - X t ω))) μ)
    (hcgf : ∀ s t, ∀ l, 0 < l → cgf (fun ω ↦ X s ω - X t ω) μ l ≤ ψ (l * dist s t)) (A : Set T) :
    expectedSup X μ A ≤ 6 * ∫⁻ ε in Ioi (0 : ℝ), ⨅ l ∈ Ioi (0 : ℝ),
      ((ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal +
        ENNReal.ofReal (ψ l)) / ENNReal.ofReal l := by
  refine expectedSup_le_lintegral_externalCoveringNumber (Φ := fun n ↦ ⨅ l ∈ Ioi (0 : ℝ),
    ((ENNReal.log (n : ℝ≥0∞)).toENNReal + ENNReal.ofReal (ψ l)) / ENNReal.ofReal l)
    (fun a b hab ↦ ?_) (fun n ↦ ?_) hX h0 (fun r hr F hF π hπ ↦ ?_) A
  · have := EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono hab))
    dsimp only
    gcongr
  · refine ne_top_of_le_ne_top ?_ (iInf₂_le (1 : ℝ) (mem_Ioi.2 one_pos))
    simp
  · have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
    rw [mul_comm, ← ENNReal.div_le_iff hr0 ENNReal.coe_ne_top]
    refine le_iInf₂ fun l hl ↦ ?_
    rw [ENNReal.div_le_iff hr0 ENNReal.coe_ne_top]
    have hl0 : 0 < l / r := div_pos hl (by exact_mod_cast hr)
    have hmgf (t : T) (ht : t ∈ F) :
        mgf (fun ω ↦ X t ω - X (π t) ω) μ (l / r) ≤ Real.exp (ψ l) := by
      refine (Real.log_le_iff_le_exp (mgf_pos (hexp t (π t) _ hl0))).1
        ((hcgf t (π t) _ hl0).trans (hψ (mem_Ici.2 (by positivity)) (mem_Ici.2 (le_of_lt hl)) ?_))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hr)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hπ t ht) (le_of_lt hl)
    have h1 := integral_sup'_le_of_mgf_le hF hl0 (fun t _ ↦ (hX t).sub (hX (π t)))
      (fun t _ ↦ hexp t (π t) _ hl0) hmgf
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [div_div_eq_mul_div, mul_div_right_comm, ENNReal.ofReal_mul' r.coe_nonneg]
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos hl]
    gcongr
    refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) le_rfl)
    have h2 : ENNReal.log ((F.card : ℕ∞) : ℝ≥0∞) = (Real.log F.card : EReal) := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.log_ofReal_of_pos (by exact_mod_cast hF.card_pos)]
    rw [h2, EReal.real_coe_toENNReal]

end ProbabilityTheory
