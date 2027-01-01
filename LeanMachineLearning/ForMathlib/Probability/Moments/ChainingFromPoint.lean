/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyChaining
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Chaining from a point, without centring

Let `X t`, `t : T`, be a process over a pseudometric space, not necessarily centred, and let the
expected maximum of `m` increments `X t - X (π t)` of length at most `r` be at most `r Φ(m)`. For a
point `t₀` and a set `A ∋ t₀` within the distance `δ` of `t₀`,
`𝔼 sup_{t ∈ A} (X t - X t₀) ≤ 4 ∫₀^{δ / 2} Φ(N(ε)) dε`, where `N(ε)` is the packing number of `A`.

The integral ends at `δ / 2`, so `Φ(1) > 0` is allowed. This happens if the increments have a drift.
The nets consist of points of `A`, and a point of the net of radius `ε` is linked to one point of
the net of radius `2 ε` at distance at most `2 ε`.

## Main results

* `ProbabilityTheory.expectedSup_sub_le_setLIntegral_packingNumber`: the general bound.
* `ProbabilityTheory.expectedSup_sub_le_of_hasSubgammaMGF`: increments with sub-gamma tails and a
  drift.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 13.1, there with the constants `3`, `12` and `12` in place of `2`, `6` and `4`.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}
  [PseudoMetricSpace T] {Φ : ℕ∞ → ℝ≥0∞} {t₀ : T}

/-- A smallest net of a finite set by its own points. -/
private theorem exists_net_subset (F : Finset T) (ε : ℝ≥0) :
    ∃ P ⊆ F, (P.card : ℕ∞) ≤ coveringNumber ε (F : Set T) ∧
      ∀ t ∈ F, ∃ p ∈ P, nnDist t p ≤ ε := by
  have htop : coveringNumber ε (F : Set T) ≠ ⊤ := ne_top_of_le_ne_top (by simp)
    ((IsCover.refl ε (F : Set T)).coveringNumber_le_encard subset_rfl)
  have hfin : (minimalCover ε (F : Set T)).Finite := finite_minimalCover
  refine ⟨hfin.toFinset, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · exact minimalCover_subset (hfin.mem_toFinset.1 ht)
  · rw [← encard_coe_eq_coe_finsetCard, Finite.coe_toFinset, encard_minimalCover htop]
  · obtain ⟨p, hp, htp⟩ := isCover_minimalCover htop ht
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    have h : edist t p ≤ ε := htp
    rwa [eDist_nnDist, ENNReal.coe_le_coe] at h

/-- One scale of the chain, in terms of the entropy integral. -/
private theorem two_mul_le_setLIntegral_Ioc (hΦ : Monotone Φ) (A : Set T) (ε : ℝ≥0) :
    2 * ε * Φ (coveringNumber ε A) ≤
      4 * ∫⁻ x in Ioc (ε / 2 : ℝ) ε, Φ (coveringNumber x.toNNReal A) := by
  have hvol : volume (Ioc (ε / 2 : ℝ) ε) = ε / 2 := by
    rw [Real.volume_Ioc, sub_half, ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hanti : Antitone fun x : ℝ => Φ (coveringNumber x.toNNReal A) :=
    fun x y hxy => hΦ (coveringNumber_anti (Real.toNNReal_mono hxy))
  have h : (ε / 2 : ℝ≥0∞) * Φ (coveringNumber ε A) ≤
      ∫⁻ x in Ioc (ε / 2 : ℝ) ε, Φ (coveringNumber x.toNNReal A) := by
    simpa only [hvol, Real.toNNReal_coe] using
      (hanti.antitoneOn (Ioc (ε / 2 : ℝ) ε)).measure_Ioc_mul_le_setLIntegral volume
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h 4)
  have h2 : (2 : ℝ≥0∞) * (ε / 2) = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc 2 * (ε : ℝ≥0∞) * Φ (coveringNumber ε A) =
        2 * (2 * (ε / 2)) * Φ (coveringNumber ε A) := by rw [h2]
    _ = 4 * (ε / 2 * Φ (coveringNumber ε A)) := by ring

/-- The chain from a net of radius `ε` to the point `t₀`. -/
private theorem expectedSup_sub_net_le (hΦ : Monotone Φ)
    (hX : ∀ s t, Integrable (fun ω => X s ω - X t ω) μ)
    (hmax : ∀ r : ℝ≥0, 0 < r → ∀ (F : Finset T) (hF : F.Nonempty) (π : T → T),
      (∀ t ∈ F, nnDist t (π t) ≤ r) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X (π t) ω) ∂μ) ≤ r * Φ F.card)
    {F : Finset T} (K : ℕ) : ∀ (ε : ℝ≥0) (P : Finset T), 0 < ε → P ⊆ F →
      (P.card : ℕ∞) ≤ coveringNumber ε (F : Set T) →
      (∀ t ∈ F, nnDist t t₀ ≤ ε * 2 ^ (K + 1)) →
      expectedSup (fun t ω => X t ω - X t₀ ω) μ P ≤
        4 * ∫⁻ x in Ioc (ε / 2 : ℝ) (ε * 2 ^ K : ℝ), Φ (coveringNumber x.toNNReal (F : Set T)) := by
  -- one link: from `P` to a set `Q`, over the distance `2 ε`
  have hlink (ε : ℝ≥0) (P Q : Finset T) (hε : 0 < ε) (hP : P.Nonempty)
      (hPN : (P.card : ℕ∞) ≤ coveringNumber ε (F : Set T))
      (h : ∀ p ∈ P, ∃ q ∈ Q, nnDist p q ≤ 2 * ε) :
      expectedSup (fun t ω => X t ω - X t₀ ω) μ P ≤
        expectedSup (fun t ω => X t ω - X t₀ ω) μ Q +
          4 * ∫⁻ x in Ioc (ε / 2 : ℝ) ε, Φ (coveringNumber x.toNNReal (F : Set T)) := by
    choose! π hπQ hπ using h
    refine (expectedSup_le_expectedSup_add_of_mapsTo hP (fun t => hX t t₀) hπQ).trans
      (add_le_add_right ?_ _)
    simp only [sub_sub_sub_cancel_right]
    refine ((hmax (2 * ε) (by positivity) P hP π hπ).trans ?_).trans
      (two_mul_le_setLIntegral_Ioc hΦ _ ε)
    push_cast
    gcongr
    exact hΦ hPN
  induction K with
  | zero =>
    intro ε P hε hPF hPN hR
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simp
    have h := hlink ε P {t₀} hε hP hPN fun p hp =>
      ⟨t₀, Finset.mem_singleton_self _, (hR p (hPF hp)).trans_eq (by ring)⟩
    have h0 : expectedSup (fun t ω => X t ω - X t₀ ω) μ ({t₀} : Finset T) = 0 := by
      refine nonpos_iff_eq_zero.1 (iSup₂_le fun G hG => iSup_le fun hGt => ?_)
      have hG1 (ω : Ω) : G.sup' hG (fun t => X t ω - X t₀ ω) = 0 :=
        (Finset.sup'_congr hG rfl fun t ht => by
          rw [Finset.mem_singleton.1 (hGt ht), sub_self]).trans (Finset.sup'_const hG 0)
      simp [hG1]
    simpa only [h0, zero_add, pow_zero, mul_one] using h
  | succ K ih =>
    intro ε P hε hPF hPN hR
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simp
    obtain ⟨Q, hQF, hQN, hFQ⟩ := exists_net_subset F (2 * ε)
    have hup := ih (2 * ε) Q (by positivity) hQF hQN fun t ht => (hR t ht).trans_eq (by ring)
    rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hup
    have he : (2 : ℝ) * ε * 2 ^ K = ε * 2 ^ (K + 1) := by ring
    have h1 : (ε : ℝ) ≤ ε * 2 ^ (K + 1) :=
      le_mul_of_one_le_right ε.coe_nonneg (one_le_pow₀ one_le_two)
    rw [he] at hup
    rw [← Ioc_union_Ioc_eq_Ioc (half_le_self ε.coe_nonneg) h1, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), mul_add, add_comm]
    exact (hlink ε P Q hε hP hPN fun p hp => hFQ p (hPF hp)).trans (add_le_add_left hup _)

/-- **Chaining from a point.** Let the expected maximum of `m` increments of the process `X` of
length at most `r` be at most `r Φ(m)`. Let `A` be a set of points at distance at most `δ` from a
point `t₀ ∈ A`. Then `𝔼 sup_{t ∈ A} (X t - X t₀) ≤ 4 ∫₀^{δ / 2} Φ(N(ε)) dε`, where `N(ε)` is the
packing number of `A`. The process need not be centred. -/
theorem expectedSup_sub_le_setLIntegral_packingNumber (hΦ : Monotone Φ)
    (hΦtop : ∀ n : ℕ, Φ n ≠ ∞) (hX : ∀ s t, Integrable (fun ω => X s ω - X t ω) μ)
    (hmax : ∀ r : ℝ≥0, 0 < r → ∀ (F : Finset T) (hF : F.Nonempty) (π : T → T),
      (∀ t ∈ F, nnDist t (π t) ≤ r) →
        ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X (π t) ω) ∂μ) ≤ r * Φ F.card)
    {A : Set T} (ht₀ : t₀ ∈ A) {δ : ℝ≥0} (hδ : ∀ t ∈ A, nnDist t t₀ ≤ δ) :
    expectedSup (fun t ω => X t ω - X t₀ ω) μ A ≤
      4 * ∫⁻ ε in Ioc (0 : ℝ) (δ / 2), Φ (packingNumber ε.toNNReal A) := by
  classical
  refine iSup₂_le fun G hG => iSup_le fun hGA => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  -- a scale `ε` for which the last link costs at most `η`
  obtain ⟨r, hr, hrη⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) * Φ G.card ≤ η := by
    refine ⟨η / ((Φ G.card).toNNReal + 1), by positivity, ?_⟩
    rw [← ENNReal.coe_toNNReal (hΦtop G.card), ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) hη.le (by gcongr; exact le_self_add)
  rcases le_or_gt δ r with hδr | hδr
  · refine ((hmax r hr G hG (fun _ => t₀) fun t ht => (hδ t (hGA ht)).trans hδr).trans hrη).trans
      le_add_self
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (δ / r) (one_lt_two : (1 : ℝ≥0) < 2)
  set ε : ℝ≥0 := δ / 2 ^ (K + 1) with hε
  have hδ0 : 0 < δ := hr.trans hδr
  have hε0 : 0 < ε := by positivity
  have hεδ : ε * 2 ^ (K + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have hεr : ε ≤ r := by
    rw [hε, div_le_iff₀ (by positivity)]
    calc δ ≤ r * 2 ^ K := ((div_lt_iff₀' hr).1 hK).le
      _ ≤ r * 2 ^ (K + 1) := by gcongr <;> simp
  set F := insert t₀ G with hF
  have hFA : (F : Set T) ⊆ A := by
    rw [hF, Finset.coe_insert]
    exact insert_subset ht₀ hGA
  obtain ⟨P, hPF, hPN, hFP⟩ := exists_net_subset F ε
  have hnet := expectedSup_sub_net_le (t₀ := t₀) hΦ hX hmax K ε P hε0 hPF hPN fun t ht =>
    (hδ t (hFA ht)).trans_eq hεδ.symm
  choose! π hπP hπ using hFP
  have hlast := (hmax r hr G hG π fun t ht => (hπ t (Finset.mem_insert_of_mem ht)).trans hεr).trans
    hrη
  have h2 : (ε * 2 ^ K : ℝ) = δ / 2 := by
    have h : (ε : ℝ) * 2 ^ (K + 1) = δ := by exact_mod_cast hεδ
    rw [← h]
    ring
  rw [h2] at hnet
  refine (ofReal_integral_sup'_le_expectedSup (X := fun t ω => X t ω - X t₀ ω) hG
    subset_rfl).trans ((expectedSup_le_expectedSup_add_of_mapsTo hG (fun t => hX t t₀) fun t ht =>
      hπP t (Finset.mem_insert_of_mem ht)).trans (add_le_add (hnet.trans ?_) ?_))
  · refine mul_le_mul_right ((lintegral_mono fun x => hΦ
      ((coveringNumber_le_packingNumber _ _).trans (packingNumber_mono_set hFA _))).trans
        (lintegral_mono_set (Ioc_subset_Ioc_left (by positivity)))) _
  · simpa only [sub_sub_sub_cancel_right] using hlast

/-- `4 √2 ≤ 6`, for the entropy integral of the sub-Gaussian part. -/
private theorem four_mul_two_mul_rpow_le (v x : ℝ≥0∞) :
    4 * (2 * v * x) ^ (2⁻¹ : ℝ) ≤ 6 * (v ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ)) := by
  have h2 : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 3 / 2 := by
    rw [ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two,
      show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
    exact_mod_cast show (2 : ℝ≥0) ≤ (3 / 2) ^ 2 by rw [← NNReal.coe_le_coe]; norm_num
  have h6 : (4 : ℝ≥0∞) * (3 / 2) = 6 := by
    rw [show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
    exact_mod_cast show (4 : ℝ≥0) * (3 / 2) = 6 by norm_num
  calc 4 * (2 * v * x) ^ (2⁻¹ : ℝ) = 4 * 2 ^ (2⁻¹ : ℝ) * (v ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 zero_le_two : (0 : ℝ) ≤ 2⁻¹),
          mul_assoc]
    _ ≤ 4 * (3 / 2) * (v ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ)) := by gcongr
    _ = 6 * (v ^ (2⁻¹ : ℝ) * x ^ (2⁻¹ : ℝ)) := by rw [h6]

/-- A variable whose sum with a constant is sub-gamma, and the same for its negative, is
integrable. -/
private theorem integrable_of_hasSubgammaMGF_sub {Y : Ω → ℝ} {b b' : ℝ} {v c v' c' : ℝ≥0}
    (h : TauCeti.HasSubgammaMGF (fun ω => Y ω - b) v c μ)
    (h' : TauCeti.HasSubgammaMGF (fun ω => -Y ω - b') v' c' μ) : Integrable Y μ := by
  have hk {Y : Ω → ℝ} {b : ℝ} {v c : ℝ≥0} (h : TauCeti.HasSubgammaMGF (fun ω => Y ω - b) v c μ)
      {l : ℝ} (hl : 0 < l) (hlc : c * l < 1) : Integrable (fun ω => Real.exp (l * Y ω)) μ := by
    refine ((h.integrable_exp_mul hl.le hlc).mul_const (Real.exp (l * b))).congr
      (.of_forall fun ω => ?_)
    simp only [← Real.exp_add]
    ring_nf
  have hl : (0 : ℝ) < 1 / (c + c' + 1) := by positivity
  have hc : (c : ℝ) * (1 / (c + c' + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [c'.coe_nonneg]
  have hc' : (c' : ℝ) * (1 / (c + c' + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [c.coe_nonneg]
  have hp := integrable_pow_abs_of_integrable_exp_mul hl.ne' (hk h hl hc)
    ((hk h' hl hc').congr (.of_forall fun ω => by ring_nf)) 1
  have hm : AEStronglyMeasurable Y μ :=
    ((h.aemeasurable.add_const b).congr (.of_forall fun ω => by simp)).aestronglyMeasurable
  exact (integrable_norm_iff hm).1 (by simpa using hp)

/-- The maximal inequality for sub-gamma increments with a drift. -/
private theorem ofReal_integral_sup'_sub_le [IsZeroOrProbabilityMeasure μ] {a v c : ℝ≥0}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω => X s ω - X t ω - a * dist s t)
      (v * nnDist s t ^ 2) (c * nnDist s t) μ)
    (hint : ∀ s t, Integrable (fun ω => X s ω - X t ω) μ) (r : ℝ≥0) {F : Finset T}
    (hF : F.Nonempty) {π : T → T} (hπ : ∀ t ∈ F, nnDist t (π t) ≤ r) :
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω - X (π t) ω) ∂μ) ≤
      r * (a + ((2 * v * (ENNReal.log ((F.card : ℕ∞) : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) +
        c * (ENNReal.log ((F.card : ℕ∞) : ℝ≥0∞)).toENNReal)) := by
  set l := Real.log F.card with hl
  have hl0 : 0 ≤ l := Real.log_natCast_nonneg _
  have hmax := TauCeti.HasSubgammaMGF.integral_sup'_le (v := v * r ^ 2) (c := c * r) hF
    (Z := fun t ω => X t ω - X (π t) ω - a * dist t (π t)) (μ := μ) fun t ht => by
      have := hπ t ht
      exact (h t (π t)).mono (by gcongr) (by gcongr)
  have hiZ := integrable_finset_sup' (μ := μ) hF
    (f := fun t ω => X t ω - X (π t) ω - a * dist t (π t)) fun t _ =>
      (hint t (π t)).sub (integrable_const _)
  have hsup : ∫ ω, F.sup' hF (fun t => X t ω - X (π t) ω) ∂μ ≤
      r * (a + (√(2 * v * l) + c * l)) := by
    have hpt (ω : Ω) : F.sup' hF (fun t => X t ω - X (π t) ω) ≤
        F.sup' hF (fun t => X t ω - X (π t) ω - a * dist t (π t)) + a * r :=
      Finset.sup'_le _ _ fun t ht => by
        have h1 := F.le_sup' (fun t => X t ω - X (π t) ω - a * dist t (π t)) ht
        have h2 : (a : ℝ) * dist t (π t) ≤ a * r :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hπ t ht) a.coe_nonneg
        linarith
    refine (integral_mono (integrable_finset_sup' hF fun t _ => hint t (π t))
      (hiZ.add (integrable_const _)) hpt).trans ?_
    have hsqrt : √(2 * (v * r ^ 2 : ℝ≥0) * l) = r * √(2 * v * l) := by
      have h1 : 2 * ((v * r ^ 2 : ℝ≥0) : ℝ) * l = r ^ 2 * (2 * v * l) := by
        push_cast
        ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq r.coe_nonneg]
    have hconst : μ.real univ * (a * r) ≤ a * r :=
      mul_le_of_le_one_left (by positivity) measureReal_le_one
    rw [← hl, hsqrt] at hmax
    simp only [Pi.add_apply]
    rw [integral_add hiZ (integrable_const _), integral_const, smul_eq_mul]
    push_cast at hmax
    linear_combination hmax + hconst
  refine (ENNReal.ofReal_le_ofReal hsup).trans_eq ?_
  have h2 : (2 : ℝ≥0∞) * v * ENNReal.ofReal l = ENNReal.ofReal (2 * v * l) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_coe_nnreal]
  have h3 : (2 * v * ENNReal.ofReal l) ^ (2⁻¹ : ℝ) = ENNReal.ofReal √(2 * v * l) := by
    rw [h2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.sqrt_eq_rpow,
      one_div]
  have h4 : ENNReal.ofReal (√(2 * v * l) + c * l) =
      ENNReal.ofReal √(2 * v * l) + c * ENNReal.ofReal l := by
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  simp only [ENat.toENNReal_coe, ENNReal.toENNReal_log_natCast hF.card_pos, ← hl, h3]
  rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_add a.coe_nonneg (by positivity), h4]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- **Chaining for sub-gamma increments with a drift** (Boucheron, Lugosi and Massart, Lemma 13.1).
Let `X s - X t - a d(s, t)` be sub-gamma with the variance factor `v d(s, t) ^ 2` and the scale
`c d(s, t)` for all `s` and `t`. If the points of `A` have distances of at most `δ` to `t₀ ∈ A`,
then, with the logarithm `H(ε)` of the packing number of `A`,
`𝔼 sup_{t ∈ A} (X t - X t₀) ≤ 2 a δ + 6 √v ∫₀^{δ / 2} √H(ε) dε + 4 c ∫₀^{δ / 2} H(ε) dε`. -/
theorem expectedSup_sub_le_of_hasSubgammaMGF [IsZeroOrProbabilityMeasure μ] {a v c : ℝ≥0}
    (h : ∀ s t, TauCeti.HasSubgammaMGF (fun ω => X s ω - X t ω - a * dist s t)
      (v * nnDist s t ^ 2) (c * nnDist s t) μ)
    {A : Set T} (ht₀ : t₀ ∈ A) {δ : ℝ≥0} (hδ : ∀ t ∈ A, nnDist t t₀ ≤ δ) :
    expectedSup (fun t ω => X t ω - X t₀ ω) μ A ≤ 2 * a * δ +
      6 * (v : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (∫⁻ ε in Ioc (0 : ℝ) (δ / 2),
        (ENNReal.log (packingNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
      4 * c * ∫⁻ ε in Ioc (0 : ℝ) (δ / 2),
        (ENNReal.log (packingNumber ε.toNNReal A : ℝ≥0∞)).toENNReal := by
  set L : ℕ∞ → ℝ≥0∞ := fun n => (ENNReal.log (n : ℝ≥0∞)).toENNReal with hL
  have hLm : Monotone L := fun a b hab =>
    EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (ENat.toENNReal_mono hab))
  have hint (s t : T) : Integrable (fun ω => X s ω - X t ω) μ :=
    integrable_of_hasSubgammaMGF_sub (b' := a * dist t s) (h s t)
      ((h t s).congr (.of_forall fun ω => by ring_nf))
  have hLtop (n : ℕ) : L n ≠ ∞ := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hL]
    · simp only [hL, ENat.toENNReal_coe, ENNReal.toENNReal_log_natCast hn]
      exact ENNReal.ofReal_ne_top
  refine (expectedSup_sub_le_setLIntegral_packingNumber
    (Φ := fun n => a + ((2 * v * L n) ^ (2⁻¹ : ℝ) + c * L n)) (fun m n hmn => ?_) (fun n => ?_)
    hint (fun r _ F hF π hπ => ofReal_integral_sup'_sub_le h hint r hF hπ) ht₀ hδ).trans ?_
  · have := hLm hmn
    dsimp only
    gcongr
  · have h1 : 2 * (v : ℝ≥0∞) * L n ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) (hLtop n)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) h1,
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hLtop n)⟩⟩
  have hmeas : Measurable fun x : ℝ => (2 * v * L (packingNumber x.toNNReal A)) ^ (2⁻¹ : ℝ) := by
    refine Antitone.measurable fun x y hxy => ?_
    have := hLm (packingNumber_anti A (Real.toNNReal_mono hxy))
    gcongr
  have hvol : volume (Ioc (0 : ℝ) (δ / 2)) = δ / 2 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_div_of_pos two_pos]
    simp
  have h4 : (4 : ℝ≥0∞) * (a * (δ / 2)) = 2 * a * δ := by
    have h2 : (2 : ℝ≥0∞) * (δ / 2) = δ := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc (4 : ℝ≥0∞) * (a * (δ / 2)) = 2 * a * (2 * (δ / 2)) := by ring
      _ = 2 * a * δ := by rw [h2]
  have h6 : 4 * ∫⁻ x in Ioc (0 : ℝ) (δ / 2), (2 * v * L (packingNumber x.toNNReal A)) ^ (2⁻¹ : ℝ) ≤
      6 * (v : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ∫⁻ x in Ioc (0 : ℝ) (δ / 2),
        L (packingNumber x.toNNReal A) ^ (2⁻¹ : ℝ) := by
    rw [mul_assoc 6, ← lintegral_const_mul' ((v : ℝ≥0∞) ^ (2⁻¹ : ℝ)) _ (by simp),
      ← lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' 6 _ ENNReal.ofNat_ne_top]
    exact lintegral_mono fun x => four_mul_two_mul_rpow_le v _
  rw [lintegral_add_left measurable_const, lintegral_add_left hmeas,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  simp only [setLIntegral_const, hvol, mul_add, h4, ← mul_assoc (4 : ℝ≥0∞) c, ← add_assoc]
  exact add_le_add_left (add_le_add_right h6 _) _

end ProbabilityTheory
