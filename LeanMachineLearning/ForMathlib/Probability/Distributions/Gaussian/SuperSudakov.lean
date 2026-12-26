/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LabelledChaining
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.RandomField.CanonicalDist
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.GaussianField.BorellTIS
import TauCeti.Probability.RandomField.GaussianField.SudakovMinoration

/-!
# The super-Sudakov inequality

Let `X` be a centred Gaussian process and let `N ⊆ A` be a finite set of points at mutual distance
more than `ε`. Sudakov's inequality bounds `E sup_A X` from below by a multiple of `ε √(log |N|)`.
The super-Sudakov inequality says that the smallest expected supremum over the pieces
`A ∩ B(s, α ε)`, `s ∈ N`, can be added to this lower bound. This is the growth condition
`Metric.HasSeparatedGrowthAt` of the partitioning scheme.

The maximum over a piece about `s` is `X s` plus the maximum of the increments `X t - X s`. The
latter has a mean which is bounded below, and it is concentrated about its mean at the scale `α ε`
by the Borell–TIS inequality. The error of replacing all these maxima by their means is therefore
at most `α ε √(2 log |N|)`, which is a small part of the lower bound in Sudakov's inequality.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_sup'_add_le_integral_sup'_biUnion`: the expected
  maximum over a union of finite sets, for any Gaussian process.
* `ProbabilityTheory.IsGaussianProcess.hasSeparatedGrowthAt_expectedSup`: the super-Sudakov
  inequality.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorem 6.11.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, second edition, Springer, 2021,
  Chapter 2.
-/

open MeasureTheory Set
open Real (log)
open TauCeti (canonicalDist)
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ}

/-- Subtracting a centred variable does not change the expectation of a finite maximum. -/
private lemma integral_sup'_sub {F : Finset T} (hX : ∀ t ∈ F, Integrable (X t) P)
    (hF : F.Nonempty) {Y : Ω → ℝ} (hY : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, F.sup' hF (fun t => X t ω - Y ω) ∂P = ∫ ω, F.sup' hF (fun t => X t ω) ∂P := by
  have h (ω : Ω) : F.sup' hF (fun t => X t ω) = F.sup' hF (fun t => X t ω - Y ω) + Y ω := by
    rw [Finset.sup'_add]
    simp
  have hint : Integrable (fun ω => F.sup' hF fun t => X t ω - Y ω) P :=
    integrable_finset_sup' hF fun t ht => (hX t ht).sub hY
  simp only [h]
  rw [integral_add hint hY, h0, add_zero]

/-- **The maximum of a Gaussian process over a union.** If the increments `X t - X (p s)` for `t`
in `G s` have variance at most `σ` and `E max_{t ∈ G s} (X t - X (p s)) ≥ m` for every `s ∈ N`, then
the expected maximum over the union of the sets `G s` is at least
`E max_{s ∈ N} X (p s) + m - √(2 σ log |N|)`. The process need not be centred. -/
theorem integral_sup'_add_le_integral_sup'_biUnion [DecidableEq T] (hX : IsGaussianProcess X P)
    {N : Finset ι} (hN : N.Nonempty) {G : ι → Finset T} (hG : ∀ s, (G s).Nonempty) (p : ι → T)
    {σ : ℝ≥0} {m : ℝ} (hσ : ∀ s ∈ N, ∀ t ∈ G s, Var[fun ω => X t ω - X (p s) ω; P] ≤ σ)
    (hm : ∀ s ∈ N, m ≤ ∫ ω, (G s).sup' (hG s) (fun t => X t ω - X (p s) ω) ∂P) :
    (∫ ω, N.sup' hN (fun s => X (p s) ω) ∂P) + m ≤
      (∫ ω, (N.biUnion G).sup' (hN.biUnion fun s _ => hG s) (fun t => X t ω) ∂P) +
        √(2 * σ * log N.card) := by
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  set M : ι → Ω → ℝ := fun s ω => (G s).sup' (hG s) fun t => X t ω - X (p s) ω with hM
  have hsub (s : ι) (hs : s ∈ N) :
      HasSubgaussianMGF (fun ω => -(M s ω - ∫ ω', M s ω' ∂P)) σ P := by
    refine (((hX.sub_comp id fun _ => p s).hasSubgaussianMGF_sup'_sub_integral (hG s)).mono
      ?_).neg
    rw [Real.toNNReal_le_iff_le_coe]
    exact Finset.sup'_le _ _ fun t ht => hσ s hs t ht
  have hmax := TauCeti.integral_sup'_le_of_hasSubgaussianMGF hN hsub
  have hint1 : Integrable (fun ω => N.sup' hN fun s => X (p s) ω) P :=
    integrable_finset_sup' hN fun s _ => hint (p s)
  have hint2 : Integrable (fun ω => (N.biUnion G).sup' (hN.biUnion fun s _ => hG s)
      fun t => X t ω) P := integrable_finset_sup' _ fun t _ => hint t
  have hint3 : Integrable (fun ω => N.sup' hN fun s => -(M s ω - ∫ ω', M s ω' ∂P)) P :=
    integrable_finset_sup' hN fun s hs => (hsub s hs).integrable
  have hle (ω : Ω) : N.sup' hN (fun s => X (p s) ω) + m ≤
      (N.biUnion G).sup' (hN.biUnion fun s _ => hG s) (fun t => X t ω) +
        N.sup' hN fun s => -(M s ω - ∫ ω', M s ω' ∂P) := by
    rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun s hs => ?_
    obtain ⟨t, ht, hts⟩ := (G s).exists_mem_eq_sup' (hG s) fun t => X t ω - X (p s) ω
    have h1 := Finset.le_sup' (fun t => X t ω) (Finset.mem_biUnion.2 ⟨s, hs, ht⟩)
    have h2 := Finset.le_sup' (fun s => -(M s ω - ∫ ω', M s ω' ∂P)) hs
    have h3 : M s ω = X t ω - X (p s) ω := hts
    have h4 : m ≤ ∫ ω', M s ω' ∂P := hm s hs
    linarith
  calc _ = ∫ ω, (N.sup' hN (fun s => X (p s) ω) + m) ∂P := by
        rw [integral_add hint1 (integrable_const m)]
        simp
    _ ≤ _ := integral_mono (hint1.add (integrable_const m)) (hint2.add hint3) hle
    _ = _ := integral_add hint2 hint3
    _ ≤ _ := by gcongr

/-- The super-Sudakov inequality for a choice of finite subsets of the small balls. -/
private lemma ofReal_add_le_expectedSup [PseudoMetricSpace T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {ε α : ℝ} (hε : 0 < ε)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 500) {A : Set T} {N : Finset T} (hN : N.Nonempty)
    (hsep : (N : Set T).Pairwise fun s t => ε < dist s t) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ s ∈ N, ∃ G : Finset T, s ∈ G ∧ (G : Set T) ⊆ A ∩ Metric.closedBall s (α * ε) ∧
      ∀ hG : G.Nonempty, b ≤ ENNReal.ofReal (∫ ω, G.sup' hG (fun t => X t ω) ∂P)) :
    ENNReal.ofReal (1 / 300 * ε * √(log N.card)) + b ≤ expectedSup X P A := by
  classical
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  choose! G hsG hGA hbG using h
  -- Outside `N` the sets are irrelevant; replace them by singletons.
  set H : T → Finset T := fun s => insert s (G s) with hH
  have hHG (s : T) (hs : s ∈ N) : H s = G s := Finset.insert_eq_of_mem (hsG s hs)
  have hHne (s : T) : (H s).Nonempty := Finset.insert_nonempty _ _
  have hvar (s : T) (hs : s ∈ N) (t : T) (ht : t ∈ H s) :
      Var[fun ω => X t ω - X (id s) ω; P] ≤ (((α * ε) ^ 2).toNNReal : ℝ) := by
    have h1 : dist t s ≤ α * ε := (hGA s hs (hHG s hs ▸ ht)).2
    have h2 := hX.isSecondOrderField.canonicalDist_sq_eq_variance_add t s
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg h1 2)
    rw [hd, h2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmean (s : T) (hs : s ∈ N) :
      b.toReal ≤ ∫ ω, (H s).sup' (hHne s) (fun t => X t ω - X (id s) ω) ∂P := by
    have h3 : 0 ≤ ∫ ω, (H s).sup' (hHne s) (fun t => X t ω) ∂P :=
      (h0 s).symm.le.trans (integral_mono (hint s) (integrable_finset_sup' _ fun t _ => hint t)
        fun ω => Finset.le_sup' (fun t => X t ω) (Finset.mem_insert_self s (G s)))
    refine le_of_le_of_eq ?_
      (integral_sup'_sub (fun t _ => hint t) (hHne s) (hint s) (h0 s)).symm
    refine (ENNReal.le_ofReal_iff_toReal_le hb h3).1 ?_
    simp only [hHG s hs]
    exact hbG s hs _
  have key := hX.integral_sup'_add_le_integral_sup'_biUnion hN hHne id hvar hmean
  have hsud := hX.sudakov_minoration h0 hN (ε := ε) fun s hs t ht hst =>
    (hsep hs ht hst).le.trans_eq (hd s t)
  have hsqrt : √(2 * (((α * ε) ^ 2).toNNReal : ℝ) * log N.card) ≤
      3 / 1000 * ε * √(log N.card) := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_mul (by positivity)]
    gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (α * ε) ^ 2 ≤ (1 / 500 * ε) ^ 2 := by gcongr
    nlinarith [sq_nonneg ε]
  have hsubset : ((N.biUnion H : Finset T) : Set T) ⊆ A := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ht)
    exact (hGA s hs (hHG s hs ▸ hts)).1
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂_of_le _ (hN.biUnion fun s _ => hHne s)
    (le_iSup_of_le hsubset le_rfl))
  have hnn : 0 ≤ ε * √(log N.card) := by positivity
  simp only [id] at key
  linarith

/-- **The super-Sudakov inequality** (van Handel, Theorem 6.11). Let the points of a finite set
`N ⊆ A` be at mutual distance more than `ε` for the canonical distance of a centred Gaussian
process. Then

`E sup_A X ≥ ε / 300 * √(log |N|) + min_{s ∈ N} E sup_{A ∩ B(s, α ε)} X` for every `α ≤ 1 / 500`.

Sudakov's inequality is the case in which the second term is replaced by `0`. -/
theorem hasSeparatedGrowthAt_expectedSup [PseudoMetricSpace T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {ε α : ℝ} (hε : 0 < ε)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 500) :
    Metric.HasSeparatedGrowthAt (expectedSup X P) (1 / 300) α ε := by
  classical
  intro A N hN hNA hsep b hb
  have hstep := fun {b' : ℝ≥0∞} =>
    ofReal_add_le_expectedSup hX h0 hd hε hα0 hα (A := A) hN hsep (b := b')
  have hball (s : T) (hs : s ∈ N) : s ∈ A ∩ Metric.closedBall s (α * ε) :=
    ⟨hNA hs, Metric.mem_closedBall_self (by positivity)⟩
  have hzero := hstep (b' := 0) ENNReal.zero_ne_top fun s hs =>
    ⟨{s}, Finset.mem_singleton_self s, by simpa using hball s hs, fun _ => zero_le⟩
  rw [add_zero] at hzero
  rw [add_comm]
  refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hzero).1
    (le_of_forall_lt_imp_le_of_dense fun b' hb' => ?_)
  refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hzero).2 ?_
  rw [add_comm]
  refine hstep hb'.ne_top fun s hs => ?_
  have h1 := hb'.trans_le (hb s hs)
  simp only [expectedSup_def, lt_iSup_iff] at h1
  obtain ⟨F, hF, hFA, hlt⟩ := h1
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  refine ⟨insert s F, Finset.mem_insert_self s F, ?_, fun hG => hlt.le.trans ?_⟩
  · rw [Finset.coe_insert]
    exact insert_subset (hball s hs) hFA
  · exact ENNReal.ofReal_le_ofReal (integral_mono (integrable_finset_sup' _ fun t _ => hint t)
      (integrable_finset_sup' _ fun t _ => hint t)
      fun ω => Finset.sup'_mono _ (Finset.subset_insert s F) hF)

end ProbabilityTheory.IsGaussianProcess

end
