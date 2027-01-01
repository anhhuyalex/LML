/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LabelledChaining
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.RandomField.CanonicalDist
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SeparatedUnion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SharpExpectedMaximum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum
import TauCeti.Probability.RandomField.GaussianField.BorellTIS
public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme

/-!
# The super-Sudakov inequality

Let `X` be a centred Gaussian process and let `N ⊆ A` be a finite set of points at mutual distance
more than `ε`. Sudakov's inequality bounds `E sup_A X` from below by a multiple of `ε √(log |N|)`.
The super-Sudakov inequality says that the smallest expected supremum over the pieces
`A ∩ B(s, α ε)`, `s ∈ N`, can be added to this lower bound. This is the growth condition
`Metric.HasSeparatedGrowthAt` of the partitioning scheme.

The points of `N` are far apart compared with the radius `α ε` of the pieces. So the pieces may be
replaced by independent copies, shifted by independent Gaussian variables of standard deviation
`ε / 4` (`ProbabilityTheory.IsGaussianProcess.mul_integral_sup'_add_le_integral_sup'_biUnion`). This
allows every `α ≤ 1 / 4`.

A second route is to replace the maxima of the increments over the pieces by their means. By the
Borell–TIS inequality the error is at most `α ε √(2 log |N|)`, which is a small part of the lower
bound in Sudakov's inequality if `α` is small. It needs no separation and no centring, and is
recorded for finite sets.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_sup'_add_le_integral_sup'_biUnion`: the expected
  maximum over a union of finite sets, for any Gaussian process.
* `ProbabilityTheory.IsGaussianProcess.hasSeparatedGrowthAt_expectedSup`: the super-Sudakov
  inequality.
* `ProbabilityTheory.IsGaussianProcess.expectedSup_eq_top_of_infinite`: infinitely many separated
  indices.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Theorem 6.11 and Problem 6.4.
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
    (hα : α ≤ 1 / 4) {A : Set T} {N : Finset T} (hN : N.Nonempty)
    (hsep : (N : Set T).Pairwise fun s t => ε < dist s t) {b : ℝ≥0∞} (hb : b ≠ ∞)
    {G : N → Finset T} (hG : ∀ s, (G s).Nonempty)
    (hGA : ∀ s, (G s : Set T) ⊆ A ∩ Metric.closedBall (s : T) (α * ε))
    (hbG : ∀ s, b.toReal ≤ ∫ ω, (G s).sup' (hG s) (fun t => X t ω) ∂P) :
    ENNReal.ofReal (1 / 16 * ε * √(log N.card)) + b ≤ expectedSup X P A := by
  classical
  have : Nonempty N := hN.to_subtype
  have hball (s : N) (t : T) (ht : t ∈ G s) : dist t s ≤ ε / 4 :=
    (hGA s ht).2.trans (by nlinarith)
  have key := hX.mul_sqrt_log_card_add_le_integral_sup'_biUnion h0 hG (fun s : N => (s : T))
    (by positivity : 0 ≤ ε / 4) (fun s t ht => (hd t s).symm.trans_le (hball s t ht))
    (fun s s' hss' t ht t' ht' => by
      rw [← hd]
      have h1 := hsep s.property s'.property (Subtype.coe_injective.ne hss')
      have h2 := dist_triangle4 (s : T) t t' s'
      rw [dist_comm (s : T) t] at h2
      linarith [hball s t ht, hball s' t' ht']) hbG
  rw [Fintype.card_coe] at key
  have hlog := mul_le_mul_of_nonneg_left (two_div_three_mul_sqrt_log_le N.card)
    (by positivity : 0 ≤ ε / 4)
  have hlog0 : 0 ≤ ε * √(log N.card) := by positivity
  rw [← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_iSup₂_of_le _
    (Finset.univ_nonempty.biUnion fun s _ => hG s) (le_iSup_of_le ?_ le_rfl))
  intro t ht
  obtain ⟨s, -, hts⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ht)
  exact (hGA s hts).1

/-- **The super-Sudakov inequality** (van Handel, Theorem 6.11 and Problem 6.4). Let the points of a
finite set `N ⊆ A` be at mutual distance more than `ε` for the canonical distance of a centred
Gaussian process. Then

`E sup_A X ≥ ε / 16 * √(log |N|) + min_{s ∈ N} E sup_{A ∩ B(s, α ε)} X` for every `α ≤ 1 / 4`.

Sudakov's inequality is the case in which the second term is replaced by `0`. -/
theorem hasSeparatedGrowthAt_expectedSup [PseudoMetricSpace T] (hX : IsGaussianProcess X P)
    (h0 : ∀ t, P[X t] = 0) (hd : ∀ s t, dist s t = canonicalDist X P s t) {ε α : ℝ} (hε : 0 < ε)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 4) :
    Metric.HasSeparatedGrowthAt (expectedSup X P) (1 / 16) α ε := by
  intro A N hN hNA hsep b hb
  have := hX.isProbabilityMeasure
  have hint (t : T) : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
  have hmem (s : N) : (s : T) ∈ A ∩ Metric.closedBall (s : T) (α * ε) :=
    ⟨hNA s.property, Metric.mem_closedBall_self (by positivity)⟩
  have hstep {b' : ℝ≥0∞} (hb' : b' ≠ ∞) {G : N → Finset T} (hG : ∀ s, (G s).Nonempty) :=
    ofReal_add_le_expectedSup hX h0 hd hε hα (A := A) hN hsep hb' hG
  have hzero := hstep (b' := 0) ENNReal.zero_ne_top (fun s => Finset.singleton_nonempty (s : T))
    (fun s => by simpa using hmem s) fun s => by simp [h0]
  rw [add_zero] at hzero
  rw [add_comm]
  refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hzero).1
    (le_of_forall_lt_imp_le_of_dense fun b' hb' => ?_)
  refine (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top hzero).2 ?_
  rw [add_comm]
  have hF (s : N) : ∃ F : Finset T, ∃ hF : F.Nonempty,
      (F : Set T) ⊆ A ∩ Metric.closedBall (s : T) (α * ε) ∧
        b' < ENNReal.ofReal (∫ ω, F.sup' hF (fun t => X t ω) ∂P) := by
    have h1 := hb'.trans_le (hb s s.property)
    simp only [expectedSup_def, lt_iSup_iff] at h1
    obtain ⟨F, hF, hFA, hlt⟩ := h1
    exact ⟨F, hF, hFA, hlt⟩
  choose G hG hGA hlt using hF
  exact hstep hb'.ne_top hG hGA fun s =>
    ((ENNReal.lt_ofReal_iff_toReal_lt hb'.ne_top).1 (hlt s)).le

/-- **Infinitely many separated indices.** If infinitely many indices of a centred Gaussian process
have mutual canonical distances of at least `ε > 0`, then the expected supremum is infinite. -/
theorem expectedSup_eq_top_of_infinite (hX : IsGaussianProcess X P) (h0 : ∀ t, P[X t] = 0)
    {A : Set T} (hA : A.Infinite) {ε : ℝ} (hε : 0 < ε)
    (hsep : A.Pairwise fun s t => ε ≤ canonicalDist X P s t) : expectedSup X P A = ∞ := by
  have h (n : ℕ) : ENNReal.ofReal (ε * √(log (n + 1 : ℕ) / (2 * Real.pi * log 2))) ≤
      expectedSup X P A := by
    obtain ⟨F, hFA, hF⟩ := hA.exists_subset_card_eq (n + 1)
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    rw [← hF]
    exact (ENNReal.ofReal_le_ofReal (hX.mul_sqrt_log_card_div_le_integral_sup' h0 hne
      fun s hs t ht => hsep (hFA hs) (hFA ht))).trans
        (ofReal_integral_sup'_le_expectedSup hne hFA)
  have hc : 0 < 2 * Real.pi * log 2 := by
    have := Real.log_pos one_lt_two
    positivity
  have hlim : Filter.Tendsto (fun n : ℕ => ε * √(log (n + 1 : ℕ) / (2 * Real.pi * log 2)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1))).atTop_div_const hc)).const_mul_atTop hε
  exact top_le_iff.1 (le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp hlim) h)

end ProbabilityTheory.IsGaussianProcess

end
