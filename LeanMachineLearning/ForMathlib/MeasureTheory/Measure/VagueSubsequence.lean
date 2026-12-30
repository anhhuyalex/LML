/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.Vague.Limit
import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Vague convergence through subsequences

A sequence in a compact space converges as soon as all its convergent subsequences have the same
limit. This applies to probability measures on a compact metrizable space with weak convergence. On
a space that is only locally compact, a sequence of probability measures need not have any weakly
convergent subsequence, because the mass may escape to infinity. It always has a vaguely convergent
subsequence, whose limit has mass at most one, and the sequence converges vaguely as soon as all
these limits agree.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_strictMono_tendsto_eq`: weak convergence on a
  compact space through subsequences.
* `MeasureTheory.hasVagueLimit_dirac_zero`: point masses escaping to infinity converge vaguely
  to `0`.
* `MeasureTheory.not_tendsto_diracProba_of_tendsto_cocompact`: they have no weak limit.
* `MeasureTheory.exists_strictMono_hasVagueLimit`: a sequence of probability measures has a vaguely
  convergent subsequence.
* `MeasureTheory.hasVagueLimit_of_forall_eq`, `MeasureTheory.hasVagueLimit_of_forall_strictMono`:
  vague convergence from the uniqueness of the subsequential limits.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.4.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}

/-- **Weak convergence on a compact space through subsequences** (van Handel, Problem 9.4(a)). -/
theorem ProbabilityMeasure.tendsto_of_forall_strictMono_tendsto_eq [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [BorelSpace X] {σ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν', Tendsto (σ ∘ φ) atTop (𝓝 ν') → ν' = ν) :
    Tendsto σ atTop (𝓝 ν) :=
  _root_.tendsto_of_forall_strictMono_tendsto_eq h

/-- **Mass can escape to infinity.** If `x i` leaves every compact set, then the point masses at
`x i` converge vaguely to `0`. -/
theorem hasVagueLimit_dirac_zero [T2Space X] [OpensMeasurableSpace X] {x : ι → X}
    (hx : Tendsto x l (cocompact X)) : HasVagueLimit (fun i ↦ Measure.dirac (x i)) l 0 where
  le_liminf _ := by simp
  limsup_le hK := by
    refine (limsup_le_of_le (by isBoundedDefault) ?_ : _ ≤ (0 : ℝ≥0∞)).trans zero_le
    filter_upwards [hx.eventually hK.compl_mem_cocompact] with i hi
    rw [Measure.dirac_apply' _ hK.measurableSet, indicator_of_notMem hi]

/-- **A sequence of probability measures without a weakly convergent subsequence** (van Handel,
Problem 9.4(b)): if `x i` leaves every compact set along a filter, then the point masses at `x i` do
not converge weakly along this filter. -/
theorem not_tendsto_diracProba_of_tendsto_cocompact [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] [l.NeBot]
    {x : ι → X} (hx : Tendsto x l (cocompact X)) (ν : ProbabilityMeasure X) :
    ¬Tendsto (fun i ↦ diracProba (x i)) l (𝓝 ν) := by
  intro h
  have h0 {K : Set X} (hK : IsCompact K) : (ν : Measure X) (interior K) = 0 := by
    refine le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
      isOpen_interior).trans ?_) zero_le
    refine (liminf_le_liminf (.of_forall fun i ↦ measure_mono interior_subset)).trans ?_
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      ((hasVagueLimit_dirac_zero hx).limsup_le hK)
  let K : CompactExhaustion X := default
  have h1 : (ν : Measure X) univ = 0 := by
    refine measure_mono_null (fun x _ ↦ mem_iUnion.2 ⟨K.find x + 1, ?_⟩)
      (measure_iUnion_null fun n ↦ h0 (K.isCompact n))
    exact K.subset_interior_succ _ (K.mem_find x)
  simp at h1

variable {μ : ι → Measure X}

/-- A vague limit along `l` is a vague limit along every reparametrization that tends to `l`. -/
theorem HasVagueLimit.comp {ν : Measure X} (h : HasVagueLimit μ l ν) {κ : Type*} {l' : Filter κ}
    {u : κ → ι} (hu : Tendsto u l' l) : HasVagueLimit (μ ∘ u) l' ν :=
  have h' := h.mono hu
  ⟨h'.le_liminf, h'.limsup_le⟩

/-- A countably generated filter on `ℕ` that is finer than `atTop` contains a subsequence. -/
private theorem exists_strictMono_tendsto_of_le_atTop {l : Filter ℕ} [l.NeBot]
    [l.IsCountablyGenerated] (hl : l ≤ atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto φ atTop l := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨φ, hφ, hφ'⟩ := strictMono_subseq_of_tendsto_atTop (hu.mono_right hl)
  exact ⟨u ∘ φ, hφ', hu.comp hφ.tendsto_atTop⟩

variable [T2Space X] [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- **Vague compactness for sequences** (van Handel, Problem 9.4(c)): every sequence of probability
measures on a locally compact second countable space has a vaguely convergent subsequence, and the
limit has mass at most one. -/
theorem exists_strictMono_hasVagueLimit (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ ∧ ν univ ≤ 1 ∧ ν.Regular ∧
      HasVagueLimit (μ ∘ φ) atTop ν := by
  obtain ⟨l', ν, hn, hl, hm, hc, hr, hv⟩ := exists_hasVagueLimit μ atTop
  have := hc inferInstance
  obtain ⟨φ, hφ, hφ'⟩ := exists_strictMono_tendsto_of_le_atTop hl
  exact ⟨φ, ν, hφ, hm, hr, hv.comp hφ'⟩

/-- **Vague convergence from the uniqueness of the limits along finer filters.** -/
theorem hasVagueLimit_of_forall_eq [∀ i, IsProbabilityMeasure (μ i)] [l.IsCountablyGenerated]
    {ν : Measure X} (h : ∀ (l' : Filter ι) (ν' : Measure X), l'.NeBot → l' ≤ l →
      l'.IsCountablyGenerated → ν' univ ≤ 1 → ν'.Regular → HasVagueLimit μ l' ν' → ν' = ν) :
    HasVagueLimit μ l ν := by
  have key {p : ι → Prop} (hp : ∃ᶠ i in l, p i) :
      ∃ l' : Filter ι, l'.NeBot ∧ (∀ᶠ i in l', p i) ∧ HasVagueLimit μ l' ν := by
    have : (l ⊓ 𝓟 {i | p i}).NeBot := frequently_iff_neBot.1 hp
    obtain ⟨l', ν', hn, hl, hm, hc, hr, hv⟩ := exists_hasVagueLimit μ (l ⊓ 𝓟 {i | p i})
    exact ⟨l', hn, le_principal_iff.1 (hl.trans inf_le_right),
      h l' ν' hn (hl.trans inf_le_left) (hc inferInstance) hm hr hv ▸ hv⟩
  constructor
  · intro U hU
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    refine hcd.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    by_contra hf
    obtain ⟨l', hn, hp, hv⟩ := key (not_eventually.1 hf)
    refine hd.not_ge ((hv.le_liminf hU).trans (liminf_le_of_frequently_le ?_))
    exact (hp.mono fun i hi ↦ (not_le.1 hi).le).frequently
  · intro K hK
    refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨d, hd, hdc⟩ := exists_between hc
    refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt hdc
    by_contra hf
    obtain ⟨l', hn, hp, hv⟩ := key (not_eventually.1 hf)
    refine hd.not_ge (le_trans (le_limsup_of_frequently_le ?_) (hv.limsup_le hK))
    exact (hp.mono fun i hi ↦ (not_le.1 hi).le).frequently

/-- **Vague convergence through subsequences** (van Handel, Problem 9.4(d)): if all vaguely
convergent subsequences of a sequence of probability measures have the same limit `ν`, then the
sequence converges vaguely to `ν`. -/
theorem hasVagueLimit_of_forall_strictMono {μ : ℕ → Measure X} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure X} (h : ∀ (φ : ℕ → ℕ) (ν' : Measure X), StrictMono φ → ν' univ ≤ 1 →
      ν'.Regular → HasVagueLimit (μ ∘ φ) atTop ν' → ν' = ν) : HasVagueLimit μ atTop ν := by
  refine hasVagueLimit_of_forall_eq fun l' ν' hn hl hc hm hr hv ↦ ?_
  obtain ⟨φ, hφ, hφ'⟩ := exists_strictMono_tendsto_of_le_atTop hl
  exact h φ ν' hφ hm hr (hv.comp hφ')

end MeasureTheory
