/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Sequences

/-!
# Helly-type subsequence selection for monotone functions

Let `μ` be a σ-finite measure on `ℝ` concentrated on a closed interval `[a, b]`, and let
`d : ℕ → ℝ → ℝ` be a sequence of functions that are nondecreasing on `[a, b]` and uniformly
bounded in `[c, B]`. Then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a
nondecreasing function `g : ℝ → ℝ` on `[a, b]` with values in `[c, B]` such that
`d (φ m) x → g x` for `μ`-almost every `x`.

The proof applies Tychonoff compactness on a countable dense subset of `[a, b]` together with the
at most countably many atoms of `μ`, extends the limit monotonically, and uses the countability of
the discontinuities of a monotone function.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MeasureTheory

/-- **Helly selection with atoms.** Given a σ-finite measure `μ` supported on `[a, b]` and a
sequence of functions `d m` that are nondecreasing on `[a, b]` with values in `[c, B]`, there is a
strictly increasing subsequence `φ` and a function `g`, nondecreasing on `[a, b]` with values in
`[c, B]`, such that `d (φ m) x → g x` for `μ`-almost every `x`. -/
theorem exists_subseq_monotoneOn_tendsto_ae {μ : Measure ℝ} [SigmaFinite μ]
    {a b c B : ℝ} (hab : a ≤ b) (hcB : c ≤ B)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    {d : ℕ → ℝ → ℝ} (hmono : ∀ m, MonotoneOn (d m) (Icc a b))
    (hbd : ∀ m, ∀ x ∈ Icc a b, d m x ∈ Icc c B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ MonotoneOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, g x ∈ Icc c B) ∧
      ∀ᵐ x ∂μ, Tendsto (fun m => d (φ m) x) atTop (𝓝 (g x)) := by
  let S : Set ℝ := ({a, b} ∪ (Set.range (fun q : ℚ => (q : ℝ)) ∩ Icc a b)) ∪ {x | μ {x} ≠ 0}
  have h_atoms : {x : ℝ | μ {x} ≠ 0}.Countable := by
    have hsub : {x : ℝ | μ {x} ≠ 0} ⊆
        ⋃ n : ℕ, {x : ℝ | μ (spanningSets μ n ∩ {x}) ≠ 0} := fun x hx => by
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h
      have hunion : {x} = ⋃ n : ℕ, spanningSets μ n ∩ {x} := by
        rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
      exact hx (hunion ▸ measure_iUnion_null h)
    refine (Set.countable_iUnion fun n => ?_).mono hsub
    let ν := μ.restrict (spanningSets μ n)
    have hfin : IsFiniteMeasure ν := ⟨by
      simp only [ν, Measure.restrict_apply_univ]
      exact measure_spanningSets_lt_top μ n⟩
    have hsub_n : {x : ℝ | μ (spanningSets μ n ∩ {x}) ≠ 0} ⊆
        ⋃ k : ℕ, {x : ℝ | ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν {x}} := fun x hx => by
      have hpos : 0 < ν {x} := pos_iff_ne_zero.2 fun h0 => by
        rw [Measure.restrict_apply (measurableSet_singleton x), inter_comm] at h0
        exact hx h0
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      refine mem_iUnion.2 ⟨k, ?_⟩
      exact (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ k)).trans hk.le
    refine (Set.countable_iUnion fun k => ?_).mono hsub_n
    refine Set.Finite.countable ?_
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.floor ((ν univ).toReal * ((k : ℝ) + 1)) + 1)
    have hdisj : Set.Pairwise (F : Set ℝ) fun x y => Disjoint ({x} : Set ℝ) {y} :=
      fun _ _ _ _ hxy => Set.disjoint_singleton.2 hxy
    have hsum : (F.card : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν univ :=
      calc (F.card : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹
          = ∑ _x ∈ F, ((k : ℝ≥0∞) + 1)⁻¹ := by simp
        _ ≤ ∑ x ∈ F, ν {x} := Finset.sum_le_sum fun x hx => hF_sub hx
        _ = ν (⋃ x ∈ F, {x}) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_singleton _).symm
        _ ≤ ν univ := measure_mono (subset_univ _)
    have hsum_r : (F.card : ℝ) * ((k : ℝ) + 1)⁻¹ ≤ (ν univ).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top ν univ) hsum
      have hkpos : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
      have hktop : ((k : ℝ≥0∞) + 1) ≠ ∞ := by finiteness
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    have hlt := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1
      (by simpa [div_eq_mul_inv] using hsum_r)
    have := Nat.lt_floor_add_one ((ν univ).toReal * ((k : ℝ) + 1))
    have : (F.card : ℝ) = (Nat.floor ((ν univ).toReal * ((k : ℝ) + 1)) : ℝ) + 1 := by
      exact_mod_cast hF_card
    linarith
  have hS_count : S.Countable :=
    (((Set.countable_singleton a).union (Set.countable_singleton b)).union
      ((Set.countable_range _).mono Set.inter_subset_left)).union h_atoms
  have hS_sub : S ∩ Icc a b ⊆ Icc a b := Set.inter_subset_right
  let T : Set ℝ := S ∩ Icc a b
  have hT_count : T.Countable := hS_count.mono Set.inter_subset_left
  have ha_mem : a ∈ T := ⟨Or.inl (Or.inl (Or.inl rfl)), ⟨le_rfl, hab⟩⟩
  have hb_mem : b ∈ T := ⟨Or.inl (Or.inl (Or.inr rfl)), ⟨hab, le_rfl⟩⟩
  -- Diagonal extraction via compactness of `T → Icc c B`
  have : Countable T := hT_count.to_subtype
  let seq : ℕ → (T → Icc c B) := fun m t => ⟨d m t.1, hbd m t.1 t.2.2⟩
  obtain ⟨lim, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := seq) (fun _ => mem_univ _)
  have hlim_pt : ∀ t : T, Tendsto (fun m => d (φ m) t.1) atTop (𝓝 (lim t).1) := fun t =>
    continuous_subtype_val.tendsto (lim t) |>.comp ((continuous_apply t).tendsto lim |>.comp hlim)
  have hlim_mono : ∀ {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T), x ≤ y →
      (lim ⟨x, hx⟩).1 ≤ (lim ⟨y, hy⟩).1 := fun {x y} hx hy hxy =>
    le_of_tendsto_of_tendsto (hlim_pt ⟨x, hx⟩) (hlim_pt ⟨y, hy⟩)
      (.of_forall fun m => hmono (φ m) hx.2 hy.2 hxy)
  -- Extend monotonically from `T` to `[a, b]`
  let g : ℝ → ℝ := fun x => sSup {y | ∃ t : T, t.1 ≤ x ∧ y = (lim t).1}
  have hset_ne : ∀ x ∈ Icc a b, {y | ∃ t : T, t.1 ≤ x ∧ y = (lim t).1}.Nonempty :=
    fun x hx => ⟨(lim ⟨a, ha_mem⟩).1, ⟨a, ha_mem⟩, hx.1, rfl⟩
  have hset_bdd : ∀ x, BddAbove {y | ∃ t : T, t.1 ≤ x ∧ y = (lim t).1} :=
    fun x => ⟨B, fun _ ⟨t, _, hy⟩ => hy ▸ (lim t).2.2⟩
  have hg_eq : ∀ t : T, g t.1 = (lim t).1 := fun t =>
    le_antisymm (csSup_le (hset_ne t.1 t.2.2) fun _ ⟨s, hsx, hy⟩ =>
      hy ▸ hlim_mono s.2 t.2 hsx)
      (le_csSup (hset_bdd t.1) ⟨t, le_rfl, rfl⟩)
  have hg_mono : MonotoneOn g (Icc a b) := fun x hx y hy hxy =>
    csSup_le_csSup (hset_bdd y) (hset_ne x hx) fun _ ⟨t, htx, hz⟩ => ⟨t, htx.trans hxy, hz⟩
  have hg_bd : ∀ x ∈ Icc a b, g x ∈ Icc c B := fun x hx =>
    ⟨(lim ⟨a, ha_mem⟩).2.1.trans (by rw [← hg_eq ⟨a, ha_mem⟩]; exact hg_mono ha_mem.2 hx hx.1),
      csSup_le (hset_ne x hx) fun _ ⟨t, _, hy⟩ => hy ▸ (lim t).2.2⟩
  -- Countably many discontinuities of the monotone extension `g`
  let g_ext : ℝ → ℝ := fun x => if x < a then c else if x ≤ b then g x else B
  have hg_ext_mono : Monotone g_ext := fun x y hxy => by
    dsimp only [g_ext]
    by_cases hx1 : x < a
    · simp only [hx1, ↓reduceIte]
      by_cases hy1 : y < a
      · simp [hy1]
      · simp only [hy1, ↓reduceIte]
        by_cases hy2 : y ≤ b
        · simp only [hy2, ↓reduceIte]
          exact (hg_bd y ⟨le_of_not_gt hy1, hy2⟩).1
        · simp [hy2, hcB]
    · simp only [hx1, ↓reduceIte]
      have hy1 : ¬ y < a := not_lt.2 ((le_of_not_gt hx1).trans hxy)
      simp only [hy1, ↓reduceIte]
      by_cases hx2 : x ≤ b
      · simp only [hx2, ↓reduceIte]
        by_cases hy2 : y ≤ b
        · simp only [hy2, ↓reduceIte]
          exact hg_mono ⟨le_of_not_gt hx1, hx2⟩ ⟨le_of_not_gt hy1, hy2⟩ hxy
        · simp [hy2, (hg_bd x ⟨le_of_not_gt hx1, hx2⟩).2]
      · simp [hx2, not_le.2 ((lt_of_not_ge hx2).trans_le hxy)]
  let E : Set ℝ := (Icc a b \ T) ∩ {x | ¬ ContinuousAt g_ext x}
  have hE_count : E.Countable := hg_ext_mono.countable_not_continuousAt.mono Set.inter_subset_right
  have hE_null : μ E = 0 := by
    have hEq : E = ⋃ x ∈ E, ({x} : Set ℝ) := by ext x; simp
    rw [hEq, (measure_biUnion_null_iff hE_count)]
    intro x hx
    have hx_not_atom : x ∉ {y | μ {y} ≠ 0} := fun h => hx.1.2 ⟨Or.inr h, hx.1.1⟩
    simpa [Set.mem_ofPred_eq] using hx_not_atom
  refine ⟨φ, g, hφ, hg_mono, hg_bd, ?_⟩
  filter_upwards [hμ, compl_mem_ae_iff.2 hE_null] with x hxI hxE
  by_cases hxT : x ∈ T
  · rw [hg_eq ⟨x, hxT⟩]; exact hlim_pt ⟨x, hxT⟩
  · have hcont : ContinuousAt g_ext x := by
      by_contra hnc
      exact hxE ⟨⟨hxI, hxT⟩, hnc⟩
    have hax : a < x := lt_of_le_of_ne hxI.1 fun h => hxT (h ▸ ha_mem)
    have hxb : x < b := lt_of_le_of_ne hxI.2 fun h => hxT (h ▸ hb_mem)
    have hge_x : g_ext x = g x := by simp [g_ext, not_lt.2 hxI.1, hxI.2]
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (max_lt hax (sub_lt_self x hδ))
    obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_min hxb (lt_add_of_pos_right x hδ))
    have hq₁I : (q₁ : ℝ) ∈ Icc a b := ⟨(le_max_left _ _).trans hq₁l.le, (hq₁r.trans hxb).le⟩
    have hq₂I : (q₂ : ℝ) ∈ Icc a b := ⟨(hax.trans hq₂l).le, hq₂r.le.trans (min_le_left _ _)⟩
    have hq₁T : (q₁ : ℝ) ∈ T := ⟨Or.inl (Or.inr ⟨⟨q₁, rfl⟩, hq₁I⟩), hq₁I⟩
    have hq₂T : (q₂ : ℝ) ∈ T := ⟨Or.inl (Or.inr ⟨⟨q₂, rfl⟩, hq₂I⟩), hq₂I⟩
    have hdist1 : |g (q₁ : ℝ) - g x| < ε := by
      have := hball (x := (q₁ : ℝ)) (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq₁r)]
        linarith [(le_max_right a (x - δ)).trans_lt hq₁l])
      simpa [Real.dist_eq, hge_x, g_ext, not_lt.2 hq₁I.1, hq₁I.2] using this
    have hdist2 : |g (q₂ : ℝ) - g x| < ε := by
      have := hball (x := (q₂ : ℝ)) (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq₂l)]
        linarith [hq₂r.trans_le (min_le_right b (x + δ))])
      simpa [Real.dist_eq, hge_x, g_ext, not_lt.2 hq₂I.1, hq₂I.2] using this
    have h1 : ∀ᶠ m in atTop, g x - ε < d (φ m) (q₁ : ℝ) := by
      have := hlim_pt ⟨(q₁ : ℝ), hq₁T⟩
      rw [← hg_eq ⟨(q₁ : ℝ), hq₁T⟩] at this
      exact this.eventually (lt_mem_nhds (by linarith [(abs_lt.1 hdist1).1]))
    have h2 : ∀ᶠ m in atTop, d (φ m) (q₂ : ℝ) < g x + ε := by
      have := hlim_pt ⟨(q₂ : ℝ), hq₂T⟩
      rw [← hg_eq ⟨(q₂ : ℝ), hq₂T⟩] at this
      exact this.eventually (gt_mem_nhds (by linarith [(abs_lt.1 hdist2).2]))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨N, fun m hm => by
      rw [Real.dist_eq, abs_lt]
      have hlo := (hN m hm).1.trans_le (hmono (φ m) hq₁I hxI hq₁r.le)
      have hhi := (hmono (φ m) hxI hq₂I hq₂l.le).trans_lt (hN m hm).2
      exact ⟨by linarith, by linarith⟩⟩

end MeasureTheory
