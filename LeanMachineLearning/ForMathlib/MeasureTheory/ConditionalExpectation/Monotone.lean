/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.MonotoneExtension
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The conditional expectation of a monotone function given a monotone function

Let `q` and `h` be two nondecreasing functions on a linear order with a finite measure. The
conditional expectation of `h` given `q` is a nondecreasing function of `q`. It averages `h` over
the intervals on which `q` is constant. So its integrals over the upper half-lines are at most those
of `h`.

## Main results

* `MeasureTheory.ae_le_condExp_of_ae_le`, `MeasureTheory.ae_condExp_le_of_ae_le`: bounds of the
  conditional expectation by functions that are measurable for the smaller `σ`-algebra.
* `MeasureTheory.ae_condExp_le_of_forall_mem_le`, `MeasureTheory.ae_le_condExp_of_forall_mem_le`:
  bounds of the conditional expectation on a set of the smaller `σ`-algebra.
* `MeasureTheory.exists_monotone_comp_ae_eq_condExp`: the conditional expectation is `H ∘ q` with a
  nondecreasing `H`.
* `MeasureTheory.setIntegral_Ioi_le_of_ae_eq_condExp`: the inequality of the tail integrals.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {α : Type*} {m mα : MeasurableSpace α} {μ : Measure α} {h : α → ℝ} {S : Set α} {b : ℝ}

/-- A lower bound `A` of `h` is a lower bound of the conditional expectation, if `A` is measurable
for the smaller `σ`-algebra. The function `A` need not be integrable. -/
theorem ae_le_condExp_of_ae_le (hm : m ≤ mα) [SigmaFinite (μ.trim hm)] (hi : Integrable h μ)
    {A : α → ℝ} (hA : StronglyMeasurable[m] A) (hle : A ≤ᵐ[μ] h) : A ≤ᵐ[μ] μ[h | m] := by
  have hs : MeasurableSet[m] {x | (μ[h | m]) x < A x} :=
    measurableSet_lt stronglyMeasurable_condExp.measurable hA.measurable
  have h0 : ∫ x in {x | (μ[h | m]) x < A x}, (h - μ[h | m]) x ∂μ = 0 := by
    rw [integral_sub' hi.integrableOn integrable_condExp.integrableOn, setIntegral_condExp hm hi hs,
      sub_self]
  rw [integral_eq_zero_iff_of_nonneg_ae _ (hi.sub integrable_condExp).integrableOn] at h0
  · filter_upwards [(ae_restrict_iff' (hm _ hs)).1 h0, hle] with x h1 h2
    by_contra h3
    exact h3 (h2.trans (sub_eq_zero.1 (h1 (not_le.1 h3))).le)
  · exact (ae_restrict_iff' (hm _ hs)).2
      (hle.mono fun x h1 h2 => sub_nonneg.2 ((le_of_lt h2).trans h1))

/-- An upper bound `A` of `h` is an upper bound of the conditional expectation, if `A` is measurable
for the smaller `σ`-algebra. The function `A` need not be integrable. -/
theorem ae_condExp_le_of_ae_le (hm : m ≤ mα) [SigmaFinite (μ.trim hm)] (hi : Integrable h μ)
    {A : α → ℝ} (hA : StronglyMeasurable[m] A) (hle : h ≤ᵐ[μ] A) : μ[h | m] ≤ᵐ[μ] A := by
  filter_upwards [ae_le_condExp_of_ae_le hm hi.neg hA.neg (hle.mono fun _ hx => neg_le_neg hx),
    condExp_neg h m (μ := μ)] with x h1 h2
  rw [h2] at h1
  exact neg_le_neg_iff.1 h1

/-- An upper bound of a function on a set of the smaller `σ`-algebra is a bound of the conditional
expectation on this set. -/
theorem ae_condExp_le_of_forall_mem_le [IsFiniteMeasure μ] (hm : m ≤ mα) (hi : Integrable h μ)
    (hS : MeasurableSet[m] S) (hb : ∀ x ∈ S, h x ≤ b) : ∀ᵐ x ∂μ, x ∈ S → (μ[h | m]) x ≤ b := by
  have h1 : μ[S.indicator h | m] ≤ᵐ[μ] μ[S.indicator fun _ => b | m] :=
    condExp_mono (hi.indicator (hm _ hS)) ((integrable_const b).indicator (hm _ hS))
      (ae_of_all _ fun x => indicator_le_indicator' (hb x))
  filter_upwards [h1, condExp_indicator hi hS, condExp_indicator (integrable_const b) hS]
    with x h2 h3 h4 hx
  rwa [h3, h4, indicator_of_mem hx, indicator_of_mem hx, condExp_const hm] at h2

/-- A lower bound of a function on a set of the smaller `σ`-algebra is a bound of the conditional
expectation on this set. -/
theorem ae_le_condExp_of_forall_mem_le [IsFiniteMeasure μ] (hm : m ≤ mα) (hi : Integrable h μ)
    (hS : MeasurableSet[m] S) (hb : ∀ x ∈ S, b ≤ h x) : ∀ᵐ x ∂μ, x ∈ S → b ≤ (μ[h | m]) x := by
  filter_upwards [ae_condExp_le_of_forall_mem_le hm hi.neg hS fun x hx => neg_le_neg (hb x hx),
    condExp_neg h m (μ := μ)] with x h1 h2 hx
  have := h1 hx
  rw [h2, Pi.neg_apply] at this
  exact neg_le_neg_iff.1 this

variable [LinearOrder α] {q : α → ℝ} {a : ℝ}

/-- **The conditional expectation of a nondecreasing function given a nondecreasing function** `q`
is a nondecreasing function of `q`. -/
theorem exists_monotone_comp_ae_eq_condExp [IsFiniteMeasure μ] (hq : Monotone q)
    (hqm : Measurable q) (hh : Monotone h) (hhm : AEStronglyMeasurable h μ) (hab : a ≤ b)
    (hb : ∀ x, h x ∈ Icc a b) : ∃ H : ℝ → ℝ, Monotone H ∧ (∀ v, H v ∈ Icc a b) ∧
      μ[h | MeasurableSpace.comap q inferInstance] =ᵐ[μ] H ∘ q := by
  have hm := hqm.comap_le
  have hi : Integrable h μ := .of_mem_Icc a b hhm.aemeasurable (ae_of_all _ hb)
  obtain ⟨G, -, hG⟩ := (stronglyMeasurable_condExp (f := h) (μ := μ)
    (m := MeasurableSpace.comap q inferInstance)).measurable.exists_eq_measurable_comp
  have hsplit (c : ℝ) : ∃ B : ℝ, (∀ x, q x ≤ c → (∃ y, c < q y) → h x ≤ B) ∧
      ∀ y, c < q y → (∃ x, q x ≤ c) → B ≤ h y := by
    have hle {x y : α} (hx : q x ≤ c) (hy : c < q y) : h x ≤ h y :=
      hh (le_of_not_ge fun hyx => absurd (hq hyx) (not_le.2 (hx.trans_lt hy)))
    exact ⟨sSup (h '' {x | q x ≤ c}), fun x hx ⟨y, hy⟩ => le_csSup
      ⟨h y, forall_mem_image.2 fun z hz => hle hz hy⟩ (mem_image_of_mem h hx), fun y hy ⟨x, hx⟩ =>
        csSup_le ⟨h x, mem_image_of_mem h hx⟩ (forall_mem_image.2 fun z hz => hle hz hy)⟩
  choose B hB hB' using hsplit
  have h1 (c : ℚ) : ∀ᵐ x ∂μ, (q x ≤ c → (∃ y, c < q y) → G (q x) ≤ B c) ∧
      (c < q x → (∃ y, q y ≤ c) → B c ≤ G (q x)) := by
    rw [Filter.eventually_and]
    constructor
    · by_cases hy : ∃ y, (c : ℝ) < q y
      · filter_upwards [ae_condExp_le_of_forall_mem_le hm hi (S := q ⁻¹' Iic (c : ℝ))
          ⟨_, measurableSet_Iic, rfl⟩ fun x hx => hB c x hx hy] with x hx h2 _
        simpa only [hG, Function.comp_apply] using hx h2
      · exact ae_of_all _ fun x _ h3 => absurd h3 hy
    · by_cases hy : ∃ y, q y ≤ c
      · filter_upwards [ae_le_condExp_of_forall_mem_le hm hi (S := q ⁻¹' Ioi (c : ℝ))
          ⟨_, measurableSet_Ioi, rfl⟩ fun x hx => hB' c x hx hy] with x hx h2 _
        simpa only [hG, Function.comp_apply] using hx h2
      · exact ae_of_all _ fun x _ h3 => absurd h3 hy
  have h2 : ∀ᵐ x ∂μ, G (q x) ∈ Icc a b := by
    filter_upwards [ae_le_condExp_of_forall_mem_le hm hi MeasurableSet.univ fun x _ => (hb x).1,
      ae_condExp_le_of_forall_mem_le hm hi MeasurableSet.univ fun x _ => (hb x).2] with x h3 h4
    simpa only [hG, Function.comp_apply, mem_Icc] using And.intro (h3 trivial) (h4 trivial)
  set E := {x | (∀ c : ℚ, (q x ≤ c → (∃ y, c < q y) → G (q x) ≤ B c) ∧
    (c < q x → (∃ y, q y ≤ c) → B c ≤ G (q x))) ∧ G (q x) ∈ Icc a b}
  have hmono : MonotoneOn G (q '' E) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rcases hxy.eq_or_lt with h3 | h3
    · rw [h3]
    obtain ⟨c, hc, hc'⟩ := exists_rat_btwn h3
    exact ((hx.1 c).1 hc.le ⟨y, hc'⟩).trans ((hy.1 c).2 hc' ⟨x, hc.le⟩)
  obtain ⟨H, hH, hHab, hHG⟩ := hmono.exists_monotone_extension_mem_Icc hab
    (forall_mem_image.2 fun x hx => hx.2)
  refine ⟨H, hH, hHab, ?_⟩
  filter_upwards [ae_all_iff.2 h1, h2] with x h3 h4
  rw [hG, Function.comp_apply, Function.comp_apply, hHG ⟨x, ⟨h3, h4⟩, rfl⟩]

/-- **The tail integrals of the conditional expectation** of a nondecreasing function `h` given a
nondecreasing function `q` are at most those of `h`. -/
theorem setIntegral_Ioi_le_of_ae_eq_condExp [IsFiniteMeasure μ] (hq : Monotone q)
    (hqm : Measurable q) (hh : Monotone h) (hi : Integrable h μ) {H : ℝ → ℝ}
    (hH : μ[h | MeasurableSpace.comap q inferInstance] =ᵐ[μ] H ∘ q) {s : α}
    (hs : MeasurableSet (Ioi s)) : ∫ x in Ioi s, H (q x) ∂μ ≤ ∫ x in Ioi s, h x ∂μ := by
  have hHi : Integrable (H ∘ q) μ := integrable_condExp.congr hH
  have heq {A : Set ℝ} (hA : MeasurableSet A) :
      ∫ x in q ⁻¹' A, H (q x) ∂μ = ∫ x in q ⁻¹' A, h x ∂μ := by
    rw [← setIntegral_condExp hqm.comap_le hi ⟨A, hA, rfl⟩]
    exact setIntegral_congr_ae (hqm hA) (hH.mono fun x hx _ => hx.symm)
  have hHi' {A : Set α} : IntegrableOn (fun x => H (q x)) A μ := hHi.integrableOn
  have hdisj' : Disjoint (q ⁻¹' {q s} ∩ Ioi s) (q ⁻¹' {q s} ∩ (Ioi s)ᶜ) :=
    disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  have hv : MeasurableSet (q ⁻¹' {q s}) := hqm (measurableSet_singleton _)
  have hw : MeasurableSet (q ⁻¹' Ioi (q s)) := hqm measurableSet_Ioi
  have hdisj : Disjoint (q ⁻¹' {q s} ∩ Ioi s) (q ⁻¹' Ioi (q s)) :=
    disjoint_left.2 fun x hx hx' => absurd hx.1 (ne_of_gt hx')
  have hunion : Ioi s = q ⁻¹' {q s} ∩ Ioi s ∪ q ⁻¹' Ioi (q s) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim And.right fun h1 => lt_of_not_ge fun h2 =>
      absurd (hq h2) (not_le.2 h1)⟩
    rcases (hq (le_of_lt hx)).eq_or_lt with h1 | h1
    exacts [.inl ⟨h1.symm, hx⟩, .inr h1]
  have hconst (B : Set α) (hB : MeasurableSet B) :
      ∫ x in q ⁻¹' {q s} ∩ B, H (q x) ∂μ = ∫ x in q ⁻¹' {q s} ∩ B, H (q s) ∂μ :=
    setIntegral_congr_fun (hv.inter hB) fun x hx => congrArg H hx.1
  have hblock : ∫ x in q ⁻¹' {q s} ∩ Ioi s, H (q x) ∂μ ≤ ∫ x in q ⁻¹' {q s} ∩ Ioi s, h x ∂μ := by
    rcases le_total (H (q s)) (h s) with h1 | h1
    · rw [hconst _ hs]
      exact setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (hv.inter hs)
        fun x hx => h1.trans (hh (le_of_lt hx.2))
    · have h2 := heq (measurableSet_singleton (q s))
      rw [← inter_union_compl (q ⁻¹' {q s}) (Ioi s), setIntegral_union hdisj'
        (hv.inter hs.compl) hHi' hHi',
        setIntegral_union hdisj' (hv.inter hs.compl)
          hi.integrableOn hi.integrableOn] at h2
      have h3 : ∫ x in q ⁻¹' {q s} ∩ (Ioi s)ᶜ, h x ∂μ ≤
          ∫ x in q ⁻¹' {q s} ∩ (Ioi s)ᶜ, H (q x) ∂μ := by
        rw [hconst _ hs.compl]
        exact setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
          (hv.inter hs.compl) fun x hx => (hh (not_lt.1 hx.2)).trans h1
      linarith
  rw [hunion, setIntegral_union hdisj hw hHi' hHi',
    setIntegral_union hdisj hw hi.integrableOn hi.integrableOn, heq measurableSet_Ioi]
  exact add_le_add_left hblock _

end MeasureTheory
