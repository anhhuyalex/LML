/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsFamily
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadePoint
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.Probability.Kernel.SumSmulDirac
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# One step of the coalescent in a Ruelle cascade

Let `u` be the family of points of a Ruelle probability cascade with the parameters `ζ 0 < ζ 1 < …`,
and let `w α = ∏ i, leafLabel u α i` be the weight of the leaf `α`. This file describes what remains
of the cascade if only the sizes of the weights of the leaves are observed.

## Main results

* `SpinGlasses.exists_hasLaw_cascade_rpow`: the powers `(w α) ^ e` are the weights of a cascade with
  the parameters `ζ p / e`, if `ζ p < e` (Panchenko, Lemma 2.6).
* `SpinGlasses.exists_equiv_hasLaw_cascade_parents`: in decreasing order, the normalized weights of
  the leaves have the law `PD(ζ s)`, where `s` is the last level. The parents of the leaves in this
  order are independent of the weights, and they are a sample from the random measure with the
  weights `(w β) ^ ζ s` on the vertices `β` of level `s`.
* `SpinGlasses.exists_equiv_hasLaw_cascade_gram`: the same for the Gram matrix of the points of the
  leaves on the sphere (Panchenko, Theorem 2.12).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, Lemma 2.6 and
  Theorem 2.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {r : ℕ}

/-! ### Powers of the weights -/

/-- **Powers of the weights of a cascade** (Panchenko, Lemma 2.6). Let `ζ p < e` for all levels
`p < r`. The powers `w ^ e` of the points of a cascade with the parameters `ζ p` are the points of a
cascade with the parameters `ζ p / e` on these levels. So the powers of the weights of the leaves
are the weights of the leaves of this cascade. -/
theorem exists_hasLaw_cascade_rpow (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) {e : ℝ}
    (he : ∀ p < r, ζ p < e) (hu : HasLaw u cascadeLaw(ζ) P) :
    ∃ (ζ' : ℕ → ℝ) (u' : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞), (∀ p < r, ζ' p = ζ p / e) ∧
      HasLaw u' cascadeLaw(ζ') P ∧
      ∀ ω (α : Fin r → ℕ), ∏ i, leafLabel (u' ω) α i = (∏ i, leafLabel (u ω) α i) ^ e := by
  let f : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞ := fun v =>
    if v.1 < r then fun t n => t n ^ e else id
  let ζ' : ℕ → ℝ := fun p => if p < r then ζ p / e else ζ p
  have hf (v : Σ p : ℕ, Fin p → ℕ) : Measurable (f v) := by
    by_cases hv : v.1 < r
    · rw [show f v = fun t n => t n ^ e from ite_eq_left hv]; fun_prop
    · rw [show f v = id from ite_eq_right hv]; exact measurable_id
  have hlaw (v : Σ p : ℕ, Fin p → ℕ) :
      HasLaw (f v) (rankedZetaPoissonLaw (ζ' v.1)) (rankedZetaPoissonLaw (ζ v.1)) := by
    by_cases hv : v.1 < r
    · rw [show f v = fun t n => t n ^ e from ite_eq_left hv,
        show ζ' v.1 = ζ v.1 / e from ite_eq_left hv]
      exact HasLaw.id.rankedZetaPoissonLaw_rpow (hζ0 _ hv) (hζ1 _ hv) (he _ hv)
    · rw [show f v = id from ite_eq_right hv, show ζ' v.1 = ζ v.1 from ite_eq_right hv]
      exact HasLaw.id
  refine ⟨ζ', fun ω v => f v (u ω v), fun p hp => ite_eq_left hp, hu.infinitePi_comp hf hlaw,
    fun ω α => ?_⟩
  have hleaf (i : Fin r) : leafLabel (fun v => f v (u ω v)) α i = leafLabel (u ω) α i ^ e := by
    rw [leafLabel_def, leafLabel_def, show f ⟨i, Fin.take i i.isLt.le α⟩ = fun t n => t n ^ e from
      ite_eq_left i.isLt]
  simp only [hleaf]
  rcases Nat.eq_zero_or_pos r with rfl | h
  · simp
  · exact ENNReal.prod_rpow_of_nonneg ((hζ0 0 h).trans (he 0 h)).le

/-- Almost surely the powers `(w α) ^ e` of the weights of a cascade are positive and summable. -/
theorem ae_cascade_rpow_pos_and_tsum_lt_top (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Iio r)) {e : ℝ} (he : ∀ p < r, ζ p < e)
    (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ ω ∂P, (∀ α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) ^ e ≠ 0) ∧
      ∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) ^ e < ∞ := by
  obtain ⟨ζ', u', hζ', hu', hpow⟩ := exists_hasLaw_cascade_rpow hζ0 hζ1 he hu
  have he0 {p : ℕ} (hp : p < r) : 0 < e := (hζ0 p hp).trans (he p hp)
  simpa only [hpow] using ae_cascade_pos_and_tsum_lt_top (r := r)
    (fun p hp => hζ' p hp ▸ div_pos (hζ0 p hp) (he0 hp))
    (fun p hp => hζ' p hp ▸ (div_lt_one (he0 hp)).2 (he p hp))
    (fun p hp q hq hpq => by
      rw [hζ' p hp, hζ' q hq]; exact div_lt_div_of_pos_right (hmono hp hq hpq) (he0 hp)) hu'

/-! ### The points at one level are independent of the other levels -/

/-- **The points at the vertices of level `s` are independent of the points at all other vertices.**
The sequences of points at the vertices of level `s` are independent and have the same law. -/
theorem hasLaw_cascade_level (hu : HasLaw u cascadeLaw(ζ) P) (s : ℕ) :
    HasLaw (fun ω => (fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} => u ω v,
        fun α : Fin s → ℕ => u ω ⟨s, α⟩))
      ((Measure.infinitePi fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} =>
        rankedZetaPoissonLaw (ζ v.val.1)).prod
          (Measure.infinitePi fun _ : Fin s → ℕ => rankedZetaPoissonLaw (ζ s))) P := by
  refine HasLaw.comp (Y := fun t : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
    (fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} => t v, fun α : Fin s → ℕ => t ⟨s, α⟩))
    ⟨by fun_prop, Measure.map_infinitePi_pair_of_disjoint
      (fun v : Σ p : ℕ, Fin p → ℕ => rankedZetaPoissonLaw (ζ v.1)) Subtype.val_injective
      (sigma_mk_injective (β := fun p => Fin p → ℕ)) ?_⟩ hu
  rw [Set.disjoint_left]
  rintro _ ⟨v, rfl⟩ ⟨α, hα⟩
  exact v.property (congrArg Sigma.fst hα).symm

/-! ### The sizes of the weights do not determine the parents -/

/-- Given the points at the levels other than `s`, almost surely the powers `(w α) ^ ζ s` of the
weights of the vertices `α` of level `s` are positive and summable. -/
private lemma ae_parent_weight_rpow_pos_and_tsum_lt_top {s : ℕ} (hζ0 : ∀ p < s + 1, 0 < ζ p)
    (hζ1 : ∀ p < s + 1, ζ p < 1) (hmono : StrictMonoOn ζ (Iio (s + 1)))
    (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ d ∂Measure.infinitePi fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} =>
        rankedZetaPoissonLaw (ζ v.val.1),
      (∀ α : Fin s → ℕ, (∏ i : Fin s, d ⟨⟨i, Fin.take i i.isLt.le α⟩, i.isLt.ne⟩ (α i)) ^ ζ s ≠ 0) ∧
        ∑' α : Fin s → ℕ,
          (∏ i : Fin s, d ⟨⟨i, Fin.take i i.isLt.le α⟩, i.isLt.ne⟩ (α i)) ^ ζ s < ∞ := by
  let w : ({v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} → ℕ → ℝ≥0∞) → (Fin s → ℕ) → ℝ≥0∞ := fun d α =>
    ∏ i : Fin s, d ⟨⟨i, Fin.take i i.isLt.le α⟩, i.isLt.ne⟩ (α i)
  have hwm : Measurable w := by fun_prop
  have hD := (hasLaw_fst_prod _ _).comp (hasLaw_cascade_level hu s)
  rw [← hD.map_eq]
  refine (ae_map_iff (p := fun d => (∀ α, w d α ^ ζ s ≠ 0) ∧ ∑' α, w d α ^ ζ s < ∞)
     hD.aemeasurable ?_).2 (ae_cascade_rpow_pos_and_tsum_lt_top
    (fun p hp => hζ0 p (hp.trans s.lt_succ_self)) (fun p hp => hζ1 p (hp.trans s.lt_succ_self))
    (hmono.mono (Iio_subset_Iio s.le_succ))
    (fun p hp => hmono (hp.trans s.lt_succ_self) s.lt_succ_self hp) hu)
  have h1 : MeasurableSet {d | ∀ α, w d α ^ ζ s ≠ 0} := by
    rw [ofPred_forall]
    exact .iInter fun α => (by fun_prop : Measurable fun d => w d α ^ ζ s)
      (measurableSet_singleton 0).compl
  have h2 : MeasurableSet {d | ∑' α, w d α ^ ζ s < ∞} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

/-- **One step of the coalescent in a Ruelle cascade** (Panchenko, Theorem 2.12). Let `G` be the
random measure on the leaves `Fin (s + 1) → ℕ` with the normalized weights of a cascade, and let
`G'` be the random measure on the parents `Fin s → ℕ` of the leaves with the normalized weights
`(w α) ^ ζ s`. There is a random enumeration `e 0, e 1, …` of the leaves that puts their weights in
decreasing order. These weights have the law `PD(ζ s)`. They are independent of the points at all
levels other than `s` and the parents of `e 0, e 1, …` together. Given the points at the other
levels, the parents are a sample from `G'`. -/
theorem exists_equiv_hasLaw_cascade_parents {s : ℕ} (hζ0 : ∀ p < s + 1, 0 < ζ p)
    (hζ1 : ∀ p < s + 1, ζ p < 1) (hmono : StrictMonoOn ζ (Iio (s + 1)))
    (hu : HasLaw u cascadeLaw(ζ) P) {G : Ω → Measure (Fin (s + 1) → ℕ)}
    (hG : ∀ᵐ ω ∂P, ∀ α, G ω {α} = (∏ i, leafLabel (u ω) α i) / ∑' β : Fin (s + 1) → ℕ,
      ∏ i, leafLabel (u ω) β i) {G' : Ω → Measure (Fin s → ℕ)}
    (hG' : ∀ᵐ ω ∂P, ∀ α, G' ω {α} = (∏ i, leafLabel (u ω) α i) ^ ζ s / ∑' β : Fin s → ℕ,
      (∏ i, leafLabel (u ω) β i) ^ ζ s) :
    ∃ e : Ω → ℕ ≃ (Fin (s + 1) → ℕ), (∀ l α, MeasurableSet {ω | e ω l = α}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun l => (G ω).real {e ω l}) ∧
      HasLaw (fun ω => (fun l => (G ω).real {e ω l},
          (fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} => u ω v, fun l => Fin.init (e ω l))))
        ((poissonDirichletLaw (ζ s)).prod (P.bind fun ω =>
          (Measure.infinitePi fun _ : ℕ => G' ω).map
            (Prod.mk fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} => u ω v))) P := by
  have := hu.isProbabilityMeasure
  have hs0 := hζ0 s s.lt_succ_self
  have hs1 := hζ1 s s.lt_succ_self
  let D : Ω → {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} → ℕ → ℝ≥0∞ := fun ω v => u ω v
  let w : ({v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} → ℕ → ℝ≥0∞) → (Fin s → ℕ) → ℝ≥0∞ := fun d α =>
    ∏ i : Fin s, d ⟨⟨i, Fin.take i i.isLt.le α⟩, i.isLt.ne⟩ (α i)
  have hDU := hasLaw_cascade_level hu s
  set ν := Measure.infinitePi fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} =>
    rankedZetaPoissonLaw (ζ v.val.1) with hν
  have hD : HasLaw D ν P := (hasLaw_fst_prod _ _).comp hDU
  -- the weights of the parents are positive and their powers are summable
  have hfin : ∀ᵐ d ∂ν, (∀ α, w d α ^ ζ s ≠ 0) ∧ ∑' α, w d α ^ ζ s < ∞ :=
    ae_parent_weight_rpow_pos_and_tsum_lt_top hζ0 hζ1 hmono hu
  -- the kernel that chooses the parents
  obtain ⟨Λ, _, hΛ⟩ := exists_isMarkovKernel_apply_singleton_eq_div_tsum (P := ν)
    (w := fun (α : Fin s → ℕ) d => w d α ^ ζ s) (fun α => by fun_prop)
    (hfin.mono fun d hd => ⟨⟨0, hd.1 0⟩, hd.2⟩)
  obtain ⟨K, _, hK⟩ := exists_kernel_infinitePi fun _ : ℕ => Λ.measurable
  have hbind : ν ⊗ₘ K = P.bind fun ω => (Measure.infinitePi fun _ : ℕ => G' ω).map
      (Prod.mk (D ω)) := by
    rw [← hD.map_eq]
    refine Measure.map_compProd_eq_bind hD.aemeasurable ?_
    filter_upwards [ae_of_ae_map hD.aemeasurable (hD.map_eq.symm ▸ hΛ), hG'] with ω h1 h2
    have : Λ (D ω) = G' ω := Measure.ext_of_singleton fun α => (h1 α).trans (h2 α).symm
    rw [hK, this]
  obtain ⟨e, he, -, hlaw⟩ := exists_equiv_hasLaw_poissonDirichlet_family hs0 hs1 hDU
    (by fun_prop : Measurable w)
    (hfin.mono fun d hd α => pos_iff_ne_zero.2 fun h => hd.1 α (by
      rw [h, ENNReal.zero_rpow_of_pos hs0])) (hfin.mono fun d hd => hd.2.ne) hΛ hK
  have : IsProbabilityMeasure (P.bind fun ω => (Measure.infinitePi fun _ : ℕ => G' ω).map
    (Prod.mk (D ω))) := hbind ▸ inferInstance
  rw [hbind] at hlaw
  let E : (Fin s → ℕ) × ℕ ≃ (Fin (s + 1) → ℕ) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => ℕ)
  have hE (i : (Fin s → ℕ) × ℕ) : E i = Fin.snoc i.1 i.2 := rfl
  have hprod (ω : Ω) (i : (Fin s → ℕ) × ℕ) :
      ∏ j, leafLabel (u ω) (E i) j = u ω ⟨s, i.1⟩ i.2 * w (D ω) i.1 := by
    rw [hE, leafLabel_snoc, Fin.prod_snoc, mul_comm]
    rfl
  have hfinal := hlaw.congr (Y := fun ω => (fun l => (G ω).real {E (e ω l)},
      (D ω, fun l => Fin.init (E (e ω l))))) (hG.mono fun ω hω => by
    refine Prod.ext (funext fun l => ?_) (Prod.ext rfl (funext fun l => ?_))
    · simp only [measureReal_def, hω, hprod, ← E.tsum_eq]
      rfl
    · simp only [hE, Fin.init_snoc])
  refine ⟨fun ω => (e ω).trans E, fun l α => ?_, ?_, hfinal⟩
  · have : {ω | (e ω).trans E l = α} = {ω | e ω l = E.symm α} :=
      ext fun ω => E.eq_symm_apply.symm
    exact this ▸ he l _
  · exact (((hasLaw_fst_prod _ _).comp hfinal).ae_poissonDirichletLaw hs0 hs1).mono fun ω h => h.1

/-- The random measure on the parents of the leaves has a measurable version with values in the
probability measures. -/
private theorem exists_measurable_ae_eq_cascade_parents {s : ℕ} (hζ0 : ∀ p < s + 1, 0 < ζ p)
    (hζ1 : ∀ p < s + 1, ζ p < 1) (hmono : StrictMonoOn ζ (Iio (s + 1)))
    (hu : HasLaw u cascadeLaw(ζ) P) {G' : Ω → Measure (Fin s → ℕ)}
    (hG' : ∀ᵐ ω ∂P, ∀ α, G' ω {α} = (∏ i, leafLabel (u ω) α i) ^ ζ s / ∑' β : Fin s → ℕ,
      (∏ i, leafLabel (u ω) β i) ^ ζ s) :
    ∃ G'' : Ω → Measure (Fin s → ℕ), (∀ ω, IsProbabilityMeasure (G'' ω)) ∧ Measurable G'' ∧
      ∀ᵐ ω ∂P, G'' ω = G' ω := by
  have := hu.isProbabilityMeasure
  let v := hu.aemeasurable.mk u
  have hv : Measurable v := hu.aemeasurable.measurable_mk
  obtain ⟨Λ, hΛp, hΛ⟩ := exists_isMarkovKernel_apply_singleton_eq_div_tsum (P := P)
    (w := fun (α : Fin s → ℕ) ω => (∏ i, leafLabel (v ω) α i) ^ ζ s) (fun α => by fun_prop) (by
      filter_upwards [ae_cascade_rpow_pos_and_tsum_lt_top
        (fun p hp => hζ0 p (hp.trans s.lt_succ_self)) (fun p hp => hζ1 p (hp.trans s.lt_succ_self))
        (hmono.mono (Iio_subset_Iio s.le_succ))
        (fun p hp => hmono (hp.trans s.lt_succ_self) s.lt_succ_self hp) hu,
        hu.aemeasurable.ae_eq_mk] with ω h1 (h2 : u ω = v ω)
      rw [← h2]
      exact ⟨⟨0, h1.1 0⟩, h1.2⟩)
  refine ⟨Λ, hΛp.isProbabilityMeasure, Λ.measurable, ?_⟩
  filter_upwards [hΛ, hG', hu.aemeasurable.ae_eq_mk] with ω h1 h2 (h3 : u ω = v ω)
  exact Measure.ext_of_singleton fun α => by rw [h1, h2, h3]

/-- **Theorem 2.12 of Panchenko for the Gram matrix.** Let `h α` be the points (2.61) of the leaves
on the sphere, and let `h' α` be the corresponding points of their parents, which use the numbers
`q 0 ≤ … ≤ q s` only. There is a random enumeration `e 0, e 1, …` of the leaves that puts their
weights in decreasing order. These weights have the law `PD(ζ s)` and are independent of the Gram
matrix of the points `h (e l)`. This matrix has the law of `X l · X l' + δ (q (s + 1) - q s)`, where
`X` is a sample from the random measure `∑ α, G' {α} δ_{h' α}`. -/
theorem exists_equiv_hasLaw_cascade_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {s : ℕ}
    {e : (Σ p : Fin (s + 1), Fin (p.val + 1) → ℕ) → H} (he : Orthonormal ℝ e)
    {q : Fin (s + 2) → ℝ} (hq : Monotone q) (hζ0 : ∀ p < s + 1, 0 < ζ p)
    (hζ1 : ∀ p < s + 1, ζ p < 1) (hmono : StrictMonoOn ζ (Iio (s + 1)))
    (hu : HasLaw u cascadeLaw(ζ) P) {G : Ω → Measure (Fin (s + 1) → ℕ)}
    (hG : ∀ᵐ ω ∂P, ∀ α, G ω {α} = (∏ i, leafLabel (u ω) α i) / ∑' β : Fin (s + 1) → ℕ,
      ∏ i, leafLabel (u ω) β i) {G' : Ω → Measure (Fin s → ℕ)}
    (hG' : ∀ᵐ ω ∂P, ∀ α, G' ω {α} = (∏ i, leafLabel (u ω) α i) ^ ζ s / ∑' β : Fin s → ℕ,
      (∏ i, leafLabel (u ω) β i) ^ ζ s) :
    ∃ π : Ω → ℕ ≃ (Fin (s + 1) → ℕ), (∀ l α, MeasurableSet {ω | π ω l = α}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun l => (G ω).real {π ω l}) ∧
      HasLaw (fun ω => (fun l => (G ω).real {π ω l},
          fun l l' => ⟪cascadePoint e q (π ω l), cascadePoint e q (π ω l')⟫))
        ((poissonDirichletLaw (ζ s)).prod ((P.bind fun ω => Measure.infinitePi fun _ : ℕ =>
          (G' ω).map (cascadePoint (fun v : Σ p : Fin s, Fin (p.val + 1) → ℕ =>
            e ⟨v.1.castSucc, v.2⟩) fun i => q i.castSucc)).map fun X l l' =>
              ⟪X l, X l'⟫ + if l = l' then q (Fin.last (s + 1)) - q (Fin.last s).castSucc else 0))
        P := by
  have := hu.isProbabilityMeasure
  obtain ⟨G'', hG''p, hG'm, hae⟩ := exists_measurable_ae_eq_cascade_parents hζ0 hζ1 hmono hu hG'
  obtain ⟨π, hπ, hanti, hlaw⟩ := exists_equiv_hasLaw_cascade_parents hζ0 hζ1 hmono hu hG
    (G' := G'') (by filter_upwards [hae, hG'] with ω h h'; rwa [h])
  refine ⟨π, hπ, hanti, ?_⟩
  set e' : (Σ p : Fin s, Fin (p.val + 1) → ℕ) → H := fun v => e ⟨v.1.castSucc, v.2⟩ with he'
  set q' : Fin (s + 1) → ℝ := fun i => q i.castSucc
  have he'o : Orthonormal ℝ e' := he.comp
    (fun v : Σ p : Fin s, Fin (p.val + 1) → ℕ => ⟨v.1.castSucc, v.2⟩) <| by
      rintro ⟨p, α⟩ ⟨p', β⟩ h
      obtain rfl := Fin.castSucc_injective _ (congrArg Sigma.fst h)
      simpa using h
  have hq' : Monotone q' := hq.comp Fin.strictMono_castSucc.monotone
  have hinner (α β : Fin (s + 1) → ℕ) : ⟪cascadePoint e q α, cascadePoint e q β⟫ =
      ⟪cascadePoint e' q' (Fin.init α), cascadePoint e' q' (Fin.init β)⟫ +
        if α = β then q (Fin.last (s + 1)) - q (Fin.last s).castSucc else 0 := by
    rw [inner_cascadePoint he hq, inner_cascadePoint he'o hq']
    by_cases h : α = β
    · subst h
      simp [q']
    · rw [ite_eq_right h, add_zero, show Fin.prefixOverlap α β =
        (Fin.prefixOverlap (Fin.init α : Fin s → ℕ) (Fin.init β)).castSucc from
          Fin.ext (Fin.prefixOverlap_init_of_ne h).symm]
      rfl
  have hh : Measurable (cascadePoint e' q') := measurable_of_countable _
  let F : (ℕ → Fin s → ℕ) → ℕ → ℕ → ℝ := fun σ l l' =>
    ⟪cascadePoint e' q' (σ l), cascadePoint e' q' (σ l')⟫ +
      if l = l' then q (Fin.last (s + 1)) - q (Fin.last s).castSucc else 0
  have hF : Measurable F := by fun_prop
  have hD : AEMeasurable (fun ω (v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s}) => u ω v) P :=
    (by fun_prop : Measurable fun (t : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞)
      (v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s}) => t v).comp_aemeasurable hu.aemeasurable
  have hG'i := Measure.measurable_infinitePi_const (ι := ℕ) hG'm
  have hsnd := Measure.snd_bind_map_prodMk hD hG'i
  have := isProbabilityMeasure_bind (m := P) hG'i.aemeasurable (.of_forall fun _ => inferInstance)
  have := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1 (hsnd ▸ this)
  have hbind := (Measure.bind_congr_right (hae.mono fun ω h =>
    congrArg (fun m : Measure (Fin s → ℕ) =>
      Measure.infinitePi fun _ : ℕ => m.map (cascadePoint e' q')) h)).symm.trans
        (Measure.bind_infinitePi_map hG'm hh)
  rw [hbind, Measure.map_map (by fun_prop) (by fun_prop), ← hsnd,
    Measure.map_map (by fun_prop) measurable_snd]
  refine (HasLaw.comp (Y := Prod.map id (F ∘ Prod.snd)) ⟨by fun_prop, ?_⟩ hlaw).congr
    (.of_forall fun ω => Prod.ext rfl ?_)
  · rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
    rfl
  · refine funext fun l => funext fun l' => ?_
    simp only [hinner, (π ω).apply_eq_iff_eq]
    rfl

end SpinGlasses
