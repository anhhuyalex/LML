/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsFamily
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadePoint

/-!
# One step of the coalescent in a Ruelle cascade

Let `u` be the family of points of a Ruelle probability cascade with the parameters `ζ 0 < ζ 1 < …`,
and let `w α = ∏ i, leafLabel u α i` be the weight of the leaf `α`. This file describes what remains
of the cascade if only the sizes of the weights of the leaves are observed.

## Main results

* `SpinGlasses.exists_hasLaw_cascade_rpow`: the powers `(w α) ^ e` are the weights of a cascade with
  the parameters `ζ p / e`, if `ζ p < e` (Panchenko, Lemma 2.6).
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
        rankedZetaPoissonLaw (ζ v.1.1)).prod
          (Measure.infinitePi fun _ : Fin s → ℕ => rankedZetaPoissonLaw (ζ s))) P := by
  refine HasLaw.comp (Y := fun t : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
    (fun v : {v : Σ p : ℕ, Fin p → ℕ // v.1 ≠ s} => t v, fun α : Fin s → ℕ => t ⟨s, α⟩))
    ⟨by fun_prop, Measure.map_infinitePi_pair_of_disjoint
      (fun v : Σ p : ℕ, Fin p → ℕ => rankedZetaPoissonLaw (ζ v.1)) Subtype.val_injective
      (sigma_mk_injective (β := fun p => Fin p → ℕ)) ?_⟩ hu
  rw [Set.disjoint_left]
  rintro _ ⟨v, rfl⟩ ⟨α, hα⟩
  exact v.2 (congrArg Sigma.fst hα).symm

end SpinGlasses
