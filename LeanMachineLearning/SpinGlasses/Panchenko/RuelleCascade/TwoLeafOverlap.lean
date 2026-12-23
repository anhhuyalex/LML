/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.FiberSquares
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.GhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.ParisiRecursion

/-!
# The overlap of two leaves of the Ruelle cascade

For weights `a` on the leaves `Fin r → ℕ` of the infinite tree, the normalized sum of the squared
masses of the subtrees at depth `k` is the probability, under `a / ∑ a`, that two independent
leaves share at least `k` ancestors (`SpinGlasses.ennreal_block_sq_div_eq_tsum_overlap`, an
instance of `ENNReal.tsum_sq_tsum_ite_fiber_div`). For the cascade weights its mean is `1` if
`k = 0` and `1 - ζ (k - 1)` if `1 ≤ k ≤ r` (`SpinGlasses.integral_cascade_block_sq_div_eq`,
Panchenko, Eq. (2.82)). The mean does not change if the weights are multiplied by a positive
function of the labels on the path to the leaf
(`SpinGlasses.integral_tilted_cascade_block_sq_div_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {r : ℕ}

/-- The block-sum identity for the leaves of a tree: for weights `a` on the leaves `Fin r → ℕ`,
the normalized sum of the squared masses of the subtrees at depth `k` is the probability, under
`a / ∑ a`, that two independent leaves share at least `k` ancestors. -/
theorem ennreal_block_sq_div_eq_tsum_overlap (a : (Fin r → ℕ) → ℝ≥0∞) (k : ℕ) (hk : k ≤ r) :
    (∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) /
      (∑' α : Fin r → ℕ, a α) ^ 2 =
    ∑' p : (Fin r → ℕ) × (Fin r → ℕ),
      (a p.1 / ∑' α, a α) * (a p.2 / ∑' α, a α) *
        if k ≤ (Fin.prefixOverlap p.1 p.2).val then (1 : ℝ≥0∞) else 0 := by
  rw [ENNReal.tsum_sq_tsum_ite_fiber_div]
  simp only [Fin.take_eq_take_iff_le_prefixOverlap hk]

/-- The normalized sum of the squared subtree masses at depth `k` is at most `1`. -/
theorem ennreal_block_sq_div_le_one (a : (Fin r → ℕ) → ℝ≥0∞) (k : ℕ) (hk : k ≤ r) :
    ((∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a α else 0) ^ 2) /
      (∑' α : Fin r → ℕ, a α) ^ 2).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    simpa only [ENNReal.ofReal_one] using ENNReal.div_le_of_le_mul
      (by simpa only [one_mul] using ENNReal.tsum_sq_tsum_ite_fiber_le a (Fin.take k hk)))

/-- **Untilted cascade block-sum identity** (Panchenko, Eq. (2.82)):
the expected probability that two independent leaves of the depth-`r` Ruelle cascade share at
least `k` ancestors equals `1` if `k = 0` and `1 - ζ (k - 1)` if `1 ≤ k ≤ r`. -/
theorem integral_cascade_block_sq_div_eq {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (k : ℕ) (hk : k ≤ r) :
    ∫ u_c,
      ((∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
            ∏ i, leafLabel u_c α i else 0) ^ 2) /
        (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i) ^ 2).toReal ∂cascadeLaw(ζ) =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  obtain ⟨G, hG_markov, hG_eq⟩ := exists_kernel_cascade (r := r) hζ0 hζ1 hmono
  let Λ : Measure (ℕ → ℕ → Fin (r + 1)) :=
    (cascadeLaw(ζ).bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => Fin.prefixOverlap (σ l) (σ l')
  have htsum := integral_cascade_array_eq_tsum r G.measurable hG_eq (Λ := Λ) rfl (m := 2)
    (fun M => if k ≤ (M 0 1).val then (1 : ℝ) else 0)
  have hLHS_eq : ∫ R, (if k ≤ (R 0 1).val then (1 : ℝ) else 0) ∂Λ =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
    have : IsProbabilityMeasure Λ := isProbabilityMeasure_of_eq_map_bind G.measurable rfl
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [probReal_univ]
    · simp only [hk0, ↓reduceIte]
      have hk' : k - 1 < r := by omega
      have h1 := measureReal_cascade_lt_overlap r G.measurable hG_eq (Λ := Λ) rfl hζ0 hζ1 hmono
        HasLaw.id ⟨k - 1, hk'⟩
      rw [← h1, ← integral_indicator_one]
      · refine integral_congr_ae (.of_forall fun R => ?_)
        simp only [Set.indicator, Set.mem_ofPred_eq]
        have : k ≤ (R 0 1).val ↔ k - 1 < (R 0 1).val := by omega
        simp [this]
      · exact (measurable_of_countable fun m : Fin (r + 1) => m.val).comp
          (f := fun R : ℕ → ℕ → Fin (r + 1) => R 0 1) (by fun_prop) measurableSet_Ioi
  simp only [Fin.val_zero, Fin.val_one] at htsum
  rw [← hLHS_eq, htsum]
  refine integral_congr_ae ?_
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
    with u_c ⟨hpos, hlt⟩
  rw [ENNReal.toReal_tsum_sq_tsum_ite_fiber_div]
  simp only [Fin.take_eq_take_iff_le_prefixOverlap hk]

/-- The normalized sum of the squared subtree masses is a measurable function of the weights. -/
theorem measurable_block_sq_div {Ω : Type*} [MeasurableSpace Ω] {a : Ω → (Fin r → ℕ) → ℝ≥0∞}
    (ha : ∀ α, Measurable fun ω => a ω α) (k : ℕ) (hk : k ≤ r) :
    Measurable fun ω =>
      (∑' x : Fin k → ℕ, (∑' α : Fin r → ℕ, if Fin.take k hk α = x then a ω α else 0) ^ 2) /
        (∑' α : Fin r → ℕ, a ω α) ^ 2 := by
  refine Measurable.div ?_ ((Measurable.tsum ha).pow_const 2)
  refine Measurable.tsum fun x => (Measurable.tsum fun α => ?_).pow_const 2
  split_ifs
  exacts [ha α, measurable_const]

/-- **The overlap of two leaves does not see a tilt by the labels** (Panchenko, Section 2.3): if the
cascade weights are multiplied by a positive function `Φ` of the labels on the path to the leaf,
with a finite mean, then two independent leaves still share at least `k` ancestors with the
probability `1` if `k = 0` and `1 - ζ (k - 1)` if `1 ≤ k ≤ r`. -/
theorem integral_tilted_cascade_block_sq_div_eq {Ω T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] {P : Measure Ω} {ζ : ℕ → ℝ} {τ : ℕ → Measure T}
    [∀ p, IsProbabilityMeasure (τ p)] {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {Φ : (Fin r → T) → ℝ≥0∞} (hΦ : Measurable Φ) (hpos : ∀ θ, 0 < Φ θ)
    (hfin : ∫⁻ θ, Φ θ ∂(Measure.pi fun i : Fin r => τ i) < ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P)
    (k : ℕ) (hk : k ≤ r) :
    ∫ ω,
      ((∑' x : Fin k → ℕ,
          (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
            (∏ i, leafLabel (u ω) α i) * Φ (leafLabel (η ω) α) else 0) ^ 2) /
        (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Φ (leafLabel (η ω) α)) ^ 2).toReal ∂P =
      if k = 0 then 1 else 1 - ζ (k - 1) := by
  have hself : parisiRecursionENNReal ζ τ Φ r = Φ := funext (parisiRecursionENNReal_self ζ τ Φ)
  obtain ⟨h0, htop⟩ := parisiRecursionENNReal_pos_and_lt_top (τ := τ) hζ0
    (fun p hp => (hζ1 p hp).le) hΦ hpos hfin
  have htilt := integral_tilted_cascade_overlap_ge hζ0 hζ1 hmono
    (measurable_parisiRecursionENNReal ζ τ hΦ r le_rfl)
    (fun l hl => ae_of_all _ (parisiRecursionENNReal_lt ζ τ Φ hl)) h0.ne' htop.ne h k hk
  rw [hself] at htilt
  have hu := (measurePreserving_fst (μ := cascadeLaw(ζ)) (ν := labelLaw(τ))).hasLaw.comp h
  rw [htilt, ← integral_cascade_block_sq_div_eq hζ0 hζ1 hmono k hk]
  exact hu.integral_comp (measurable_block_sq_div
    (a := fun (v : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) α => ∏ i, leafLabel v α i)
    (fun α => by fun_prop) k hk).ennreal_toReal.aestronglyMeasurable

end SpinGlasses
