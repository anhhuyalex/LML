/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Topology.Order.ComonotoneSum
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Moments.Variance

/-!
# Two comonotone overlap arrays as functions of one array

In the cavity method, the overlap `R` of two replicas determines a second overlap `B = a(R)`, for
example the covariance of the cavity field, where `a` is nondecreasing. Approximation by Ruelle
cascades needs one array with the Ghirlanda–Guerra identities, of which both `R` and `B` are
continuous functions, although `a` can have jumps. The normalized sum of `R` and `B` is such an
array.

## Main results

* `ProbabilityTheory.exists_isGhirlandaGuerraOverlapLaw_map_prodMk_eq`: the law of the pair `(R, B)`
  is the image, under two continuous nondecreasing functions, of a law of one array with the
  Ghirlanda–Guerra identities.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ProbabilityTheory

/-- If the second array of a pair is `a(R)` off the diagonal and `a 1` on it, and the first array
`R` has the diagonal `1`, then the second array is `a(R)`. -/
private theorem ae_forall_snd_eq_comp_fst {Λ' : Measure (ℕ → ℕ → ℝ × ℝ)} {Γ : Measure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ) (hΛΓ : Λ'.map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (haΛ : ∀ᵐ X ∂Λ', ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1) :
    ∀ᵐ X ∂Λ', ∀ k k', (X k k').2 = a (X k k').1 := by
  have hd := hΓ.ae_diag_eq
  rw [← hΛΓ] at hd
  filter_upwards [haΛ, ae_of_ae_map (Measurable.aemeasurable (by fun_prop)) hd] with X hX hX' k k'
  rcases eq_or_ne k k' with rfl | hk
  · rw [(hX k).2, hX' k]
  · exact (hX k).1 k' hk

/-- For a nondecreasing `a` with `0 ≤ a 0`, both `r` and `a r` are continuous nondecreasing
functions of `(r + a r) / (1 + a 1)`, `r ≥ 0`, even if `a` has jumps. -/
private theorem Monotone.exists_continuous_comp_add_div_eq {a : ℝ → ℝ} (ha : Monotone a)
    (ha0 : 0 ≤ a 0) :
    ∃ θ₁ θ₂ : ℝ → ℝ, Continuous θ₁ ∧ Continuous θ₂ ∧ Monotone θ₁ ∧ Monotone θ₂ ∧ θ₁ 0 = 0 ∧
      θ₂ 0 = 0 ∧ θ₁ 1 = 1 ∧ θ₂ 1 = a 1 ∧ ∀ r, 0 ≤ r →
        θ₁ ((r + a r) / (1 + a 1)) = r ∧ θ₂ ((r + a r) / (1 + a 1)) = a r := by
  obtain ⟨φ, hφL, hφm, hφm', hφ0, hφ⟩ := (ha.monotoneOn (Ici 0)).exists_monotone_comp_add_eq ha0
  have hφc := hφL.continuous
  have hκ : 0 < 1 + a 1 := by linarith [ha (zero_le_one (α := ℝ))]
  have hs (r : ℝ) : (1 + a 1) * ((r + a r) / (1 + a 1)) = r + a r := mul_div_cancel₀ _ hκ.ne'
  have h1 : φ (1 + a 1) = 1 := hφ 1 zero_le_one
  refine ⟨fun t => φ ((1 + a 1) * t), fun t => (1 + a 1) * t - φ ((1 + a 1) * t), by fun_prop,
    by fun_prop, fun x y h => hφm (mul_le_mul_of_nonneg_left h hκ.le),
    fun x y h => hφm' (mul_le_mul_of_nonneg_left h hκ.le), by simp [hφ0], by simp [hφ0],
    by simp [h1], by simp [h1],
    fun r hr => ⟨?_, ?_⟩⟩
  · simp only [hs, hφ r hr]
  · simp only [hs, hφ r hr, add_sub_cancel_left]

/-- **A comonotone pair of overlap arrays is a function of one overlap array.** Let `R` be an array
whose law satisfies the Ghirlanda–Guerra identities with the diagonal `1`, and let the second array
be `B = a(R)` off the diagonal and `a 1` on it, where `a` is nondecreasing and `0 ≤ a 0`. If `B` is
almost surely positive semidefinite, then there are an array `S` with the Ghirlanda–Guerra
identities and the diagonal `1`, and continuous nondecreasing functions `θ₁` and `θ₂` with the value
`0` at `0`, such that `(R, B)` has the law of `(θ₁(S), θ₂(S))`.

The array is `S = (R + a(R)) / (1 + a 1)`: both `R` and `a(R)` are Lipschitz functions of the sum
`R + a(R)`, even if `a` has jumps. -/
theorem exists_isGhirlandaGuerraOverlapLaw_map_prodMk_eq
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hpsd2 : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)),
      (Matrix.of fun k k' => (X k k').2).PosSemidef) :
    ∃ (ΓS : ProbabilityMeasure (ℕ → ℕ → ℝ)) (θ₁ θ₂ : ℝ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (ΓS : Measure (ℕ → ℕ → ℝ)) ∧ Continuous θ₁ ∧ Continuous θ₂ ∧
      Monotone θ₁ ∧ Monotone θ₂ ∧ θ₁ 0 = 0 ∧ θ₂ 0 = 0 ∧ θ₁ 1 = 1 ∧ θ₂ 1 = a 1 ∧
      (ΓS : Measure (ℕ → ℕ → ℝ)).map (fun R k k' => (θ₁ (R k k'), θ₂ (R k k'))) = Λ' := by
  have hκ0 : 0 < 1 + a 1 := by linarith [ha (zero_le_one (α := ℝ))]
  obtain ⟨θ₁, θ₂, hθ₁c, hθ₂c, hθ₁m, hθ₂m, hθ₁0, hθ₂0, hθ₁1, hθ₂1, hθ⟩ :=
    Monotone.exists_continuous_comp_add_div_eq ha ha0
  let s : ℝ → ℝ := fun r => (r + a r) / (1 + a 1)
  have hsm : Measurable s := (measurable_id.add ha.measurable).div_const _
  have hs1 : s 1 = 1 := div_self hκ0.ne'
  -- the law of the pairs
  have hR0 : ∀ᵐ R ∂(Γ : Measure (ℕ → ℕ → ℝ)), ∀ k k', 0 ≤ R k k' := by
    filter_upwards [hΓ.ae_forall_apply_mem_Icc, hΓ.ae_diag_eq] with R hR hR' k k'
    rcases eq_or_ne k k' with rfl | hk
    · rw [hR']; exact zero_le_one
    · exact (hR k k' hk).1
  have ham := ha.measurable
  have hfst : Measurable fun (X : ℕ → ℕ → ℝ × ℝ) k k' => (X k k').1 := by fun_prop
  have hpairm : Measurable fun (R : ℕ → ℕ → ℝ) k k' => (R k k', a (R k k')) := by fun_prop
  have haΛ' := ae_forall_snd_eq_comp_fst hΓ hΛΓ haΛ
  have hΛ'eq : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)) =
      (Γ : Measure (ℕ → ℕ → ℝ)).map fun R k k' => (R k k', a (R k k')) := by
    rw [← hΛΓ, Measure.map_map hpairm hfst]
    conv_lhs => rw [← Measure.map_id (μ := (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)))]
    exact Measure.map_congr (haΛ'.mono fun X hX => funext fun k => funext fun k' =>
      Prod.ext rfl (hX k k'))
  -- the array `s(R)` has the Ghirlanda–Guerra identities
  have hpsd : ∀ᵐ R ∂(Γ : Measure (ℕ → ℕ → ℝ)), (Matrix.of fun k k' => s (R k k')).PosSemidef := by
    have h1 := hΓ.ae_posSemidef
    rw [← hΛΓ] at h1 ⊢
    refine (ae_map_iff hfst.aemeasurable ((isClosed_setOfPred_posSemidef (n := ℕ)
      (R := ℝ)).measurableSet.preimage (by
        exact measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' => by
          simp only [Matrix.of_apply]; fun_prop))).2 ?_
    filter_upwards [ae_of_ae_map hfst.aemeasurable h1, hpsd2, haΛ'] with X h1 h2 h3
    have := (h1.add h2).smul (inv_pos.2 hκ0).le
    convert this using 1
    ext k k'
    simp [s, h3, div_eq_inv_mul]
  have hsM : Measurable fun (R : ℕ → ℕ → ℝ) k k' => s (R k k') := by fun_prop
  obtain ⟨ΓS, hΓS⟩ : ∃ ΓS : ProbabilityMeasure (ℕ → ℕ → ℝ), (ΓS : Measure (ℕ → ℕ → ℝ)) =
      (Γ : Measure (ℕ → ℕ → ℝ)).map fun R k k' => s (R k k') :=
    ⟨⟨_, (Measure.isProbabilityMeasure_map_iff hsM.aemeasurable).2 inferInstance⟩, rfl⟩
  have hGG : IsGhirlandaGuerraOverlapLaw 1 (ΓS : Measure (ℕ → ℕ → ℝ)) := by
    rw [hΓS, ← hs1]; exact hΓ.map hsm hpsd
  have hΘ : Measurable fun (R : ℕ → ℕ → ℝ) k k' => (θ₁ (R k k'), θ₂ (R k k')) := by
    have := hθ₁c.measurable
    have := hθ₂c.measurable
    fun_prop
  refine ⟨ΓS, θ₁, θ₂, hGG, hθ₁c, hθ₂c, hθ₁m, hθ₂m, hθ₁0, hθ₂0, hθ₁1, hθ₂1, ?_⟩
  rw [hΓS, hΛ'eq, Measure.map_map hΘ hsM]
  exact Measure.map_congr (hR0.mono fun R hR => funext fun k => funext fun k' =>
    Prod.ext (hθ _ (hR k k')).1 (hθ _ (hR k k')).2)

end ProbabilityTheory
