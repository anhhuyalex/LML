/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Topology.Order.ComonotoneSum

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
  have ha1 : 0 ≤ a 1 := ha0.trans (ha zero_le_one)
  -- `R` and `a(R)` as functions of one variable
  obtain ⟨φ, hφL, hφm, hφm', hφ0, hφ⟩ := (ha.monotoneOn (Ici 0)).exists_monotone_comp_add_eq ha0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 + a 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by linarith
  let s : ℝ → ℝ := fun r => (r + a r) / κ
  let θ₁ : ℝ → ℝ := fun t => φ (κ * t)
  let θ₂ : ℝ → ℝ := fun t => κ * t - φ (κ * t)
  have hsm : Measurable s := (measurable_id.add ha.measurable).div_const κ
  have hs1 : s 1 = 1 := by simp only [s, ← hκ]; exact div_self hκ0.ne'
  have hκs (r : ℝ) : κ * s r = r + a r := mul_div_cancel₀ _ hκ0.ne'
  have hθ₁s (r : ℝ) (hr : 0 ≤ r) : θ₁ (s r) = r := by simp only [θ₁, hκs]; exact hφ r hr
  have hθ₂s (r : ℝ) (hr : 0 ≤ r) : θ₂ (s r) = a r := by simp only [θ₂, hκs, hφ r hr]; ring
  have hφc := hφL.continuous
  have hθ₁c : Continuous θ₁ := by fun_prop
  have hθ₂c : Continuous θ₂ := by fun_prop
  have hθ₁m : Monotone θ₁ := fun x y h => hφm (mul_le_mul_of_nonneg_left h hκ0.le)
  have hθ₂m : Monotone θ₂ := fun x y h => hφm' (mul_le_mul_of_nonneg_left h hκ0.le)
  have hθ₁0 : θ₁ 0 = 0 := by simp [θ₁, hφ0]
  have hθ₂0 : θ₂ 0 = 0 := by simp [θ₂, hφ0]
  have hθ₁1 : θ₁ 1 = 1 := by rw [← hs1, hθ₁s 1 zero_le_one, hs1]
  have hθ₂1 : θ₂ 1 = a 1 := by rw [← hθ₂s 1 zero_le_one, hs1]
  -- the law of the pairs
  have hRI := hΓ.ae_forall_apply_mem_Icc
  have hR0 : ∀ᵐ R ∂(Γ : Measure (ℕ → ℕ → ℝ)), ∀ k k', 0 ≤ R k k' := by
    filter_upwards [hRI, hΓ.ae_diag_eq] with R hR hR' k k'
    rcases eq_or_ne k k' with rfl | hk
    · rw [hR']; exact zero_le_one
    · exact (hR k k' hk).1
  have ham := ha.measurable
  have hfst : Measurable fun (X : ℕ → ℕ → ℝ × ℝ) k k' => (X k k').1 := by fun_prop
  have hpairm : Measurable fun (R : ℕ → ℕ → ℝ) k k' => (R k k', a (R k k')) := by fun_prop
  have hd1 : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k, (X k k).1 = 1 := by
    have := hΓ.ae_diag_eq
    rw [← hΛΓ] at this
    exact ae_of_ae_map hfst.aemeasurable this
  have haΛ' : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k k', (X k k').2 = a (X k k').1 := by
    filter_upwards [haΛ, hd1] with X hX hX' k k'
    rcases eq_or_ne k k' with rfl | hk
    · rw [(hX k).2, hX']
    · exact (hX k).1 k' hk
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
    Prod.ext (hθ₁s _ (hR k k')) (hθ₂s _ (hR k k')))

end ProbabilityTheory
