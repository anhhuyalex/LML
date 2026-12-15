/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The `L¹` law of large numbers on finite product spaces

Mathlib states the law of large numbers for a *sequence* of random variables on one probability
space (`ProbabilityTheory.strong_law_Lp`).  Free energies of disordered systems involve instead
the triangular family `x ↦ N⁻¹ ∑ i : Fin N, f (x i)` on the product space `Fin N → α`, a different
space for each `N`.  Since the law of the first `N` coordinates of `infinitePi` is the finite
product measure, the two statements are equivalent.

* `ProbabilityTheory.tendsto_integral_abs_inv_mul_sum_sub`: for an integrable observable `f` the
  sample mean over `Fin N → α` converges to `∫ f dμ` in `L¹(μ^⊗N)`.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **`L¹` law of large numbers on `Fin N → α`.** -/
theorem tendsto_integral_abs_inv_mul_sum_sub {f : α → ℝ} (hm : Measurable f)
    (hf : Integrable f μ) :
    Tendsto (fun N : ℕ => ∫ x : Fin N → α, |(N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ a, f a ∂μ|
      ∂Measure.pi fun _ => μ) atTop (𝓝 0) := by
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ => μ
  set X : ℕ → (ℕ → α) → ℝ := fun n ω => f (ω n) with hX
  have hmeas : ∀ n, Measurable (X n) := fun n => hm.comp (measurable_pi_apply n)
  have hlaw : ∀ n, P.map (X n) = μ.map f := fun n => by
    have : X n = f ∘ fun ω : ℕ → α => ω n := rfl
    rw [this, ← Measure.map_map hm (measurable_pi_apply n), Measure.infinitePi_map_eval]
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [hlaw, hlaw]⟩
  have hindep : Pairwise (fun i j => X i ⟂ᵢ[P] X j) := fun i j hij =>
    (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f) fun _ => hm).indepFun hij
  have hint : Integrable (X 0) P := by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).integrable_comp_of_integrable
      hf
    exact this
  have hlim := strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top X
    (memLp_one_iff_integrable.2 hint) hindep hident
  have hmean : P[X 0] = ∫ a, f a ∂μ :=
    by
      have h := integral_map (μ := P) (φ := fun ω : ℕ → α => ω 0)
        (measurable_pi_apply 0).aemeasurable (f := f)
        (by rw [Measure.infinitePi_map_eval]; exact hm.aestronglyMeasurable)
      rw [Measure.infinitePi_map_eval] at h
      exact h.symm
  have key : ∀ N : ℕ, ∫ x : Fin N → α, |(N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ a, f a ∂μ|
      ∂Measure.pi (fun _ => μ) =
      (eLpNorm (fun ω => (N : ℝ)⁻¹ • (∑ i ∈ range N, X i ω) - P[X 0]) 1 P).toReal := by
    intro N
    have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
      (f := ((↑) : Fin N → ℕ)) Fin.val_injective
    have hφ : Measurable fun (ω : ℕ → α) (i : Fin N) => ω i :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
    have hsum : Measurable fun x : Fin N → α => |(N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ a, f a ∂μ| := by
      fun_prop
    have haesm : AEStronglyMeasurable
        (fun ω : ℕ → α => (N : ℝ)⁻¹ • (∑ i ∈ range N, X i ω) - P[X 0]) P := by
      have h1 : Measurable fun ω : ℕ → α => ∑ i ∈ range N, X i ω :=
        Finset.measurable_sum _ fun i _ => hmeas i
      exact ((h1.const_smul (N : ℝ)⁻¹).sub_const (P[X 0])).aestronglyMeasurable
    rw [← Measure.infinitePi_eq_pi, ← hmap, integral_map hφ.aemeasurable hsum.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm haesm]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Fin.sum_univ_eq_sum_range (fun i => f (ω i)) N, smul_eq_mul, Real.norm_eq_abs, hX]
      rw [← hmean]
    · exact haesm
  simp_rw [key]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

end ProbabilityTheory
