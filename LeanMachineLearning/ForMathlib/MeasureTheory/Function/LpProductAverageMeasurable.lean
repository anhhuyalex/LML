/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityClip
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage

/-!
# Joint measurability of the normalized average of a weight over densities

For positive weights `W θ`, jointly measurable in the parameter and the spins and bounded between
two positive constants depending on `θ`, the normalized average `normalizedProductAverage η (W θ) X`
is jointly measurable in `(θ, X)` for `X` ranging over the probability densities
(`MeasureTheory.measurable_normalizedProductAverage_subtype`), and over all classes of `L¹(η)` after
clipping (`MeasureTheory.measurable_normalizedProductAverage_clipDensity`). The proof combines the
measurability in `θ` for fixed `X` with the continuity in `X` for fixed `θ`
(Lemma 6.6.2, `norm_normalizedProductAverage_sub_le`), through a Carathéodory-type lemma.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsProbabilityMeasure η]
  {ι : Type*} [Fintype ι] {Θ : Type*} [MeasurableSpace Θ]
  [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **Joint measurability of the normalized average in the weight parameter and the densities.**
Let `W θ` be positive weights, jointly measurable in `(θ, σ, ε)`, bounded between `m θ > 0` and
`M θ`. Then `(θ, X) ↦ normalizedProductAverage η (W θ) X` is measurable on `Θ × 𝒟^ι`: it is
measurable in `θ` for fixed `X` and continuous in `X` for fixed `θ`, by the Lipschitz estimate
`norm_normalizedProductAverage_sub_le` with the oscillation `log (M θ / m θ)`. -/
theorem measurable_normalizedProductAverage_subtype {W : Θ → (ι → α) → α → ℝ} {m M : Θ → ℝ}
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2) (hm0 : ∀ θ, 0 < m θ)
    (hWb : ∀ θ σ ε, m θ ≤ W θ σ ε ∧ W θ σ ε ≤ M θ) :
    Measurable fun p : Θ × (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) =>
      normalizedProductAverage η (W p.1) (fun i => (p.2 i : Lp ℝ 1 η)) := by
  classical
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure η
  let u : (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) → Θ → Lp ℝ 1 η :=
    fun X θ => normalizedProductAverage η (W θ) (fun i => (X i : Lp ℝ 1 η))
  have hW0 : ∀ θ σ ε, 0 < W θ σ ε := fun θ σ ε => (hm0 θ).trans_le (hWb θ σ ε).1
  have hu : ∀ θ, Continuous fun X => u X θ := by
    intro θ
    refine continuous_iff_continuousAt.2 fun X₀ => ?_
    have hbound : Continuous fun X : ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} =>
        ∑ i, (Real.exp (Real.log (M θ / m θ)) - 1) *
          dist (X i : Lp ℝ 1 η) (X₀ i : Lp ℝ 1 η) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (((continuous_apply i).subtype_val).dist continuous_const)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun X => ?_)
      (by simpa using hbound.tendsto X₀))
    rw [dist_eq_norm]
    have hMm : 0 < M θ / m θ := div_pos ((hm0 θ).trans_le ((hWb θ (fun _ => a₀) a₀).1.trans
      (hWb θ _ _).2)) (hm0 θ)
    refine (norm_normalizedProductAverage_sub_le (W := W θ) (M := M θ)
      (hWm.comp (measurable_const.prodMk measurable_id)) (hW0 θ) (fun σ ε => (hWb θ σ ε).2)
      (o := fun _ => Real.log (M θ / m θ)) ?_ (fun i => (X i).2.1) (fun i => (X i).2.2)
      (fun i => (X₀ i).2.1) fun i => (X₀ i).2.2).trans_eq (by simp [dist_eq_norm])
    intro i σ s t ε
    rw [Real.exp_log hMm]
    calc W θ (update σ i s) ε ≤ M θ := (hWb θ _ _).2
      _ = M θ / m θ * m θ := by field_simp [(hm0 θ).ne']
      _ ≤ M θ / m θ * W θ (update σ i t) ε :=
        mul_le_mul_of_nonneg_left (hWb θ _ _).1 hMm.le
  have hm : ∀ X, Measurable (u X) := fun X =>
    measurable_normalizedProductAverage_param (Θ := Θ) (W := W) (M := M) hWm hW0
      (fun θ σ ε => (hWb θ σ ε).2) (fun i => (X i).2.1) fun i => (X i).2.2
  have h : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (u := u) hu hm
  have h' : Measurable fun p : Θ × (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) =>
      Function.uncurry u (p.2, p.1) := h.comp (measurable_snd.prodMk measurable_fst)
  exact h'

/-- The same with arbitrary classes in place of densities: the densities are first clipped. -/
theorem measurable_normalizedProductAverage_clipDensity {W : Θ → (ι → α) → α → ℝ}
    {m M : Θ → ℝ} (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2)
    (hm0 : ∀ θ, 0 < m θ) (hWb : ∀ θ σ ε, m θ ≤ W θ σ ε ∧ W θ σ ε ≤ M θ) :
    Measurable fun p : Θ × (ι → Lp ℝ 1 η) =>
      normalizedProductAverage η (W p.1) (fun i => clipDensity η (p.2 i)) := by
  let clipSub : Lp ℝ 1 η → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} := fun f =>
    ⟨clipDensity η f, clipDensity_mem η f⟩
  have hclipSub : Measurable clipSub := measurable_clipDensity.subtype_mk
  have hcl : Measurable fun p : Θ × (ι → Lp ℝ 1 η) => (p.1, fun i => clipSub (p.2 i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      hclipSub.comp ((measurable_pi_apply i).comp measurable_snd))
  have h := (measurable_normalizedProductAverage_subtype (η := η) hWm hm0 hWb).comp hcl
  exact h

end MeasureTheory
