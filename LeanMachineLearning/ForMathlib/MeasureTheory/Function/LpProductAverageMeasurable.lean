/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityClip
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverageLocalLipschitz

/-!
# Joint measurability of the normalized average of a weight over densities

For positive weights `W θ`, jointly measurable in the parameter and the spins and bounded above
for each `θ`, the normalized average `normalizedProductAverage η (W θ) X`
is jointly measurable in `(θ, X)` for `X` ranging over the probability densities
(`MeasureTheory.measurable_normalizedProductAverage_subtype_of_pos`). For weights bounded away
from zero for each parameter, the same holds over all classes of `L¹(η)` after clipping
(`MeasureTheory.measurable_normalizedProductAverage_clipDensity`). The proof combines the
measurability in `θ` for fixed `X` with the continuity in `X` for fixed `θ`
(`continuous_normalizedProductAverage`), through a Carathéodory-type lemma.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsProbabilityMeasure η]
  {ι : Type*} [Fintype ι] {Θ : Type*} [MeasurableSpace Θ]
  [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- A positive weight, bounded above for each parameter, gives a jointly measurable normalized
average on the probability densities. The normalization is continuous and positive at each
family of densities, so there is no need for a uniform positive lower bound on the weight. -/
theorem measurable_normalizedProductAverage_subtype_of_pos {W : Θ → (ι → α) → α → ℝ} {M : Θ → ℝ}
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2)
    (hW0 : ∀ θ σ ε, 0 < W θ σ ε) (hWM : ∀ θ σ ε, W θ σ ε ≤ M θ) :
    Measurable fun p : Θ × (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) =>
      normalizedProductAverage η (W p.1) (fun i => (p.2 i : Lp ℝ 1 η)) := by
  let u : (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) → Θ → Lp ℝ 1 η :=
    fun X θ => normalizedProductAverage η (W θ) (fun i => (X i : Lp ℝ 1 η))
  have hu (θ : Θ) : Continuous fun X => u X θ := by
    have hθm : Measurable fun p : (ι → α) × α => W θ p.1 p.2 :=
      hWm.comp (measurable_const.prodMk measurable_id)
    exact continuous_normalizedProductAverage (η := η) hθm (hW0 θ) (hWM θ)
  have hm : ∀ X, Measurable (u X) := fun X =>
    measurable_normalizedProductAverage_param (Θ := Θ) (W := W) (M := M) hWm hW0
      hWM (fun i => (X i).property.1) fun i => (X i).property.2
  have h : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (u := u) hu hm
  change Measurable fun p : Θ × (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) =>
    Function.uncurry u (p.2, p.1)
  exact h.comp measurable_swap

/-- The normalized average is jointly measurable for a weight bounded between two positive
constants depending on the parameter. -/
theorem measurable_normalizedProductAverage_subtype {W : Θ → (ι → α) → α → ℝ} {m M : Θ → ℝ}
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2) (hm0 : ∀ θ, 0 < m θ)
    (hWb : ∀ θ σ ε, m θ ≤ W θ σ ε ∧ W θ σ ε ≤ M θ) :
    Measurable fun p : Θ × (ι → {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}) =>
      normalizedProductAverage η (W p.1) (fun i => (p.2 i : Lp ℝ 1 η)) :=
  measurable_normalizedProductAverage_subtype_of_pos hWm
    (fun θ σ ε => (hm0 θ).trans_le (hWb θ σ ε).1) (fun θ σ ε => (hWb θ σ ε).2)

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
