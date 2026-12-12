/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityPerturbation

/-!
# Local Lipschitz continuity of the normalized product average

For a weight `W` with `0 < W ≤ M` (no control of its oscillation), the unnormalized average
`ε ↦ ⟨W (·, ε)⟩_X = ∫ W (σ, ε) ∏ X i (σ i) dη^ι` is `M/2`-Lipschitz, uniformly in `ε`, in each
density `X i` for the `L¹(η)` norm: this is the bound `|∫ g (X - Y)| ≤ (M / 2) ‖X - Y‖₁` for a
function `g` with values in `[0, M]`, applied one density at a time. The normalized average
`normalizedProductAverage η W X` (Talagrand's (6.137)) is then Lipschitz near a family `Y`
of densities with constant `M / c Y`, where `c Y = ∫ ⟨W (·, ε)⟩_Y dη(ε) > 0` is its normalization
(`norm_normalizedProductAverage_sub_le_div`). The constant is not uniform in `Y`: for the weights
`exp ∑ θ` of the diluted SK model with `θ ≤ 0` unbounded below the normalization `c Y` is only
positive, which is what Talagrand's Section 6.7 needs (the book's Section 6.6 bounds `|θ|`).

## Main declarations

* `MeasureTheory.abs_integral_pi_withDensity_ofReal_sub_le`: the unnormalized averages.
* `MeasureTheory.abs_integral_integral_pi_withDensity_ofReal_sub_le`: the normalization.
* `MeasureTheory.norm_normalizedProductAverage_sub_le_div`: the normalized averages.
* `MeasureTheory.measurable_integral_integral_pi_withDensity_ofReal_param`: measurability of the
  normalization in a parameter of the weight.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} {ι : Type*} [Fintype ι]
  {W : (ι → α) → α → ℝ} {M : ℝ} {X Y : ι → Lp ℝ 1 η}

local notation "ρ[" X "]" => Measure.pi fun i => η.withDensity fun x => ENNReal.ofReal (X i x)

/-- **A bounded function averaged against two nearby densities.** If `0 ≤ g ≤ M` and `X, Y` are
probability densities in `L¹(η)`, then `|∫ g X dη - ∫ g Y dη| ≤ (M / 2) ‖X - Y‖₁`: centering `g`
in the middle of its range `[0, M]` gives the factor `1 / 2`. -/
theorem abs_integral_withDensity_sub_le_of_le_of_nonneg {g : α → ℝ} (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hgM : ∀ t, g t ≤ M) {X Y : Lp ℝ 1 η} (hX0 : 0 ≤ᵐ[η] X)
    (hX1 : ∫ x, X x ∂η = 1) (hY0 : 0 ≤ᵐ[η] Y) (hY1 : ∫ x, Y x ∂η = 1) :
    |∫ t, g t ∂η.withDensity (fun x => ENNReal.ofReal (X x)) -
        ∫ t, g t ∂η.withDensity (fun x => ENNReal.ofReal (Y x))| ≤ M / 2 * ‖X - Y‖ := by
  have hTV := abs_integral_mul_sub_integral_mul_le_of_integral_eq (μ := η) (g := g) (X := Y)
    (Y := X) (c := M / 2) (δ := M / 2) hg.aestronglyMeasurable
    (fun t => abs_le.2 ⟨by linarith [hg0 t, hgM t], by linarith [hg0 t, hgM t]⟩)
    (L1.integrable_coeFn Y) (L1.integrable_coeFn X) (by rw [hX1, hY1])
  rw [integral_withDensity_ofReal_lp hX0, integral_withDensity_ofReal_lp hY0]
  rw [norm_sub_eq_integral_abs_sub]
  simpa only [mul_comm (g _)] using hTV

variable [IsProbabilityMeasure η]

/-- **The unnormalized averages, one density at a time.** -/
theorem abs_integral_pi_withDensity_ofReal_sub_update_le
    [DecidableEq ι] (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2)
    (hW0 : ∀ σ ε, 0 < W σ ε) (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i)
    (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι) {y : Lp ℝ 1 η} (hy0 : 0 ≤ᵐ[η] y)
    (hy1 : ∫ x, y x ∂η = 1) (ε : α) :
    |∫ σ, W σ ε ∂ρ[X] - ∫ σ, W σ ε ∂ρ[update X i y]| ≤ M / 2 * ‖X i - y‖ := by
  have hgm : ∀ x : ι → α, Measurable fun t => W (update x i t) ε := fun x =>
    hWm.comp ((measurable_update x).prodMk measurable_const)
  have : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (y x)) :=
    isProbabilityMeasure_withDensity_ofReal_lp hy0 hy1
  have hP : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (X i x)) :=
    isProbabilityMeasure_withDensity_ofReal_lp (hX0 i) (hX1 i)
  have := isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  refine (abs_integral_pi_withDensity_sub_update_le_of_forall hWm hW0 hWM hX0 hX1 i hy0 hy1 ε
    (C := fun _ => M / 2 * ‖X i - y‖) (integrable_const _) fun x =>
      abs_integral_withDensity_sub_le_of_le_of_nonneg (hgm x) (fun t => (hW0 _ _).le)
        (fun t => hWM _ _) (hX0 i) (hX1 i) hy0 hy1).trans_eq ?_
  simp

/-- **The unnormalized averages are Lipschitz in the densities.** For a weight with
`0 < W ≤ M` and two families `X, Y` of probability densities in `L¹(η)`,
`|⟨W (·, ε)⟩_X - ⟨W (·, ε)⟩_Y| ≤ (M / 2) ∑ i, ‖X i - Y i‖₁` for every `ε`. -/
theorem abs_integral_pi_withDensity_ofReal_sub_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1)
    (hY0 : ∀ i, 0 ≤ᵐ[η] Y i) (hY1 : ∀ i, ∫ x, Y i x ∂η = 1) (ε : α) :
    |∫ σ, W σ ε ∂ρ[X] - ∫ σ, W σ ε ∂ρ[Y]| ≤ M / 2 * ∑ i, ‖X i - Y i‖ := by
  classical
  have h := dist_le_sum_of_dist_update_le
    (s := {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (f := fun Z : ι → Lp ℝ 1 η => ∫ σ, W σ ε ∂ρ[Z]) (c := fun _ => M / 2) ?_
    (x := X) (y := Y) (fun i => ⟨hX0 i, hX1 i⟩) (fun i => ⟨hY0 i, hY1 i⟩)
  · rw [Real.dist_eq] at h
    simpa only [dist_eq_norm, ← Finset.mul_sum] using h
  · intro Z hZ i y hy
    rw [Real.dist_eq, dist_eq_norm (Z i) y]
    exact abs_integral_pi_withDensity_ofReal_sub_update_le hWm hW0 hWM (fun k => (hZ k).1)
      (fun k => (hZ k).2) i hy.1 hy.2 ε

/-- **The normalization of the average is Lipschitz in the densities.**
`|∫ ⟨W (·, ε)⟩_X dη - ∫ ⟨W (·, ε)⟩_Y dη| ≤ (M / 2) ∑ i, ‖X i - Y i‖₁`. -/
theorem abs_integral_integral_pi_withDensity_ofReal_sub_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1)
    (hY0 : ∀ i, 0 ≤ᵐ[η] Y i) (hY1 : ∀ i, ∫ x, Y i x ∂η = 1) :
    |∫ ε, (∫ σ, W σ ε ∂ρ[X]) ∂η - ∫ ε, (∫ σ, W σ ε ∂ρ[Y]) ∂η| ≤ M / 2 * ∑ i, ‖X i - Y i‖ := by
  rw [← integral_sub (integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hX0 hX1)
    (integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hY0 hY1)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ε, |(∫ σ, W σ ε ∂ρ[X]) - ∫ σ, W σ ε ∂ρ[Y]| ∂η ≤ ∫ _ε, M / 2 * ∑ i, ‖X i - Y i‖ ∂η :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun ε => abs_integral_pi_withDensity_ofReal_sub_le hWm hW0 hWM hX0 hX1
          hY0 hY1 ε)
    _ = M / 2 * ∑ i, ‖X i - Y i‖ := by simp

/-- **Local Lipschitz continuity of the normalized average.** For a weight with `0 < W ≤ M` and two
families `X, Y` of probability densities, the normalized averages are at `L¹(η)` distance at most
`M / c Y * ∑ i, ‖X i - Y i‖₁`, where `c Y = ∫ ⟨W (·, ε)⟩_Y dη(ε) > 0` is the normalization at `Y`.
No assumption on the oscillation of `W` is needed; the constant is not uniform in `Y`. -/
theorem norm_normalizedProductAverage_sub_le_div
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1)
    (hY0 : ∀ i, 0 ≤ᵐ[η] Y i) (hY1 : ∀ i, ∫ x, Y i x ∂η = 1) :
    ‖normalizedProductAverage η W X - normalizedProductAverage η W Y‖ ≤
      M / (∫ ε, (∫ σ, W σ ε ∂ρ[Y]) ∂η) * ∑ i, ‖X i - Y i‖ := by
  set Z : α → ℝ := fun ε => ∫ σ, W σ ε ∂ρ[X] with hZdef
  set Z' : α → ℝ := fun ε => ∫ σ, W σ ε ∂ρ[Y] with hZ'def
  have hZ := integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hX0 hX1
  have hZ' := integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hY0 hY1
  have hc := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1
  have hc' := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hY0 hY1
  have hS : ∫ ε, |Z ε - Z' ε| ∂η ≤ M / 2 * ∑ i, ‖X i - Y i‖ :=
    calc _ ≤ ∫ _ε, M / 2 * ∑ i, ‖X i - Y i‖ ∂η :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun ε => abs_integral_pi_withDensity_ofReal_sub_le hWm hW0 hWM hX0 hX1
            hY0 hY1 ε)
      _ = _ := by simp
  rw [norm_sub_eq_integral_abs_sub]
  have hmain : ∫ ε, |Z ε / (∫ y, Z y ∂η) - Z' ε / ∫ y, Z' y ∂η| ∂η ≤
      2 * (∫ ε, |Z ε - Z' ε| ∂η) / ∫ y, Z' y ∂η := by
    exact integral_abs_div_integral_sub_div_integral_le_div hZ hZ'
      (fun ε => (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε).le) hc hc'
  calc _ = ∫ ε, |Z ε / (∫ y, Z y ∂η) - Z' ε / ∫ y, Z' y ∂η| ∂η := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_normalizedProductAverage hWm hW0 hWM hX0 hX1,
          coeFn_normalizedProductAverage hWm hW0 hWM hY0 hY1] with ε h1 h2
        rw [h1, h2]
    _ ≤ 2 * (∫ ε, |Z ε - Z' ε| ∂η) / ∫ y, Z' y ∂η := hmain
    _ ≤ 2 * (M / 2 * ∑ i, ‖X i - Y i‖) / ∫ y, Z' y ∂η := by gcongr
    _ = _ := by ring

local notation "𝒟[" η "]" => {f : Lp ℝ 1 η // 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1}

/-- The normalization of a positive bounded weight is continuous in its input densities. -/
private theorem continuous_integral_integral_pi_withDensity_ofReal
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) :
    Continuous fun X : ι → 𝒟[η] => ∫ ε, ∫ σ, W σ ε
      ∂ρ[fun i => (X i : Lp ℝ 1 η)] ∂η := by
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  have hbound : Continuous fun X : ι → 𝒟[η] =>
      M / 2 * ∑ i, dist (X i : Lp ℝ 1 η) (X₀ i : Lp ℝ 1 η) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).subtype_val).dist continuous_const)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun X => ?_)
    (by simpa using hbound.tendsto X₀))
  change |(∫ ε, ∫ σ, W σ ε ∂ρ[fun i => (X i : Lp ℝ 1 η)] ∂η) -
    (∫ ε, ∫ σ, W σ ε ∂ρ[fun i => (X₀ i : Lp ℝ 1 η)] ∂η)| ≤ _
  simp only [dist_eq_norm]
  exact abs_integral_integral_pi_withDensity_ofReal_sub_le hWm hW0 hWM
    (fun i => (X i).2.1) (fun i => (X i).2.2) (fun i => (X₀ i).2.1) (fun i => (X₀ i).2.2)

/-- A positive bounded weight gives a continuous normalized average on families of densities.
The normalization at the limiting family is positive, with no uniform lower bound needed. -/
theorem continuous_normalizedProductAverage
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) :
    Continuous fun X : ι → 𝒟[η] => normalizedProductAverage η W (fun i => (X i : Lp ℝ 1 η)) := by
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  let C : ℝ := M / (∫ ε, ∫ σ, W σ ε ∂ρ[fun i => (X₀ i : Lp ℝ 1 η)] ∂η)
  have hbound : Continuous fun X : ι → 𝒟[η] =>
      C * ∑ i, dist (X i : Lp ℝ 1 η) (X₀ i : Lp ℝ 1 η) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).subtype_val).dist continuous_const)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun X => ?_)
    (by simpa using hbound.tendsto X₀))
  simp only [dist_eq_norm]
  exact norm_normalizedProductAverage_sub_le_div hWm hW0 hWM
    (fun i => (X i).2.1) (fun i => (X i).2.2) (fun i => (X₀ i).2.1) (fun i => (X₀ i).2.2)

section Measurability

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {W : Θ → (ι → α) → α → ℝ} {M : Θ → ℝ}

/-- **Joint measurability of the normalization.** For a weight that is jointly measurable in
`(θ, σ, ε)` with `0 < W θ ≤ M θ`, the normalization `∫ ε, ⟨W θ (·, ε)⟩_X dη(ε)` is jointly
measurable in the parameter `θ` and in a family `X` of probability densities (a family in the
closed subset of probability densities of `L¹(η)`): it is measurable in `θ` and, by
`abs_integral_integral_pi_withDensity_ofReal_sub_le`, continuous in `X`. -/
theorem measurable_integral_integral_pi_withDensity_ofReal_subtype
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2)
    (hW0 : ∀ θ σ ε, 0 < W θ σ ε) (hWM : ∀ θ σ ε, W θ σ ε ≤ M θ) :
    Measurable fun p : Θ × (ι → 𝒟[η]) =>
      ∫ ε, ∫ σ, W p.1 σ ε ∂ρ[fun i => (p.2 i : Lp ℝ 1 η)] ∂η := by
  let u : (ι → 𝒟[η]) → Θ → ℝ := fun X θ =>
    ∫ ε, ∫ σ, W θ σ ε ∂ρ[fun i => (X i : Lp ℝ 1 η)] ∂η
  have hu (θ : Θ) : Continuous fun X => u X θ := by
    have hθm : Measurable fun p : (ι → α) × α => W θ p.1 p.2 :=
      hWm.comp (measurable_const.prodMk measurable_id)
    exact continuous_integral_integral_pi_withDensity_ofReal (η := η) hθm (hW0 θ) (hWM θ)
  have hm (X : ι → 𝒟[η]) : Measurable (u X) :=
    measurable_integral_integral_pi_withDensity_ofReal_param
      (X := fun i => (X i : Lp ℝ 1 η)) hWm
  have h : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (ι := ι → 𝒟[η]) (α := Θ) (β := ℝ)
      (u := u) hu hm
  change Measurable fun p : Θ × (ι → 𝒟[η]) => Function.uncurry u (p.2, p.1)
  exact h.comp measurable_swap

end Measurability

end MeasureTheory
