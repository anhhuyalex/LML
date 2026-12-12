/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityPerturbation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The normalized average of a weight over a product of probability densities

Let `η` be a probability measure on a spin space `α`, `ι` a finite set of sites, and
`W : (ι → α) → α → ℝ` a weight depending on a configuration `σ ∈ α^ι` and on an extra spin `ε`.
For a family `X : ι → L¹(η)` of probability densities, `ρ[X]` is the product probability measure
with density `∏ i, X i (σ i)` with respect to `η^ι`, and `⟨f⟩_X = ∫ f dρ[X]`.
`normalizedProductAverage η W X` is the `L¹(η)` class of the function
`ε ↦ ⟨W(·, ε)⟩_X / ∫ ⟨W(·, ε')⟩_X dη(ε')`, a probability density in `ε`.

For a bounded, positive, jointly measurable weight, the map
`X ↦ normalizedProductAverage η W X` is Lipschitz in each density, with a constant given by the
multiplicative oscillation `e^{o i}` of `W` in the `i`-th spin
(`norm_normalizedProductAverage_sub_le`). This is Talagrand's Lemma 6.6.2 (the estimate
(6.139)), for the weight `W(σ, ε) = exp ∑_j θ_j(σ_{I_j}, ε)` of the diluted SK model.

## Main declarations

* `MeasureTheory.normalizedProductAverage`: the normalized average (6.137).
* `MeasureTheory.normalizedProductAverage_nonneg`,
  `MeasureTheory.integral_normalizedProductAverage`: it is a probability density.
* `MeasureTheory.abs_integral_withDensity_sub_le_of_mul_le`: the one-spin estimate (6.146)-(6.147)
  in a form that gives the factor `(e^o - 1) / 2`.
* `MeasureTheory.norm_normalizedProductAverage_sub_update_le`: replace one density.
* `MeasureTheory.norm_normalizedProductAverage_sub_le`: the sum over all densities.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.6, (6.135)-(6.147).
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (η : Measure α) {ι : Type*} [Fintype ι]

local notation "ρ[" X "]" => Measure.pi fun i => η.withDensity fun x => ENNReal.ofReal (X i x)

/-- A density in `L¹(η)` defines a finite measure `η.withDensity (ofReal f)`. -/
instance isFiniteMeasure_withDensity_ofReal_lp (f : Lp ℝ 1 η) :
    IsFiniteMeasure (η.withDensity fun x => ENNReal.ofReal (f x)) :=
  isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn f).hasFiniteIntegral

variable {η}

/-- A nonnegative density of integral one in `L¹(η)` defines a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal_lp {f : Lp ℝ 1 η} (hf : 0 ≤ᵐ[η] f)
    (h : ∫ x, f x ∂η = 1) : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn f) hf, h]
  simp

/-- Integrals against a density in `L¹(η)` that is nonnegative almost everywhere. -/
theorem integral_withDensity_ofReal_lp {f : Lp ℝ 1 η} (hf : 0 ≤ᵐ[η] f) (g : α → ℝ) :
    ∫ x, g x ∂η.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, f x * g x ∂η := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => by simp)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simp [ENNReal.toReal_ofReal hx]

variable (η) (W : (ι → α) → α → ℝ) in
open scoped Classical in
/-- **The normalized average of a weight over a product of densities** (Talagrand's (6.137)).
For `X : ι → L¹(η)` consisting of probability densities, `ρ[X]` is the product probability
measure with density `∏ X i (σ i)` with respect to `η^ι`, and this is the `L¹(η)` class of the
function `ε ↦ ⟨W(·, ε)⟩_X / ∫ ⟨W(·, ε')⟩_X dη(ε')`, where `⟨f⟩_X = ∫ f dρ[X]`. For a
bounded positive jointly measurable weight `W` it is a probability density
(`normalizedProductAverage_nonneg`, `integral_normalizedProductAverage`); otherwise (when the
function is not integrable) it is `0`. -/
noncomputable def normalizedProductAverage (X : ι → Lp ℝ 1 η) : Lp ℝ 1 η :=
  if h : MemLp (fun ε => (∫ σ, W σ ε ∂ρ[X]) / ∫ ε', (∫ σ, W σ ε' ∂ρ[X]) ∂η) 1 η then
    h.toLp _ else 0

section Bounded

variable {W : (ι → α) → α → ℝ} {X : ι → Lp ℝ 1 η}

/-- The product of the probability measures with densities `X i` is a probability measure. -/
theorem isProbabilityMeasure_pi_withDensity_ofReal (hX0 : ∀ i, 0 ≤ᵐ[η] X i)
    (hX1 : ∀ i, ∫ x, X i x ∂η = 1) : IsProbabilityMeasure ρ[X] := by
  have : ∀ i, IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (X i x)) :=
    fun i => isProbabilityMeasure_withDensity_ofReal_lp (hX0 i) (hX1 i)
  infer_instance

/-- The unnormalized average `ε ↦ ⟨W(·, ε)⟩_X` is measurable for a jointly measurable weight. -/
theorem measurable_integral_pi_withDensity_ofReal
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) :
    Measurable fun ε => ∫ σ, W σ ε ∂ρ[X] := by
  have h : StronglyMeasurable (Function.uncurry fun (ε : α) (σ : ι → α) => W σ ε) :=
    (hWm.comp measurable_swap).stronglyMeasurable
  exact (h.integral_prod_right').measurable

variable {M : ℝ}

/-- A bounded jointly measurable weight is integrable for the product measure. -/
theorem integrable_pi_withDensity_ofReal_of_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (ε : α) :
    Integrable (fun σ => W σ ε) ρ[X] := by
  have := isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  refine Integrable.of_bound ?_ M (ae_of_all _ fun σ => ?_)
  · exact (hWm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (hW0 σ ε)]; exact hWM σ ε

/-- A positive weight has positive averages. -/
theorem integral_pi_withDensity_ofReal_pos
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (ε : α) :
    0 < ∫ σ, W σ ε ∂ρ[X] := by
  have := isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  rw [integral_pos_iff_support_of_nonneg (fun σ => (hW0 σ ε).le)
    (integrable_pi_withDensity_ofReal_of_le hWm hW0 hWM hX0 hX1 ε)]
  have : Function.support (fun σ => W σ ε) = Set.univ :=
    Set.eq_univ_of_forall fun σ => (hW0 σ ε).ne'
  rw [this]
  simp

/-- The averages of a weight bounded by `M` are bounded by `M`. -/
theorem integral_pi_withDensity_ofReal_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (ε : α) :
    ∫ σ, W σ ε ∂ρ[X] ≤ M := by
  have := isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  calc ∫ σ, W σ ε ∂ρ[X] ≤ ∫ _σ, M ∂ρ[X] :=
        integral_mono (integrable_pi_withDensity_ofReal_of_le hWm hW0 hWM hX0 hX1 ε)
          (integrable_const M) fun σ => hWM σ ε
    _ = M := by simp

variable [IsProbabilityMeasure η]

/-- The unnormalized average of a bounded positive weight is integrable in `ε`. -/
theorem integrable_integral_pi_withDensity_ofReal
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    Integrable (fun ε => ∫ σ, W σ ε ∂ρ[X]) η := by
  refine Integrable.of_bound (measurable_integral_pi_withDensity_ofReal hWm).aestronglyMeasurable
    M (ae_of_all _ fun ε => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε)]
  exact integral_pi_withDensity_ofReal_le hWm hW0 hWM hX0 hX1 ε

/-- The normalizing constant `∫ ⟨W(·, ε)⟩_X dη(ε)` is positive. -/
theorem integral_integral_pi_withDensity_ofReal_pos
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    0 < ∫ ε, (∫ σ, W σ ε ∂ρ[X]) ∂η := by
  have hint := integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hX0 hX1
  rw [integral_pos_iff_support_of_nonneg
    (fun ε => (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε).le) hint]
  have : Function.support (fun ε => ∫ σ, W σ ε ∂ρ[X]) = Set.univ :=
    Set.eq_univ_of_forall fun ε => (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε).ne'
  rw [this]
  simp

/-- The normalized average is in `L¹(η)`: it is bounded and measurable. -/
theorem memLp_integral_pi_withDensity_ofReal_div
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    MemLp (fun ε => (∫ σ, W σ ε ∂ρ[X]) / ∫ ε', (∫ σ, W σ ε' ∂ρ[X]) ∂η) 1 η := by
  have hc := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1
  have hm := measurable_integral_pi_withDensity_ofReal (X := X) hWm
  refine MemLp.of_bound (hm.div_const _).aestronglyMeasurable
    (M / ∫ ε', (∫ σ, W σ ε' ∂ρ[X]) ∂η) (ae_of_all _ fun ε => ?_)
  have h1 := integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε
  have h2 := integral_pi_withDensity_ofReal_le hWm hW0 hWM hX0 hX1 ε
  rw [Real.norm_eq_abs, abs_of_pos (div_pos h1 hc)]
  exact div_le_div_of_nonneg_right h2 hc.le

/-- Almost everywhere, `normalizedProductAverage η W X` is the ratio (6.137). -/
theorem coeFn_normalizedProductAverage
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    ⇑(normalizedProductAverage η W X) =ᵐ[η]
      fun ε => (∫ σ, W σ ε ∂ρ[X]) / ∫ ε', (∫ σ, W σ ε' ∂ρ[X]) ∂η := by
  have hmem := memLp_integral_pi_withDensity_ofReal_div hWm hW0 hWM hX0 hX1
  have : normalizedProductAverage η W X = hmem.toLp _ := by
    simp only [normalizedProductAverage, hmem, ↓reduceDIte]
  rw [this]
  exact hmem.coeFn_toLp

/-- The normalized average is nonnegative. -/
theorem normalizedProductAverage_nonneg
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    0 ≤ᵐ[η] normalizedProductAverage η W X := by
  have hc := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1
  filter_upwards [coeFn_normalizedProductAverage hWm hW0 hWM hX0 hX1] with ε hε
  rw [hε]
  exact div_nonneg (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε).le hc.le

/-- The normalized average has integral one (`Av f = 1` below (6.137)). -/
theorem integral_normalizedProductAverage
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    ∫ ε, normalizedProductAverage η W X ε ∂η = 1 := by
  have hc := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1
  rw [integral_congr_ae (coeFn_normalizedProductAverage hWm hW0 hWM hX0 hX1), integral_div,
    div_self hc.ne']


omit [IsProbabilityMeasure η] in
/-- The `L¹(η)` norm of a difference is the integral of the pointwise absolute difference. -/
theorem norm_sub_eq_integral_abs_sub (f g : Lp ℝ 1 η) : ‖f - g‖ = ∫ x, |f x - g x| ∂η := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Real.norm_eq_abs]; rfl

/-- **A positive function of bounded multiplicative oscillation, averaged against two nearby
densities.** If `g > 0` satisfies `g s ≤ e^o g t` for all `s, t`, and `X, Y` are probability
densities in `L¹(η)`, then
`|∫ g X dη - ∫ g Y dη| ≤ (e^o - 1) / 2 * ‖X - Y‖₁ * ∫ g Y dη`. The factor `1/2` is the gain from
centering `g` in the middle of its range `[m, e^o m]`. -/
theorem abs_integral_withDensity_sub_le_of_mul_le {g : α → ℝ} {o : ℝ}
    (hg : Measurable g) (hg0 : ∀ t, 0 < g t) (hosc : ∀ s t, g s ≤ Real.exp o * g t)
    {X Y : Lp ℝ 1 η} (hX0 : 0 ≤ᵐ[η] X) (hX1 : ∫ x, X x ∂η = 1) (hY0 : 0 ≤ᵐ[η] Y)
    (hY1 : ∫ x, Y x ∂η = 1) :
    |∫ t, g t ∂η.withDensity (fun x => ENNReal.ofReal (X x)) -
        ∫ t, g t ∂η.withDensity (fun x => ENNReal.ofReal (Y x))| ≤
      (Real.exp o - 1) / 2 * ‖X - Y‖ *
        ∫ t, g t ∂η.withDensity (fun x => ENNReal.ofReal (Y x)) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure η
  set m : ℝ := ⨅ t, g t with hm
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hg0 t).le⟩
  have hmle : ∀ t, m ≤ g t := fun t => ciInf_le hbdd t
  have hlow : ∀ s, (Real.exp o)⁻¹ * g s ≤ m := fun s =>
    le_ciInf fun t => by
      rw [inv_mul_le_iff₀ (Real.exp_pos o)]; exact hosc s t
  have hge : ∀ s, g s ≤ Real.exp o * m := fun s => by
    calc g s = Real.exp o * ((Real.exp o)⁻¹ * g s) := by field_simp
      _ ≤ Real.exp o * m := mul_le_mul_of_nonneg_left (hlow s) (Real.exp_pos o).le
  have h1 : 1 ≤ Real.exp o := by
    obtain ⟨t⟩ := ‹Nonempty α›
    have := hosc t t
    nlinarith [hg0 t, Real.exp_pos o]
  have hmpos : 0 < m := by
    obtain ⟨t⟩ := ‹Nonempty α›
    exact lt_of_lt_of_le (mul_pos (inv_pos.2 (Real.exp_pos o)) (hg0 t)) (hlow t)
  have hgc : ∀ t, |g t - (1 + Real.exp o) * m / 2| ≤ (Real.exp o - 1) * m / 2 := fun t => by
    rw [abs_le]
    constructor <;> nlinarith [hmle t, hge t]
  have hTV := abs_integral_mul_sub_integral_mul_le_of_integral_eq (μ := η) (g := g) (X := Y)
    (Y := X)
    (c := (1 + Real.exp o) * m / 2) (δ := (Real.exp o - 1) * m / 2) hg.aestronglyMeasurable hgc
    (L1.integrable_coeFn Y) (L1.integrable_coeFn X) (by rw [hX1, hY1])
  rw [integral_withDensity_ofReal_lp hX0, integral_withDensity_ofReal_lp hY0]
  have hgb : ∀ t, ‖g t‖ ≤ Real.exp o * m := fun t => by
    rw [Real.norm_eq_abs, abs_of_pos (hg0 t)]; exact hge t
  have hYg : Integrable (fun t => Y t * g t) η :=
    (L1.integrable_coeFn Y).mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hmY : m ≤ ∫ t, Y t * g t ∂η := by
    calc m = ∫ t, Y t * m ∂η := by rw [integral_mul_const, hY1, one_mul]
      _ ≤ ∫ t, Y t * g t ∂η := by
        refine integral_mono_ae ((L1.integrable_coeFn Y).mul_const m) hYg ?_
        filter_upwards [hY0] with t ht
        exact mul_le_mul_of_nonneg_left (hmle t) ht
  have hnorm : ‖X - Y‖ = ∫ t, |X t - Y t| ∂η := norm_sub_eq_integral_abs_sub X Y
  have hTV' : |∫ t, X t * g t ∂η - ∫ t, Y t * g t ∂η| ≤
      (Real.exp o - 1) * m / 2 * ‖X - Y‖ := by
    rw [hnorm]
    simpa only [mul_comm (g _)] using hTV
  refine hTV'.trans ?_
  have hn : 0 ≤ ‖X - Y‖ := norm_nonneg _
  have : 0 ≤ Real.exp o - 1 := by linarith
  nlinarith [mul_nonneg this hn]

section Oscillation

variable [DecidableEq ι]

omit [Fintype ι] [IsProbabilityMeasure η] in
/-- Replacing the `i`-th density by `y` keeps a family of probability densities. -/
theorem update_mem_densities (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι)
    {y : Lp ℝ 1 η} (hy0 : 0 ≤ᵐ[η] y) (hy1 : ∫ x, y x ∂η = 1) :
    (∀ k, 0 ≤ᵐ[η] update X i y k) ∧ ∀ k, ∫ x, update X i y k x ∂η = 1 := by
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases hk : k = i
  · subst hk; simpa using hy0
  · simpa [update_of_ne hk] using hX0 k
  · subst hk; simpa using hy1
  · simpa [update_of_ne hk] using hX1 k

omit [Fintype ι] in
/-- The integral over the `i`-th spin, with the others fixed, is jointly measurable in the other
spins for a jointly measurable weight. -/
theorem measurable_integral_update_pi
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (i : ι) (ε : α) (ν' : Measure α)
    [IsProbabilityMeasure ν'] : Measurable fun x : ι → α => ∫ t, W (update x i t) ε ∂ν' := by
  have : StronglyMeasurable (Function.uncurry fun (x : ι → α) (t : α) => W (update x i t) ε) :=
    (hWm.comp (measurable_update'.prodMk measurable_const)).stronglyMeasurable
  exact (this.integral_prod_right').measurable

omit [IsProbabilityMeasure η] in
/-- The integral over the `i`-th spin, with the others fixed, of a bounded weight is integrable
against the product of the densities. -/
theorem integrable_integral_update_pi
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι)
    (ε : α) (ν' : Measure α) [IsProbabilityMeasure ν'] :
    Integrable (fun x : ι → α => ∫ t, W (update x i t) ε ∂ν') ρ[X] := by
  have := isProbabilityMeasure_pi_withDensity_ofReal hX0 hX1
  refine Integrable.of_bound (measurable_integral_update_pi hWm i ε ν').aestronglyMeasurable M
    (ae_of_all _ fun x => ?_)
  have := norm_integral_le_of_norm_le_const (μ := ν') (f := fun t => W (update x i t) ε)
    (C := M) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (hW0 _ _)]; exact hWM _ _)
  simpa using this

/-- **Integrating out one spin of the product of densities.** Replacing the `i`-th density `X i`
by `y`, the average of the weight against the new product is the average over the other spins of
the average over the `i`-th spin against `y`. -/
theorem integral_pi_withDensity_update_eq
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι)
    {y : Lp ℝ 1 η} (hy0 : 0 ≤ᵐ[η] y) (hy1 : ∫ x, y x ∂η = 1) (ε : α) :
    ∫ σ, W σ ε ∂ρ[update X i y] = ∫ x, ∫ t, W (update x i t) ε
      ∂(η.withDensity fun x => ENNReal.ofReal (y x)) ∂ρ[X] := by
  obtain ⟨hY0, hY1⟩ := update_mem_densities hX0 hX1 i hy0 hy1
  have hρY : ρ[update X i y] = Measure.pi (update (fun k => η.withDensity fun x =>
      ENNReal.ofReal (X k x)) i (η.withDensity fun x => ENNReal.ofReal (y x))) := by
    congr 1; funext k
    exact Function.apply_update (fun _ (z : Lp ℝ 1 η) => η.withDensity fun x =>
      ENNReal.ofReal (z x)) X i y k
  have hf' := integrable_pi_withDensity_ofReal_of_le hWm hW0 hWM hY0 hY1 ε
  have : ∀ k, IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (X k x)) :=
    fun k => isProbabilityMeasure_withDensity_ofReal_lp (hX0 k) (hX1 k)
  have : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (y x)) :=
    isProbabilityMeasure_withDensity_ofReal_lp hy0 hy1
  rw [hρY]
  exact integral_pi_update_eq_integral_update
    (fun k => η.withDensity fun x => ENNReal.ofReal (X k x)) i _ (by rw [← hρY]; exact hf')

/-- **Coordinatewise comparison of the unnormalized averages.** If integrating out the `i`-th spin
of the weight against `X i` and against `y` gives results within `C x` of each other (for every
configuration `x` of the other spins), then the averages against the products of the densities
`X` and `update X i y` are within `∫ C dρ[X]`. -/
theorem abs_integral_pi_withDensity_sub_update_le_of_forall
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι)
    {y : Lp ℝ 1 η} (hy0 : 0 ≤ᵐ[η] y) (hy1 : ∫ x, y x ∂η = 1) (ε : α) {C : (ι → α) → ℝ}
    (hC : Integrable C ρ[X])
    (hb : ∀ x : ι → α, |∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (X i x)) -
      ∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (y x))| ≤ C x) :
    |∫ σ, W σ ε ∂ρ[X] - ∫ σ, W σ ε ∂ρ[update X i y]| ≤ ∫ x, C x ∂ρ[X] := by
  have hP : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (X i x)) :=
    isProbabilityMeasure_withDensity_ofReal_lp (hX0 i) (hX1 i)
  have hν : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (y x)) :=
    isProbabilityMeasure_withDensity_ofReal_lp hy0 hy1
  have hf := integrable_pi_withDensity_ofReal_of_le hWm hW0 hWM hX0 hX1 ε
  have hZ : ∫ σ, W σ ε ∂ρ[X] = ∫ x, ∫ t, W (update x i t) ε
      ∂(η.withDensity fun x => ENNReal.ofReal (X i x)) ∂ρ[X] :=
    integral_pi_eq_integral_update (fun k => η.withDensity fun x => ENNReal.ofReal (X k x)) i hf
  rw [hZ, integral_pi_withDensity_update_eq hWm hW0 hWM hX0 hX1 i hy0 hy1 ε,
    ← integral_sub (integrable_integral_update_pi hWm hW0 hWM hX0 hX1 i ε _)
      (integrable_integral_update_pi hWm hW0 hWM hX0 hX1 i ε _)]
  calc _ = ‖∫ x, (∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (X i x)) -
          ∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (y x))) ∂ρ[X]‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, C x ∂ρ[X] := norm_integral_le_of_norm_le hC (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hb x)

/-- **One density at a time.** -/
theorem norm_normalizedProductAverage_sub_update_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) {o : ι → ℝ}
    (hosc : ∀ i σ s t ε, W (update σ i s) ε ≤ Real.exp (o i) * W (update σ i t) ε)
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) (i : ι) {y : Lp ℝ 1 η}
    (hy0 : 0 ≤ᵐ[η] y) (hy1 : ∫ x, y x ∂η = 1) :
    ‖normalizedProductAverage η W X - normalizedProductAverage η W (update X i y)‖ ≤
      (Real.exp (o i) - 1) * ‖X i - y‖ := by
  set Y := update X i y with hYdef
  obtain ⟨hY0, hY1⟩ := update_mem_densities hX0 hX1 i hy0 hy1
  -- the pointwise bound for the unnormalized averages
  have hkey : ∀ ε, |(∫ σ, W σ ε ∂ρ[X]) - ∫ σ, W σ ε ∂ρ[Y]| ≤
      ((Real.exp (o i) - 1) / 2 * ‖X i - y‖) * ∫ σ, W σ ε ∂ρ[Y] := by
    intro ε
    set κ : ℝ := (Real.exp (o i) - 1) / 2 * ‖X i - y‖ with hκ
    have hgm : ∀ x : ι → α, Measurable fun t => W (update x i t) ε := fun x =>
      hWm.comp ((measurable_update x).prodMk measurable_const)
    have : IsProbabilityMeasure (η.withDensity fun x => ENNReal.ofReal (y x)) :=
      isProbabilityMeasure_withDensity_ofReal_lp hy0 hy1
    have hGi := integrable_integral_update_pi hWm hW0 hWM hX0 hX1 i ε
      (η.withDensity fun x => ENNReal.ofReal (y x))
    have hb : ∀ x : ι → α, |∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (X i x))
        - ∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (y x))| ≤
        κ * ∫ t, W (update x i t) ε ∂(η.withDensity fun x => ENNReal.ofReal (y x)) := fun x =>
      abs_integral_withDensity_sub_le_of_mul_le (hgm x) (fun t => hW0 _ _)
        (fun s t => hosc i x s t ε) (hX0 i) (hX1 i) hy0 hy1
    refine (abs_integral_pi_withDensity_sub_update_le_of_forall hWm hW0 hWM hX0 hX1 i hy0 hy1 ε
      (hGi.const_mul κ) hb).trans_eq ?_
    rw [integral_const_mul, ← integral_pi_withDensity_update_eq hWm hW0 hWM hX0 hX1 i hy0 hy1 ε]
  have hcX := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1
  have hcY := integral_integral_pi_withDensity_ofReal_pos hWm hW0 hWM hY0 hY1
  have hratio := integral_abs_div_integral_sub_div_integral_le
    (integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hX0 hX1)
    (integrable_integral_pi_withDensity_ofReal hWm hW0 hWM hY0 hY1)
    (fun ε => (integral_pi_withDensity_ofReal_pos hWm hW0 hWM hX0 hX1 ε).le) hcX hcY hkey
  rw [norm_sub_eq_integral_abs_sub]
  calc ∫ ε, |normalizedProductAverage η W X ε - normalizedProductAverage η W Y ε| ∂η
      = ∫ ε, |(∫ σ, W σ ε ∂ρ[X]) / ∫ ε', (∫ σ, W σ ε' ∂ρ[X]) ∂η -
          (∫ σ, W σ ε ∂ρ[Y]) / ∫ ε', (∫ σ, W σ ε' ∂ρ[Y]) ∂η| ∂η := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_normalizedProductAverage hWm hW0 hWM hX0 hX1,
          coeFn_normalizedProductAverage hWm hW0 hWM hY0 hY1] with ε h1 h2
        rw [h1, h2]
    _ ≤ 2 * ((Real.exp (o i) - 1) / 2 * ‖X i - y‖) := hratio
    _ = (Real.exp (o i) - 1) * ‖X i - y‖ := by ring


/-- **Lemma 6.6.2, in the form of a coordinatewise Lipschitz bound.** For a bounded positive
jointly measurable weight `W` such that changing the `i`-th spin multiplies `W` by at most `e^{o i}`
(`W (update σ i s) ε ≤ e^{o i} W (update σ i t) ε`), and two families `X, Y` of probability
densities, the normalized averages of `W` are `∑ i, (e^{o i} - 1) ‖X i - Y i‖₁` apart in `L¹(η)`. -/
theorem norm_normalizedProductAverage_sub_le
    (hWm : Measurable fun p : (ι → α) × α => W p.1 p.2) (hW0 : ∀ σ ε, 0 < W σ ε)
    (hWM : ∀ σ ε, W σ ε ≤ M) {o : ι → ℝ}
    (hosc : ∀ i σ s t ε, W (update σ i s) ε ≤ Real.exp (o i) * W (update σ i t) ε)
    {Y : ι → Lp ℝ 1 η} (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1)
    (hY0 : ∀ i, 0 ≤ᵐ[η] Y i) (hY1 : ∀ i, ∫ x, Y i x ∂η = 1) :
    ‖normalizedProductAverage η W X - normalizedProductAverage η W Y‖ ≤
      ∑ i, (Real.exp (o i) - 1) * ‖X i - Y i‖ := by
  have h := dist_le_sum_of_dist_update_le
    (s := {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
    (f := normalizedProductAverage η W) (c := fun i => Real.exp (o i) - 1) ?_
    (x := X) (y := Y) (fun i => ⟨hX0 i, hX1 i⟩) (fun i => ⟨hY0 i, hY1 i⟩)
  · simpa only [dist_eq_norm] using h
  · intro Z hZ i y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_normalizedProductAverage_sub_update_le hWm hW0 hWM hosc (fun k => (hZ k).1)
      (fun k => (hZ k).2) i hy.1 hy.2

end Oscillation

section Parameter

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] {W : Θ → (ι → α) → α → ℝ} {M : Θ → ℝ}
  {X : ι → Lp ℝ 1 η}

omit [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)] in
/-- **Measurability in a parameter of the weight, for the normalization.** For a weight that is
jointly measurable in `(θ, σ, ε)` and fixed densities `X`, the normalization
`θ ↦ ∫ ε, ⟨W θ (·, ε)⟩_X dη(ε)` is measurable. -/
theorem measurable_integral_integral_pi_withDensity_ofReal_param
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2) :
    Measurable fun θ => ∫ ε, ∫ σ, W θ σ ε ∂ρ[X] ∂η := by
  have hZ : Measurable fun p : Θ × α => ∫ σ, W p.1 σ p.2 ∂ρ[X] := by
    have h : StronglyMeasurable (Function.uncurry fun (p : Θ × α) (σ : ι → α) => W p.1 σ p.2) :=
      (hWm.comp (measurable_fst.comp measurable_fst |>.prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
    exact (h.integral_prod_right').measurable
  have h : StronglyMeasurable (Function.uncurry fun (θ : Θ) (ε : α) => ∫ σ, W θ σ ε ∂ρ[X]) :=
    hZ.stronglyMeasurable
  exact (h.integral_prod_right').measurable

/-- **Measurability in a parameter of the weight.** For a family `W θ` of bounded positive weights
that is jointly measurable in `(θ, σ, ε)`, and fixed probability densities `X`, the normalized
average `θ ↦ normalizedProductAverage η (W θ) X` is a measurable map into `L¹(η)` (for any Borel
structure on `L¹(η)`): the section `ε ↦ ⟨W θ (·, ε)⟩_X / ∫ ⟨W θ (·, ε')⟩_X dη` is jointly measurable
and `measurable_toLp_section` applies. -/
theorem measurable_normalizedProductAverage_param
    (hWm : Measurable fun p : Θ × (ι → α) × α => W p.1 p.2.1 p.2.2)
    (hW0 : ∀ θ σ ε, 0 < W θ σ ε) (hWM : ∀ θ σ ε, W θ σ ε ≤ M θ)
    (hX0 : ∀ i, 0 ≤ᵐ[η] X i) (hX1 : ∀ i, ∫ x, X i x ∂η = 1) :
    Measurable fun θ => normalizedProductAverage η (W θ) X := by
  have hZ : Measurable fun p : Θ × α => ∫ σ, W p.1 σ p.2 ∂ρ[X] := by
    have h : StronglyMeasurable (Function.uncurry fun (p : Θ × α) (σ : ι → α) => W p.1 σ p.2) :=
      (hWm.comp (measurable_fst.comp measurable_fst |>.prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
    exact (h.integral_prod_right').measurable
  have hc : Measurable fun θ => ∫ ε, ∫ σ, W θ σ ε ∂ρ[X] ∂η :=
    measurable_integral_integral_pi_withDensity_ofReal_param hWm
  have hF : Measurable fun p : Θ × α =>
      (∫ σ, W p.1 σ p.2 ∂ρ[X]) / ∫ ε', ∫ σ, W p.1 σ ε' ∂ρ[X] ∂η :=
    hZ.div (hc.comp measurable_fst)
  have hmem : ∀ θ, MemLp (fun ε => (∫ σ, W θ σ ε ∂ρ[X]) / ∫ ε', ∫ σ, W θ σ ε' ∂ρ[X] ∂η) 1 η :=
    fun θ => memLp_integral_pi_withDensity_ofReal_div (W := W θ)
      (hWm.comp (measurable_const.prodMk measurable_id)) (hW0 θ) (hWM θ) hX0 hX1
  have h := measurable_toLp_section (p := 1) one_ne_zero ENNReal.one_ne_top hF hmem
  convert h using 2 with θ
  simp only [normalizedProductAverage, hmem θ, ↓reduceDIte]

end Parameter

end Bounded

end MeasureTheory
