/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.MeasurableOfContinuousParam
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The functional fixed point of the V-statistics model

Talagrand, *Spin Glasses* Vol. I, Lemma 5.4.2.  For a bounded kernel `u`, the operator
`U(ψ)(x) = α E[u(θ, x) exp ψ(θ) / E_ξ exp ψ(θ)]`, with `θ = θ(z, ξ)` and the expectation `E_ξ`
in `ξ` only, is a contraction of the functions with values in `[-1, 1]` when `L α D ≤ 1`.  It has a
unique fixed point `γ`, and every approximate fixed point `γ*` is close to `γ` (5.47).

The book takes `θ = √q z + √(1-q) ξ` with independent standard Gaussians `z, ξ`.  Here `z ∼ μ`,
`ξ ∼ ν` are arbitrary probability measures and `θ : Z × Ξ → T` is any measurable map into a
topological measurable space `T`; the inner average is the tilted measure `ν.tilted (ψ ∘ θ(z, ·))`.

## Main declarations

* `SpinGlasses.tiltedFieldOperator`: the operator `U`.
* `SpinGlasses.abs_tiltedFieldOperator_sub_le_half`: the contraction estimate (5.48).
* `SpinGlasses.exists_tiltedFieldOperator_fixedPoint`: Lemma 5.4.2, existence of a continuous
  fixed point `γ` with `|γ| ≤ 1`, the stability bound (5.47) and uniqueness.
* `SpinGlasses.measurable_of_eq_tiltedFieldOperator`: every solution of `γ = U(γ)` is measurable.
* `SpinGlasses.existsUnique_tiltedFieldOperator_fixedPoint`: exactly one solution among all
  functions.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {T Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]

/-- **The operator `U` of Lemma 5.4.2.**  `U(ψ)(x) = α ∫ z, ⟨u(θ(z, ·), x)⟩_z dμ`, where
`⟨·⟩_z` is the average for the law `ν` of `ξ` tilted by `ψ(θ(z, ξ))`; this is
`α E[u(θ, x) exp ψ(θ) / E_ξ exp ψ(θ)]` (`tiltedFieldOperator_eq_integral_div`). -/
noncomputable def tiltedFieldOperator (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T) (α : ℝ)
    (u : T → T → ℝ) (ψ : T → ℝ) (x : T) : ℝ :=
  α * ∫ z, ∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ

/-- Unfolding lemma for `tiltedFieldOperator` (by `rfl`). -/
theorem tiltedFieldOperator_def (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T) (α : ℝ)
    (u : T → T → ℝ) (ψ : T → ℝ) (x : T) :
    tiltedFieldOperator μ ν θ α u ψ x =
      α * ∫ z, ∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ := rfl

/-- The operator `U` in the book's form (5.46): `α E[u(θ, x) exp ψ(θ) / E_ξ exp ψ(θ)]`. -/
theorem tiltedFieldOperator_eq_integral_div (μ : Measure Z) (ν : Measure Ξ) (θ : Z × Ξ → T)
    (α : ℝ) (u : T → T → ℝ) (ψ : T → ℝ) (x : T) :
    tiltedFieldOperator μ ν θ α u ψ x = α * ∫ z, (∫ ξ, u (θ (z, ξ)) x * Real.exp (ψ (θ (z, ξ))) ∂ν)
      / ∫ ξ, Real.exp (ψ (θ (z, ξ))) ∂ν ∂μ := by
  simp only [tiltedFieldOperator_def, integral_tilted_eq_div]

variable {μ : Measure Z} {ν : Measure Ξ} {θ : Z × Ξ → T} {α D : ℝ} {u : T → T → ℝ}

omit [MeasurableSpace Z] in
/-- The inner tilted average of a kernel bounded by `D` is bounded by `D`. -/
private theorem abs_integral_tilted_kernel_le (ψ : T → ℝ) (z : Z) (x : T)
    (hu : ∀ t, |u t x| ≤ D) : |∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))| ≤ D :=
  norm_integral_le_of_forall_norm_le ((abs_nonneg _).trans (hu x)) fun _ =>
    (Real.norm_eq_abs _).trans_le (hu _)

/-- `|U(ψ)(x)| ≤ α D` for a kernel bounded by `D`. -/
theorem abs_tiltedFieldOperator_le [IsProbabilityMeasure μ] (hα : 0 ≤ α)
    (hu : ∀ t x, |u t x| ≤ D) (ψ : T → ℝ) (x : T) :
    |tiltedFieldOperator μ ν θ α u ψ x| ≤ α * D := by
  rw [tiltedFieldOperator_def, abs_mul, abs_of_nonneg hα]
  refine mul_le_mul_of_nonneg_left ?_ hα
  exact norm_integral_le_of_ae_norm_le (μ := μ) (ae_of_all _ fun z =>
    (Real.norm_eq_abs _).trans_le (abs_integral_tilted_kernel_le ψ z x fun t => hu t x))

/-- The difference of two values of `U`, for any two maps `θ₁`, `θ₂` and any two tilts, is `α` times
the difference of the two-stage averages. -/
theorem abs_tiltedFieldOperator_sub_eq (hα : 0 ≤ α) (θ₁ θ₂ : Z × Ξ → T) (ψ₁ ψ₂ : T → ℝ) (x : T) :
    |tiltedFieldOperator μ ν θ₁ α u ψ₁ x - tiltedFieldOperator μ ν θ₂ α u ψ₂ x| =
      α * |(∫ z, ∫ ξ, u (θ₁ (z, ξ)) x ∂(ν.tilted fun ξ => ψ₁ (θ₁ (z, ξ))) ∂μ) -
        ∫ z, ∫ ξ, u (θ₂ (z, ξ)) x ∂(ν.tilted fun ξ => ψ₂ (θ₂ (z, ξ))) ∂μ| := by
  simp only [tiltedFieldOperator_def, ← mul_sub, abs_mul, abs_of_nonneg hα]

/-- Changing the constraint density while keeping the tilt fixed changes the operator by at
most the density difference times the kernel bound. -/
theorem abs_tiltedFieldOperator_sub_density_le [IsProbabilityMeasure μ]
    (hu : ∀ t x, |u t x| ≤ D) (ψ : T → ℝ) (x : T) (α β : ℝ) :
    |tiltedFieldOperator μ ν θ α u ψ x - tiltedFieldOperator μ ν θ β u ψ x| ≤ |α - β| * D := by
  have h := abs_tiltedFieldOperator_le (μ := μ) (ν := ν) (θ := θ) (α := 1) zero_le_one hu ψ x
  simp only [tiltedFieldOperator_def, one_mul] at h
  simp only [tiltedFieldOperator_def, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

variable [MeasurableSpace T]

/-- The inner tilted average is measurable in the outer variable `z` by the TauCeti
measurable-tilting argument in `Measure.measurable_tilted`. -/
private theorem measurable_integral_tilted_kernel (hθ : Measurable θ)
    (hum : ∀ x, Measurable (u · x)) {ψ : T → ℝ} (hψ : Measurable ψ) (x : T) :
    Measurable fun z => ∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) :=
  measurable_integral_tilted_dep (e := fun z ξ => ψ (θ (z, ξ)))
    (Y := fun z ξ => u (θ (z, ξ)) x) (hψ.comp hθ) ((hum x).comp hθ)

/-- Subtracting the field operator centers the scaled kernel under the two-stage tilted law.
This identity holds for any measurable bounded-above tilt, including a fixed point of (5.46). -/
theorem integral_integral_sub_tiltedFieldOperator_eq_zero [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hθ : Measurable θ) {ψ : T → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hψB : ∀ t, ψ t ≤ B) (α : ℝ) (x : T) (hu : ∀ t, |u t x| ≤ D)
    (hum : Measurable (u · x)) :
    ∫ z, ∫ ξ, (α * u (θ (z, ξ)) x - tiltedFieldOperator μ ν θ α u ψ x)
      ∂(ν.tilted fun ξ => ψ (θ (z, ξ))) ∂μ = 0 := by
  let a (z : Z) := ∫ ξ, u (θ (z, ξ)) x ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))
  have hinner (z : Z) (U : ℝ) :
      (∫ ξ, (α * u (θ (z, ξ)) x - U) ∂(ν.tilted fun ξ => ψ (θ (z, ξ)))) = α * a z - U := by
    have ht : Measurable fun ξ => θ (z, ξ) := hθ.comp (measurable_const.prodMk measurable_id)
    have : IsProbabilityMeasure (ν.tilted fun ξ => ψ (θ (z, ξ))) :=
      isProbabilityMeasure_tilted_of_ae_le (hψ.comp ht).aemeasurable
        (ae_of_all ν fun ξ => hψB (θ (z, ξ)))
    have hi : Integrable (fun ξ => u (θ (z, ξ)) x) (ν.tilted fun ξ => ψ (θ (z, ξ))) :=
      integrable_of_measurable_bound (hum.comp ht) fun ξ => hu (θ (z, ξ))
    rw [integral_sub_const_of_isProbabilityMeasure _ _ _ (hi.const_mul α), integral_const_mul]
  have ha : Integrable a μ := integrable_of_measurable_bound
    (measurable_integral_tilted_dep (hψ.comp hθ) (hum.comp hθ)) fun z =>
      abs_integral_tilted_kernel_le ψ z x hu
  simp_rw [hinner]
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _ (ha.const_mul α), integral_const_mul]
  exact sub_self _

/-- **Perturbation of `U`.**  If `|ψ₁ - ψ₂| ≤ δ` then
`|U(ψ₁)(x) - U(ψ₂)(x)| ≤ α D (exp (2δ) - 1)`. -/
theorem abs_tiltedFieldOperator_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x)) (hα : 0 ≤ α)
    {ψ₁ ψ₂ : T → ℝ} (hψ₁ : Measurable ψ₁) (hψ₂ : Measurable ψ₂) {B : ℝ} (hψ₂B : ∀ t, ψ₂ t ≤ B)
    {δ : ℝ} (hψ : ∀ t, |ψ₁ t - ψ₂ t| ≤ δ) (x : T) :
    |tiltedFieldOperator μ ν θ α u ψ₁ x - tiltedFieldOperator μ ν θ α u ψ₂ x| ≤
      α * (D * (Real.exp (2 * δ) - 1)) := by
  rw [abs_tiltedFieldOperator_sub_eq hα]
  exact mul_le_mul_of_nonneg_left (abs_integral_integral_tilted_sub_le (hψ₁.comp hθ)
    (hψ₂.comp hθ) ((hum x).comp hθ) (fun z ξ => hψ₂B _) (fun z ξ => hψ _)
    (fun z ξ => hu _ x)) hα

/-- **The contraction estimate (5.48).**  If `4 e⁴ α D ≤ 1`, `|ψ₁|, |ψ₂| ≤ 1` and
`|ψ₁ - ψ₂| ≤ δ`, then `|U(ψ₁)(x) - U(ψ₂)(x)| ≤ δ / 2`. -/
theorem abs_tiltedFieldOperator_sub_le_half [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {ψ₁ ψ₂ : T → ℝ} (hψ₁ : Measurable ψ₁)
    (hψ₂ : Measurable ψ₂) (hψ₁1 : ∀ t, |ψ₁ t| ≤ 1) (hψ₂1 : ∀ t, |ψ₂ t| ≤ 1) {δ : ℝ}
    (hψ : ∀ t, |ψ₁ t - ψ₂ t| ≤ δ) (x : T) :
    |tiltedFieldOperator μ ν θ α u ψ₁ x - tiltedFieldOperator μ ν θ α u ψ₂ x| ≤ δ / 2 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu x x)
  have hδ' : ∀ t, |ψ₁ t - ψ₂ t| ≤ min δ 2 := fun t =>
    le_min (hψ t) ((abs_sub _ _).trans (by linarith [hψ₁1 t, hψ₂1 t]))
  have h0 : 0 ≤ min δ 2 := (abs_nonneg _).trans (hδ' x)
  refine (abs_tiltedFieldOperator_sub_le hθ hu hum hα hψ₁ hψ₂ (fun t => le_of_abs_le (hψ₂1 t))
    hδ' x).trans ?_
  have hE : Real.exp (2 * min δ 2) - 1 ≤ 2 * Real.exp 4 * min δ 2 := by
    calc
      Real.exp (2 * min δ 2) - 1 ≤ Real.exp (2 * min δ 2) * (2 * min δ 2) := by
        simpa only [Real.exp_zero, sub_zero] using Real.exp_sub_exp_le_exp_mul_sub (2 * min δ 2) 0
      _ ≤ Real.exp 4 * (2 * min δ 2) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [min_le_right δ 2]))
          (mul_nonneg (by norm_num) h0)
      _ = 2 * Real.exp 4 * min δ 2 := by ring
  calc α * (D * (Real.exp (2 * min δ 2) - 1))
      ≤ α * (D * (2 * Real.exp 4 * min δ 2)) := by gcongr
    _ = (4 * Real.exp 4 * α * D) * (min δ 2 / 2) := by ring
    _ ≤ 1 * (min δ 2 / 2) := by gcongr
    _ ≤ δ / 2 := by linarith [min_le_left δ 2]

/-- `U(ψ)` is continuous when `u(t, ·)` is continuous for each `t`.
The outer law need only be finite, and the inner base law is arbitrary. -/
theorem continuous_tiltedFieldOperator [TopologicalSpace T] [FirstCountableTopology T]
    [IsFiniteMeasure μ] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {ψ : T → ℝ}
    (hψ : Measurable ψ) : Continuous (tiltedFieldOperator μ ν θ α u ψ) := by
  refine continuous_const.mul (continuous_of_dominated
    (fun x => (measurable_integral_tilted_kernel hθ hum hψ x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun z => abs_integral_tilted_kernel_le ψ z x fun t => hu t x)
    (integrable_const D) (ae_of_all _ fun z => ?_))
  have hθz : Measurable fun ξ => θ (z, ξ) := hθ.comp measurable_prodMk_left
  exact continuous_of_dominated (fun x => ((hum x).comp hθz).aestronglyMeasurable)
    (fun x => ae_of_all _ fun ξ => hu _ x) (integrable_const D)
    (ae_of_all _ fun ξ => huc _)

/-- `U(ψ)` is measurable for every function `ψ`, measurable or not, when `u(t, ·)` is continuous
for each `t`. -/
theorem measurable_tiltedFieldOperator_of_continuous [TopologicalSpace T] [FirstCountableTopology T]
    [OpensMeasurableSpace T] [IsFiniteMeasure μ] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) (ψ : T → ℝ) :
    Measurable (tiltedFieldOperator μ ν θ α u ψ) := by
  refine (measurable_integral_of_continuous_of_dominated (ae_of_all _ fun z => ?_)
    (fun x => ae_of_all _ fun z => abs_integral_tilted_kernel_le ψ z x fun t => hu t x)
    (integrable_const D)).const_mul α
  have hθz : Measurable fun ξ => θ (z, ξ) := hθ.comp measurable_prodMk_left
  exact continuous_of_dominated (fun x => ((hum x).comp hθz).aestronglyMeasurable)
    (fun x => ae_of_all _ fun ξ => hu _ x) (integrable_const D)
    (ae_of_all _ fun ξ => huc _)

/-- A solution of `γ = U(γ)` is measurable.  The fixed point equation implies it, so it is not a
restriction in Lemma 5.4.2 or in the results which use a solution of (5.46). -/
theorem measurable_of_eq_tiltedFieldOperator [TopologicalSpace T] [FirstCountableTopology T]
    [OpensMeasurableSpace T] [IsFiniteMeasure μ] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) {γ : T → ℝ}
    (hγ : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) : Measurable γ := by
  rw [funext hγ]
  exact measurable_tiltedFieldOperator_of_continuous hθ hu hum huc γ

/-- **Stability of the fixed point (5.47).**  If `γ = U(γ)` and `γ*` is an `ε`-approximate fixed
point, `|γ* - U(γ*)| ≤ ε`, both measurable with values in `[-1, 1]`, then `|γ - γ*| ≤ 2ε`. -/
theorem abs_sub_le_two_mul_of_tiltedFieldOperator [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    {γ γ' : T → ℝ} (hγm : Measurable γ) (hγ'm : Measurable γ') (hγ1 : ∀ t, |γ t| ≤ 1)
    (hγ'1 : ∀ t, |γ' t| ≤ 1) (hγ : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t) {ε : ℝ}
    (hε : ∀ t, |γ' t - tiltedFieldOperator μ ν θ α u γ' t| ≤ ε) (x : T) :
    |γ x - γ' x| ≤ 2 * ε := by
  have : Nonempty T := ⟨x⟩
  have hbdd : BddAbove (Set.range fun y => |γ y - γ' y|) :=
    ⟨2, by
      rintro _ ⟨y, rfl⟩
      exact (abs_sub _ _).trans (by linarith [hγ1 y, hγ'1 y])⟩
  set s := ⨆ y, |γ y - γ' y|
  have hle : ∀ y, |γ y - γ' y| ≤ s := fun y => le_ciSup hbdd y
  have hstep : ∀ y, |γ y - γ' y| ≤ s / 2 + ε := fun y => by
    have hc := abs_tiltedFieldOperator_sub_le_half (μ := μ) (ν := ν) hθ hu hum hα hαD
      hγm hγ'm hγ1 hγ'1 hle y
    have he := hε y
    rw [hγ y]
    calc |tiltedFieldOperator μ ν θ α u γ y - γ' y|
        = |(tiltedFieldOperator μ ν θ α u γ y - tiltedFieldOperator μ ν θ α u γ' y) -
            (γ' y - tiltedFieldOperator μ ν θ α u γ' y)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hc he)
  have hs2 : s ≤ s / 2 + ε := ciSup_le hstep
  linarith [hle x]

/-- **Uniqueness in Lemma 5.4.2.**  Two measurable fixed points of `U` with values in `[-1, 1]`
coincide. -/
theorem eq_of_tiltedFieldOperator_fixedPoint [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) {γ γ' : T → ℝ} (hγm : Measurable γ)
    (hγ'm : Measurable γ') (hγ1 : ∀ t, |γ t| ≤ 1) (hγ'1 : ∀ t, |γ' t| ≤ 1)
    (hγ : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t)
    (hγ' : ∀ t, γ' t = tiltedFieldOperator μ ν θ α u γ' t) : γ = γ' := by
  funext x
  have h := abs_sub_le_two_mul_of_tiltedFieldOperator (μ := μ) (ν := ν) hθ hu hum hα hαD
    hγm hγ'm hγ1 hγ'1 hγ
    (ε := 0) (fun t => by rw [← hγ' t, sub_self, abs_zero]) x
  rw [mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- On the unit ball, the fixed point changes by at most `2 D |α - β|` when only the density
changes. This controls the change from the full density to the density after deleting rows. -/
theorem abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1)
    {β : ℝ} {γ γ' : T → ℝ} (hγm : Measurable γ) (hγ'm : Measurable γ')
    (hγ1 : ∀ t, |γ t| ≤ 1) (hγ'1 : ∀ t, |γ' t| ≤ 1)
    (hγ : ∀ t, γ t = tiltedFieldOperator μ ν θ α u γ t)
    (hγ' : ∀ t, γ' t = tiltedFieldOperator μ ν θ β u γ' t) (x : T) :
    |γ x - γ' x| ≤ 2 * (|β - α| * D) := by
  apply abs_sub_le_two_mul_of_tiltedFieldOperator hθ hu hum hα hαD hγm hγ'm hγ1 hγ'1 hγ
  intro t
  rw [hγ' t]
  exact abs_tiltedFieldOperator_sub_density_le hu γ' t β α

/-- **Lemma 5.4.2.**  If `4 e⁴ α D ≤ 1`, the operator `U` has a continuous fixed point `γ` with
values in `[-1, 1]`; it is the unique measurable fixed point with values in `[-1, 1]`
(`eq_of_tiltedFieldOperator_fixedPoint`), and every `ε`-approximate fixed point is within `2ε`
of it (5.47).  The book's `θ = √q z + √(1-q) ξ` is the case of standard Gaussian `μ`, `ν`. -/
theorem exists_tiltedFieldOperator_fixedPoint [TopologicalSpace T] [FirstCountableTopology T]
    [OpensMeasurableSpace T]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hθ : Measurable θ)
    (hu : ∀ t x, |u t x| ≤ D) (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t))
    (hα : 0 ≤ α) (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ∃ γ : T →ᵇ ℝ, ‖γ‖ ≤ 1 ∧ (∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x) ∧
      ∀ γ' : T → ℝ, Measurable γ' → (∀ x, |γ' x| ≤ 1) → ∀ ε : ℝ,
        (∀ x, |γ' x - tiltedFieldOperator μ ν θ α u γ' x| ≤ ε) → ∀ x, |γ x - γ' x| ≤ 2 * ε := by
  set S := Metric.closedBall (0 : T →ᵇ ℝ) 1
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have hS1 : ∀ (f : S) t, |(f : T →ᵇ ℝ) t| ≤ 1 := fun f t =>
    ((f : T →ᵇ ℝ).norm_coe_le_norm t).trans (mem_closedBall_zero_iff.1 f.property)
  have hαD1 : ∀ t : T, α * D ≤ 1 := fun t => by
    have hD : 0 ≤ D := (abs_nonneg _).trans (hu t t)
    nlinarith [Real.add_one_le_exp 4, mul_nonneg hα hD]
  let F : S → S := fun f =>
    ⟨BoundedContinuousFunction.mkOfBound
      ⟨tiltedFieldOperator μ ν θ α u f,
        continuous_tiltedFieldOperator hθ hu hum huc (f : T →ᵇ ℝ).continuous.measurable⟩
      (2 * (α * D)) fun x y => by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (abs_tiltedFieldOperator_le hα hu _ x)
          (abs_tiltedFieldOperator_le hα hu _ y)).trans_eq (by ring)),
      mem_closedBall_zero_iff.2 ((BoundedContinuousFunction.norm_le zero_le_one).2 fun x =>
        (Real.norm_eq_abs _).trans_le ((abs_tiltedFieldOperator_le hα hu _ x).trans (hαD1 x)))⟩
  have hF : ContractingWith (1 / 2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    rw [Real.dist_eq]
    refine (abs_tiltedFieldOperator_sub_le_half hθ hu hum hα hαD
      (f : T →ᵇ ℝ).continuous.measurable (g : T →ᵇ ℝ).continuous.measurable (hS1 f) (hS1 g)
      (fun t => (Real.dist_eq _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist t))
      x).trans_eq ?_
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  set γ := ContractingWith.fixedPoint F hF
  have hγ : F γ = γ := ContractingWith.fixedPoint_isFixedPt hF
  have hγx : ∀ x, (γ : T →ᵇ ℝ) x = tiltedFieldOperator μ ν θ α u (γ : T →ᵇ ℝ) x := fun x =>
    (congrArg (fun f : S => (f : T →ᵇ ℝ) x) hγ).symm
  refine ⟨γ, mem_closedBall_zero_iff.1 γ.property, hγx, fun γ' hγ'm hγ'1 ε hε x => ?_⟩
  exact abs_sub_le_two_mul_of_tiltedFieldOperator hθ hu hum hα hαD
    (γ : T →ᵇ ℝ).continuous.measurable hγ'm (hS1 γ) hγ'1 hγx hε x

/-- **Lemma 5.4.2, existence and uniqueness among all functions.**  If `4 e⁴ α D ≤ 1`, the
equation `γ = U(γ)` has exactly one solution `γ : T → ℝ`.  Measurability of `γ` and
`|γ| ≤ 1` are not assumed for uniqueness, since both follow from the equation. -/
theorem existsUnique_tiltedFieldOperator_fixedPoint [TopologicalSpace T]
    [FirstCountableTopology T] [OpensMeasurableSpace T] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hθ : Measurable θ) (hu : ∀ t x, |u t x| ≤ D)
    (hum : ∀ x, Measurable (u · x)) (huc : ∀ t, Continuous (u t)) (hα : 0 ≤ α)
    (hαD : 4 * Real.exp 4 * α * D ≤ 1) :
    ∃! γ : T → ℝ, ∀ x, γ x = tiltedFieldOperator μ ν θ α u γ x := by
  obtain ⟨γ, -, hγ, -⟩ := exists_tiltedFieldOperator_fixedPoint (μ := μ) (ν := ν) hθ hu hum huc
    hα hαD
  have hb : ∀ ψ : T → ℝ, (∀ x, ψ x = tiltedFieldOperator μ ν θ α u ψ x) → ∀ x, |ψ x| ≤ 1 := by
    intro ψ hψ x
    have hD : 0 ≤ D := (abs_nonneg _).trans (hu x x)
    rw [hψ x]
    refine (abs_tiltedFieldOperator_le hα hu ψ x).trans ?_
    nlinarith [Real.add_one_le_exp 4, mul_nonneg hα hD]
  exact ⟨γ, hγ, fun ψ hψ => eq_of_tiltedFieldOperator_fixedPoint hθ hu hum hα hαD
    (measurable_of_eq_tiltedFieldOperator hθ hu hum huc hψ) γ.continuous.measurable
    (hb ψ hψ) (hb γ hγ) hψ hγ⟩

end SpinGlasses
