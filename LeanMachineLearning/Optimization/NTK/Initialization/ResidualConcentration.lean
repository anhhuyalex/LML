/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Initialization.GaussianConditioning
import LeanMachineLearning.Optimization.NTK.Initialization.DeepRecursion
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Convergence in Measure of Residual Gaussian Forms

Sequence-level (`n → ∞`) versions of the conditional Chebyshev bounds of
`Initialization/GaussianConditioning.lean`, stated over an arbitrary probability space `(Ω, μ)`
equipped, for each width `n`, with a measure-preserving coordinate map
`Ψ n : Ω → Z × (Fin n → Fin n → ℝ)` onto `ρ.prod (𝒩(0,1)^{n×n})` (past `z ∈ Z`, Gaussian layer
`V`). The projector is the Gram projector `P = gramProjector (Φ n z)` of past features.

* `tendsto_residualQuadForm`: for vectors `u, v` depending on `(V P, z)` and a past-measurable
  matrix `A`, the normalized residual quadratic form
  `n⁻² uᵀ (V Pᗮ) A (V Pᗮ)ᵀ v` is within `ε` of its conditional mean `n⁻² (u ⬝ᵥ v) tr(Pᗮ A Pᗮ)`
  with probability `→ 1`, provided `n⁻¹‖u‖²`, `n⁻¹‖v‖²`, `n⁻¹‖A‖_F²` converge in measure.
* `tendsto_residualLinearForm`: `n⁻¹ √(n⁻¹) u ⬝ᵥ ((V Pᗮ) b) → 0` in measure, provided `n⁻¹‖u‖²`
  and `n⁻¹‖b‖²` converge in measure.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal Matrix

namespace NTK

/-- A real sequence of random variables is bounded above by a sequence converging in measure. This
is the form of "tightness" needed for the Chebyshev bounds (it is implied by convergence in
measure, and also holds for quantities dominated by averages of fourth powers). -/
def BddByConv {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (q : ℕ → Ω → ℝ) : Prop :=
  ∃ (B : ℕ → Ω → ℝ) (c : ℝ), (∀ n ω, q n ω ≤ B n ω) ∧
    TendstoInMeasure μ B atTop (fun _ => c)

/-- A sequence converging in measure to a constant satisfies `BddByConv` (it is dominated by
itself). -/
lemma BddByConv.of_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {q : ℕ → Ω → ℝ} {c : ℝ} (h : TendstoInMeasure μ q atTop (fun _ => c)) : BddByConv μ q :=
  ⟨q, c, fun _ _ => le_rfl, h⟩

section prelim

variable {Z : Type*} [MeasurableSpace Z] {n m : ℕ}

/-- The Gram projector `gramProjector (Φ z)` depends measurably on `z` when `Φ` does. -/
lemma measurable_gramProjector {Φ : Z → Matrix (Fin n) (Fin m) ℝ} (hΦ : Measurable Φ) :
    Measurable fun z => gramProjector (Φ z) := by
  simp only [gramProjector_def]
  have hT : Measurable fun z => (Φ z)ᵀ := Measurable.matrix_transpose hΦ
  exact Measurable.matrix_mul (Measurable.matrix_mul hΦ
    (TauCeti.measurable_matrix_inv.comp (Measurable.matrix_mul hT hΦ))) hT

/-- `u` evaluated at the projected weight `V P` and the past: the argument of the conditional
Chebyshev bounds. -/
noncomputable def atProj (Φ : Z → Matrix (Fin n) (Fin m) ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ × Z → Fin n → ℝ) (q : Z × (Fin n → Fin n → ℝ)) :
    Fin n → ℝ :=
  u (Matrix.of q.2 * gramProjector (Φ q.1), q.1)

omit [MeasurableSpace Z] in
/-- The defining formula of `atProj`, for rewriting. -/
theorem atProj_def (Φ : Z → Matrix (Fin n) (Fin m) ℝ) (u : Matrix (Fin n) (Fin n) ℝ × Z → Fin n → ℝ)
    (q : Z × (Fin n → Fin n → ℝ)) :
    atProj Φ u q =
      u (Matrix.of q.2 * gramProjector (Φ q.1), q.1) := rfl

/-- `atProj Φ u` is measurable when `Φ` and `u` are. -/
lemma measurable_atProj {Φ : Z → Matrix (Fin n) (Fin m) ℝ} (hΦ : Measurable Φ)
    {u : Matrix (Fin n) (Fin n) ℝ × Z → Fin n → ℝ} (hu : Measurable u) :
    Measurable (atProj Φ u) := by
  refine hu.comp (Measurable.prodMk ?_ measurable_fst)
  exact Measurable.matrix_mul measurable_snd
    ((measurable_gramProjector hΦ).comp measurable_fst)

/-- **Conditional Chebyshev squeeze.** Let `Ψ n` map `μ` to `κ n`. If `κ n (S n)` is at most
`∫⁻ min 1 (q n)` for `n ≥ 1`, and `q n ∘ Ψ n` is dominated by a sequence tending to `0` in measure,
then the probability that `Ψ n` lies in `S n` tends to `0`. -/
private lemma tendsto_measure_preimage_of_le_lintegral_min_one {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)] {μ : Measure Ω} [IsFiniteMeasure μ]
    {κ : ∀ n, Measure (Y n)} {Ψ : ∀ n, Ω → Y n} (hΨ : ∀ n, MeasurePreserving (Ψ n) μ (κ n))
    {S : ∀ n, Set (Y n)} {q : ∀ n, Y n → ℝ} (hq : ∀ n, Measurable (q n)) {b : ℕ → Ω → ℝ}
    (hb : TendstoInMeasure μ b atTop (fun _ => 0)) (hqb : ∀ n ω, q n (Ψ n ω) ≤ b n ω)
    (hS : ∀ n, 0 < n → κ n (S n) ≤ ∫⁻ y, min 1 (ENNReal.ofReal (q n y)) ∂κ n) :
    Tendsto (fun n => μ (Ψ n ⁻¹' S n)) atTop (nhds 0) := by
  refine tendsto_measure_of_le_lintegral_min_one
    ((eventually_gt_atTop 0).mono fun n hn => ?_) hb
  calc μ (Ψ n ⁻¹' S n) ≤ (μ.map (Ψ n)) (S n) :=
        Measure.le_map_apply (hΨ n).measurable.aemeasurable _
    _ = κ n (S n) := by rw [(hΨ n).map_eq]
    _ ≤ ∫⁻ y, min 1 (ENNReal.ofReal (q n y)) ∂κ n := hS n hn
    _ = ∫⁻ ω, min 1 (ENNReal.ofReal (q n (Ψ n ω))) ∂μ :=
        ((hΨ n).lintegral_comp (measurable_const.min (hq n).ennreal_ofReal)).symm
    _ ≤ _ := lintegral_mono fun ω => min_le_min_left _ (ENNReal.ofReal_le_ofReal (hqb n ω))

end prelim

section quad

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {m : ℕ}

/-- **Residual quadratic form concentrates around its conditional mean.** -/
theorem tendsto_residualQuadForm (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure Z)
    (Ψ : ∀ n : ℕ, Ω → Z × (Fin n → Fin n → ℝ))
    (hΨ : ∀ n, MeasurePreserving (Ψ n) μ (ρ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin
        n => gaussianReal 0 1)))
    (Φ : ∀ n : ℕ, Z → Matrix (Fin n) (Fin m) ℝ) (hΦ : ∀ n, Measurable (Φ n))
    (A : ∀ n : ℕ, Z → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ n, Measurable (A n))
    (u v : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ × Z → Fin n → ℝ)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hcu : BddByConv μ (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * (atProj (Φ n) (u n) (Ψ n ω) ⬝ᵥ atProj (Φ n) (u n) (Ψ n ω))))
    (hcv : BddByConv μ (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * (atProj (Φ n) (v n) (Ψ n ω) ⬝ᵥ atProj (Φ n) (v n) (Ψ n ω))))
    (hcA : BddByConv μ (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * ∑ k, ∑ l, A n (Ψ n ω).1 k l ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε ≤ |((n : ℝ) ^ 2)⁻¹ *
        (atProj (Φ n) (u n) (Ψ n ω) ⬝ᵥ
          ((Matrix.of (Ψ n ω).2 * (1 - gramProjector (Φ n (Ψ n ω).1)) *
              A n (Ψ n ω).1 *
            (Matrix.of (Ψ n ω).2 * (1 - gramProjector (Φ n (Ψ n ω).1)))ᵀ) *ᵥ
            atProj (Φ n) (v n) (Ψ n ω))) -
      ((n : ℝ) ^ 2)⁻¹ * ((atProj (Φ n) (u n) (Ψ n ω) ⬝ᵥ atProj (Φ n) (v n) (Ψ n ω)) *
        ((1 - gramProjector (Φ n (Ψ n ω).1)) * A n (Ψ n ω).1 *
          (1 - gramProjector (Φ n (Ψ n ω).1))).trace)|})
      atTop (nhds 0) := by
  obtain ⟨Bu, cu, hBu, hBuc⟩ := hcu
  obtain ⟨Bv, cv, hBv, hBvc⟩ := hcv
  obtain ⟨BA, cA, hBA, hBAc⟩ := hcA
  refine tendsto_measure_preimage_of_le_lintegral_min_one hΨ (fun n => ?_)
    (tendstoInMeasure_const_mul_inv_nat_mul (2 * (ε ^ 2)⁻¹)
      (tendstoInMeasure_mul (tendstoInMeasure_mul hBuc hBvc) hBAc)) (fun n ω => ?_)
    fun n hn => conditional_quadForm_chebyshev_normalized ρ n n hn
      (fun z => gramProjector (Φ n z)) (fun z => isOrthogonalProjection_gramProjector _)
      (measurable_gramProjector (hΦ n)) (A n) (hA n) (u n) (v n) (hu n) (hv n) hε
  · have hau := measurable_atProj (hΦ n) (hu n)
    have hav := measurable_atProj (hΦ n) (hv n)
    exact Measurable.div_const (((measurable_const.mul
      (measurable_const.mul (Measurable.dotProduct hau hau))).mul
      (measurable_const.mul (Measurable.dotProduct hav hav))).mul
      (measurable_const.mul (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
        (((hA n).comp measurable_fst).eval_matrix (i := k) (j := l)).pow_const 2))) _
  · have hu0 := inv_natCast_mul_dotProduct_self_nonneg n (atProj (Φ n) (u n) (Ψ n ω))
    have hv0 := inv_natCast_mul_dotProduct_self_nonneg n (atProj (Φ n) (v n) (Ψ n ω))
    have hA0 : 0 ≤ (n : ℝ)⁻¹ * ∑ k, ∑ l, A n (Ψ n ω).1 k l ^ 2 := by positivity
    have hmul := mul_le_mul (mul_le_mul (hBu n ω) (hBv n ω) hv0 (hu0.trans (hBu n ω))) (hBA n ω)
      hA0 (mul_nonneg (hu0.trans (hBu n ω)) (hv0.trans (hBv n ω)))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul
      (inv_nonneg.2 (Nat.cast_nonneg n))) (by positivity))
    simp only [atProj_def]
    ring

end quad

section linear

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {m : ℕ}

/-- **The residual linear form tends to zero.** -/
theorem tendsto_residualLinearForm (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure Z)
    (Ψ : ∀ n : ℕ, Ω → Z × (Fin n → Fin n → ℝ))
    (hΨ : ∀ n, MeasurePreserving (Ψ n) μ (ρ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin
        n => gaussianReal 0 1)))
    (Φ : ∀ n : ℕ, Z → Matrix (Fin n) (Fin m) ℝ) (hΦ : ∀ n, Measurable (Φ n))
    (b : ∀ n : ℕ, Z → Fin n → ℝ) (hb : ∀ n, Measurable (b n))
    (u : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ × Z → Fin n → ℝ) (hu : ∀ n, Measurable (u n))
    (hcu : BddByConv μ (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * (atProj (Φ n) (u n) (Ψ n ω) ⬝ᵥ atProj (Φ n) (u n) (Ψ n ω))))
    (hcb : BddByConv μ (fun (n : ℕ) (ω : Ω) =>
      (n : ℝ)⁻¹ * (b n (Ψ n ω).1 ⬝ᵥ b n (Ψ n ω).1)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ε ≤ |((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹)) *
        (atProj (Φ n) (u n) (Ψ n ω) ⬝ᵥ
          ((Matrix.of (Ψ n ω).2 * (1 - gramProjector (Φ n (Ψ n ω).1))) *ᵥ
            b n (Ψ n ω).1))|})
      atTop (nhds 0) := by
  obtain ⟨Bu, cu, hBu, hBuc⟩ := hcu
  obtain ⟨Bb, cb, hBb, hBbc⟩ := hcb
  refine tendsto_measure_preimage_of_le_lintegral_min_one hΨ (fun n => ?_)
    (tendstoInMeasure_const_mul_inv_nat_mul (ε ^ 2)⁻¹ (tendstoInMeasure_mul hBuc hBbc))
    (fun n ω => ?_) fun n hn => conditional_linearForm_chebyshev_normalized ρ n n hn
      (fun z => gramProjector (Φ n z)) (fun z => isOrthogonalProjection_gramProjector _)
      (measurable_gramProjector (hΦ n)) (b n) (hb n) (u n) (hu n) hε
  · have hau := measurable_atProj (hΦ n) (hu n)
    have hbb : Measurable fun q : Z × (Fin n → Fin n → ℝ) => b n q.1 := (hb n).comp measurable_fst
    exact Measurable.div_const ((measurable_const.mul (Measurable.dotProduct hau hau)).mul
      (measurable_const.mul (Measurable.dotProduct hbb hbb))) _
  · have hu0 := inv_natCast_mul_dotProduct_self_nonneg n (atProj (Φ n) (u n) (Ψ n ω))
    have hmul := mul_le_mul (hBu n ω) (hBb n ω)
      (inv_natCast_mul_dotProduct_self_nonneg n (b n (Ψ n ω).1)) (hu0.trans (hBu n ω))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul
      (inv_nonneg.2 (Nat.cast_nonneg n))) (by positivity))
    simp only [atProj_def]
    ring

end linear

end NTK

end
