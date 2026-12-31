/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate

/-!
# Standard Gaussian coordinates of a measure

A real function `c` on a measure space `(Ω, P)`, together with lines `τ ↦ upd ω τ` through each
point, is a *standard Gaussian coordinate* (`IsStdGaussianCoord P c upd`) when Stein's identity
`∫ c Φ dP = ∫ Φ' dP` holds for every `Φ` whose derivative along the lines (at the parameter
`c ω`) is `Φ'`, both sides being integrable. This packages, once and for all, the Fubini step that
reduces a Gaussian integration by parts in one coordinate of a structured disorder to
`integral_id_smul_gaussianReal_eq`.

* `isStdGaussianCoord_gaussianReal`: the identity coordinate of `𝒩(0, 1)`;
* `integrable_abs_eval_pi_gaussianReal`: `|x i|` is integrable for a product of Gaussian laws;
* `IsStdGaussianCoord.pi`: a coordinate of one factor of a finite product `Measure.pi μ`;
* `IsStdGaussianCoord.prod_left`, `IsStdGaussianCoord.prod_right`: a coordinate of one factor of
  a binary product.
-/

@[expose] public section

open MeasureTheory Function
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Standard Gaussian coordinate.** Stein's identity `∫ c Φ dP = ∫ Φ' dP` holds for every `Φ`
with derivative `Φ' ω` along the line `τ ↦ upd ω τ` at `τ = c ω`, when `c Φ` and `Φ'` are
integrable. -/
def IsStdGaussianCoord (P : Measure Ω) (c : Ω → ℝ) (upd : Ω → ℝ → Ω) : Prop :=
  ∀ Φ Φ' : Ω → ℝ, Integrable (fun ω => c ω * Φ ω) P → Integrable Φ' P →
    (∀ ω, HasDerivAt (fun τ => Φ (upd ω τ)) (Φ' ω) (c ω)) →
    ∫ ω, c ω * Φ ω ∂P = ∫ ω, Φ' ω ∂P

/-- The identity is a standard Gaussian coordinate of `𝒩(0, 1)` (Stein's lemma). -/
theorem isStdGaussianCoord_gaussianReal :
    IsStdGaussianCoord (gaussianReal 0 1) id fun _ τ => τ := by
  intro Φ Φ' h1 h2 hd
  simpa using integral_id_smul_gaussianReal_eq 1 hd h1 h2

/-- The absolute value of one coordinate is integrable for a finite product of Gaussian laws
(any mean and variance). -/
theorem integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ℝ) (v : ℝ≥0) (i : ι) :
    Integrable (fun x : ι → ℝ => |x i|) (Measure.pi fun _ : ι => gaussianReal m v) :=
  integrable_comp_eval (μ := fun _ : ι => gaussianReal m v) (i := i) (f := fun y : ℝ => |y|)
    IsGaussian.integrable_id.abs

/-- Rescaling the law by a finite constant keeps a standard Gaussian coordinate. -/
theorem IsStdGaussianCoord.smul_measure {P : Measure Ω} {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (h : IsStdGaussianCoord P c upd) {r : ENNReal} (hr : r ≠ ⊤) :
    IsStdGaussianCoord (r • P) c upd := by
  intro Φ Φ' h1 h2 hd
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  rw [integral_smul_measure, integral_smul_measure,
    h Φ Φ' ((integrable_smul_measure hr0 hr).1 h1) ((integrable_smul_measure hr0 hr).1 h2) hd]

/-- A standard Gaussian coordinate of one factor `μ j` of a finite product of σ-finite measures is
a standard Gaussian coordinate of the product, along the lines that move the factor `j` only. -/
theorem IsStdGaussianCoord.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)] {j : ι}
    {c : X j → ℝ} {upd : X j → ℝ → X j} (h : IsStdGaussianCoord (μ j) c upd) :
    IsStdGaussianCoord (Measure.pi μ) (fun x => c (x j))
      (fun x τ => update x j (upd (x j) τ)) := by
  intro Φ Φ' h1 h2 hd
  rcases isEmpty_or_nonempty (X j) with hX | ⟨⟨a⟩⟩
  · have : IsEmpty (∀ i, X i) := ⟨fun x => hX.elim (x j)⟩
    simp [Measure.eq_zero_of_isEmpty]
  -- an auxiliary product whose factor `j` is a point mass
  set μ' := update μ j (Measure.dirac a) with hμ'
  have hμ'σ i : SigmaFinite (μ' i) := by
    rcases eq_or_ne i j with rfl | hi
    · rw [hμ', update_self]; infer_instance
    · rw [hμ', update_of_ne hi]; infer_instance
  have : IsProbabilityMeasure (μ' j) := by rw [hμ', update_self]; infer_instance
  have hμ : update μ' j (μ j) = μ := by rw [hμ', update_idem, update_eq_self]
  rw [← hμ] at h1 h2 ⊢
  rw [integral_pi_update_eq_integral_update μ' j _ h1,
    integral_pi_update_eq_integral_update μ' j _ h2]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_update_pi_update μ' j _ h1).prod_right_ae,
    (integrable_update_pi_update μ' j _ h2).prod_right_ae] with x hx1 hx2
  simp only [update_self] at hx1 ⊢
  refine h (fun t => Φ (update x j t)) (fun t => Φ' (update x j t)) hx1 hx2 fun t => ?_
  simpa only [update_idem, update_self] using hd (update x j t)

/-- A standard Gaussian coordinate of the first factor of a product. -/
theorem IsStdGaussianCoord.prod_left {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    [SFinite P] {Q : Measure Ω'} [SFinite Q] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (h : IsStdGaussianCoord P c upd) :
    IsStdGaussianCoord (P.prod Q) (fun ω => c ω.1) (fun ω τ => (upd ω.1 τ, ω.2)) := by
  intro Φ Φ' h1 h2 hd
  rw [integral_prod_symm _ h1, integral_prod_symm _ h2]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with y hy1 hy2
  exact h (fun x => Φ (x, y)) (fun x => Φ' (x, y)) hy1 hy2 fun x => hd (x, y)

/-- A standard Gaussian coordinate of the second factor of a product. -/
theorem IsStdGaussianCoord.prod_right {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    [SFinite P] {Q : Measure Ω'} [SFinite Q] {c : Ω' → ℝ} {upd : Ω' → ℝ → Ω'}
    (h : IsStdGaussianCoord Q c upd) :
    IsStdGaussianCoord (P.prod Q) (fun ω => c ω.2) (fun ω τ => (ω.1, upd ω.2 τ)) := by
  intro Φ Φ' h1 h2 hd
  rw [integral_prod _ h1, integral_prod _ h2]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  exact h (fun y => Φ (x, y)) (fun y => Φ' (x, y)) hx1 hx2 fun y => hd (x, y)

end ProbabilityTheory
