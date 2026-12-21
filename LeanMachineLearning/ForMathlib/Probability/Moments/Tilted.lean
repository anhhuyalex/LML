/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import Mathlib.Probability.Moments.Tilted
public import TauCeti.Probability.Moments.Tilted.Basic

/-! # Generating functions under exponential tilting -/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {s t : ℝ}

/-- The MGF of a tilted law is the ratio of two partition integrals. The form with
an arbitrary base energy extends TauCeti's `mgf_tilted_mul` from
`TauCeti/Probability/Moments/Tilted.lean`. -/
theorem mgf_tilted (μ : Measure α) (ψ X : α → ℝ) (t : ℝ) :
    mgf X (μ.tilted ψ) t =
      (∫ a, exp (ψ a + t * X a) ∂μ) / ∫ a, exp (ψ a) ∂μ :=
  integral_exp_tilted ψ (fun a => t * X a)

/-- The CGF of a tilted law is the difference of the perturbed and base log partition integrals.
This is the arbitrary base-energy identity used in LML's proof of Talagrand (4.130), written
using the MGF ratio adapted from TauCeti in `mgf_tilted`. -/
theorem cgf_tilted [NeZero μ] {ψ : α → ℝ}
    (hψ : Integrable (fun a => exp (ψ a)) μ) (X : α → ℝ) (t : ℝ)
    (hψX : Integrable (fun a => exp (ψ a + t * X a)) μ) :
    cgf X (μ.tilted ψ) t =
      log (∫ a, exp (ψ a + t * X a) ∂μ) - log (∫ a, exp (ψ a) ∂μ) := by
  rw [cgf, mgf_tilted]
  exact log_div (integral_exp_pos hψX).ne' (integral_exp_pos hψ).ne'




end ProbabilityTheory
