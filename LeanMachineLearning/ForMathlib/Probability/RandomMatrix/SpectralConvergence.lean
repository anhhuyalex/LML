/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuity
import TauCeti.Analysis.Matrix.Resolvent.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical

/-!
# From the trace of the resolvent to the distribution of the eigenvalues

For random Hermitian matrices `W k` of any sizes, on any probability spaces, suppose that the
normalized trace of `(W k - z)⁻¹` converges in `L¹` to the Stieltjes transform of a probability
measure `ρ`, for every `z` in the upper half plane. Then the distribution of the eigenvalues of
`W k` converges to `ρ`, weakly in mean
(`ProbabilityTheory.tendsto_integral_norm_integral_eigenvalues_sub_of_trace_inv`).

Wigner's semicircle law and the Marchenko–Pastur law are proved in this way: what depends on the
model is only the limit of the trace.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Matrix Complex Filter Topology

namespace ProbabilityTheory

/-- **Convergence of the resolvents implies convergence of the spectra.** If the normalized trace of
the resolvent of the random Hermitian matrices `W k` converges in `L¹` to the Stieltjes transform of
`ρ` at every point of the upper half plane, then `E |∫ f dμ_k - ∫ f dρ| → 0` for every bounded
continuous `f`, where `μ_k` is the uniform distribution on the eigenvalues of `W k`. -/
theorem tendsto_integral_norm_integral_eigenvalues_sub_of_trace_inv {K : Type*} {l : Filter K}
    [l.IsCountablyGenerated] {n : K → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : K) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {W : (k : K) → Ω k → Matrix (n k) (n k) ℂ}
    (hW : ∀ k ω, (W k ω).IsHermitian) (hWm : ∀ k i j, Measurable fun ω => W k ω i j)
    (hn : ∀ᶠ k in l, Nonempty (n k)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun k => ∫ ω, ‖(Fintype.card (n k) : ℂ)⁻¹ *
      ((W k ω - z • 1)⁻¹).trace - resolventTransform (A := ℂ) ρ z‖ ∂P k) l (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun k => ∫ ω, ‖∫ t,
        f t ∂(empiricalFiniteMeasure (hW k ω).eigenvalues : Measure ℝ) - ∫ t, f t ∂ρ‖ ∂P k)
      l (𝓝 0) := by
  refine (tendsto_comap'_iff (i := ((↑) : {k // Nonempty (n k)} → K)) ?_).1 ?_
  · rwa [Subtype.range_coe_subtype]
  have hne' : ∀ k : {k // Nonempty (n k)}, Nonempty (n k) := fun k => k.property
  refine tendsto_integral_norm_integral_sub_of_resolventTransform
    (l := l.comap ((↑) : {k // Nonempty (n k)} → K))
    (Ω := fun k => Ω k.val) (P := fun k => P k.val)
    (μ := fun k ω => (empiricalFiniteMeasure (hW k.val ω).eigenvalues : Measure ℝ))
    (fun k => measurable_coe_empiricalFiniteMeasure.comp (Measurable.of_eval <|
      Matrix.IsHermitian.measurable_eigenvalues (hW k.val) (hWm k.val))) (fun z hz => ?_) hf hC
  refine ((h z hz).comp tendsto_comap).congr fun k =>
    integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [(hW k.val ω).resolventTransform_eigenvalues_eq_trace_inv
    ((hW k.val ω).notMem_spectrum_of_im_ne_zero hz.ne')]

end ProbabilityTheory
