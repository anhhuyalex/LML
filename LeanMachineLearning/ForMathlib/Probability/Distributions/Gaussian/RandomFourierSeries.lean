/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.RandomField.Stationary
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SquareSummableSeries
import TauCeti.Probability.RandomField.GaussianField.Basic

/-!
# Random Fourier series

Let `χ k` be characters of an abelian group `G`, let `c k` be square-summable coefficients, and let
`g k`, `g' k` be independent standard Gaussian variables. The random Fourier series
`X t = ∑ k, (Re (c k χ k t) g k + Im (c k χ k t) g' k)` converges in `L²`. It is a stationary
Gaussian process, since its covariance `∑ k, ‖c k‖² Re (χ k (s - t))` depends only on `s - t`. For
the circle, `χ k t = exp (i k t)` and real `c k`, the series is
`∑ k, c k (g k cos (k t) + g' k sin (k t))`.

By Dudley's inequality and Fernique's theorem on groups
(`IsGaussianProcess.lintegral_sqrt_log_externalCoveringNumber_le_of_stationary`), the expected
supremum of the process is, up to universal constants, the entropy integral of its canonical
distance.

## Main results

* `ProbabilityTheory.exists_isGaussianProcess_randomFourierSeries`: the random Fourier series.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Example 6.15.
-/

public section

open Filter MeasureTheory Topology

namespace ProbabilityTheory

/-- **Random Fourier series** (van Handel, Example 6.15, there for the circle): let `χ k` be
characters of an abelian group `G`, let `∑ ‖c k‖² < ∞`, and let `g (k, 0)`, `g (k, 1)` be
independent standard Gaussian variables. The series
`∑ (Re (c k χ k t) g (k, 0) + Im (c k χ k t) g (k, 1))` converges in `L²` to a centred stationary
Gaussian process with covariance `∑ ‖c k‖² Re (χ k (s - t))`. -/
theorem exists_isGaussianProcess_randomFourierSeries {Ω κ G : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [AddCommGroup G] {g : κ × Fin 2 → Ω → ℝ} (hg : iIndepFun g P)
    (hlaw : ∀ k, HasLaw (g k) (gaussianReal 0 1) P) (χ : κ → AddChar G Circle) {c : κ → ℂ}
    (hc : Summable fun k => ‖c k‖ ^ 2) :
    ∃ X : G → Ω → ℝ, IsGaussianProcess X P ∧ (∀ t, P[X t] = 0) ∧
      (∀ t, Tendsto (fun s : Finset (κ × Fin 2) => eLpNorm (fun ω => ∑ k ∈ s,
        ![(c k.1 * χ k.1 t).re, (c k.1 * χ k.1 t).im] k.2 * g k ω - X t ω) 2 P) atTop (𝓝 0)) ∧
      TauCeti.IsSecondOrderStationary X P ∧
      ∀ s t, HasSum (fun k => ‖c k‖ ^ 2 * (χ k (s - t) : ℂ).re) cov[X s, X t; P] := by
  have hz (s t : G) (k : κ) : ∑ i, ![(c k * χ k s).re, (c k * χ k s).im] i *
      ![(c k * χ k t).re, (c k * χ k t).im] i = ‖c k‖ ^ 2 * (χ k (s - t) : ℂ).re := by
    have h : (χ k (s - t) : ℂ) = χ k s * (starRingEnd ℂ) (χ k t : ℂ) := by
      simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul,
        Circle.coe_inv_eq_conj]
    rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  obtain ⟨X, hX, h0, hlim, hcov⟩ := exists_isGaussianProcess_tendsto_eLpNorm_sum hg hlaw
    (a := fun t k => ![(c k.1 * χ k.1 t).re, (c k.1 * χ k.1 t).im] k.2) fun t => by
      refine (summable_prod_of_nonneg fun _ => sq_nonneg _).2 ⟨fun _ => .of_finite, ?_⟩
      refine hc.congr fun k => ?_
      rw [tsum_fintype]
      simpa [sq] using (hz t t k).symm
  have hcov' (s t : G) : HasSum (fun k => ‖c k‖ ^ 2 * (χ k (s - t) : ℂ).re) cov[X s, X t; P] :=
    (hcov s t).prod_fiberwise fun k => hz s t k ▸ hasSum_fintype _
  refine ⟨X, hX, h0, hlim, TauCeti.isSecondOrderStationary_iff.2
    ⟨hX.isSecondOrderField, fun s t => by rw [h0, h0], fun s t h => ?_⟩, hcov'⟩
  refine (hcov' (s + h) (t + h)).unique ?_
  simpa using hcov' s t

end ProbabilityTheory

end
