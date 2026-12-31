/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# The entropy of `exp (t X)` for small `t`

For a random variable `X` with exponential moments near `0`,
`Ent (exp (t X)) = t² Var X / 2 + o(t²)`. This linearization turns a logarithmic Sobolev
inequality for the functions `exp (t X)` into a Poincaré inequality.

## Main results

* `ProbabilityTheory.tendsto_entropy_exp_mul_div_sq`: `Ent (exp (t X)) / t² → Var X / 2`.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 3.28.
-/

open Filter MeasureTheory Real
open scoped Topology

public section

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- **Second order expansion of the entropy of an exponential:**
`Ent (exp (t X)) / t² → Var X / 2` as `t → 0`. -/
theorem tendsto_entropy_exp_mul_div_sq [IsProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet X μ)) :
    Tendsto (fun t => μ.entropy (fun ω => exp (t * X ω)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (Var[X; μ] / 2)) := by
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ interior (integrableExpSet X μ) :=
    isOpen_interior.eventually_mem h
  have han := analyticAt_cgf h
  have hd2 : iteratedDeriv 2 (cgf X μ) 0 = Var[X; μ] := by
    simp [← variance_tilted_mul h]
  have hψ'' : Tendsto (deriv (deriv (cgf X μ))) (𝓝 0) (𝓝 (Var[X; μ])) := by
    rw [← hd2, iteratedDeriv_succ, iteratedDeriv_one]
    exact han.deriv.deriv.continuousAt.tendsto
  have hmain : Tendsto (fun t => (t * deriv (cgf X μ) t - cgf X μ t) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (Var[X; μ] / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => t * deriv (deriv (cgf X μ)) t)
      (g' := fun t => 2 * t) ?_ (.of_forall fun t => by simpa using hasDerivAt_pow 2 t)
      (eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero two_ne_zero ht) ?_ ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
      have h1 := (analyticAt_cgf ht).deriv.differentiableAt.hasDerivAt
      have h2 := (analyticAt_cgf ht).differentiableAt.hasDerivAt
      exact (((hasDerivAt_id t).mul h1).sub h2).congr_deriv (by simp)
    · have hc : ContinuousAt (fun t => t * deriv (cgf X μ) t - cgf X μ t) 0 :=
        (continuousAt_id.mul han.deriv.continuousAt).sub han.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · refine ((hψ''.mono_left nhdsWithin_le_nhds).div_const 2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t ≠ 0 := ht
      field_simp
  have hM : Tendsto (mgf X μ) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (analyticAt_mgf h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [← mul_one (Var[X; μ] / 2)]
  refine (hmain.mul hM).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hnhds] with t ht
  have hpos : mgf X μ t ≠ 0 :=
    (mgf_pos (interior_subset (s := integrableExpSet X μ) ht)).ne'
  rw [← TauCeti.entropy_exp_mul_div_mgf_eq ht]
  field_simp

end ProbabilityTheory

end
