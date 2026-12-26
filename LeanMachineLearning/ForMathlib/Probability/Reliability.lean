/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultilinearExtension
public import Mathlib.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.Reliability.CoherentSystem

/-!
# The reliability function as a multilinear extension

The reliability function `TauCeti.Reliability.reliability W p` of a system with working sets `W`
is the multilinear extension of the indicator of `W`. This gives its derivative along a curve of
component probabilities: the partial derivative in `p i` is the difference of the reliability with
component `i` working and failed (Birnbaum's importance of component `i`). When all components
work with the same probability `p`, the reliability is the probability that the random set
`setBer(univ, p)` of working components belongs to `W`.

## Main results

* `TauCeti.Reliability.reliability_eq_multilinearExtension`
* `TauCeti.Reliability.hasDerivWithinAt_reliability`: the derivative.
* `TauCeti.Reliability.setBernoulli_real_image_coe_eq_reliability`

## References

* Z. W. Birnbaum, *On the importance of different components in a multicomponent system*, in
  Multivariate Analysis II, Academic Press, 1969.
* L. Russo, *On the critical percolation probabilities*, Z. Wahrscheinlichkeitstheorie 56 (1981).
-/

public section

open Finset Function ProbabilityTheory Set unitInterval

namespace TauCeti.Reliability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reliability function is the multilinear extension of the indicator of the working
sets. -/
theorem reliability_eq_multilinearExtension (W : Finset (Finset ι)) (p : ι → ℝ) :
    reliability W p = multilinearExtension
      (fun q : ι → Bool => if ({i | q i = true} : Finset ι) ∈ W then (1 : ℝ) else 0) p := by
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun q => {i | q i = true}
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun q => funext fun i => by simp
      right_inv := fun s => by ext i; simp }
  have he (q : ι → Bool) (i : ι) : q i = true ↔ i ∈ e q := by simp [e]
  rw [reliability_eq_sum_prod_ite, multilinearExtension_def]
  simp only [he, Finset.filter_univ_mem, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [e.sum_comp fun s => if s ∈ W then ∏ j, (if j ∈ s then p j else 1 - p j) else 0,
    sum_ite_mem, Finset.univ_inter]

/-- **The derivative of the reliability function** along a differentiable curve of component
probabilities: the partial derivative in `p i` is the difference between component `i` working
and failed. -/
theorem hasDerivWithinAt_reliability (W : Finset (Finset ι)) {p : ℝ → ι → ℝ} {p' : ι → ℝ}
    {s : Set ℝ} {x : ℝ} (hp : ∀ i, HasDerivWithinAt (fun t => p t i) (p' i) s x) :
    HasDerivWithinAt (fun t => reliability W (p t))
      (∑ i, p' i *
        (reliability W (update (p x) i 1) - reliability W (update (p x) i 0))) s x := by
  simp only [reliability_eq_multilinearExtension]
  exact HasDerivWithinAt.multilinearExtension hp _

/-- When every component works with probability `p`, the reliability is the probability that the
random set of working components is a working set. -/
theorem setBernoulli_real_image_coe_eq_reliability (W : Finset (Finset ι)) (p : I) :
    setBer((univ : Set ι), p).real ((fun s : Finset ι => (s : Set ι)) '' W) =
      reliability W fun _ => p := by
  classical
  rw [← coe_image, ← MeasureTheory.sum_measureReal_singleton,
    sum_image coe_injective.injOn, reliability_def]
  refine sum_congr rfl fun s _ => ?_
  have h : (univ : Set ι) \ s = (sᶜ : Finset ι) := by rw [coe_compl, compl_eq_univ_sdiff]
  rw [setBernoulli_real_singleton p (subset_univ _) finite_univ, h, ncard_coe_finset,
    ncard_coe_finset, prod_const, prod_const]

end TauCeti.Reliability
