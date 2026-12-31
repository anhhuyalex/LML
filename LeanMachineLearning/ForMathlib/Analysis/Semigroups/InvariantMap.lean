/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous linear maps that are invariant under a semigroup

Let `S` be a strongly continuous semigroup on a real Banach space, with generator `A`. A continuous
linear map `φ` satisfies `φ (S t x) = φ x` for all `t` and `x` if and only if `φ (A x) = 0` for
every `x` in the domain of `A`, and it is enough to check this on a core of `A`.

If `S` is the semigroup of a Markov process and `φ` is the integral for a probability measure, this
is the criterion `∫ A f dμ = 0` for a stationary measure.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.comp_eq_iff_forall_generator`
* `LinearPMap.HasCore.forall_apply_eq_zero`: the equation on a core is enough.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.6(b).
-/

public section

open Set
open scoped NNReal

/-- If a continuous linear map vanishes on the values of a linear operator `A` on a core of `A`, it
vanishes on all values of `A`. -/
theorem LinearPMap.HasCore.forall_apply_eq_zero {R E F G : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup F] [Module R F] [TopologicalSpace F] [ContinuousAdd F]
    [TopologicalSpace R] [ContinuousSMul R E] [ContinuousSMul R F]
    [AddCommGroup G] [Module R G] [TopologicalSpace G] [T1Space G]
    {A : E →ₗ.[R] F} {D : Submodule R E} (hD : A.HasCore D) {φ : F →L[R] G}
    (h : ∀ x : A.domain, (x : E) ∈ D → φ (A x) = 0) (x : A.domain) : φ (A x) = 0 := by
  have hgraph : A.graph ≤ (A.domRestrict D).graph.topologicalClosure := by
    nth_rw 1 [← hD.closure_eq]
    by_cases hc : (A.domRestrict D).IsClosable
    · exact hc.graph_closure_eq_closure_graph.ge
    · rw [closure_def' hc]
      exact Submodule.le_topologicalClosure _
  have hker : (A.domRestrict D).graph.topologicalClosure ≤
      (φ ∘L ContinuousLinearMap.snd R E F).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    rintro p hp
    obtain ⟨y, hy⟩ := (mem_graph_iff _).1 hp
    obtain ⟨hyD, hyA⟩ := y.property
    have hv : A.domRestrict D y = A ⟨y, hyA⟩ := A.domRestrict_apply rfl
    simpa [← hy.2, hv] using h ⟨y, hyA⟩ hyD
  simpa using hker (hgraph (A.mem_graph x))

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous linear map is invariant under a strongly continuous semigroup if and only if it
vanishes on the range of the generator. -/
theorem comp_eq_iff_forall_generator (S : StronglyContinuousSemigroup X) (φ : X →L[ℝ] Y) :
    (∀ t : ℝ≥0, φ ∘L S t = φ) ↔ ∀ x : S.generator.domain, φ (S.generator x) = 0 := by
  refine ⟨fun h x => ?_, fun h t => ?_⟩
  · have hx : (x : X) ∈ S.domain := S.generator_domain ▸ x.property
    have hd := φ.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (S.realOperator_hasDerivWithinAt_zero ⟨x, hx⟩)
    have hc : (φ ∘ fun s : ℝ => S.realOperator s (x : X)) = fun _ => φ x := by
      ext s
      simpa [S.realOperator_def] using DFunLike.congr_fun (h s.toNNReal) (x : X)
    rw [hc] at hd
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hd (hasDerivWithinAt_const _ _ _)
  · refine ContinuousLinearMap.ext fun x => S.dense_domain.induction (fun x hx => ?_)
      (isClosed_eq (φ ∘L S t).continuous φ.continuous) x
    have hd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) t) :
        HasDerivWithinAt (fun s => φ (S.realOperator s x)) 0 (Ici s) s := by
      have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt s
        (S.realOperator_hasDerivWithinAt hs.1 (S.realOperator_mem_domain hx))
      rwa [h] at h1
    have h2 := constant_of_has_deriv_right_zero
      (φ.continuous.comp (S.continuous_realOperator_apply x)).continuousOn hd t
      (right_mem_Icc.2 t.coe_nonneg)
    simpa [S.realOperator_def] using h2

end TauCeti.Semigroups.StronglyContinuousSemigroup
