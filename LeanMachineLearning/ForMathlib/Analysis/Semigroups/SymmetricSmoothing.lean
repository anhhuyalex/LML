/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Semigroups.CovarianceIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Semigroups.Generator.Closed
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
import LeanMachineLearning.ForMathlib.Analysis.Semigroups.DissipativeDecay

/-!
# Smoothing by symmetric contraction semigroups

Let `S` be a strongly continuous contraction semigroup on a real Hilbert space with symmetric
generator `A`. For `t > 0` the operator `S t` maps the whole space into the domain of `A`, and
`√2 t ‖A S t x‖ ≤ ‖x‖`. So the energy `-⟪A S t x, S t y⟫` is defined for all vectors `x`, `y` and
all `t > 0`, and the integral formulas for the variance and the covariance hold without assuming
that the vectors are in the domain.

For `x` in the domain the bound follows from the fact that
`‖S t x‖ ^ 2 - 2 t ⟪A S t x, S t x⟫ + 2 t ^ 2 ‖A S T x‖ ^ 2` decreases on `[0, T]`. The general case
follows because the domain is dense and `A` is closed.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.two_mul_sq_mul_norm_sq_realOperator_generator_le`:
  the bound on the domain.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_mem_generator_domain`: smoothing.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.exists_integral_neg_two_mul_inner_eq`: the
  integral representation of `‖x‖ ^ 2 - lim ‖S t x‖ ^ 2` for every `x`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.two_mul_integral_neg_inner_of_mem_graph`: the
  covariance identity for all `x` and `y`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 2.30 and
  Problem 2.11 (a).
-/

public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X}

private lemma hasDerivAt_realOperator (x : S.generator.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => S.realOperator s x) (S.realOperator t (S.generator x)) t :=
  S.hasDerivAt_realOperator_of_mem_graph (fun s _ => S.realOperator_mem_graph x s) ht

/-- The energy `⟪S t A x, S t x⟫` has derivative `2 ‖S t A x‖ ^ 2`. -/
private lemma hasDerivAt_energy (hS : S.generator.IsFormalAdjoint S.generator)
    (x : S.generator.domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪S.realOperator s (S.generator x), S.realOperator s x⟫)
      (2 * ‖S.realOperator t (S.generator x)‖ ^ 2) t := by
  have hdouble (z : X) {s : ℝ} (hs : 0 < s) :
      ⟪S.realOperator s (S.generator x), S.realOperator s z⟫ =
        ⟪S.generator x, S.realOperator (2 * s) z⟫ := by
    rw [inner_realOperator_left hS, ← S.realOperator_add_apply s s hs.le hs.le, two_mul]
  have hd := (hasDerivAt_const t (S.generator x)).inner ℝ
    ((hasDerivAt_realOperator x (mul_pos two_pos ht)).scomp t ((hasDerivAt_id t).const_mul 2))
  rw [inner_zero_left, add_zero, mul_one] at hd
  rw [real_inner_smul_right, ← hdouble _ ht, real_inner_self_eq_norm_sq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hdouble x hs

/-- **Smoothing bound on the domain**: `2 T ^ 2 ‖S T A x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem two_mul_sq_mul_norm_sq_realOperator_generator_le (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) (x : S.generator.domain) {T : ℝ} (hT : 0 ≤ T) :
    2 * T ^ 2 * ‖S.realOperator T (S.generator x)‖ ^ 2 ≤ ‖(x : X)‖ ^ 2 := by
  set c := ‖S.realOperator T (S.generator x)‖ ^ 2 with hc
  let e : ℝ → ℝ := fun t => ⟪S.realOperator t (S.generator x), S.realOperator t x⟫
  have hcont (z : X) : Continuous fun t => S.realOperator t z := S.continuous_realOperator_apply z
  have hanti : AntitoneOn (fun t => ‖S.realOperator t x‖ ^ 2 - 2 * t * e t + 2 * t ^ 2 * c)
      (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => 4 * t * (c - ‖S.realOperator t (S.generator x)‖ ^ 2)) ?_ ?_ ?_
    · have h1 := hcont x
      have h2 := hcont (S.generator x)
      fun_prop
    · rw [interior_Icc]
      intro t ht
      have hd := (((hasDerivAt_realOperator x ht.1).norm_sq).sub
        (((hasDerivAt_id t).const_mul 2).mul (hasDerivAt_energy hS x ht.1))).add
        (((hasDerivAt_pow 2 t).const_mul 2).mul_const c)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      rw [real_inner_comm]
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    · rw [interior_Icc]
      intro t ht
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht.1]) (sub_nonpos.2 ?_)
      exact pow_le_pow_left₀ (norm_nonneg _) (antitone_norm_realOperator_apply
        ((norm_apply_le_one_iff_isDissipative S).2 h) _ ht.2.le) 2
  have key := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  have he : e T ≤ 0 := inner_nonpos_of_mem_graph S h (S.realOperator_mem_graph x T)
  have h0 : S.realOperator 0 (x : X) = x := by simp
  simp only [h0] at key
  nlinarith only [key, mul_nonneg hT (neg_nonneg.2 he), sq_nonneg ‖S.realOperator T (x : X)‖]

/-- **Smoothing**: a contraction semigroup with symmetric generator maps every vector into the
domain of the generator at positive times. -/
theorem realOperator_mem_generator_domain (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) (x : X) {T : ℝ} (hT : 0 < T) :
    S.realOperator T x ∈ S.generator.domain := by
  let f : S.generator.domain →ₗ[ℝ] X := (S.realOperator T).toLinearMap ∘ₗ S.generator.toFun
  have hf (z : S.generator.domain) : ‖f z‖ ≤ T⁻¹ * ‖z‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hT]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have := two_mul_sq_mul_norm_sq_realOperator_generator_le h hS z hT.le
    rw [mul_pow]
    exact (le_mul_of_one_le_left (by positivity) one_le_two).trans ((mul_assoc _ _ _).symm.trans_le
      this)
  have hx : x ∈ closure (S.generator.domain : Set X) := by
    rw [S.generator_domain]
    exact S.dense_domain x
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have hcauchy : CauchySeq fun n => (⟨z n, hz n⟩ : S.generator.domain) :=
    (isUniformInducing_val _).cauchy_map_iff.1 (by
      rw [map_map]
      exact hlim.cauchySeq)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    ((f.mkContinuous _ hf).uniformContinuous.comp_cauchySeq hcauchy)
  exact LinearPMap.mem_domain_of_mem_graph (S.isClosed_generator.mem_of_tendsto
    ((((S.realOperator T).continuous.tendsto x).comp hlim).prodMk_nhds hv)
    (.of_forall fun n => S.realOperator_mem_graph ⟨z n, hz n⟩ T))

/-- At positive times the whole orbit of any vector lies in the domain of the generator. -/
theorem exists_forall_realOperator_mem_graph (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) (x : X) :
    ∃ u : ℝ → X, ∀ t, 0 < t → (S.realOperator t x, u t) ∈ S.generator.graph := by
  choose! u hu using fun (t : ℝ) (ht : 0 < t) =>
    (⟨_, S.generator.mem_graph ⟨_, realOperator_mem_generator_domain h hS x ht⟩⟩ :
      ∃ v, (S.realOperator t x, v) ∈ S.generator.graph)
  exact ⟨u, hu⟩

/-- **Integral representation of the variance** for every vector `x`: with `u t = A S t x`, the
energy `-2 ⟪u t, S t x⟫` is integrable on `(0, ∞)` with integral `‖x‖ ^ 2 - lim ‖S t x‖ ^ 2`. -/
theorem exists_integral_neg_two_mul_inner_eq (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) {x : X} {L : ℝ}
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    ∃ u : ℝ → X, (∀ t, 0 < t → (S.realOperator t x, u t) ∈ S.generator.graph) ∧
      IntegrableOn (fun t => -2 * ⟪u t, S.realOperator t x⟫) (Ioi 0) ∧
      ∫ t in Ioi 0, -2 * ⟪u t, S.realOperator t x⟫ = ‖x‖ ^ 2 - L := by
  obtain ⟨u, hu⟩ := exists_forall_realOperator_mem_graph h hS x
  exact ⟨u, hu, S.integral_neg_two_mul_inner_of_mem_graph h hu hL⟩

/-- **Covariance identity** for all vectors `x` and `y`: with `u t = A S t x`, the energy
`-⟪u t, S t y⟫` is integrable on `(0, ∞)`, and twice its integral is
`⟪x, y⟫ - lim ⟪S t x, S t y⟫`. -/
theorem two_mul_integral_neg_inner_of_mem_graph (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) {x y : X} {u : ℝ → X} {L : ℝ}
    (hu : ∀ t, 0 < t → (S.realOperator t x, u t) ∈ S.generator.graph)
    (hL : Tendsto (fun t => ⟪S.realOperator t x, S.realOperator t y⟫) atTop (𝓝 L)) :
    IntegrableOn (fun t => -⟪u t, S.realOperator t y⟫) (Ioi 0) ∧
      2 * ∫ t in Ioi 0, -⟪u t, S.realOperator t y⟫ = ⟪x, y⟫ - L := by
  obtain ⟨v, hv⟩ := exists_forall_realOperator_mem_graph h hS y
  have hlim (z : X) := ((tendsto_atTop_ciInf (antitone_norm_realOperator_apply
    ((norm_apply_le_one_iff_isDissipative S).2 h) z)
    ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩).pow 2)
  obtain ⟨ix, ex⟩ := S.integral_neg_two_mul_inner_of_mem_graph h hu (hlim x)
  obtain ⟨iy, ey⟩ := S.integral_neg_two_mul_inner_of_mem_graph h hv (hlim y)
  have huv (t : ℝ) (ht : 0 < t) :
      (S.realOperator t (x + y), u t + v t) ∈ S.generator.graph := by
    rw [(S.realOperator t).map_add]
    exact add_mem (hu t ht) (hv t ht)
  have hsum : Tendsto (fun t => ‖S.realOperator t (x + y)‖ ^ 2) atTop
      (𝓝 ((⨅ t, ‖S.realOperator t x‖) ^ 2 + 2 * L + (⨅ t, ‖S.realOperator t y‖) ^ 2)) := by
    simp only [ContinuousLinearMap.map_add, norm_add_sq_real]
    exact ((hlim x).add (hL.const_mul 2)).add (hlim y)
  obtain ⟨is, es⟩ := S.integral_neg_two_mul_inner_of_mem_graph h huv hsum
  have hpol : EqOn (fun t => 1 / 4 * (-2 * ⟪u t + v t, S.realOperator t (x + y)⟫ -
      -2 * ⟪u t, S.realOperator t x⟫ - -2 * ⟪v t, S.realOperator t y⟫))
      (fun t => -⟪u t, S.realOperator t y⟫) (Ioi 0) := by
    intro t ht
    obtain ⟨a, ha, hau⟩ := (LinearPMap.mem_graph_iff _).1 (hu t ht)
    obtain ⟨b, hb, hbv⟩ := (LinearPMap.mem_graph_iff _).1 (hv t ht)
    have hab : ⟪v t, S.realOperator t x⟫ = ⟪u t, S.realOperator t y⟫ := by
      dsimp only at ha hau hb hbv
      rw [← ha, ← hb, ← hau]
      rw [← hbv, hS b a, real_inner_comm]
    simp only [ContinuousLinearMap.map_add, inner_add_left, inner_add_right, hab]
    ring
  have hsx := Integrable.sub is ix
  refine ⟨IntegrableOn.congr_fun ((Integrable.sub hsx iy).const_mul (1 / 4)) hpol
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpol, integral_const_mul,
    integral_sub (f := fun t => _ - _) hsx iy, integral_sub is ix]
  rw [es, ex, ey, norm_add_sq_real]
  ring

end TauCeti.Semigroups.StronglyContinuousSemigroup
