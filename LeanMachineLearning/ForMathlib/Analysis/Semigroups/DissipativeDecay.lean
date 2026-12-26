/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Dissipative generators and exponential decay of semigroups

A strongly continuous semigroup on a real Banach space consists of contractions exactly when its
generator is dissipative, and so `‖T t‖ ≤ e^{-α t}` exactly when `A + α` is dissipative. On a
real Hilbert space the second condition reads `⟪A x, x⟫ ≤ -α ‖x‖²` on the domain of the
generator `A`. For a Markov semigroup restricted to the functions of mean zero this is the
Poincaré inequality, with `α = 1 / c`.

The squared norm lost along an orbit is the integral of the energy `-2 ⟪A x, x⟫` along it: for a
reversible ergodic Markov semigroup this writes the variance as an integral of the Dirichlet form.
No symmetry is assumed anywhere.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_apply_le_one_iff_isDissipative`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_apply_le_exp_iff_isDissipative`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_apply_le_exp_iff_inner_generator_le`
* `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_neg_two_mul_inner_generator_eq`

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 2.18,
  `1 ⇔ 2`, and Corollary 2.30.
-/

public section

open Real Set Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X]

section Banach

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- A strongly continuous semigroup on a real Banach space consists of contractions if and only
if its generator is dissipative. -/
theorem norm_apply_le_one_iff_isDissipative (S : StronglyContinuousSemigroup X) :
    (∀ t : ℝ≥0, ‖S t‖ ≤ 1) ↔ IsDissipative S.generator := by
  refine ⟨fun h => ContractionSemigroup.isDissipative_generator ⟨S, h⟩, fun h => ?_⟩
  obtain ⟨ω, M, hω, hb⟩ := S.existsGrowthBound_ge_omega 1
  have hm : IsMDissipative S.generator :=
    h.isMDissipative (lambda := ω + 1) (by linarith only [hω])
      (smul_sub_generator_surjective S hb (lt_add_one ω))
  have hdense : Dense (S.generator.domain : Set X) := by
    rw [S.generator_domain]
    exact S.dense_domain
  obtain ⟨T, hT⟩ := hm.exists_contractionSemigroup_generator_eq hdense
  exact eq_of_generator_eq hT ▸ T.contracting

/-- The norm of a strongly continuous semigroup on a real Banach space decays like `e^{-α t}`,
with constant one, if and only if `A + α` is dissipative, where `A` is its generator. -/
theorem norm_apply_le_exp_iff_isDissipative (T : StronglyContinuousSemigroup X) (α : ℝ) :
    (∀ t : ℝ≥0, ‖T t‖ ≤ exp (-α * t)) ↔
      IsDissipative (LinearPMap.subScalar T.generator (-α)) := by
  rw [← generator_expShift, ← norm_apply_le_one_iff_isDissipative]
  refine forall_congr' fun t => ?_
  have hn : ‖T.expShift (-α) t‖ = exp (α * t) * ‖T t‖ := by simp [norm_smul]
  rw [hn, neg_mul, exp_neg]
  simpa using (le_inv_mul_iff₀ (exp_pos (α * t)) (a := ‖T t‖) (b := 1))

end Banach

variable [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Poincaré inequality and exponential decay**: the norm of a strongly continuous semigroup
on a real Hilbert space decays like `e^{-α t}`, with constant one, if and only if
`⟪A x, x⟫ ≤ -α ‖x‖²` on the domain of its generator `A`. -/
theorem norm_apply_le_exp_iff_inner_generator_le (T : StronglyContinuousSemigroup X) (α : ℝ) :
    (∀ t : ℝ≥0, ‖T t‖ ≤ exp (-α * t)) ↔
      ∀ x : T.generator.domain, ⟪T.generator x, (x : X)⟫ ≤ -α * ‖(x : X)‖ ^ 2 := by
  have hinner (x : (LinearPMap.subScalar T.generator (-α)).domain)
      (hx : (x : X) ∈ T.generator.domain) :
      ⟪LinearPMap.subScalar T.generator (-α) x, (x : X)⟫ =
        ⟪T.generator ⟨x, hx⟩, (x : X)⟫ + α * ‖(x : X)‖ ^ 2 := by
    have hv : LinearPMap.subScalar T.generator (-α) x = T.generator ⟨x, hx⟩ + α • (x : X) := by
      rw [LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdom := LinearPMap.subScalar_domain T.generator (-α)
  rw [norm_apply_le_exp_iff_isDissipative, isDissipative_iff_real_inner_nonpos]
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · have hx := h ⟨x, hdom.symm ▸ x.property⟩
    rw [hinner _ x.property] at hx
    linarith only [hx]
  · rw [hinner x (hdom ▸ x.property)]
    linarith only [h ⟨x, hdom ▸ x.property⟩]

section Energy

variable (S : StronglyContinuousSemigroup X) (x : S.generator.domain)

private lemma hasDerivWithinAt_norm_sq_realOperator {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ‖S.realOperator s x‖ ^ 2)
      (2 * ⟪S.realOperator t (S.generator x), S.realOperator t x⟫) (Ici 0) t := by
  have hx : (x : X) ∈ S.domain := by
    rw [← S.generator_domain]
    exact x.property
  have h := (S.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ ht).norm_sq
  rwa [S.realOperator_generator_map ⟨x, hx⟩, real_inner_comm] at h

omit [CompleteSpace X] in
private lemma inner_realOperator_generator_nonpos (h : IsDissipative S.generator) (t : ℝ) :
    ⟪S.realOperator t (S.generator x), S.realOperator t x⟫ ≤ 0 := by
  have hx : (x : X) ∈ S.domain := by
    rw [← S.generator_domain]
    exact x.property
  have hm : S.realOperator t x ∈ S.generator.domain := by
    have hmem := S.realOperator_mem_domain (s := t) hx
    rwa [← S.generator_domain] at hmem
  have hd := (isDissipative_iff_real_inner_nonpos _).1 h ⟨_, hm⟩
  rwa [S.realOperator_generator_map ⟨x, hx⟩] at hd

/-- For a dissipative generator the energy along an orbit with a convergent squared norm is
integrable on `(0, ∞)`. -/
theorem integrableOn_neg_two_mul_inner_generator (h : IsDissipative S.generator) {L : ℝ}
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    IntegrableOn (fun t => -2 * ⟪S.realOperator t (S.generator x), S.realOperator t x⟫)
      (Ioi 0) := by
  have hint := integrableOn_Ioi_deriv_of_nonpos
    (hasDerivWithinAt_norm_sq_realOperator S x le_rfl).continuousWithinAt
    (fun t ht => (hasDerivWithinAt_norm_sq_realOperator S x (le_of_lt ht)).hasDerivAt
      (Ici_mem_nhds ht))
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos two_pos.le
      (inner_realOperator_generator_nonpos S x h t)) hL
  exact IntegrableOn.congr_fun hint.neg (fun t _ => (neg_mul _ _).symm) measurableSet_Ioi

/-- **Energy identity**: for a strongly continuous semigroup on a real Hilbert space with
dissipative generator `A`, and `x` in the domain of `A` with `‖S t x‖² → L`,
`∫ t in (0, ∞), -2 ⟪A S t x, S t x⟫ = ‖x‖² - L`. -/
theorem integral_neg_two_mul_inner_generator_eq (h : IsDissipative S.generator) {L : ℝ}
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    ∫ t in Ioi 0, -2 * ⟪S.realOperator t (S.generator x), S.realOperator t x⟫ =
      ‖(x : X)‖ ^ 2 - L := by
  simp only [neg_mul]
  rw [integral_neg, integral_Ioi_of_hasDerivAt_of_nonpos
    (hasDerivWithinAt_norm_sq_realOperator S x le_rfl).continuousWithinAt
    (fun t ht => (hasDerivWithinAt_norm_sq_realOperator S x (le_of_lt ht)).hasDerivAt
      (Ici_mem_nhds ht))
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos two_pos.le
      (inner_realOperator_generator_nonpos S x h t)) hL, neg_sub, S.realOperator_zero_apply]

end Energy

end TauCeti.Semigroups.StronglyContinuousSemigroup
