/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Semigroups.DissipativeDecay
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import TauCeti.Analysis.Semigroups.Generator.Symmetric
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

/-!
# Covariance identities for contraction semigroups

Let `S` be a strongly continuous semigroup of contractions on a real Hilbert space, with generator
`A`, and let `x` and `y` be in the domain of `A`. The inner product lost along the two orbits is the
integral of the energy: if `⟪S t x, S t y⟫ → L`, then `⟪x, y⟫ - L` is the integral of
`-(⟪S t A x, S t y⟫ + ⟪S t x, S t A y⟫)` over `(0, ∞)`. If `A` is symmetric, which is equivalent
to self-adjointness of the operators `S t`, this is `2 ∫ -⟪A S t x, S t y⟫` and also
`∫ -⟪A x, S t y⟫`. For a reversible ergodic Markov semigroup these are two formulas for the
covariance in terms of the Dirichlet form.

The energy is always integrable: by polarization it is a combination of the energies of `x`, `y` and
`x + y`, which are nonnegative.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.antitone_norm_realOperator_apply`: the norm
  decreases along the orbits of a contraction semigroup.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_inner_generator_add_inner_generator`:
  the identity without symmetry.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.two_mul_integral_neg_inner_generator_eq` and
  `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_neg_inner_generator_eq`: the two
  identities for self-adjoint semigroups.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.11 (a), (b).
-/

public section

open Set Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X]

/-- The norm decreases along the orbits of a strongly continuous semigroup of contractions. -/
theorem antitone_norm_realOperator_apply [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X}
    (h : ∀ t : ℝ≥0, ‖S t‖ ≤ 1) (x : X) : Antitone fun t : ℝ ↦ ‖S.realOperator t x‖ := by
  intro s t hst
  have hst' : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  have hd : 0 ≤ max t 0 - max s 0 := sub_nonneg.2 hst'
  have key := S.realOperator_add_apply _ _ hd (le_max_right s 0) x
  rw [sub_add_cancel, S.realOperator_max_zero, S.realOperator_max_zero] at key
  dsimp only
  rw [key, S.realOperator_def (max t 0 - max s 0)]
  exact ((S _).le_of_opNorm_le (h _) _).trans_eq (one_mul _)

variable [InnerProductSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
  (x y : S.generator.domain)

private theorem hasDerivWithinAt_inner_realOperator {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ⟪S.realOperator s x, S.realOperator s y⟫)
      (⟪S.realOperator t x, S.realOperator t (S.generator y)⟫ +
        ⟪S.realOperator t (S.generator x), S.realOperator t y⟫) (Ici 0) t := by
  have hd (z : S.generator.domain) : HasDerivWithinAt (fun s ↦ S.realOperator s z)
      (S.realOperator t (S.generator z)) (Ici 0) t := by
    have hz : (z : X) ∈ S.domain := by
      rw [← S.generator_domain]
      exact z.property
    have h := S.realOperator_hasDerivWithinAt_Ici ⟨z, hz⟩ ht
    rwa [S.realOperator_generator_map ⟨z, hz⟩] at h
  exact (hd x).inner ℝ (hd y)

variable {S}

/-- The mixed energy along two orbits of a contraction semigroup is integrable on `(0, ∞)`. -/
theorem integrableOn_inner_generator_add_inner_generator (h : IsDissipative S.generator) :
    IntegrableOn (fun t ↦ ⟪S.realOperator t x, S.realOperator t (S.generator y)⟫ +
      ⟪S.realOperator t (S.generator x), S.realOperator t y⟫) (Ioi 0) := by
  have hi (z : S.generator.domain) := by
    refine S.integrableOn_neg_two_mul_inner_generator z h
      (L := (⨅ t, ‖S.realOperator t (z : X)‖) ^ 2) ((tendsto_atTop_ciInf
      (antitone_norm_realOperator_apply ((norm_apply_le_one_iff_isDissipative S).2 h) (z : X))
      ⟨0, ?_⟩).pow 2)
    rintro _ ⟨t, rfl⟩
    exact norm_nonneg _
  refine IntegrableOn.congr_fun ((((hi (x + y)).sub (hi x)).sub (hi y)).const_mul (-(1 / 2)))
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, LinearPMap.map_add, Submodule.coe_add, (S.realOperator t).map_add,
    inner_add_left, inner_add_right]
  rw [real_inner_comm (S.realOperator t x) (S.realOperator t (S.generator y))]
  ring

/-- **Covariance identity without symmetry.** If `⟪S t x, S t y⟫ → L`, then the integral of the
derivative of `⟪S t x, S t y⟫` is `L - ⟪x, y⟫`. -/
theorem integral_inner_generator_add_inner_generator (h : IsDissipative S.generator) {L : ℝ}
    (hL : Tendsto (fun t ↦ ⟪S.realOperator t x, S.realOperator t y⟫) atTop (𝓝 L)) :
    ∫ t in Ioi 0, (⟪S.realOperator t x, S.realOperator t (S.generator y)⟫ +
      ⟪S.realOperator t (S.generator x), S.realOperator t y⟫) = L - ⟪(x : X), (y : X)⟫ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivWithinAt_inner_realOperator S x y le_rfl).continuousWithinAt
    (fun t ht ↦ (hasDerivWithinAt_inner_realOperator S x y (le_of_lt ht)).hasDerivAt
      (Ici_mem_nhds ht)) (integrableOn_inner_generator_add_inner_generator x y h) hL,
    S.realOperator_zero_apply, S.realOperator_zero_apply]

/-- The operators of a semigroup with a symmetric generator are symmetric. -/
theorem inner_realOperator_left (hS : S.generator.IsFormalAdjoint S.generator) (t : ℝ) (u v : X) :
    ⟪S.realOperator t u, v⟫ = ⟪u, S.realOperator t v⟫ := by
  rw [S.realOperator_def]
  exact S.inner_apply_eq_inner_apply hS _ u v

/-- For a self-adjoint semigroup the energy is a function of the sum of the two times. -/
private theorem inner_realOperator_generator (hS : S.generator.IsFormalAdjoint S.generator) {t : ℝ}
    (ht : 0 ≤ t) :
    ⟪S.realOperator t x, S.realOperator t (S.generator y)⟫ =
      ⟪S.generator x, S.realOperator (2 * t) y⟫ ∧
    ⟪S.realOperator t (S.generator x), S.realOperator t y⟫ =
      ⟪S.generator x, S.realOperator (2 * t) y⟫ := by
  have hy : (y : X) ∈ S.domain := by
    rw [← S.generator_domain]
    exact y.property
  have hy' := S.realOperator_mem_domain (s := 2 * t) hy
  rw [← S.generator_domain] at hy'
  constructor
  · rw [inner_realOperator_left hS, ← S.realOperator_add_apply t t ht ht, ← two_mul,
      ← S.realOperator_generator_map ⟨y, hy⟩]
    exact (hS x ⟨_, hy'⟩).symm
  · rw [inner_realOperator_left hS, ← S.realOperator_add_apply t t ht ht, ← two_mul]

/-- **First covariance identity.** For a self-adjoint contraction semigroup with
`⟪S t x, S t y⟫ → L`, twice the integral of the energy `-⟪A S t x, S t y⟫` is `⟪x, y⟫ - L`. -/
theorem two_mul_integral_neg_inner_generator_eq (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) {L : ℝ}
    (hL : Tendsto (fun t ↦ ⟪S.realOperator t x, S.realOperator t y⟫) atTop (𝓝 L)) :
    2 * ∫ t in Ioi 0, -⟪S.realOperator t (S.generator x), S.realOperator t y⟫ =
      ⟪(x : X), (y : X)⟫ - L := by
  have key := integral_inner_generator_add_inner_generator x y h hL
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
    2 * ⟪S.realOperator t (S.generator x), S.realOperator t y⟫) fun t ht ↦ by
      obtain ⟨h1, h2⟩ := inner_realOperator_generator x y hS (le_of_lt ht)
      simp only [h1, h2]
      ring, integral_const_mul] at key
  rw [integral_neg]
  linarith only [key]

/-- The energy `-⟪A x, S t y⟫` of a self-adjoint contraction semigroup is integrable. -/
theorem integrableOn_inner_generator (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) :
    IntegrableOn (fun t ↦ ⟪S.generator x, S.realOperator t y⟫) (Ioi 0) := by
  have key := (integrableOn_inner_generator_add_inner_generator x y h).const_mul (1 / 2)
  have h2 : IntegrableOn (fun t ↦ ⟪S.generator x, S.realOperator (2 * t) y⟫) (Ioi 0) :=
    IntegrableOn.congr_fun key (fun t ht ↦ by
      obtain ⟨h1, h2⟩ := inner_realOperator_generator x y hS (le_of_lt ht)
      simp only [h1, h2]
      ring) measurableSet_Ioi
  simpa using (integrableOn_Ioi_comp_mul_left_iff
    (fun t ↦ ⟪S.generator x, S.realOperator t y⟫) 0 two_pos).1 h2

/-- **Second covariance identity.** For a self-adjoint contraction semigroup with
`⟪S t x, S t y⟫ → L`, the integral of `-⟪A x, S t y⟫` is `⟪x, y⟫ - L`. -/
theorem integral_neg_inner_generator_eq (h : IsDissipative S.generator)
    (hS : S.generator.IsFormalAdjoint S.generator) {L : ℝ}
    (hL : Tendsto (fun t ↦ ⟪S.realOperator t x, S.realOperator t y⟫) atTop (𝓝 L)) :
    ∫ t in Ioi 0, -⟪S.generator x, S.realOperator t y⟫ = ⟪(x : X), (y : X)⟫ - L := by
  rw [← two_mul_integral_neg_inner_generator_eq x y h hS hL]
  have key := integral_comp_mul_left_Ioi (fun t ↦ -⟪S.generator x, S.realOperator t y⟫) 0
    (two_pos (α := ℝ))
  rw [mul_zero, smul_eq_mul] at key
  have h2 : ∫ t in Ioi 0, -⟪S.realOperator t (S.generator x), S.realOperator t y⟫ =
      ∫ t in Ioi 0, -⟪S.generator x, S.realOperator (2 * t) y⟫ :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      congrArg Neg.neg (inner_realOperator_generator x y hS (le_of_lt ht)).2
  rw [h2, key, mul_inv_cancel_left₀ two_ne_zero]

end TauCeti.Semigroups.StronglyContinuousSemigroup
