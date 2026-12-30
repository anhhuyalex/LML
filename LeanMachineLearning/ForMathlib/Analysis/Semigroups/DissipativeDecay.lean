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
* `TauCeti.Semigroups.StronglyContinuousSemigroup.integral_neg_two_mul_inner_of_mem_graph`:
  the energy identity for an orbit that lies in the domain at positive times.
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

variable (S : StronglyContinuousSemigroup X) {x : X} {y : ℝ → X} {L : ℝ}

/-- An orbit in the domain of the generator at positive times is differentiable there. -/
theorem hasDerivAt_realOperator_of_mem_graph
    (hy : ∀ t, 0 < t → (S.realOperator t x, y t) ∈ S.generator.graph) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => S.realOperator s x) (y t) t := by
  have h2 : 0 < t / 2 := half_pos ht
  have hmem : S.realOperator (t / 2) x ∈ S.domain :=
    S.generator_domain ▸ LinearPMap.mem_domain_of_mem_graph (hy _ h2)
  have hshift {f : ℝ → X} {v : X} (hf : HasDerivAt f v (t / 2)) :
      HasDerivAt (fun s => f (s - t / 2)) v t :=
    HasDerivAt.comp_sub_const t (t / 2) (by rwa [sub_half])
  have hd := hshift
    ((S.realOperator_hasDerivWithinAt_Ici ⟨_, hmem⟩ h2.le).hasDerivAt (Ici_mem_nhds h2))
  have hv := LinearPMap.mem_graph S.generator ⟨S.realOperator (t / 2) (S.realOperator (t / 2) x),
    S.generator_domain ▸ S.realOperator_mem_domain hmem⟩
  have h := hy t ht
  rw [S.realOperator_apply_eq_sub_apply h2.le (half_le_self ht.le), sub_half] at h
  rw [← LinearPMap.mem_graph_snd_inj _ hv h rfl]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds (half_lt_self ht)] with s hs
  exact S.realOperator_apply_eq_sub_apply h2.le hs x

omit [CompleteSpace X] in
/-- For a dissipative generator `A` one has `⟪A u, u⟫ ≤ 0`, in terms of the graph of `A`. -/
theorem inner_nonpos_of_mem_graph (h : IsDissipative S.generator) {u v : X}
    (huv : (u, v) ∈ S.generator.graph) : ⟪v, u⟫ ≤ 0 := by
  obtain ⟨z, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 huv
  exact (isDissipative_iff_real_inner_nonpos _).1 h z

/-- **Energy identity**: let `S` be a strongly continuous semigroup on a real Hilbert space with
dissipative generator `A`, and suppose that `S t x` is in the domain of `A` for every `t > 0`, with
`A (S t x) = y t`. If `‖S t x‖² → L`, then the energy `-2 ⟪A S t x, S t x⟫` is integrable on
`(0, ∞)` with integral `‖x‖² - L`. The vector `x` need not be in the domain. -/
theorem integral_neg_two_mul_inner_of_mem_graph (h : IsDissipative S.generator)
    (hy : ∀ t, 0 < t → (S.realOperator t x, y t) ∈ S.generator.graph)
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    IntegrableOn (fun t => -2 * ⟪y t, S.realOperator t x⟫) (Ioi 0) ∧
      ∫ t in Ioi 0, -2 * ⟪y t, S.realOperator t x⟫ = ‖x‖ ^ 2 - L := by
  have hc : ContinuousWithinAt (fun t => ‖S.realOperator t x‖ ^ 2) (Ici 0) 0 :=
    (S.realOperator_continuousWithinAt x 0).norm.pow 2
  have hd (t : ℝ) (ht : t ∈ Ioi 0) :
      HasDerivAt (fun s => ‖S.realOperator s x‖ ^ 2) (2 * ⟪y t, S.realOperator t x⟫) t := by
    rw [real_inner_comm]
    exact (hasDerivAt_realOperator_of_mem_graph S hy ht).norm_sq
  have hn (t : ℝ) (ht : t ∈ Ioi 0) : 2 * ⟪y t, S.realOperator t x⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos two_pos.le (inner_nonpos_of_mem_graph S h (hy t ht))
  simp only [neg_mul]
  refine ⟨(integrableOn_Ioi_deriv_of_nonpos hc hd hn hL).neg, ?_⟩
  rw [integral_neg, integral_Ioi_of_hasDerivAt_of_nonpos hc hd hn hL, neg_sub]
  simp

omit [CompleteSpace X] in
/-- On the domain of the generator `A` the orbit stays in the domain, and `A S t x = S t A x`. -/
theorem realOperator_mem_graph (x : S.generator.domain) (t : ℝ) :
    (S.realOperator t x, S.realOperator t (S.generator x)) ∈ S.generator.graph := by
  have hx : (x : X) ∈ S.domain := S.generator_domain ▸ x.property
  have ht := S.realOperator_mem_domain (s := t) hx
  rw [← S.generator_domain] at ht
  have h := S.generator.mem_graph ⟨_, ht⟩
  rwa [S.realOperator_generator_map ⟨x, hx⟩] at h

variable (x : S.generator.domain)

/-- For a dissipative generator the energy along an orbit with a convergent squared norm is
integrable on `(0, ∞)`. -/
theorem integrableOn_neg_two_mul_inner_generator (h : IsDissipative S.generator)
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    IntegrableOn (fun t => -2 * ⟪S.realOperator t (S.generator x), S.realOperator t x⟫)
      (Ioi 0) :=
  (S.integral_neg_two_mul_inner_of_mem_graph h
    (fun t _ => S.realOperator_mem_graph x t) hL).1

/-- The energy identity for `x` in the domain of the generator `A`, where `A S t x = S t A x`. -/
theorem integral_neg_two_mul_inner_generator_eq (h : IsDissipative S.generator)
    (hL : Tendsto (fun t => ‖S.realOperator t x‖ ^ 2) atTop (𝓝 L)) :
    ∫ t in Ioi 0, -2 * ⟪S.realOperator t (S.generator x), S.realOperator t x⟫ =
      ‖(x : X)‖ ^ 2 - L :=
  (S.integral_neg_two_mul_inner_of_mem_graph h
    (fun t _ => S.realOperator_mem_graph x t) hL).2

end Energy

end TauCeti.Semigroups.StronglyContinuousSemigroup
