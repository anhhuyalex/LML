/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Functional inequalities and exponential decay along a flow

Let `T t` be a family of maps of a set `X`, and let `Φ I : X → ℝ` be such that `-I` is the time
derivative of `Φ` along `t ↦ T t x`. Then the inequality `a * Φ ≤ I` holds everywhere if and only if
`Φ (T t x) ≤ exp (-(a * t)) * Φ x` everywhere. No semigroup law, topology or sign of `a` is
needed. A Poincaré inequality and the decay of the variance along a Markov semigroup, a modified
logarithmic Sobolev inequality and the decay of the entropy, and the Polyak-Łojasiewicz inequality
and the convergence of a gradient flow are instances. The inequality also follows from the decay of
`I` together with the convergence of `Φ (T t x)`.

## Main results

* `apply_flow_le_exp_mul_of_mul_le`: the inequality on the orbit gives the decay of `Φ`.
* `mul_le_of_apply_flow_le_exp_mul`: the decay of `Φ` near `t = 0` gives the inequality.
* `forall_mul_le_iff_forall_apply_flow_le_exp_mul`: the equivalence on an invariant set.
* `mul_sub_le_of_dissipation_flow_le_exp_mul`: the decay of `I` and `Φ (T t x) → L` give the
  inequality for `Φ - L`.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 2.18 and Theorem 3.20.
-/

open Filter Real Set
open scoped Topology

public section

variable {X : Type*} {T : ℝ → X → X} {s : Set X} {Φ I : X → ℝ} {a t : ℝ} {x : X}

/-- If `a * Φ ≤ I` on the orbit of `x` and `-I` is the derivative of `Φ` along the orbit, then
`Φ` decays along the orbit at the exponential rate `a`. -/
theorem apply_flow_le_exp_mul_of_mul_le (hT0 : T 0 x = x)
    (hderiv : ∀ u, 0 ≤ u → HasDerivWithinAt (fun v => Φ (T v x)) (-I (T u x)) (Ici 0) u)
    (h : ∀ u, 0 ≤ u → a * Φ (T u x) ≤ I (T u x)) (ht : 0 ≤ t) :
    Φ (T t x) ≤ exp (-(a * t)) * Φ x := by
  have hc : ContinuousOn (fun v => Φ (T v x)) (Icc 0 t) := fun u hu =>
    (hderiv u hu.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hdecay := gronwall_exponential_decay_Icc (E := fun v => Φ (T v x))
    (E' := fun u => -I (T u x)) (c := a) hc
    (fun u hu => (hderiv u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1))
    (fun u hu => by linarith only [h u hu.1.le]) (right_mem_Icc.2 ht)
  rwa [hT0, sub_zero, neg_mul, mul_comm] at hdecay

/-- If `Φ` decays along the orbit of `x` at the exponential rate `a` for small times, then
`a * Φ x ≤ I x`, where `-I x` is the derivative of `Φ` along the orbit at time `0`. -/
theorem mul_le_of_apply_flow_le_exp_mul (hT0 : T 0 x = x)
    (hderiv : HasDerivWithinAt (fun v => Φ (T v x)) (-I x) (Ici 0) 0)
    (h : ∀ᶠ u in 𝓝[>] 0, Φ (T u x) ≤ exp (-(a * u)) * Φ x) : a * Φ x ≤ I x := by
  have hg : HasDerivWithinAt (fun u => exp (-(a * u)) * Φ x - Φ (T u x)) (I x - a * Φ x)
      (Ioi 0) 0 := by
    have he : HasDerivAt (fun u => exp (-(a * u)) * Φ x) (-a * Φ x) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).neg.exp).mul_const (Φ x)
    exact (he.hasDerivWithinAt.sub (hderiv.mono Ioi_subset_Ici_self)).congr_deriv (by ring)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg
  refine sub_nonneg.1 (ge_of_tendsto hslope ?_)
  filter_upwards [h, self_mem_nhdsWithin] with u hu hu0
  rw [slope_def_field, mul_zero, neg_zero, exp_zero, one_mul, hT0, sub_self, sub_zero, sub_zero]
  exact div_nonneg (sub_nonneg.2 hu) (mem_Ioi.1 hu0).le

/-- **Functional inequality and exponential decay.** Let the maps `T t`, `t ≥ 0`, preserve `s`,
with `T 0 = id` on `s`, and let `-I` be the time derivative of `Φ` along the orbits. Then
`a * Φ ≤ I` on `s` if and only if `Φ` decays at the exponential rate `a` along the orbits. -/
theorem forall_mul_le_iff_forall_apply_flow_le_exp_mul (hmaps : ∀ u, 0 ≤ u → MapsTo (T u) s s)
    (hT0 : ∀ x ∈ s, T 0 x = x)
    (hderiv : ∀ x ∈ s, ∀ u, 0 ≤ u →
      HasDerivWithinAt (fun v => Φ (T v x)) (-I (T u x)) (Ici 0) u) :
    (∀ x ∈ s, a * Φ x ≤ I x) ↔ ∀ x ∈ s, ∀ t, 0 ≤ t → Φ (T t x) ≤ exp (-(a * t)) * Φ x := by
  refine ⟨fun h x hx t ht => apply_flow_le_exp_mul_of_mul_le (hT0 x hx) (hderiv x hx)
    (fun u hu => h _ (hmaps u hu hx)) ht, fun h x hx => ?_⟩
  have h0 := hderiv x hx 0 le_rfl
  rw [hT0 x hx] at h0
  refine mul_le_of_apply_flow_le_exp_mul (hT0 x hx) h0 ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using h x hx u (mem_Ioi.1 hu).le

/-- Let `-I` be the derivative of `Φ` along the orbit of `x`. If `I` decays along the orbit at the
exponential rate `a > 0` and `Φ (T t x) → L`, then `a * (Φ x - L) ≤ I x`. -/
theorem mul_sub_le_of_dissipation_flow_le_exp_mul {L : ℝ} (hT0 : T 0 x = x)
    (hderiv : ∀ u, 0 ≤ u → HasDerivWithinAt (fun v => Φ (T v x)) (-I (T u x)) (Ici 0) u)
    (ha : 0 < a) (h : ∀ u, 0 ≤ u → I (T u x) ≤ exp (-(a * u)) * I x)
    (hlim : Tendsto (fun u => Φ (T u x)) atTop (𝓝 L)) : a * (Φ x - L) ≤ I x := by
  set g := fun u => a * (Φ (T u x) - L) - exp (-(a * u)) * I x with hg
  have hg' (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt g
      (a * (exp (-(a * u)) * I x - I (T u x))) (Ici 0) u := by
    have he : HasDerivAt (fun u => exp (-(a * u)) * I x) (exp (-(a * u)) * -a * I x) u := by
      simpa using (((hasDerivAt_id u).const_mul a).neg.exp).mul_const (I x)
    exact ((((hderiv u hu).sub_const L).const_mul a).sub he.hasDerivWithinAt).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu => (hg' u hu).continuousWithinAt)
      (fun u hu => (hg' u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    exact mul_nonneg ha.le (sub_nonneg.2 (h u (interior_subset hu)))
  have htend : Tendsto g atTop (𝓝 0) := by
    have he : Tendsto (fun u => exp (-(a * u))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    simpa using ((hlim.sub_const L).const_mul a).sub (he.mul_const (I x))
  have h0 : g 0 ≤ 0 := ge_of_tendsto htend <| by
    filter_upwards [eventually_ge_atTop 0] with u hu using hmono self_mem_Ici hu hu
  simpa only [hg, hT0, mul_zero, neg_zero, exp_zero, one_mul, sub_nonpos] using h0

end
