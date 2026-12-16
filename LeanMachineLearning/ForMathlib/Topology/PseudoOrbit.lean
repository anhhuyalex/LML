/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Monoid

/-!
# Asymptotic pseudo-orbits

A sequence with `dist (s (n+1)) (f (s n)) → 0` is an asymptotic pseudo-orbit of `f`. If the
iterates of `f` converge to `p` uniformly on an invariant set `K`, on which `f` is uniformly
continuous, then every asymptotic pseudo-orbit in `K` converges to `p`. So an attracting fixed
point is stable under errors that vanish.
-/

@[expose] public section

open Filter Topology Metric

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {K : Set X} {p : X} {s : ℕ → X}

/-- Over a fixed number `N` of steps, a pseudo-orbit stays close to the true orbit. -/
theorem tendsto_dist_add_iterate_of_tendsto_dist_succ (hf : UniformContinuousOn f K)
    (hmaps : Set.MapsTo f K K) (hs : ∀ n, s n ∈ K)
    (herr : Tendsto (fun n => dist (s (n + 1)) (f (s n))) atTop (𝓝 0)) (N : ℕ) :
    Tendsto (fun n => dist (s (n + N)) (f^[N] (s n))) atTop (𝓝 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Tendsto (fun n => dist (s (n + N + 1)) (f (s (n + N)))) atTop (𝓝 0) :=
      herr.comp (tendsto_add_atTop_nat N)
    have h2 : Tendsto (fun n => dist (f (s (n + N))) (f (f^[N] (s n)))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hf ε hε
      filter_upwards [(Metric.tendsto_nhds.1 ih) δ hδ] with n hn
      rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hn ⊢
      exact h _ (hs _) _ (hmaps.iterate N (hs n)) hn
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using h1.add h2)
    rw [Function.iterate_succ_apply']
    exact dist_triangle _ _ _

/-- **Stability of a uniformly attracting point:** every asymptotic pseudo-orbit in `K` converges
to `p`. -/
theorem tendsto_of_tendsto_dist_succ (hf : UniformContinuousOn f K) (hmaps : Set.MapsTo f K K)
    (hunif : TendstoUniformlyOn (fun n => f^[n]) (fun _ => p) atTop K) (hs : ∀ n, s n ∈ K)
    (herr : Tendsto (fun n => dist (s (n + 1)) (f (s n))) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)).exists
  have h := (Metric.tendsto_nhds.1
    (tendsto_dist_add_iterate_of_tendsto_dist_succ hf hmaps hs herr N)) (ε / 2) (half_pos hε)
  have h' : ∀ᶠ n in atTop, dist (s (n + N)) p < ε := by
    filter_upwards [h] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hn
    have h2 := hN (s n) (hs n)
    rw [dist_comm] at h2
    linarith [dist_triangle (s (n + N)) (f^[N] (s n)) p]
  obtain ⟨M, hM⟩ := eventually_atTop.1 h'
  refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
  have := hM (n - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this
