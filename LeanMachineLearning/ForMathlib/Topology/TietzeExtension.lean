/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.TietzeExtension

/-!
# Tietze extension of a function that is bounded and continuous on a closed set

Mathlib states the extension theorem for functions defined on the subtype of a closed set. The
version here is for a function on the whole space that is continuous only on the set.

## Main declarations

* `ContinuousOn.exists_boundedContinuousFunction_eqOn`.
* `exists_continuousMap_forall_eq_of_abs_sub_le`: a function that is uniformly approximated by
  continuous functions has a continuous extension.
-/

@[expose] public section

open Set Filter Topology
open scoped BoundedContinuousFunction

/-- A real function that is bounded and continuous on a closed set agrees on this set with a
bounded continuous function (Tietze). -/
theorem ContinuousOn.exists_boundedContinuousFunction_eqOn {X : Type*} [TopologicalSpace X]
    [NormalSpace X] {s : Set X} (hs : IsClosed s) {f : X → ℝ} (hf : ContinuousOn f s) {M : ℝ}
    (hM : ∀ x ∈ s, |f x| ≤ M) : ∃ g : X →ᵇ ℝ, EqOn g f s := by
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hf.domRestrict M
      fun x => hM x x.2) hs
  exact ⟨g, fun x hx => congrFun (congrArg DFunLike.coe hg) ⟨x, hx⟩⟩

/-- **A function that is uniformly approximated by continuous functions has a continuous
extension.** Let `F n` be continuous functions on a normal space and `ε n → 0`. There is one
continuous function `g` with the following property: if `|v - F n x| ≤ ε n` for all `n`, then
`g x = v`. So `g` extends every function, defined on any subset, that is within `ε n` of `F n` for
all `n`. The function `g` is the limit of `F n` on the closed set of the points where the sequence
satisfies the Cauchy condition with these errors, extended by the theorem of Tietze. -/
theorem exists_continuousMap_forall_eq_of_abs_sub_le {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (F : ℕ → C(X, ℝ)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ g : C(X, ℝ), ∀ x v, (∀ n, |v - F n x| ≤ ε n) → g x = v := by
  let s : Set X := {x | ∀ n m, |F n x - F m x| ≤ ε n + ε m}
  have hs : IsClosed s := by
    simp only [s, Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_le (by fun_prop) (by fun_prop)
  have hC : UniformCauchySeqOn (fun n x => F n x) atTop s := by
    refine Metric.uniformCauchySeqOn_iff.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually_lt_const (half_pos hδ))
    exact ⟨N, fun m hm n hn x hx => (hx m n).trans_lt (by linarith [hN m hm, hN n hn])⟩
  have hlim : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop fun n => F n x)) :=
    fun x hx => (hC.cauchySeq hx).tendsto_limUnder
  have hcont := (hC.tendstoUniformlyOn_of_tendsto hlim).continuousOn
    (.of_forall fun n => (F n).continuous.continuousOn)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs ⟨_, hcont.domRestrict⟩
  refine ⟨g, fun x v hv => ?_⟩
  have hx : x ∈ s := fun n m => by
    have := abs_sub_abs_le_abs_sub (F n x - v) (F m x - v)
    have h1 := hv n
    have h2 := hv m
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have h : Tendsto (fun n => F n x) atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact hv n) hε)
  exact (DFunLike.congr_fun hg ⟨x, hx⟩).trans (tendsto_nhds_unique (hlim x hx) h)
