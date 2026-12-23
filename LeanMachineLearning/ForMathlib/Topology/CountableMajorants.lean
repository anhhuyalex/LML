/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countably many majorants of the bounded continuous functions

The space of the bounded continuous functions on a noncompact space is not separable for the uniform
norm. But on a proper metric space there is a countable set `S` of bounded continuous functions such
that every bounded continuous `g` is the pointwise limit of a uniformly bounded sequence in `S` of
functions `v n ≥ g`. So the convergence of monotone functionals has to be checked only on the
countable set `S` and its negatives, if the limit is continuous for bounded pointwise convergence.
This turns almost sure convergence for each function into convergence for all functions on one
event.

## Main results

* `BoundedContinuousFunction.exists_countable_forall_exists_tendsto_of_le`: the countable set.
* `BoundedContinuousFunction.exists_countable_forall_tendsto_of_monotone`: convergence of monotone
  functionals on a countable set implies convergence for all bounded continuous functions.
-/

public section

open Filter Set Topology

namespace BoundedContinuousFunction

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- A continuous function is approximated uniformly on a compact set by the elements of a dense set
of continuous functions. -/
theorem _root_.Dense.exists_forall_dist_lt_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {D : Set C(X, Y)} (hD : Dense D) (g : C(X, Y)) {K : Set X}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ d ∈ D, ∀ x ∈ K, dist (d x) (g x) < δ := by
  have h := Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 g)) K hK) δ hδ
  obtain ⟨d, hdD, hd⟩ := ((mem_closure_iff_frequently.1 (hD g)).and_eventually h).exists
  exact ⟨d, hdD, fun x hx => by simpa [dist_comm] using hd x hx⟩

/-- **Countably many majorants:** there is a countable set `S` of bounded continuous functions such
that every bounded continuous `g` is the pointwise limit of a uniformly bounded sequence of
functions `v n ≥ g` in `S`. -/
theorem exists_countable_forall_exists_tendsto_of_le :
    ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ ∀ g : X →ᵇ ℝ, ∃ v : ℕ → X →ᵇ ℝ, ∃ C : ℝ, (∀ n, v n ∈ S) ∧
      (∀ n x, g x ≤ v n x) ∧ (∀ n x, |v n x| ≤ C) ∧
        ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (g x)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · exact ⟨{0}, countable_singleton 0, fun g => ⟨fun _ => 0, 0, fun _ => rfl,
      fun _ x => isEmptyElim x, fun _ x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  -- outside the ball of radius `n + 1` the function `V d n k` has its largest value `k`
  let V (d : C(X, ℝ)) (n k : ℕ) (x : X) : ℝ :=
    max (-k) (min k (max (-(k : ℝ)) (d x) + (n + 1 : ℝ)⁻¹ + 2 * k * max 0 (dist x a - n)))
  have hVk (d : C(X, ℝ)) (n k : ℕ) (x : X) : |V d n k x| ≤ k := abs_le.2
    ⟨le_max_left _ _, max_le (neg_le_self k.cast_nonneg) (min_le_left _ _)⟩
  let W (d : C(X, ℝ)) (n k : ℕ) : X →ᵇ ℝ :=
    .ofNormedAddCommGroup (V d n k) (by fun_prop) k (hVk d n k)
  refine ⟨(fun p : C(X, ℝ) × ℕ × ℕ => W p.1 p.2.1 p.2.2) '' (D ×ˢ univ),
    (hDc.prod (to_countable _)).image _, fun g => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ‖g‖
  have hg (x : X) := abs_le.1 ((g.norm_coe_le_norm x).trans hk)
  -- approximate `g` uniformly on the closed balls
  have hd (n : ℕ) : ∃ d ∈ D, ∀ x ∈ Metric.closedBall a (n + 1), |d x - g x| < (n + 1 : ℝ)⁻¹ :=
    hD.exists_forall_dist_lt_of_isCompact g.toContinuousMap (isCompact_closedBall a (n + 1 : ℝ))
      (by positivity)
  choose d hdD hd using hd
  have hle (n : ℕ) (x : X) : g x ≤ V (d n) n k x := by
    refine le_max_of_le_right (le_min (hg x).2 ?_)
    rcases le_total (dist x a) (n + 1) with hx | hx
    · have h1 := (abs_lt.1 (hd n x hx)).1
      have h2 : (0 : ℝ) ≤ 2 * k * max 0 (dist x a - n) := by positivity
      linarith [le_max_right (-(k : ℝ)) (d n x)]
    · have h1 : (1 : ℝ) ≤ max 0 (dist x a - n) := le_max_of_le_right (by linarith)
      have h2 : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * k)
      linarith [le_max_left (-(k : ℝ)) (d n x), (hg x).2]
  refine ⟨fun n => W (d n) n k, k, fun n => ⟨(d n, n, k), ⟨hdD n, mem_univ _⟩, rfl⟩,
    hle, fun n => hVk (d n) n k, fun x => ?_⟩
  have hlim : Tendsto (fun n : ℕ => g x + 2 * (n + 1 : ℝ)⁻¹) atTop (𝓝 (g x)) := by
    simpa [one_div] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add (g x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun n => hle n x) ?_
  filter_upwards [eventually_ge_atTop ⌈dist x a⌉₊] with n hn
  have hx : dist x a ≤ n := Nat.ceil_le.1 hn
  have h1 := (abs_lt.1 (hd n x (hx.trans (by linarith)))).2
  have h2 : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
  have h3 : max (-(k : ℝ)) (d n x) ≤ g x + (n + 1 : ℝ)⁻¹ :=
    max_le (by linarith [(hg x).1]) (by linarith)
  refine max_le (by linarith [(hg x).1]) ((min_le_right _ _).trans ?_)
  rw [max_eq_left (sub_nonpos.2 hx), mul_zero]
  linarith

/-- **Monotone functionals converge for all bounded continuous functions if they converge for
countably many.** Let `S` be the countable set. If the functionals `F i` are monotone, the limit
functional `L` is continuous for bounded pointwise convergence of sequences, and `F i v` tends to
`L v` for every `v ∈ S`, then `F i g` tends to `L g` for every bounded continuous `g`. -/
theorem exists_countable_forall_tendsto_of_monotone {ι : Type*} (l : Filter ι) :
    ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ ∀ (F : ι → (X →ᵇ ℝ) → ℝ) (L : (X →ᵇ ℝ) → ℝ),
      (∀ i, Monotone (F i)) → (∀ (g : X →ᵇ ℝ) (v : ℕ → X →ᵇ ℝ) (C : ℝ), (∀ n x, |v n x| ≤ C) →
        (∀ x, Tendsto (fun n => v n x) atTop (𝓝 (g x))) →
          Tendsto (fun n => L (v n)) atTop (𝓝 (L g))) →
      (∀ v ∈ S, Tendsto (fun i => F i v) l (𝓝 (L v))) →
        ∀ g, Tendsto (fun i => F i g) l (𝓝 (L g)) := by
  obtain ⟨S, hS, h⟩ := exists_countable_forall_exists_tendsto_of_le (X := X)
  refine ⟨S ∪ Neg.neg '' S, hS.union (hS.image _), fun F L hF hL hlim g => ?_⟩
  obtain ⟨v, C, hvS, hv, hvC, hvg⟩ := h g
  obtain ⟨u, B, huS, hu, huB, hug⟩ := h (-g)
  have h1 := hL g v C hvC hvg
  have h2 := hL g (fun n => -u n) B (by simpa using huB) fun x => by simpa using (hug x).neg
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (h2.eventually_const_lt ha).exists
    filter_upwards [(hlim _ (.inr ⟨u n, huS n, rfl⟩)).eventually_const_lt hn] with i hi
    exact hi.trans_le (hF i fun x => neg_le.1 (hu n x))
  · obtain ⟨n, hn⟩ := (h1.eventually_lt_const ha).exists
    filter_upwards [(hlim _ (.inl (hvS n))).eventually_lt_const hn] with i hi
    exact (hF i fun x => hv n x).trans_lt hi

end BoundedContinuousFunction
