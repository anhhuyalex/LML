/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Neighborhoods

/-!
# A diagonal choice

Let `P 0, P 1, …` be properties of points `x` in sets `A n`. If, for every `K`, all large `n` have a
point in `A n` with the first `K` properties, then one sequence of points `x n` has, for every `k`,
the property `P k` for all large `n` (`Filter.exists_forall_eventually_atTop`).

In particular, an iterated limit, first `n → ∞` and then `e → l`, is attained along a diagonal
sequence `e n → l` (`Filter.Tendsto.exists_seq_tendsto_of_curry`). An iterated limit in a
topological space is a limit along the curried filter (`Filter.Tendsto.curry_nhds`).

A property that holds eventually along every choice of points holds eventually for all points
(`Filter.eventually_forall_of_forall_choice`).
-/

public section

open scoped Topology

namespace Filter

/-- **Diagonal choice.** If for every `K` and all large `n` there is a point `x ∈ A n` with the
properties `P k` for all `k < K`, then there are points `x n ∈ A n` such that, for every `k`, the
point `x n` has the property `P k` for all large `n`. -/
theorem exists_forall_eventually_atTop {A : ℕ → Type*} [∀ n, Nonempty (A n)]
    {P : ℕ → ∀ n, A n → Prop} (h : ∀ K, ∀ᶠ n in atTop, ∃ x, ∀ k < K, P k n x) :
    ∃ x : ∀ n, A n, ∀ k, ∀ᶠ n in atTop, P k n (x n) := by
  classical
  have h0 : ∀ n, ∃ x, ∀ k < Nat.findGreatest (fun K => ∃ x, ∀ k < K, P k n x) n, P k n x :=
    fun n => Nat.findGreatest_spec (P := fun K => ∃ x, ∀ k < K, P k n x) (Nat.zero_le n)
      ⟨Classical.arbitrary _, by simp⟩
  choose x hx using h0
  refine ⟨x, fun k => ?_⟩
  filter_upwards [h (k + 1), eventually_ge_atTop (k + 1)] with n h1 h2
  exact hx n k (Nat.le_findGreatest h2 h1)

/-- **Uniformity from choices.** If for every choice of points `x i ∈ A i` the point `x i` has the
property `P i` eventually, then eventually all points of `A i` have the property `P i`. -/
theorem eventually_forall_of_forall_choice {ι : Type*} {l : Filter ι} {A : ι → Type*}
    [∀ i, Nonempty (A i)] {P : ∀ i, A i → Prop} (h : ∀ x : ∀ i, A i, ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ x, P i x := by
  have hex (i : ι) : ∃ x : A i, P i x → ∀ y, P i y := by
    by_cases hi : ∀ y, P i y
    · exact ⟨Classical.arbitrary _, fun _ => hi⟩
    · obtain ⟨y, hy⟩ := not_forall.1 hi
      exact ⟨y, fun h => absurd h hy⟩
  choose x hx using hex
  exact (h x).mono hx

/-- The curried filter of two nontrivial filters is nontrivial. -/
instance NeBot.curry {E D : Type*} {l : Filter E} {m : Filter D} [l.NeBot] [m.NeBot] :
    (l.curry m).NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h1 : ∀ᶠ _ : E × D in l.curry m, False := by rw [hbot]; exact eventually_bot
  obtain ⟨_, h2⟩ := (eventually_curry_iff.1 h1).exists
  exact h2.exists.elim fun _ h => h

/-- **An iterated limit as a limit along the curried filter.** If `F e → 𝓝 (G e)` along `m` for
`l`-eventually all `e`, and `G → 𝓝 x` along `l`, then `F → 𝓝 x` along `l.curry m`. -/
theorem Tendsto.curry_nhds {E D X : Type*} [TopologicalSpace X] {l : Filter E} {m : Filter D}
    {F : E → D → X} {G : E → X} {x : X} (hF : ∀ᶠ e in l, Tendsto (F e) m (𝓝 (G e)))
    (hG : Tendsto G l (𝓝 x)) : Tendsto (fun p : E × D => F p.1 p.2) (l.curry m) (𝓝 x) := by
  refine (nhds_basis_opens x).tendsto_right_iff.2 fun U hU => eventually_curry_iff.2 ?_
  filter_upwards [hF, hG.eventually (hU.2.mem_nhds hU.1)] with e h1 h2
  exact h1.eventually (hU.2.mem_nhds h2)

/-- **A diagonal sequence for an iterated limit.** If `F e n → m` when first `n → ∞` and then
`e → l`, then there is a sequence `e n → l` with `F (e n) n → m`. -/
theorem Tendsto.exists_seq_tendsto_of_curry {E X : Type*} {l : Filter E} [l.NeBot]
    [l.IsCountablyGenerated] {m : Filter X} [m.IsCountablyGenerated] {F : E → ℕ → X}
    (h : Tendsto (fun p : E × ℕ => F p.1 p.2) (l.curry atTop) m) :
    ∃ e : ℕ → E, Tendsto e atTop l ∧ Tendsto (fun n => F (e n) n) atTop m := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  obtain ⟨W, hW⟩ := m.exists_antitone_basis
  have : Nonempty E := l.nonempty_of_neBot
  obtain ⟨e, he⟩ := exists_forall_eventually_atTop (A := fun _ => E)
    (P := fun k n e => e ∈ U k ∧ F e n ∈ W k) fun K => by
      have h1 : ∀ᶠ e in l, ∀ k ∈ Finset.range K, e ∈ U k :=
        (Finset.eventually_all _).2 fun k _ => hU.toHasBasis.mem_of_mem trivial
      have h2 : ∀ᶠ e in l, ∀ k ∈ Finset.range K, ∀ᶠ n in atTop, F e n ∈ W k :=
        (Finset.eventually_all _).2 fun k _ =>
          eventually_curry_iff.1 (h.eventually (hW.toHasBasis.mem_of_mem trivial))
      obtain ⟨e, h3, h4⟩ := (h1.and h2).exists
      filter_upwards [(Finset.eventually_all _).2 h4] with n hn
      exact ⟨e, fun k hk => ⟨h3 k (Finset.mem_range.2 hk), hn k (Finset.mem_range.2 hk)⟩⟩
  exact ⟨e, hU.toHasBasis.tendsto_right_iff.2 fun k _ => (he k).mono fun _ hn => hn.1,
    hW.toHasBasis.tendsto_right_iff.2 fun k _ => (he k).mono fun _ hn => hn.2⟩

end Filter
