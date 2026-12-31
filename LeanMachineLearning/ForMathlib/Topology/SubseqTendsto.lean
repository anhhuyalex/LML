/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Convergence of a sequence through its subsequences

Mathlib's `tendsto_of_subseq_tendsto` quantifies over all sequences of indices that tend to
infinity. The version here needs only the strictly increasing ones, which is the form that a
compactness argument gives.

The file also contains the diagonal step for finitely many properties of sequences
(`exists_strictMono_forall_of_finite`): if each of them holds along some subsequence of every
sequence, then one subsequence has all of them.
-/

public section

open Filter Topology

/-- If every strictly increasing subsequence of `f` has a further subsequence that converges to
`x`, then `f` converges to `x`. -/
theorem tendsto_of_forall_strictMono_exists_tendsto {X : Type*} [TopologicalSpace X] {f : ℕ → X}
    {x : X} (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => f (ψ (φ k))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) :=
  tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨χ, -, hχ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨φ, -, hφ⟩ := h _ hχ
    exact ⟨χ ∘ φ, hφ⟩

/-- In a sequentially compact space, a sequence converges to `a` if every convergent subsequence has
the limit `a`. -/
theorem tendsto_of_forall_strictMono_tendsto_eq {X : Type*} [TopologicalSpace X] [SeqCompactSpace X]
    {f : ℕ → X} {a : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b, Tendsto (f ∘ φ) atTop (𝓝 b) → b = a) :
    Tendsto f atTop (𝓝 a) :=
  tendsto_of_forall_strictMono_exists_tendsto fun ψ hψ => by
    obtain ⟨b, φ, hφ, hb⟩ := SeqCompactSpace.tendsto_subseq (f ∘ ψ)
    exact ⟨φ, hφ, h _ (hψ.comp hφ) b hb ▸ hb⟩

/-- **A common subsequence for finitely many properties.** If each of finitely many properties of
sequences is inherited by subsequences, and every sequence has a subsequence with this property,
then one sequence has all the properties. -/
theorem exists_strictMono_forall_of_finite {κ : Type*} [Finite κ] {P : κ → (ℕ → ℕ) → Prop}
    (hP : ∀ j (n k : ℕ → ℕ), StrictMono k → P j n → P j (n ∘ k))
    (h : ∀ j (n : ℕ → ℕ), StrictMono n → ∃ k : ℕ → ℕ, StrictMono k ∧ P j (n ∘ k)) :
    ∃ n, StrictMono n ∧ ∀ j, P j n := by
  cases nonempty_fintype κ
  suffices ∀ s : Finset κ, ∃ n, StrictMono n ∧ ∀ j ∈ s, P j n by
    simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | cons j s _ ih =>
    obtain ⟨n, hn, hs⟩ := ih
    obtain ⟨k, hk, hj⟩ := h j n hn
    refine ⟨n ∘ k, hn.comp hk, fun i hi => ?_⟩
    rcases Finset.mem_cons.1 hi with rfl | hi
    · exact hj
    · exact hP i n k hk (hs i hi)

/-- If `F n (r n)` tends to `x` along every sequence `r` in `s`, then `F n` tends to the constant
`x` uniformly on `s`. -/
theorem tendstoUniformlyOn_const_of_forall_seq {α X : Type*} [PseudoMetricSpace X]
    {F : ℕ → α → X} {x : X} {s : Set α} (h : ∀ r : ℕ → α, (∀ n, r n ∈ s) →
      Tendsto (fun n => F n (r n)) atTop (𝓝 x)) :
    TendstoUniformlyOn F (fun _ => x) atTop s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, ∃ a ∈ s, ¬dist x (F n a) < ε := by
    refine (not_eventually.1 hcon).mono fun n hn => ?_
    push Not at hn ⊢
    exact hn
  obtain ⟨_, a₀, ha₀, -⟩ := hfreq.exists
  have hchoice (n : ℕ) : ∃ a ∈ s, (∃ b ∈ s, ¬dist x (F n b) < ε) → ¬dist x (F n a) < ε := by
    by_cases hb : ∃ b ∈ s, ¬dist x (F n b) < ε
    · obtain ⟨b, hbs, hbd⟩ := hb
      exact ⟨b, hbs, fun _ => hbd⟩
    · exact ⟨a₀, ha₀, fun h => absurd h hb⟩
  choose r hrs hr using hchoice
  have hev := Metric.tendsto_nhds.1 (h r hrs) ε hε
  obtain ⟨n, hn, hn'⟩ := (hfreq.and_eventually hev).exists
  exact hr n hn (dist_comm x (F n (r n)) ▸ hn')
