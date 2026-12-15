/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Sequences

/-!
# Convergence of a sequence through its subsequences

Mathlib's `tendsto_of_subseq_tendsto` quantifies over all sequences of indices that tend to
infinity. The version here needs only the strictly increasing ones, which is the form that a
compactness argument gives.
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
