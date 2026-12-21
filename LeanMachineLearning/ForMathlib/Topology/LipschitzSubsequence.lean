/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# A convergent subsequence of equi-Lipschitz functions

Every sequence of `K`-Lipschitz functions `ℝ → ℝ` whose values at `0` are bounded has a
subsequence that converges pointwise on a given interval `[-r, r]` (Arzelà-Ascoli).
-/

@[expose] public section

open Filter Topology Set
open scoped NNReal

/-- **Arzelà-Ascoli for equi-Lipschitz functions bounded at `0`:** if every `f n` is
`K`-Lipschitz and `|f n 0| ≤ C`, a subsequence converges at every point of `[-r, r]`. -/
theorem exists_subseq_tendsto_of_lipschitz {K : ℝ≥0} {C : ℝ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, LipschitzWith K (f n)) (h0 : ∀ n, |f n 0| ≤ C) (r : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ : ℝ → ℝ, ∀ x ∈ Icc (-r) r,
      Tendsto (fun n => f (φ n) x) atTop (𝓝 (ψ x)) := by
  have hLip : ∀ n (x y : ℝ), |f n x - f n y| ≤ K * |x - y| := by
    intro n x y
    simpa [Real.dist_eq] using (hf n).dist_le_mul x y
  let g : ℕ → C(Icc (-r) r, ℝ) := fun n =>
    ⟨fun x => f n x.val, (hf n).continuous.comp continuous_subtypeVal⟩
  let S : Set C(Icc (-r) r, ℝ) :=
    {F | (∀ x y : Icc (-r) r, |F x - F y| ≤ K * dist x y) ∧ ∀ x, |F x| ≤ C + K * r}
  let T : Set (Icc (-r) r → ℝ) :=
    {u | (∀ x y : Icc (-r) r, |u x - u y| ≤ K * dist x y) ∧ ∀ x, |u x| ≤ C + K * r}
  have hg : ∀ n, g n ∈ S := by
    intro n
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simpa [g, Real.dist_eq, Subtype.dist_eq] using hLip n x.val y.val
    · have h1 := hLip n x.val 0
      rw [sub_zero] at h1
      have hx : |x.val| ≤ r := abs_le.2 ⟨by linarith [x.property.1], x.property.2⟩
      have h2 : (K : ℝ) * |x.val| ≤ K * r := mul_le_mul_of_nonneg_left hx K.val_nonneg
      calc |g n x| = |(f n x.val - f n 0) + f n 0| := by simp [g]
        _ ≤ |f n x.val - f n 0| + |f n 0| := abs_add_le _ _
        _ ≤ C + K * r := by linarith [h0 n]
  have hTclosed : IsClosed T := by
    have h1 : IsClosed {u : Icc (-r) r → ℝ | ∀ x y : Icc (-r) r, |u x - u y| ≤ K * dist x y} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {u : Icc (-r) r → ℝ | ∀ x, |u x| ≤ C + K * r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hTcompact : IsCompact T := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Icc (-r) r => isCompact_Icc
      (a := -(C + K * r)) (b := C + K * r)) hTclosed fun u hu x _ => ?_
    exact abs_le.1 (hu.2 x)
  have himg : (ContinuousMap.toFun '' S) = T := by
    ext u
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact hF
    · intro hu
      have hl : LipschitzWith K u := LipschitzWith.of_dist_le_mul fun x y => by
        simpa [Real.dist_eq, Subtype.dist_eq] using hu.1 x y
      exact ⟨⟨u, hl.continuous⟩, hu, rfl⟩
  have hS1 : IsCompact (ContinuousMap.toFun '' S) := himg ▸ hTcompact
  have hS2 : Equicontinuous ((↑) : S → Icc (-r) r → ℝ) := by
    refine (LipschitzWith.uniformEquicontinuous (fun i : S => (i : C(Icc (-r) r, ℝ)).toFun) K
      fun i => LipschitzWith.of_dist_le_mul fun x y => ?_).equicontinuous
    simpa [Real.dist_eq, Subtype.dist_eq] using i.property.1 x y
  have hSc : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS2
  obtain ⟨a, -, φ, hφ, hlim⟩ := hSc.tendsto_subseq hg
  refine ⟨φ, hφ, fun x => if hx : x ∈ Icc (-r) r then a ⟨x, hx⟩ else 0, fun x hx => ?_⟩
  simp only [hx, dite_true]
  exact ((continuous_eval_const (⟨x, hx⟩ : Icc (-r) r)).tendsto a).comp hlim
