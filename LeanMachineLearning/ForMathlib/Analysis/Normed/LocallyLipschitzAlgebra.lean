/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Sums, products and coordinates of locally Lipschitz functions

Mathlib has `LocallyLipschitz.add` and `LocallyLipschitz.prodMk`, and its `LocallyLipschitz.mul`
is about the multiplication of a normed commutative group. This file adds finite sums, products of
real functions and maps into a finite `ℓ^p` product.

## Main results

* `locallyLipschitz_finset_sum`: a finite sum of locally Lipschitz functions.
* `locallyLipschitz_mul_real`: a product of functions with values in a normed algebra over `ℝ`.
* `locallyLipschitz_euclidean_of_coord`: a map into `PiLp p E` whose coordinates are locally
  Lipschitz.
* `lipschitz_on_ball_of_locallyLipschitz`: a locally Lipschitz map on a proper space is Lipschitz on
  every ball.
-/

public section

open Metric
open scoped ENNReal NNReal

/-- A finite sum of locally Lipschitz functions is locally Lipschitz. -/
theorem locallyLipschitz_finset_sum {α ι β : Type*} [PseudoEMetricSpace α]
    [SeminormedAddCommGroup β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) : LocallyLipschitz fun x => ∑ i ∈ s, f i x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f LocallyLipschitz (fun _ _ h => h.add)
    (LocallyLipschitz.const (0 : β)) hf

/-- The product of two locally Lipschitz functions with values in a normed algebra over `ℝ` is
locally Lipschitz. -/
theorem locallyLipschitz_mul_real {α A : Type*} [PseudoEMetricSpace α] [NormedRing A]
    [NormedAlgebra ℝ A] {f g : α → A} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => f x * g x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := A)).locallyLipschitz.comp (hf.prodMk hg)

/-- The `ℓ²` norm is at most the sum of the norms of the coordinates. It is a case of Tau Ceti's
`PiLp.norm_le_sum_norm`. -/
theorem norm_euclidean_le_sum_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (v : EuclideanSpace 𝕜 ι) :
    ‖v‖ ≤ ∑ k, ‖v k‖ :=
  PiLp.norm_le_sum_norm v

/-- A map into a finite `ℓ^p` product is locally Lipschitz if every coordinate is. -/
theorem locallyLipschitz_euclidean_of_coord {α ι : Type*} [PseudoEMetricSpace α] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : ι → Type*} [∀ i, PseudoEMetricSpace (E i)] {g : α → PiLp p E}
    (h : ∀ i, LocallyLipschitz fun x => g x i) : LocallyLipschitz g := by
  have hpi : LocallyLipschitz fun x => WithLp.ofLp (g x) := fun x => by
    choose K t ht hK using fun i => h i x
    refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.2 ht, fun y hy z hz => ?_⟩
    refine edist_pi_le_iff.2 fun i =>
      (hK i (Set.mem_iInter.1 hy i) (Set.mem_iInter.1 hz i)).trans ?_
    gcongr
    exact Finset.le_sup (Finset.mem_univ i)
  exact (PiLp.lipschitzWith_toLp p E).locallyLipschitz.comp hpi

/-- A locally Lipschitz map on a proper normed space is Lipschitz on every closed ball centered at
`0`, in the form used by `exists_forward_flow` and `forwardFlow_unique`. -/
theorem lipschitz_on_ball_of_locallyLipschitz {E F : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] [SeminormedAddCommGroup F] {V : E → F} (hV : LocallyLipschitz V) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, ‖x‖ ≤ A → ‖y‖ ≤ A → ‖V x - V y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := (hV.locallyLipschitzOn (s := closedBall (0 : E) A)
    ).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 A)
  exact ⟨K, K.coe_nonneg, fun x y hx hy => by
    simpa only [dist_eq_norm] using hK.dist_le_mul x (by simpa using hx) y (by simpa using hy)⟩
