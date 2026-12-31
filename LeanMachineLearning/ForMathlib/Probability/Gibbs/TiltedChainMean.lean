/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChain
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale

/-!
# Conditional means of a function of the last position of a tilted chain

Let `X j` be the positions of a tilted chain with `n` steps. The conditional mean of `f (X n)` given
the first `j` steps is a function of the position `X j`. We define this function by the recursion
over the steps, and we prove that it is linear and monotone in `f`.

In the Parisi formula `f x` is the mean of a function of the spins for the Gibbs measure in the
field `x`, and the conditional mean is the one for the Gibbs measure at level `j`.

## Main definitions

* `ProbabilityTheory.tiltedChainMean`: the conditional mean of `f (X n)` as a function of `X j`.

## Main results

* `ProbabilityTheory.eq_tiltedChainMean`: it is the only solution of the recursion.
* `ProbabilityTheory.integral_mul_comp_tiltedChainPosition_eq_tiltedChainMean`: it is the
  conditional mean. For a bounded function `G` of the first `j` steps, the mean of `G * f (X n)` is
  the mean of `G * tiltedChainMean f j (X j)`.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {E : Type*} [AddCommMonoid E]

/-- **The conditional mean of `f (X n)` given the first `j` steps** of a tilted chain with the steps
`A i`, the laws `ν i`, the weights `ζ i` and the functions `V i`, as a function of the position
`X j`. It is `f` for `j = n`, and the mean over the tilted step `j` of the function for `j + 1`
otherwise. -/
noncomputable def tiltedChainMean (A : ∀ i, T i → E) (ν : ∀ i, Measure (T i)) (ζ : ℕ → ℝ)
    (V : ℕ → E → ℝ) (f : E → ℝ) (j : ℕ) (x : E) : ℝ :=
  if h : j < n then ∫ z, tiltedChainMean A ν ζ V f (j + 1) (x + A ⟨j, h⟩ z)
    ∂(ν ⟨j, h⟩).tilted fun z => ζ j * V (j + 1) (x + A ⟨j, h⟩ z)
  else f x
termination_by n - j

variable {A : ∀ i, T i → E} {ν : ∀ i, Measure (T i)} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {f : E → ℝ}

@[simp]
theorem tiltedChainMean_self : tiltedChainMean A ν ζ V f n = f := by
  ext x
  rw [tiltedChainMean]
  simp

theorem tiltedChainMean_apply (i : Fin n) (x : E) : tiltedChainMean A ν ζ V f i x =
    ∫ z, tiltedChainMean A ν ζ V f (i + 1) (x + A i z)
      ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z) := by
  rw [tiltedChainMean]
  simp

/-- **The recursion determines the conditional means.** -/
theorem eq_tiltedChainMean {g : ℕ → E → ℝ} (hn : g n = f) (hg : ∀ (i : Fin n) x, g i x =
    ∫ z, g (i + 1) (x + A i z) ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) {j : ℕ}
    (hj : j ≤ n) : g j = tiltedChainMean A ν ζ V f j := by
  induction hj using Nat.decreasingInduction with
  | self => rw [hn, tiltedChainMean_self]
  | of_succ j hj ih =>
    ext x
    rw [hg ⟨j, hj⟩, tiltedChainMean_apply ⟨j, hj⟩]
    simp only [ih]

variable [MeasurableSpace E] [MeasurableAdd₂ E]

section Bounded

variable (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j)) (hf : Measurable f)

include hA hVm hf in
theorem measurable_tiltedChainMean {j : ℕ} (hj : j ≤ n) :
    Measurable (tiltedChainMean A ν ζ V f j) := by
  induction hj using Nat.decreasingInduction with
  | self => rwa [tiltedChainMean_self]
  | of_succ j hj ih =>
    have hp : Measurable fun p : E × T ⟨j, hj⟩ => p.1 + A ⟨j, hj⟩ p.2 :=
      measurable_fst.add ((hA _).comp measurable_snd)
    rw [show tiltedChainMean A ν ζ V f j = _ from funext (tiltedChainMean_apply ⟨j, hj⟩)]
    exact (stronglyMeasurable_integral_tilted_dep (((hVm _ hj).comp hp).const_mul _)
      (ih.comp hp).stronglyMeasurable).measurable

variable (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  {C : ℝ} (hC : ∀ x, |f x| ≤ C)

include hi hC in
omit [MeasurableSpace E] [MeasurableAdd₂ E] in
theorem abs_tiltedChainMean_le [∀ i, NeZero (ν i)] {j : ℕ} (hj : j ≤ n) (x : E) :
    |tiltedChainMean A ν ζ V f j x| ≤ C := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simpa using hC x
  | of_succ j hj ih =>
    rw [tiltedChainMean_apply ⟨j, hj⟩]
    exact norm_integral_tilted_le_of_ae_norm_le (hi ⟨j, hj⟩ x) (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).trans_le (ih _))

include hA hVm hf hi hC in
private theorem integrable_tiltedChainMean_step [∀ i, NeZero (ν i)] (i : Fin n) (x : E) :
    Integrable (fun z => tiltedChainMean A ν ζ V f (i + 1) (x + A i z))
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) := by
  have := isProbabilityMeasure_tilted (hi i x)
  exact .of_bound ((measurable_tiltedChainMean hA hVm hf i.isLt).comp
    (measurable_const.add (hA i))).aestronglyMeasurable C
    (ae_of_all _ fun z => abs_tiltedChainMean_le hi hC i.isLt _)

end Bounded

variable [∀ i, NeZero (ν i)] (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))

include hA hVm hi

/-- The conditional mean of a finite linear combination. -/
theorem tiltedChainMean_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) {f : κ → E → ℝ}
    (hf : ∀ k ∈ s, Measurable (f k)) (hC : ∀ k ∈ s, ∃ C, ∀ x, |f k x| ≤ C) {j : ℕ} (hj : j ≤ n)
    (x : E) : tiltedChainMean A ν ζ V (fun x => ∑ k ∈ s, c k * f k x) j x =
      ∑ k ∈ s, c k * tiltedChainMean A ν ζ V (f k) j x := by
  refine (congrFun (eq_tiltedChainMean (g := fun j x =>
    ∑ k ∈ s, c k * tiltedChainMean A ν ζ V (f k) j x) (by simp) (fun i x => ?_) hj) x).symm
  rw [integral_finsetSum _ fun k hk => ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, ← tiltedChainMean_apply]
  · obtain ⟨C, hC⟩ := hC k hk
    exact (integrable_tiltedChainMean_step hA hVm (hf k hk) hi hC i x).const_mul _

/-- The conditional mean is monotone. -/
theorem tiltedChainMean_mono {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (hfg : ∀ x, f x ≤ g x) {j : ℕ} (hj : j ≤ n)
    (x : E) : tiltedChainMean A ν ζ V f j x ≤ tiltedChainMean A ν ζ V g j x := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simpa using hfg x
  | of_succ j hj ih =>
    rw [tiltedChainMean_apply ⟨j, hj⟩, tiltedChainMean_apply ⟨j, hj⟩]
    exact integral_mono (integrable_tiltedChainMean_step hA hVm hf hi hC ⟨j, hj⟩ x)
      (integrable_tiltedChainMean_step hA hVm hg hi hD ⟨j, hj⟩ x) fun z => ih _

omit [∀ i, NeZero (ν i)] in
/-- **The conditional mean.** For a bounded function `G` of the first `j` steps, the mean of
`G * f (X n)` is the mean of `G` times the function `tiltedChainMean f j` of the position `X j`. -/
theorem integral_mul_comp_tiltedChainPosition_eq_tiltedChainMean [∀ i, IsProbabilityMeasure (ν i)]
    (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {j : ℕ} (hj : j ≤ n) {G : (∀ i, T i) → ℝ}
    (hG : Measurable G) {B : ℝ} (hGB : ∀ y, |G y| ≤ B) (hGj : DependsOn G {k | k.val < j}) :
    ∫ y, G y * f (tiltedChainPosition A n y)
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, G y * tiltedChainMean A ν ζ V f j (tiltedChainPosition A j y)
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  simpa using integral_mul_levelAverage_eq hA hVm hi hV
    (f := tiltedChainMean A ν ζ V f) (fun j hj => measurable_tiltedChainMean hA hVm hf hj)
    (fun j hj => abs_tiltedChainMean_le hi hC hj) (fun i => tiltedChainMean_apply i) hj le_rfl hG
    hGB hGj

end ProbabilityTheory
