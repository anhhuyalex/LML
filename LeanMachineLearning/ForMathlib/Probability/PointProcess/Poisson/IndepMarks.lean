/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Transform
public import Mathlib.Probability.Kernel.Representation

/-!
# Independent marks of Poisson blocks

A block is a pair of a Poisson number of points and the sequence the points are read from. All
statements hold for a countable family of independent blocks.

## Main statements

* `ProbabilityTheory.iIndepFun_hasLaw_indepMarkedBlocks`: attaching independent marks to given
  blocks gives independent blocks of marked points. The law of the marks may depend on the block.
* `ProbabilityTheory.exists_kernelMarkedBlocks`: marks whose law depends on the position can be
  attached to given blocks as well, as functions of the position and an independent uniform
  variable.
* `ProbabilityTheory.indepFun_poissonBlocks_snd_marks`: conversely, if the points carry two marks
  with a product law, the second marks are independent of the counts and the first marks. So one
  can condition on the counts and the first marks, and treat the second marks as a fixed
  independent field.

All three follow from the formula for a product measure with attached marks,
`MeasureTheory.Measure.prod_infinitePi_map_attach_marks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace ProbabilityTheory

variable {ι Ω S T : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω}

/-- The joint law of all blocks with attached independent marks; the law `γₙ` of the marks may
depend on the block. -/
theorem hasLaw_indepMarkedBlocks (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)]
    (r : ι → ℝ≥0) (γ : ι → Measure T) [∀ n, IsProbabilityMeasure (γ n)]
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    HasLaw (fun (q : Ω × (ι → ℕ → T)) n => ((B n q.1).1, fun l => ((B n q.1).2 l, q.2 n l)))
      (Measure.infinitePi fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n).prod (γ n)))
      (P.prod (Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n)) := by
  have := hB.isProbabilityMeasure
  have h := hB.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable)
  have h1 := (indepFun_prod₀ (X := fun ω n => B n ω) (Y := fun w : ι → ℕ → T => w)
      (ν := Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n)
      h.aemeasurable aemeasurable_id).hasLaw_prod
    (h.comp measurePreserving_fst.hasLaw) measurePreserving_snd.hasLaw
  exact (⟨by fun_prop, Measure.prod_infinitePi_map_attach_marks (fun n => Po(r n))
    (fun n _ => ν n) (fun n _ => γ n)⟩ : HasLaw (fun p : (ι → ℕ × (ℕ → S)) × (ι → ℕ → T) =>
      fun k => ((p.1 k).1, fun l => ((p.1 k).2 l, p.2 k l))) _ _).comp h1

/-- **Marking a given family of blocks by independent marks.** Given independent Poisson blocks
`B n` on `(Ω, P)`, enlarge the space to `Ω × (ι → ℕ → T)` with the product of `P` and the laws
`γₙ^{⊗ℕ}`, and attach to the `l`-th point of block `n` the mark `q.2 n l`. The marked blocks `C n`
are independent and have the laws `Po(rₙ) ⊗ (νₙ ⊗ γₙ)^{⊗ℕ}`. This is the case of marking used in
the book's Theorem 2.6, where the marks are independent of the positions and of the process. -/
theorem iIndepFun_hasLaw_indepMarkedBlocks (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)]
    (r : ι → ℝ≥0) (γ : ι → Measure T) [∀ n, IsProbabilityMeasure (γ n)]
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {C : ι → Ω × (ι → ℕ → T) → ℕ × (ℕ → S × T)}
    (hC : ∀ n q, C n q = ((B n q.1).1, fun l => ((B n q.1).2 l, q.2 n l))) :
    iIndepFun C (P.prod (Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n)) ∧
      ∀ n, HasLaw (C n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n).prod (γ n)))
        (P.prod (Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n)) := by
  have := hB.isProbabilityMeasure
  obtain rfl : C = fun n q => ((B n q.1).1, fun l => ((B n q.1).2 l, q.2 n l)) :=
    funext fun n => funext (hC n)
  have h := hasLaw_indepMarkedBlocks ν r γ hB hlaw
  have hn := fun n => (hasLaw_eval_infinitePi (fun n => Po(r n).prod
    (Measure.infinitePi fun _ : ℕ => (ν n).prod (γ n))) n).comp h
  exact ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hn h.aemeasurable).2 h, hn⟩

/-- **Position-dependent marks on a given family of blocks (Panchenko, Theorem 2.3).** Let `K` be a
probability kernel from `S` to a standard Borel space `T`. There is a measurable function `g` such
that, if the uniform variables `q.2 n l` are independent of the blocks and of each other, the points
`X` of the blocks with the marks `g X (q.2 n l)` form independent blocks with the sample laws
`νₙ ⊗ₘ K`. So the marks are conditionally independent with the laws `K (X, ·)`. -/
theorem exists_kernelMarkedBlocks [StandardBorelSpace T] [Nonempty T] (ν : ι → Measure S)
    [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0) (K : Kernel S T) [IsMarkovKernel K]
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    ∃ g : S → I → T, Measurable (Function.uncurry g) ∧
      HasLaw (fun (q : Ω × (ι → ℕ → I)) n =>
          ((B n q.1).1, fun l => ((B n q.1).2 l, g ((B n q.1).2 l) (q.2 n l))))
        (Measure.infinitePi fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n ⊗ₘ K))
        (P.prod (Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ =>
          (volume : Measure I))) := by
  obtain ⟨g, hg, hgK⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  refine ⟨g, hg, ?_⟩
  have h := hasLaw_indepMarkedBlocks ν r (fun _ => (volume : Measure I)) hB hlaw
  have hf : Measurable fun p : S × I => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have hν : ∀ n, ((ν n).prod (volume : Measure I)).map (fun p => (p.1, g p.1 p.2)) = ν n ⊗ₘ K :=
    fun n => by
      ext A hA
      rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), Measure.compProd_apply hA]
      refine lintegral_congr fun s => ?_
      have hgs : Measurable (g s) := hg.comp measurable_prodMk_left
      rw [← hgK s, Measure.map_apply hgs (measurable_prodMk_left hA)]
      rfl
  have hm := Measure.infinitePi_map_pi
    (fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n).prod (volume : Measure I)))
    (f := fun _ (b : ℕ × (ℕ → S × I)) => (b.1, fun l => ((b.2 l).1, g (b.2 l).1 (b.2 l).2)))
    (fun _ => by fun_prop)
  have hb : ∀ n, (Po(r n).prod (Measure.infinitePi fun _ : ℕ =>
      (ν n).prod (volume : Measure I))).map
      (fun b => (b.1, fun l => ((b.2 l).1, g (b.2 l).1 (b.2 l).2))) =
        Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n ⊗ₘ K) := fun n => by
    rw [← hν n]
    exact (hasLaw_map_prod_infinitePi HasLaw.id hf).map_eq
  simp only [hb] at hm
  exact (⟨by fun_prop, hm⟩ : HasLaw _ _ _).comp h

/-- **Independent marks.** If Poisson blocks have product mark law `νₙ ⊗ γₙ`, the second marks
`g n l` are independent of the counts and first marks, and form an array of independent samples
from `γₙ`. This is the structure needed to condition on the counts and masses and treat the
Gaussian marks as a fixed independent field. -/
theorem indepFun_poissonBlocks_snd_marks (ν : ι → Measure S) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : ι → Measure T) [∀ n, IsProbabilityMeasure (γ n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → S × T)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n)
      (Po(r n).prod (Measure.infinitePi fun _ : ℕ => (ν n).prod (γ n))) P) :
    IndepFun (fun ω n => ((B n ω).1, fun l => ((B n ω).2 l).1))
      (fun ω n l => ((B n ω).2 l).2) P ∧
    HasLaw (fun ω n l => ((B n ω).2 l).2)
      (Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n) P ∧
    HasLaw (fun ω n => ((B n ω).1, fun l => ((B n ω).2 l).1))
      (Measure.infinitePi fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P := by
  have := hB.isProbabilityMeasure
  let u : (ι → ℕ × (ℕ → S × T)) → (ι → ℕ × (ℕ → S)) × (ι → ℕ → T) :=
    fun b => (fun n => ((b n).1, fun l => ((b n).2 l).1), fun n l => ((b n).2 l).2)
  have hu : Measurable u := by fun_prop
  have h : HasLaw (fun ω => u fun n => B n ω)
      ((Measure.infinitePi fun n => Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)).prod
        (Measure.infinitePi fun n => Measure.infinitePi fun _ : ℕ => γ n)) P := by
    refine (⟨hu.aemeasurable, ?_⟩ : HasLaw u _ _).comp
      (hB.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable))
    rw [← Measure.prod_infinitePi_map_attach_marks (fun n => Po(r n)) (fun n _ => ν n)
      (fun n _ => γ n), Measure.map_map hu (by fun_prop)]
    exact Measure.map_id
  have h1 := measurePreserving_fst.hasLaw.comp h
  have h2 := measurePreserving_snd.hasLaw.comp h
  exact ⟨(indepFun_iff_hasLaw_prodMk_prod h1 h2).2 h, h2, h1⟩

end ProbabilityTheory
