/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafLabel
public import Mathlib.Probability.Independence.Process.Basic
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi

/-!
# The law of the points of a Ruelle probability cascade

Let every vertex `v = ⟨p, γ⟩` of the infinite tree, `γ : Fin p → ℕ`, carry an independent Poisson
process with intensity `ζ p x ^ (-1 - ζ p) dx`, and let `u v 0 > u v 1 > …` be its points. This is
the family of random variables (2.44) of Panchenko's book. Its law is the product measure
`cascadeLaw(ζ)`. The weights of the cascade of depth `r` are the products
`w α = ∏ i, leafLabel (u ω) α i` of the points on the paths to the leaves `α : Fin r → ℕ`. They use
only the parameters `ζ p` with `p < r`. Therefore the theorems on the cascade of depth `r` have
hypotheses on these parameters only, and the same family `u` gives the cascades of all depths.

Labels `η v n` of the children of the vertices, independent and with a law `τ p` that depends on the
level of `v`, have the law `labelLaw(τ)`. A cascade with independent labels is a pair `(u, η)` with
the law `cascadeLaw(ζ).prod labelLaw(τ)`.

## Main results

* `SpinGlasses.measurePreserving_root_subtrees`: independent data at the vertices, with a law that
  depends on the level only, consist of the data at the root and of independent families of data for
  the trees below the children of the root, which have the same structure.
* `SpinGlasses.hasLaw_cascade_root_subtrees`: the same for a cascade with labels.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

/-- The law of the points of a Ruelle probability cascade with the parameters `ζ 0, ζ 1, …`: the
points at the vertices of level `p` are the ranked points of independent Poisson processes with
intensity `ζ p x ^ (-1 - ζ p) dx`. -/
scoped notation "cascadeLaw(" ζ ")" =>
  Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ => rankedZetaPoissonLaw (ζ (Sigma.fst v))

/-- The law of independent labels of the children of all vertices, where the labels of the children
of the vertices of level `p` have the law `τ p`. -/
scoped notation "labelLaw(" τ ")" =>
  Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => τ (Sigma.fst v)

section Data

variable {V 𝒟 : Type*} [MeasurableSpace 𝒟]

/-- The vertices below different children of the root are different. -/
theorem injective_subtreeVertex :
    Function.Injective fun x : V × (Σ p : ℕ, Fin p → V) =>
      (⟨x.2.1 + 1, Fin.cons x.1 x.2.2⟩ : Σ p : ℕ, Fin p → V) := by
  rintro ⟨n, ⟨p, γ⟩⟩ ⟨m, ⟨q, δ⟩⟩ h
  obtain rfl : p = q := Nat.succ.inj (congrArg Sigma.fst h)
  obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 (eq_of_heq (Sigma.mk.inj h).2)
  rfl

/-- **The root and the trees below its children.** Let the vertices of the tree carry independent
data, with the law `𝔡 p` at level `p`. Then the data at the root have the law `𝔡 0`, the families of
the data below the children of the root are i.i.d. and independent of the data at the root, and each
of them consists of independent data with the law `𝔡 (p + 1)` at level `p`. -/
theorem measurePreserving_root_subtrees (𝔡 : ℕ → Measure 𝒟) [∀ p, IsProbabilityMeasure (𝔡 p)] :
    MeasurePreserving (fun (s : (Σ p : ℕ, Fin p → V) → 𝒟) =>
        (s ⟨0, Fin.elim0⟩, fun (n : V) (v : Σ p : ℕ, Fin p → V) => s ⟨v.1 + 1, Fin.cons n v.2⟩))
      (Measure.infinitePi fun v => 𝔡 v.1)
      ((𝔡 0).prod (Measure.infinitePi fun _ : V =>
        Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1))) := by
  have hm : Measurable fun (s : (Σ p : ℕ, Fin p → V) → 𝒟) (n : V) (v : Σ p : ℕ, Fin p → V) =>
      s ⟨v.1 + 1, Fin.cons n v.2⟩ := by fun_prop
  have hi : iIndepFun (fun v (s : (Σ p : ℕ, Fin p → V) → 𝒟) => s v)
      (Measure.infinitePi fun v => 𝔡 v.1) := iIndepFun_infinitePi (X := fun _ d => d) fun _ =>
    measurable_id
  have hl := fun v : Σ p : ℕ, Fin p → V =>
    (measurePreserving_eval_infinitePi (fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1) v).hasLaw
  have hcurry : iIndepFun (fun (n : V) (s : (Σ p : ℕ, Fin p → V) → 𝒟) (v : Σ p : ℕ, Fin p → V) =>
      s ⟨v.1 + 1, Fin.cons n v.2⟩) (Measure.infinitePi fun v => 𝔡 v.1) :=
    iIndepFun.curry' (X := fun (n : V) (v : Σ p : ℕ, Fin p → V)
      (s : (Σ p : ℕ, Fin p → V) → 𝒟) => s ⟨v.1 + 1, Fin.cons n v.2⟩)
      (fun _ _ => measurable_pi_apply _) (hi.precomp injective_subtreeVertex)
  have hsub := hcurry.hasLaw_infinitePi (fun n => (hi.precomp
    (injective_subtreeVertex.comp (Prod.mk_right_injective n))).hasLaw_infinitePi (fun _ => hl _)
      (hm.eval (a := n)).aemeasurable) hm.aemeasurable
  have hind : IndepFun (fun s : (Σ p : ℕ, Fin p → V) → 𝒟 => s ⟨0, Fin.elim0⟩)
      (fun s (n : V) (v : Σ p : ℕ, Fin p → V) => s ⟨v.1 + 1, Fin.cons n v.2⟩)
      (Measure.infinitePi fun v => 𝔡 v.1) := by
    have h := hi.indepFun_set_of_disjoint (fun _ => measurable_pi_apply _)
      {v | v.1 = 0} {v | v.1 ≠ 0} disjoint_compl_right
    have h0 : Measurable fun x : {v : Σ p : ℕ, Fin p → V | v.1 = 0} → 𝒟 =>
      x ⟨⟨0, Fin.elim0⟩, rfl⟩ := measurable_pi_apply _
    have h1 : Measurable fun (y : {v : Σ p : ℕ, Fin p → V | v.1 ≠ 0} → 𝒟) (n : V)
        (v : Σ p : ℕ, Fin p → V) => y ⟨⟨v.1 + 1, Fin.cons n v.2⟩, Nat.succ_ne_zero _⟩ :=
      measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun v => measurable_pi_apply _
    exact h.comp h0 h1
  exact ((indepFun_iff_hasLaw_prodMk_prod (hl ⟨0, Fin.elim0⟩) hsub).1 hind).measurePreserving
    ((measurable_pi_apply _).prodMk hm)

/-- The joint law of a function of the data at the root, and of the same function of the data below
every child of the root. -/
theorem hasLaw_root_subtrees_map (𝔡 : ℕ → Measure 𝒟) [∀ p, IsProbabilityMeasure (𝔡 p)]
    {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] {G : 𝒟 → E} (hG : Measurable G)
    {F : ((Σ p : ℕ, Fin p → V) → 𝒟) → W} (hF : Measurable F) :
    HasLaw (fun s : (Σ p : ℕ, Fin p → V) → 𝒟 => (G (s ⟨0, Fin.elim0⟩),
        fun n : V => F fun v : Σ p : ℕ, Fin p → V => s ⟨v.1 + 1, Fin.cons n v.2⟩))
      (((𝔡 0).map G).prod (Measure.infinitePi fun _ : V =>
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)).map F))
      (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1) := by
  have hF' : Measurable fun (s : V → (Σ p : ℕ, Fin p → V) → 𝒟) n => F (s n) := by fun_prop
  refine HasLaw.comp (Y := Prod.map G fun (s : V → (Σ p : ℕ, Fin p → V) → 𝒟) n => F (s n))
    ⟨(hG.prodMap hF').aemeasurable, ?_⟩ (measurePreserving_root_subtrees 𝔡).hasLaw
  rw [← Measure.map_prod_map _ _ hG hF', Measure.infinitePi_map_pi _ fun _ => hF]

end Data

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {ζ : ℕ → ℝ}
  {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- The points at a vertex of level `p` are the ranked points of a Poisson process with intensity
`ζ p x ^ (-1 - ζ p) dx`. -/
theorem hasLaw_cascade_vertex (hu : HasLaw u cascadeLaw(ζ) P) (v : Σ p : ℕ, Fin p → ℕ) :
    HasLaw (fun ω => u ω v) (rankedZetaPoissonLaw (ζ v.1)) P :=
  (hasLaw_eval_infinitePi (fun v : Σ p : ℕ, Fin p → ℕ => rankedZetaPoissonLaw (ζ v.1)) v).comp hu

/-- The labels on the path to a leaf are independent, and the label at level `i` has the law
`τ i`. -/
theorem hasLaw_leafLabel {r : ℕ} (hη : HasLaw η labelLaw(τ) P) (α : Fin r → ℕ) :
    HasLaw (fun ω => leafLabel (η ω) α) (Measure.pi fun i : Fin r => τ i) P := by
  have hinj : Function.Injective fun i : Fin r =>
      (⟨i, Fin.take i i.isLt.le α⟩ : Σ p : ℕ, Fin p → ℕ) := fun i j h =>
    Fin.ext (congrArg Sigma.fst h)
  have hi : iIndepFun (fun v (s : (Σ p : ℕ, Fin p → ℕ) → ℕ → T) => s v) labelLaw(τ) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hi' := (hi.precomp hinj).comp (fun i (x : ℕ → T) => x (α i)) fun _ => measurable_pi_apply _
  exact (iIndepFun.hasLaw_pi (fun i : Fin r =>
    (hasLaw_eval_infinitePi (fun _ : ℕ => τ i) (α i)).comp (hasLaw_eval_infinitePi
      (fun v : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun _ : ℕ => τ v.1)
      ⟨i, Fin.take i i.isLt.le α⟩)) hi').comp hη

/-- The points and the labels of every vertex, together, are independent data at the vertices. -/
theorem hasLaw_cascade_zip (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    HasLaw (fun ω v => (u ω v, η ω v)) (Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ =>
      (rankedZetaPoissonLaw (ζ v.1)).prod (Measure.infinitePi fun _ : ℕ => τ v.1)) P :=
  HasLaw.comp (Y := fun (p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
    ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) v => (p.1 v, p.2 v))
    ⟨by fun_prop, Measure.infinitePi_prod_map_zip _ _⟩ h

/-- **A cascade with labels: the root and the trees below its children.** The points at the root
have the law `rankedZetaPoissonLaw (ζ 0)`. They are independent of the labels of the children of the
root and of the cascades with labels below these children, which form an i.i.d. family. -/
theorem hasLaw_cascade_root_subtrees
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    HasLaw (fun ω => (u ω ⟨0, Fin.elim0⟩, fun n => (η ω ⟨0, Fin.elim0⟩ n,
        (fun v : Σ p : ℕ, Fin p → ℕ => u ω ⟨v.1 + 1, Fin.cons n v.2⟩,
          fun v : Σ p : ℕ, Fin p → ℕ => η ω ⟨v.1 + 1, Fin.cons n v.2⟩))))
      ((rankedZetaPoissonLaw (ζ 0)).prod (Measure.infinitePi fun _ : ℕ => (τ 0).prod
        (cascadeLaw(fun p => ζ (p + 1)).prod labelLaw(fun p => τ (p + 1))))) P := by
  have h1 := (measurePreserving_root_subtrees fun p =>
    (rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ p)).hasLaw.comp
      (hasLaw_cascade_zip h)
  -- the points and the labels of a tree are again a pair of families
  have hun : Measurable fun s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → T) =>
    (fun v => (s v).1, fun v => (s v).2) := by fun_prop
  have h2 : (Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ =>
      (rankedZetaPoissonLaw (ζ (v.1 + 1))).prod (Measure.infinitePi fun _ : ℕ => τ (v.1 + 1))).map
        (fun s => (fun v => (s v).1, fun v => (s v).2)) =
      cascadeLaw(fun p => ζ (p + 1)).prod labelLaw(fun p => τ (p + 1)) := by
    rw [← Measure.infinitePi_prod_map_zip, Measure.map_map hun (by fun_prop)]
    exact Measure.map_id
  have h3 := Measure.infinitePi_map_pi (fun _ : ℕ => Measure.infinitePi
    fun v : Σ p : ℕ, Fin p → ℕ => (rankedZetaPoissonLaw (ζ (v.1 + 1))).prod
      (Measure.infinitePi fun _ : ℕ => τ (v.1 + 1))) fun _ => hun
  simp only [h2] at h3
  refine HasLaw.comp (Y := fun p : ((ℕ → ℝ≥0∞) × (ℕ → T)) ×
      (ℕ → (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → T)) => (p.1.1, fun n => (p.1.2 n,
        ((fun v => (p.2 n v).1 : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞),
          (fun v => (p.2 n v).2 : (Σ p : ℕ, Fin p → ℕ) → ℕ → T)))))
    ⟨by fun_prop, ?_⟩ h1
  have h4 := Measure.map_prod_map ((rankedZetaPoissonLaw (ζ 0)).prod
    (Measure.infinitePi fun _ : ℕ => τ 0)) (Measure.infinitePi fun _ : ℕ => Measure.infinitePi
    fun v : Σ p : ℕ, Fin p → ℕ => (rankedZetaPoissonLaw (ζ (v.1 + 1))).prod
      (Measure.infinitePi fun _ : ℕ => τ (v.1 + 1))) measurable_id
      (g := fun x (n : ℕ) => ((fun v => (x n v).1 : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞),
        (fun v => (x n v).2 : (Σ p : ℕ, Fin p → ℕ) → ℕ → T))) (by fun_prop)
  rw [Measure.map_id] at h4
  rw [← Measure.prod_infinitePi_map_assoc_zip, ← h3, h4, Measure.map_map (by fun_prop)
    (by fun_prop)]
  rfl

end SpinGlasses
