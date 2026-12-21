/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# The transport cost of a cost that sees only a function of the points

If a cost `c' (f x) (g y)` on `α × β` only depends on the images of the points under measurable
maps `f` and `g`, the transport cost between `μ` and `ν` for this cost is at most the transport
cost between the images `μ.map f` and `ν.map g` for the cost `c'`: a coupling of the images lifts
to a coupling of the measures by gluing it with the graphs of `f` and `g` (conditional
independence given the images), and the cost is the same.

The proof does not disintegrate: it applies the triangle inequality `transportCost_le_add` twice,
with the cost that vanishes on the graph of the map and is infinite elsewhere.

## Main declarations

* `MeasureTheory.transportCost_comp_le`: the lifting statement.
* `MeasureTheory.transportCost_sum_edist_subtype_le`: for a set `s` of coordinates, the cost
  `∑_{i ∈ s} edist (x i) (y i)` on a product `ι → α` is bounded by the `ℓ¹` transport cost between
  the `s`-marginals (Talagrand's (6.68), (6.69): `D (N, k, γ)` is a cost between marginals of `k`
  coordinates).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α']
  [MeasurableSpace β']

/-- The cost that is `0` on the graph of `f` and `⊤` elsewhere is measurable when the diagonal of
the target is. -/
theorem measurable_indicator_ne_graph [MeasurableEq α'] {f : α → α'} (hf : Measurable f) :
    Measurable (Function.uncurry fun (x : α) (a : α') =>
      {a | f x ≠ a}.indicator (fun _ => (⊤ : ℝ≥0∞)) a) :=
  show Measurable fun p : α × α' =>
      ({q : α × α' | f q.1 ≠ q.2}).indicator (fun _ => (⊤ : ℝ≥0∞)) p from
    measurable_const.indicator (measurableSet_eq_fun (hf.comp measurable_fst)
      measurable_snd).compl

/-- A measure and its image under `f` are at transport cost zero for the cost that is `0` on the
graph of `f` and `⊤` elsewhere: the coupling is the image of the measure under `x ↦ (x, f x)`. -/
theorem transportCost_graph_eq_zero [MeasurableEq α'] {f : α → α'} (hf : Measurable f)
    (μ : Measure α) :
    transportCost (fun x a => {a | f x ≠ a}.indicator (fun _ => (⊤ : ℝ≥0∞)) a) μ (μ.map f) =
      0 := by
  refine le_antisymm ?_ zero_le
  refine (transportCost_le_lintegral (P := μ) (X := id) (Y := f)
    ⟨measurable_id.aemeasurable, by simp⟩ ⟨hf.aemeasurable, rfl⟩
    (measurable_indicator_ne_graph hf)).trans ?_
  simp

/-- Lift the first marginal of a finite coupling through a measurable map. -/
theorem exists_coupling_lift_fst [MeasurableEq α'] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → α'} (hf : Measurable f)
    {κ : Measure (α' × β)} (hκ : κ.fst = μ.map f) :
    ∃ ρ : Measure (α × β), ρ.fst = μ ∧ ρ.map (fun p => (f p.1, p.2)) = κ := by
  let P := μ.map (fun x => (x, f x))
  have hm : Measurable fun x => (x, f x) := measurable_id.prodMk hf
  have hP1 : P.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  have hP2 : P.snd = μ.map f := by rw [Measure.snd, Measure.map_map measurable_snd hm]; rfl
  have : IsFiniteMeasure κ := ⟨by rw [← Measure.fst_univ, hκ]; exact measure_lt_top _ _⟩
  let G := P ⊗ₘ ProbabilityTheory.Kernel.prodMkLeft α κ.condKernel
  have hG1 : G.fst = P := Measure.fst_compProd _ _
  have hG2 : G.map (fun p => (p.1.2, p.2)) = κ := by
    rw [map_compProd_prodMkLeft_snd, hP2, ← hκ]
    exact κ.disintegrate _
  have hgraph : ∀ᵐ p ∂P, f p.1 = p.2 := by
    exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)).2 (ae_of_all _ fun _ => rfl)
  have hmp : MeasurePreserving Prod.fst G P := ⟨measurable_fst, hG1⟩
  have hae : ∀ᵐ p ∂G, f p.1.1 = p.1.2 := hmp.quasiMeasurePreserving.ae hgraph
  refine ⟨G.map (fun p => (p.1.1, p.2)), ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    change G.map (Prod.fst ∘ Prod.fst) = μ
    rw [← Measure.map_map measurable_fst measurable_fst]
    change G.fst.fst = μ
    rw [hG1, hP1]
  · rw [Measure.map_map (by fun_prop) (by fun_prop), ← hG2]
    exact Measure.map_congr <| hae.mono fun p hp => Prod.ext hp rfl

/-- **Lifting a coupling of images.** For measurable `f` and `g` and a measurable cost `c` on the
images, the transport cost for `(x, y) ↦ c (f x) (g y)` between finite measures `μ` and `ν` is at
most the transport cost for `c` between `μ.map f` and `ν.map g` (the target `β` is standard
Borel; the diagonals of the image spaces are measurable). -/
theorem transportCost_comp_le [MeasurableEq α'] [MeasurableEq β'] [StandardBorelSpace β]
    [Nonempty β] {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g)
    {c : α' → β' → ℝ≥0∞} (hc : Measurable (Function.uncurry c)) (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    transportCost (fun x y => c (f x) (g y)) μ ν ≤ transportCost c (μ.map f) (ν.map g) := by
  have hcg : Measurable (Function.uncurry fun (a : α') (y : β) => c a (g y)) :=
    hc.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have hcfg : Measurable (Function.uncurry fun (x : α) (y : β) => c (f x) (g y)) :=
    hc.comp ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))
  have step1 : transportCost (fun x y => c (f x) (g y)) μ ν ≤
      transportCost (fun x a => {a | f x ≠ a}.indicator (fun _ => (⊤ : ℝ≥0∞)) a) μ (μ.map f) +
        transportCost (fun a y => c a (g y)) (μ.map f) ν :=
    transportCost_le_add (measurable_indicator_ne_graph hf) hcg hcfg (fun x a y => by
      by_cases h : f x = a
      · simp [h]
      · simp [h]) μ (μ.map f) ν
  have step2 : transportCost (fun a y => c a (g y)) (μ.map f) ν ≤
      transportCost c (μ.map f) (ν.map g) +
        transportCost (fun b y => {y | g y ≠ b}.indicator (fun _ => (⊤ : ℝ≥0∞)) y) (ν.map g)
          ν :=
    transportCost_le_add hc (by
      have := measurable_indicator_ne_graph hg
      exact this.comp (measurable_snd.prodMk measurable_fst)) hcg (fun a b y => by
      by_cases h : g y = b
      · simp [h]
      · simp [h]) (μ.map f) (ν.map g) ν
  have h3 : transportCost (fun b y => {y | g y ≠ b}.indicator (fun _ => (⊤ : ℝ≥0∞)) y)
      (ν.map g) ν = 0 :=
    (transportCost_swap (fun x a => {a | g x ≠ a}.indicator (fun _ => (⊤ : ℝ≥0∞)) a) ν
      (ν.map g)).trans (transportCost_graph_eq_zero hg ν)
  rw [transportCost_graph_eq_zero hf, zero_add] at step1
  rw [h3, add_zero] at step2
  exact step1.trans step2

/-- **The `ℓ¹` cost on a set of coordinates is a cost between marginals.** For a finite set `s` of
coordinates, described by a predicate `p`, and finite measures `ν`, `μ` on `ι → α` (`α` a
second-countable standard Borel pseudo-emetric space), the transport cost for
`∑_{i ∈ s} edist (x i) (y i)` is at most the `ℓ¹` transport cost between the images of `ν` and `μ`
under the restriction to the coordinates with `p`. -/
theorem transportCost_sum_edist_subtype_le {ι : Type*} {α : Type*} [MeasurableSpace α]
    [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α] [StandardBorelSpace α]
    [Nonempty α] [Finite ι] {s : Finset ι} {p : ι → Prop} [Fintype {i // p i}]
    (hp : ∀ i, i ∈ s ↔ p i) (ν μ : Measure (ι → α)) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    transportCost (fun x y : ι → α => ∑ i ∈ s, edist (x i) (y i)) ν μ ≤
      transportCost (fun x y : {i // p i} → α => ∑ i, edist (x i) (y i))
        (ν.map fun x i => x i.val) (μ.map fun x i => x i.val) := by
  have hm : Measurable (Function.uncurry fun x y : {i // p i} → α => ∑ i, edist (x i) (y i)) :=
    Finset.measurable_sum _ fun i _ => measurable_edist.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hr : Measurable fun (x : ι → α) (i : {i // p i}) => x i.val := by fun_prop
  have hfun : (fun x y : ι → α => ∑ i ∈ s, edist (x i) (y i)) =
      fun x y => ∑ i : {i // p i}, edist (x i.val) (y i.val) :=
    funext fun x => funext fun y => Finset.sum_subtype s hp fun i => edist (x i) (y i)
  rw [hfun]
  exact transportCost_comp_le hr hr hm ν μ

end MeasureTheory
