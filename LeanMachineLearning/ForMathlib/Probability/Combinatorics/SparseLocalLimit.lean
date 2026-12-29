/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.Scheffe
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SelfAvoidingRecursion
import LeanMachineLearning.ForMathlib.Data.Finset.PairwiseDisjointPigeonhole
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EqOffSet
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PreimageSingletonSum
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
import LeanMachineLearning.ForMathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat

/-!
# The local limit of sparse random graphs, seen by recursions

Give the vertices of `G(n, p)` i.i.d. marks `ω v ∼ ρ` and run the recursion
`m v = g (ω v) (∑ k, m k)` to depth `l` on the self-avoiding paths from a few distinct vertices.
If `n p → c`, the values at these vertices become independent, each with the law of the `l`-th step
of the recursive distributional equation
`m ↦ g ω (∑ i < d, m i)`, `d ∼ Poisson c`, `ω ∼ ρ`,
started from `m₀`. This is the statement that `G(n, p)` is locally a Galton–Watson tree with
Poisson offspring, and that distinct vertices see independent trees, without constructing the tree
(Krzakala–Zdeborová, Sections 4.3.1–4.3.2). The convergence is for every bounded measurable test
function, with no continuity assumption on `g`.

The proof is by induction on the depth: the edges at the roots are independent of the graph on the
other vertices, which is a smaller sparse random graph, and the neighbours of the roots are its new
roots.

## Main results

* `SimpleGraph.tendsto_integral_selfAvoidingRecursion_binomialRandom`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter unitInterval Finset Function
open scoped Topology ENNReal NNReal

namespace SimpleGraph

variable {Ω M : Type*} [MeasurableSpace Ω] [AddCommMonoid M] [MeasurableSpace M]
  [MeasurableAdd₂ M] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {g : Ω → M → M} {m₀ : M}

/-- The expectation of `Φ` of the values at the vertices `e`. -/
private noncomputable def rootMean (ρ : Measure Ω) (g : Ω → M → M) (m₀ : M) {V α : Type*}
    [Fintype V] (p : I) (l : ℕ) (e : α → V) (Φ : (α → M) → ℝ) : ℝ :=
  ∫ G : SimpleGraph V, ∫ ω : V → Ω,
    Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ (e j))
      ∂(Measure.pi fun _ => ρ) ∂G(V, p)

omit [AddCommMonoid M] [MeasurableAdd₂ M] in
/-- The node function composed with measurable marks and inputs is measurable. -/
private theorem measurable_node (hg : Measurable (uncurry g)) {α : Type*} [MeasurableSpace α]
    {a : α → Ω} {b : α → M} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => g (a x) (b x) :=
  hg.comp (ha.prodMk hb)

omit [IsProbabilityMeasure ρ] in
private theorem measurable_values (hg : Measurable (uncurry g)) {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (l : ℕ) (e : α → V) :
    Measurable fun ω : V → Ω => fun j =>
      G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ (e j) :=
  .of_eval fun j => G.measurable_selfAvoidingRecursion (g := fun (ω : V → Ω) v => g (ω v)) m₀
    (fun v => measurable_node hg ((measurable_pi_apply v).comp measurable_fst) measurable_snd)
    l ∅ (e j)

/-- **Exchangeability**: relabelling the vertices does not change the law of the values. -/
private theorem rootMean_congr (hg : Measurable (uncurry g)) {V W α : Type*} [Fintype V]
    [Fintype W] (τ : W ≃ V) (p : I) (l : ℕ) (e : α → W) {Φ : (α → M) → ℝ} (hΦ : Measurable Φ) :
    rootMean ρ g m₀ p l (τ ∘ e) Φ = rootMean ρ g m₀ p l e Φ := by
  have hτ : ∀ (G : SimpleGraph V) (ω : V → Ω) (w : W),
      G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ (τ w) =
        (G.comap τ.toEmbedding).selfAvoidingRecursion (fun w => g (ω (τ w))) m₀ l ∅ w :=
    fun G ω w => G.selfAvoidingRecursion_eq_comap _ m₀ τ.toEmbedding l (A := ∅) (B := ∅)
      (fun x => by simpa using ⟨τ.symm x, τ.apply_symm_apply x⟩) (notMem_empty w)
  simp only [rootMean, Function.comp_apply, hτ]
  exact integral_integral_comap_equiv ρ τ p
    (fun H ξ => Φ fun j => H.selfAvoidingRecursion (fun w => g (ξ w)) m₀ l ∅ (e j))
    fun H => hΦ.comp (measurable_values hg H l e)

/-- Any injectively placed roots can be taken as the left summand. -/
private theorem rootMean_eq_inl (hg : Measurable (uncurry g)) {V : Type*} [Fintype V] {K : ℕ}
    (e : Fin K ↪ V) (p : I) (l : ℕ) {Φ : (Fin K → M) → ℝ} (hΦ : Measurable Φ) :
    rootMean ρ g m₀ p l e Φ =
      rootMean ρ g m₀ (V := Fin K ⊕ Fin (Fintype.card V - K)) p l Sum.inl Φ := by
  classical
  have hcard : Fintype.card ↥(Set.range e)ᶜ = Fintype.card V - K := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective e.injective, Fintype.card_fin]
  set τ : Fin K ⊕ Fin (Fintype.card V - K) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective)
      (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.Set.sumCompl (Set.range e)) with hτ
  have he : τ ∘ Sum.inl = e := funext fun j => by simp [hτ]
  rw [← he, rootMean_congr hg τ p l Sum.inl hΦ]

omit [MeasurableAdd₂ M] in
/-- A bounded measurable function is integrable against a finite measure. -/
private theorem integrable_of_forall_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h x))

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
private theorem abs_rootMean_le {V α : Type*} [Fintype V] (p : I) (l : ℕ) (e : α → V)
    {Φ : (α → M) → ℝ} {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) : |rootMean ρ g m₀ p l e Φ| ≤ C :=
  abs_integral_le_of_forall_abs_le _ fun _ => abs_integral_le_of_forall_abs_le _ fun _ => hC _

/-- The test function seen by the neighbours of the roots when the root `j` has `d j` of them. -/
private noncomputable def childTest (ρ : Measure Ω) (g : Ω → M → M) {m : ℕ}
    (Φ : (Fin m → M) → ℝ) (d : Fin m → ℕ) (z : Fin (∑ j, d j) → M) : ℝ :=
  ∫ ω : Fin m → Ω, Φ (fun j => g (ω j) (∑ i : Fin (d j), z (finSigmaFinEquiv ⟨j, i⟩)))
    ∂Measure.pi fun _ => ρ

omit [IsProbabilityMeasure ρ] in
private theorem measurable_childTest [IsFiniteMeasure ρ] (hg : Measurable (uncurry g)) {m : ℕ}
    {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) (d : Fin m → ℕ) :
    Measurable (childTest ρ g Φ d) := by
  have hsum : ∀ j : Fin m, Measurable fun q : (Fin (∑ j, d j) → M) × (Fin m → Ω) =>
      ∑ i : Fin (d j), q.1 (finSigmaFinEquiv ⟨j, i⟩) := fun j =>
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply _).comp measurable_fst
  have : Measurable fun q : (Fin (∑ j, d j) → M) × (Fin m → Ω) =>
      Φ (fun j => g (q.2 j) (∑ i : Fin (d j), q.1 (finSigmaFinEquiv ⟨j, i⟩))) :=
    hΦ.comp (.of_eval fun j =>
      measurable_node hg ((measurable_pi_apply j).comp measurable_snd) (hsum j))
  exact (this.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin m => ρ)).measurable

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
private theorem abs_childTest_le {m : ℕ} {Φ : (Fin m → M) → ℝ} {C : ℝ} (hC : ∀ y, |Φ y| ≤ C)
    (d : Fin m → ℕ) (z : Fin (∑ j, d j) → M) : |childTest ρ g Φ d z| ≤ C :=
  abs_integral_le_of_forall_abs_le _ fun _ => hC _

omit [IsProbabilityMeasure ρ] in
/-- The node of the limit recursion, `((d, ω), y) ↦ g ω (∑ i < d, y i)`, is measurable. -/
private theorem measurable_node_sum_range (hg : Measurable (uncurry g)) :
    Measurable fun q : (ℕ × Ω) × (ℕ → M) => g q.1.2 (∑ i ∈ range q.1.1, q.2 i) := by
  have hs : Measurable fun q : ℕ × (ℕ → M) => ∑ i ∈ range q.1, q.2 i :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_sum (range n) fun i _ => measurable_pi_apply i
  exact hg.comp ((measurable_snd.comp measurable_fst).prodMk
    (hs.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

/-- **The children used by the roots are independent copies.** If the root `j` uses the first
`d j` of its independent children `y j i ∼ ν`, the mean of `Φ` of the values at the roots is the
mean of `childTest` at `∑ j, d j` independent children. -/
private theorem integral_integral_sum_range_eq_childTest (hg : Measurable (uncurry g))
    (ν : Measure M) [IsProbabilityMeasure ν] {m : ℕ} {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ)
    {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) (d : Fin m → ℕ) :
    ∫ ω, ∫ y, Φ (fun j => g (ω j) (∑ i ∈ range (d j), y j i))
        ∂Measure.pi (fun _ => Measure.infinitePi fun _ : ℕ => ν) ∂Measure.pi (fun _ => ρ) =
      ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν := by
  set ν' := Measure.infinitePi fun _ : ℕ => ν with hν'
  set Ψ : (Fin m → Ω) → (Fin m → ℕ → M) → ℝ := fun ω y =>
    Φ fun j => g (ω j) (∑ i ∈ range (d j), y j i) with hΨ
  have hΨm : Measurable fun q : (Fin m → Ω) × (Fin m → ℕ → M) => Ψ q.1 q.2 :=
    hΦ.comp (.of_eval fun j => measurable_node hg ((measurable_pi_apply j).comp measurable_fst)
      (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))
  set f : Fin (∑ j, d j) → Fin m × ℕ := fun x =>
    ((finSigmaFinEquiv.symm x).1, ((finSigmaFinEquiv.symm x).2 : ℕ)) with hf
  have hfinj : Injective f := fun x y h => by
    apply finSigmaFinEquiv.symm.injective
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg d h1)).2 h2)
  have hcurry : Measurable fun w : Fin m × ℕ → M => fun j i => w (j, i) :=
    .of_eval fun j => .of_eval fun i => measurable_pi_apply (j, i)
  have hpi : (Measure.pi fun _ : Fin m => ν') =
      (Measure.infinitePi fun _ : Fin m × ℕ => ν).map fun w j i => w (j, i) := by
    rw [hν', ← Measure.infinitePi_eq_pi]
    exact (Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : ℕ) => ν)).symm
  have hrestr : (Measure.infinitePi fun _ : Fin m × ℕ => ν).map (fun w x => w (f x)) =
      Measure.pi fun _ : Fin (∑ j, d j) => ν := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin m × ℕ => ν) hfinj,
      Measure.infinitePi_eq_pi]
  have hrm : Measurable fun w : Fin m × ℕ → M => fun x => w (f x) :=
    .of_eval fun x => measurable_pi_apply (f x)
  have hsum : ∀ (w : Fin m × ℕ → M) (j : Fin m),
      ∑ i ∈ range (d j), w (j, i) =
        ∑ i : Fin (d j), w (f (finSigmaFinEquiv ⟨j, i⟩)) := fun w j => by
    rw [← Fin.sum_univ_eq_sum_range fun i => w (j, i)]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ a : (j : Fin m) × Fin (d j), a = ⟨j, i⟩ → w (j, (i : ℕ)) = w (a.1, (a.2 : ℕ)) := by
      rintro a rfl
      rfl
    exact this _ (Equiv.symm_apply_apply _ _)
  have hswap : ∫ ω, ∫ y, Ψ ω y ∂Measure.pi (fun _ => ν') ∂Measure.pi (fun _ => ρ) =
      ∫ y, ∫ ω, Ψ ω y ∂Measure.pi (fun _ => ρ) ∂Measure.pi fun _ => ν' := by
    exact integral_integral_swap (.of_bound hΨm.aestronglyMeasurable C
      (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hC _)))
  have hym : Measurable fun y : Fin m → ℕ → M =>
      ∫ ω, Ψ ω y ∂Measure.pi fun _ => ρ :=
    (hΨm.stronglyMeasurable.integral_prod_left'
      (μ := Measure.pi fun _ : Fin m => ρ)).measurable
  refine hswap.trans ?_
  rw [hpi, integral_map hcurry.aemeasurable hym.aestronglyMeasurable, ← hrestr,
    integral_map hrm.aemeasurable
      (measurable_childTest hg hΦ d).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hΨ, hsum]

/-- **One step of the limit recursion**, conditioned on the numbers of children. -/
private theorem integral_pi_map_eq_tsum (hg : Measurable (uncurry g)) (c : ℝ≥0) (ν : Measure M)
    [IsProbabilityMeasure ν] {m : ℕ} {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ y, |Φ y| ≤ C) :
    ∫ y, Φ y ∂Measure.pi (fun _ : Fin m =>
        (((poissonMeasure c).prod ρ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
          fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i)) =
      ∑' d : Fin m → ℕ, (Measure.pi fun _ : Fin m => poissonMeasure c).real {d} *
        ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν := by
  set F : (ℕ × Ω) × (ℕ → M) → M := fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i) with hF
  have hFm : Measurable F := measurable_node_sum_range hg
  set ν' := Measure.infinitePi fun _ : ℕ => ν with hν'
  set Ψ : (Fin m → ℕ) → (Fin m → Ω) → (Fin m → ℕ → M) → ℝ := fun d ω y =>
    Φ fun j => g (ω j) (∑ i ∈ range (d j), y j i) with hΨ
  have hΨd : ∀ d : Fin m → ℕ, Measurable fun q : (Fin m → Ω) × (Fin m → ℕ → M) =>
      Ψ d q.1 q.2 := fun d => hΦ.comp (.of_eval fun j => measurable_node hg
    ((measurable_pi_apply j).comp measurable_fst) (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))
  have hΨm : Measurable fun q : ((Fin m → ℕ) × (Fin m → Ω)) × (Fin m → ℕ → M) =>
      Ψ q.1.1 q.1.2 q.2 := by
    have : Measurable fun q : (Fin m → ℕ) × ((Fin m → Ω) × (Fin m → ℕ → M)) =>
        Ψ q.1 q.2.1 q.2.2 := measurable_from_prod_countable_right fun d => hΨd d
    exact this.comp MeasurableEquiv.prodAssoc.measurable
  -- separate the numbers of children, the marks and the children
  have e1 := measurePreserving_arrowProdEquivProdArrow (ℕ × Ω) (ℕ → M) (Fin m)
    (fun _ => (poissonMeasure c).prod ρ) (fun _ => ν')
  have e2 := measurePreserving_arrowProdEquivProdArrow ℕ Ω (Fin m)
    (fun _ => poissonMeasure c) (fun _ => ρ)
  have e := (e2.prod (MeasurePreserving.id (Measure.pi fun _ : Fin m => ν'))).comp e1
  have hFpi : Measurable fun q : Fin m → (ℕ × Ω) × (ℕ → M) => fun j => F (q j) :=
    .of_eval fun j => hFm.comp (measurable_pi_apply j)
  have hstep : ∫ y, Φ y ∂Measure.pi (fun _ : Fin m =>
      (((poissonMeasure c).prod ρ).prod ν').map F) =
      ∫ q, Ψ q.1.1 q.1.2 q.2 ∂((Measure.pi fun _ => poissonMeasure c).prod
        (Measure.pi fun _ => ρ)).prod (Measure.pi fun _ => ν') := by
    rw [← Measure.pi_map_pi (f := fun _ : Fin m => F) fun _ => hFm.aemeasurable,
      integral_map hFpi.aemeasurable hΦ.aestronglyMeasurable, ← e.map_eq,
      integral_map e.measurable.aemeasurable hΨm.aestronglyMeasurable]
    rfl
  have hint : Integrable (fun q : ((Fin m → ℕ) × (Fin m → Ω)) × (Fin m → ℕ → M) =>
      Ψ q.1.1 q.1.2 q.2) (((Measure.pi fun _ => poissonMeasure c).prod
        (Measure.pi fun _ => ρ)).prod (Measure.pi fun _ => ν')) :=
    .of_bound hΨm.aestronglyMeasurable C
      (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hC _))
  have hfix : ∀ d : Fin m → ℕ,
      ∫ ω, ∫ y, Ψ d ω y ∂Measure.pi (fun _ => ν') ∂Measure.pi (fun _ => ρ) =
        ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν := fun d =>
    integral_integral_sum_range_eq_childTest hg ν hΦ hC d
  rw [hstep, integral_prod _ hint, integral_prod _ hint.integral_prod_left,
    integral_countable hint.integral_prod_left.integral_prod_left]
  exact tsum_congr fun d => congrArg _ (hfix d)

/-- **Two roots are rarely close.** If `n p n → c`, the probability that two of the `m` roots of
`G(Fin m ⊕ Fin n, p n)` are at distance at most `l + 2` tends to `0`. -/
private theorem tendsto_binomialRandom_real_roots_close {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (m l : ℕ) :
    Tendsto (fun n => G(Fin m ⊕ Fin n, p n).real
      (⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)})) atTop (𝓝 0) := by
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_natCast_mul hp
  have hbound : ∀ n, G(Fin m ⊕ Fin n, p n).real
      (⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)}) ≤
      #((univ : Finset (Fin m)).offDiag) *
        ∑ k ∈ range (l + 2), ((m + n : ℕ) : ℝ) ^ k * (p n : ℝ) ^ (k + 1) := fun n => by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun jj hjj => ?_
    refine (binomialRandom_real_edist_le (p := p n)
      (Sum.inl_injective.ne (mem_offDiag.1 hjj).2.2) (l + 2)).trans_eq ?_
    simp [Nat.card_eq_fintype_card]
  refine squeeze_zero (fun n => measureReal_nonneg) hbound ?_
  have h1 : Tendsto (fun n => ((m + n : ℕ) : ℝ) * p n) atTop (𝓝 c) := by
    have := (hp0.const_mul (m : ℝ)).add hp
    rw [mul_zero, zero_add] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have : Tendsto (fun n => ∑ k ∈ range (l + 2), ((m + n : ℕ) : ℝ) ^ k * (p n : ℝ) ^ (k + 1))
      atTop (𝓝 (∑ k ∈ range (l + 2), (c : ℝ) ^ k * 0)) := by
    refine tendsto_finsetSum _ fun k _ => ((h1.pow k).mul hp0).congr fun n => ?_
    rw [mul_pow, pow_succ, mul_assoc]
  simp only [mul_zero, sum_const_zero] at this
  simpa using this.const_mul (#((univ : Finset (Fin m)).offDiag) : ℝ)

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
/-- **On the good event the recursion goes through the neighbours of the root.** In a graph on
`α ⊕ β` where the root `inl j` is at distance more than `l + 2` from every other root, the
recursion at `inl j` to depth `l + 1` is the node function applied to the sum, over the neighbours
`inr b` of the root, of the recursion to depth `l` in the graph induced on `β`. -/
private theorem selfAvoidingRecursion_succ_inl_of_lt_edist {α β : Type*} [Fintype α]
    [Fintype β] (G : SimpleGraph (α ⊕ β)) [DecidableRel G.Adj]
    (f : α ⊕ β → M → M) (l : ℕ) (j : α)
    (hfar : ∀ j', j ≠ j' → ((l + 2 : ℕ) : ℕ∞) < G.edist (.inl j) (.inl j')) :
    G.selfAvoidingRecursion f m₀ (l + 1) ∅ (.inl j) =
      f (.inl j) (∑ b ∈ ({b | G.Adj (.inl j) (.inr b)} : Finset β),
        (G.comap Sum.inr).selfAvoidingRecursion (fun b => f (.inr b)) m₀ l ∅ b) := by
  classical
  rw [selfAvoidingRecursion_succ]
  refine congrArg (f (.inl j)) ?_
  have hnb : ({k | G.Adj (.inl j) k ∧ k ∉ (∅ : Finset (α ⊕ β))} :
      Finset (α ⊕ β)) = ({b | G.Adj (.inl j) (.inr b)} : Finset β).map .inr := by
    ext k
    rcases k with j' | b
    · simp only [mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true,
        Finset.mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
        iff_false]
      intro hadj
      have hne : j ≠ j' := fun h => hadj.ne (congrArg Sum.inl h)
      have h1 := hfar j' hne
      rw [edist_eq_one_iff_adj.2 hadj] at h1
      exact absurd h1 (not_lt.2 (by exact_mod_cast (by omega : 1 ≤ l + 2)))
    · simp
  rw [hnb, sum_map]
  refine sum_congr rfl fun b hb => ?_
  have hadj : G.Adj (.inl j) (.inr b) := by simpa using hb
  set R : Finset (α ⊕ β) := univ.map .inl with hR
  have hjR : insert (Sum.inl j : α ⊕ β) ∅ ⊆ R := by simp [hR]
  have h1 := G.selfAvoidingRecursion_eq_of_lt_edist f m₀ l hjR
    (v := .inr b) fun r hr hrj => by
    obtain ⟨j', -, rfl⟩ := mem_map.1 hr
    have hne : j ≠ j' := fun h => hrj (by simp [h])
    have h2 := hfar j' hne
    have h3 : G.edist (.inl j) (.inl j') ≤ 1 + G.edist (.inr b) (.inl j') := by
      refine (G.edist_triangle (v := .inr b)).trans_eq ?_
      rw [edist_eq_one_iff_adj.2 hadj]
    have h4 := h2.trans_le h3
    rw [show ((l + 2 : ℕ) : ℕ∞) = ((l + 1 : ℕ) : ℕ∞) + 1 by push_cast; ring,
      add_comm (1 : ℕ∞)] at h4
    exact lt_trans (by exact_mod_cast Nat.lt_succ_self l)
      ((ENat.add_lt_add_iff_right ENat.one_ne_top).1 h4)
  rw [Function.Embedding.inr_apply, h1]
  exact G.selfAvoidingRecursion_eq_comap f m₀ .inr l (A := R) (B := ∅)
    (fun x => by rcases x with a | b <;> simp [hR]) (notMem_empty b)

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
/-- A joint enumeration of pairwise disjoint finite sets `S j`: the elements of `S j` have the
numbers that `finSigmaFinEquiv` gives to the pairs with first component `j`. -/
private theorem exists_embedding_sum_eq {α : Type*} {m : ℕ} (S : Fin m → Finset α)
    (hS : ∀ j j', j ≠ j' → Disjoint (S j) (S j')) :
    ∃ ι : Fin (∑ j, #(S j)) ↪ α, ∀ (j : Fin m) (f : α → M),
      ∑ b ∈ S j, f b = ∑ i : Fin #(S j), f (ι (finSigmaFinEquiv ⟨j, i⟩)) := by
  set ι₀ : (j : Fin m) × Fin #(S j) → α := fun a => (S a.1).equivFin.symm a.2 with hι₀
  have hinj : Injective ι₀ := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    obtain rfl : j = j' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hS _ _ hne) ((S j).equivFin.symm i).property
        ((show ((S j).equivFin.symm i : α) = (S j').equivFin.symm i' from h) ▸ Subtype.prop _)
    exact congrArg _ ((S j).equivFin.symm.injective (Subtype.ext h))
  refine ⟨⟨ι₀ ∘ finSigmaFinEquiv.symm, hinj.comp (Equiv.injective _)⟩, fun j f => ?_⟩
  rw [← sum_coe_sort]
  refine (Fintype.sum_equiv (S j).equivFin.symm _ _ fun i => ?_).symm
  rw [Function.Embedding.coeFn_mk, Function.comp_apply, Equiv.symm_apply_apply]

/-- **For disjoint neighbourhoods the value only depends on their sizes.** If the roots `j` have
pairwise disjoint sets of neighbours `S j` among the other `n` vertices, the mean of `Φ` of the
values at the roots is that of `childTest` at `∑ j, #(S j)` fresh roots. -/
private theorem integral_integral_eq_rootMean_of_pairwise_disjoint (hg : Measurable (uncurry g))
    {m n : ℕ} {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) (q : I)
    (l : ℕ) (S : Fin m → Finset (Fin n)) (hS : ∀ j j', j ≠ j' → Disjoint (S j) (S j')) :
    ∫ H, ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
        (∑ b ∈ S j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
        ∂(Measure.pi fun _ => ρ) ∂G(Fin n, q) =
      rootMean ρ g m₀ (V := Fin (∑ j, #(S j)) ⊕ Fin (n - ∑ j, #(S j))) q l Sum.inl
        (childTest ρ g Φ fun j => #(S j)) := by
  obtain ⟨ι, hsumS⟩ := exists_embedding_sum_eq (M := M) S hS
  have hroot : ∫ H, ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
      (∑ b ∈ S j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
      ∂(Measure.pi fun _ => ρ) ∂G(Fin n, q) =
      rootMean ρ g m₀ q l ι (childTest ρ g Φ fun j => #(S j)) := by
    refine integral_congr_ae (ae_of_all _ fun H => ?_)
    have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Fin n => Ω) fun _ => ρ
    set Θ : (Fin m → Ω) × (Fin n → Ω) → ℝ := fun x =>
      Φ fun j => g (x.fst j) (∑ b ∈ S j,
        H.selfAvoidingRecursion (fun b => g (x.snd b)) m₀ l ∅ b) with hΘ
    have hrec : ∀ b : Fin n, Measurable fun ω : Fin n → Ω =>
        H.selfAvoidingRecursion (fun b => g (ω b)) m₀ l ∅ b := fun b =>
      (measurable_pi_apply b).comp (measurable_values hg H l id)
    have hΘm : Measurable Θ := hΦ.comp (.of_eval fun j => measurable_node hg
      ((measurable_pi_apply j).comp measurable_fst)
      (Finset.measurable_sum _ fun b _ => (hrec b).comp measurable_snd))
    have hΘi : Integrable Θ ((Measure.pi fun _ : Fin m => ρ).prod
        (Measure.pi fun _ : Fin n => ρ)) := integrable_of_forall_abs_le hΘm fun _ => hC _
    calc ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
          (∑ b ∈ S j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
          ∂Measure.pi (fun _ => ρ)
        = ∫ x, Θ x ∂(Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin n => ρ) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hΘm.aestronglyMeasurable]
          rfl
      _ = ∫ ω', ∫ ω, Θ (ω, ω') ∂(Measure.pi fun _ => ρ) ∂Measure.pi fun _ => ρ :=
          integral_prod_symm _ hΘi
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [hΘ, hsumS]
  rw [hroot, rootMean_eq_inl hg _ q l (measurable_childTest hg hΦ _), Fintype.card_fin]

/-- **Roots with a common neighbour are close.** Two roots of a graph on `α ⊕ β` with a common
neighbour are at distance at most `2`. Hence the probability that independent edges of probability
`q` between the roots and the other vertices give two roots a common neighbour is at most the
probability that two roots of `G(α ⊕ β, q)` are at distance at most `l + 2`. -/
private theorem measureReal_not_pairwise_disjoint_le {α β : Type*} [Fintype α] [Finite β]
    (q : I) (l : ℕ) :
    (Measure.infinitePi fun _ : α × β => Ber(True, False, q)).real
        {X | ¬∀ j j', j ≠ j' → Disjoint {b | X (j, b)} {b | X (j', b)}} ≤
      G(α ⊕ β, q).real (⋃ jj ∈ (univ : Finset α).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)}) := by
  set cross : SimpleGraph (α ⊕ β) → (α × β → Prop) :=
    fun G ab => G.Adj (.inl ab.1) (.inr ab.2) with hcross
  have hcross_law : Measure.infinitePi (fun _ : α × β => Ber(True, False, q)) =
      G(α ⊕ β, q).map cross := by
    have := congrArg (Measure.map Prod.fst) (map_adj_comap_binomialRandom (α := α) (β := β)
      (p := q))
    simp only [Measure.map_map measurable_fst (measurable_of_countable _)] at this
    rw [Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this.symm
  rw [hcross_law, map_measureReal_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  refine measureReal_mono (fun G hG => ?_) (measure_ne_top _ _)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hG
  push Not at hG
  obtain ⟨j, j', hne, hnot⟩ := hG
  obtain ⟨b, hb, hb'⟩ := Set.not_disjoint_iff.1 hnot
  have e1 : G.Adj (.inl j) (.inr b) := hb
  have e2 : G.Adj (.inr b) (.inl j') := G.adj_symm hb'
  refine Set.mem_iUnion₂.2 ⟨(j, j'), by simpa using hne, ?_⟩
  refine (edist_le (Walk.cons e1 (Walk.cons e2 Walk.nil))).trans ?_
  exact_mod_cast (by simp : (Walk.cons e1 (Walk.cons e2 Walk.nil)).length ≤ l + 2)

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
/-- **Splitting off the edges at the roots.** Let `S X j` be the set of neighbours of the root `j`
for the edges `X` between the roots and the other vertices. Up to `2 C` times the probability that
two roots are at distance at most `l + 2`, the value at the roots of `G(Fin m ⊕ Fin n, q)` to depth
`l + 1` is the mean, over independent edges `X` at the roots and `H ∼ G(Fin n, q)`, of `Φ` of the
node function at each root applied to the sum, over its neighbours, of the recursion to depth `l`
in `H`. -/
private theorem abs_rootMean_succ_sub_integral_le {m n : ℕ} {Φ : (Fin m → M) → ℝ} {C : ℝ}
    (hC : ∀ y, |Φ y| ≤ C) (q : I) (l : ℕ) (S : (Fin m × Fin n → Prop) → Fin m → Finset (Fin n))
    (hS : ∀ X j b, b ∈ S X j ↔ X (j, b)) :
    |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) q (l + 1) Sum.inl Φ -
      ∫ X, ∫ H, ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
        (∑ b ∈ S X j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
        ∂(Measure.pi fun _ => ρ) ∂G(Fin n, q)
        ∂(Measure.infinitePi fun _ => Ber(True, False, q))| ≤
      2 * C * G(Fin m ⊕ Fin n, q).real (⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)}) := by
  classical
  set A : Set (SimpleGraph (Fin m ⊕ Fin n)) := ⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
    {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)} with hA
  set cross : SimpleGraph (Fin m ⊕ Fin n) → (Fin m × Fin n → Prop) :=
    fun G ab => G.Adj (.inl ab.1) (.inr ab.2) with hcross
  set T : (Fin m × Fin n → Prop) × SimpleGraph (Fin n) → ℝ := fun x =>
    ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
      (∑ b ∈ S x.1 j, x.2.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
      ∂Measure.pi fun _ => ρ with hT
  have hTm : Measurable T := measurable_of_countable _
  have hTC : ∀ x, |T x| ≤ C := fun x => abs_integral_le_of_forall_abs_le _ fun _ => hC _
  -- on the good event the recursion goes through the neighbours of the roots
  have hgood : ∀ G ∉ A, ∀ ω : Fin m ⊕ Fin n → Ω,
      Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ (l + 1) ∅ (.inl j)) =
        Φ (fun j => g (ω (.inl j)) (∑ b ∈ S (cross G) j,
          (G.comap Sum.inr).selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b)) := by
    intro G hG ω
    refine congrArg Φ (funext fun j => ?_)
    have hSG : S (cross G) j = ({b | G.Adj (.inl j) (.inr b)} : Finset (Fin n)) := by
      ext b
      simp [hS, hcross]
    rw [hSG]
    refine selfAvoidingRecursion_succ_inl_of_lt_edist G (fun v => g (ω v)) l j
      fun j' hne => lt_of_not_ge fun h => hG (Set.mem_iUnion₂.2 ⟨(j, j'), ?_, h⟩)
    simpa using hne
  -- the edges at the roots are independent of the graph on the other vertices
  have hprod : ∫ X, ∫ H, T (X, H) ∂G(Fin n, q) ∂(Measure.infinitePi fun _ => Ber(True, False, q)) =
      ∫ x, T x ∂((Measure.infinitePi fun _ => Ber(True, False, q)).prod G(Fin n, q)) :=
    (integral_prod _ (integrable_of_forall_abs_le hTm hTC)).symm
  refine (congrArg (fun z : ℝ => |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) q (l + 1) Sum.inl Φ - z|)
    hprod).trans_le ?_
  rw [← map_adj_comap_binomialRandom,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop), rootMean,
    ← Real.norm_eq_abs]
  refine norm_integral_sub_integral_le_of_ae_eq_off .of_finite .of_finite (measure_lt_top _ _)
    (ae_of_all _ fun G hG => ?_) (ae_of_all _ fun G _ => ?_)
  · simp only [hT, hgood G hG]
    rfl
  · rw [Real.norm_eq_abs, two_mul]
    exact (abs_sub _ _).trans
      (add_le_add (abs_integral_le_of_forall_abs_le _ fun _ => hC _) (hTC _))

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
/-- The value at the fresh roots, set to `0` when there are more than `n` of them, is bounded. -/
private theorem abs_ite_rootMean_le {m : ℕ} {Φ : (Fin m → M) → ℝ} {C : ℝ} (hC : ∀ y, |Φ y| ≤ C)
    (q : I) (l n : ℕ) (d : Fin m → ℕ) :
    |if ∑ j, d j ≤ n then rootMean ρ g m₀ (V := Fin (∑ j, d j) ⊕ Fin (n - ∑ j, d j)) q l
      Sum.inl (childTest ρ g Φ d) else 0| ≤ C := by
  split_ifs
  · exact abs_rootMean_le _ _ _ (abs_childTest_le hC d)
  · simpa using (abs_nonneg _).trans (hC fun _ => 0)

/-- **The numbers of neighbours of the roots are independent binomial variables.** -/
private theorem integral_card_infinitePi_bernoulli {m n : ℕ} {B : (Fin m → ℕ) → ℝ} {C : ℝ}
    (hB : ∀ d, |B d| ≤ C) (q : I) (S : (Fin m × Fin n → Prop) → Fin m → Finset (Fin n))
    (hS : ∀ X j b, b ∈ S X j ↔ X (j, b)) :
    ∫ X, B (fun j => #(S X j)) ∂(Measure.infinitePi fun _ => Ber(True, False, q)) =
      ∑' d : Fin m → ℕ, (Measure.pi fun _ : Fin m => Bin(n, q)).real {d} * B d := by
  have hncard : (fun X j => #(S X j)) = fun X j => Set.ncard {b | X (j, b)} := by
    funext X j
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun b => hS X j b)
  have hBi : Integrable B (Measure.pi fun _ : Fin m => Bin(Nat.card (Fin n), q)) :=
    integrable_of_forall_abs_le (measurable_of_countable _) hB
  have h := integral_ncard_row_infinitePi_bernoulli q hBi
  rw [Nat.card_fin] at h
  exact (congrArg (fun F : (Fin m × Fin n → Prop) → Fin m → ℕ => ∫ X, B (F X)
    ∂(Measure.infinitePi fun _ => Ber(True, False, q))) hncard).trans h

/-- **One step of the induction, at a fixed size.** The value at the `m` roots of
`G(Fin m ⊕ Fin n, q)` to depth `l + 1` differs from the mean, over independent `Bin(n, q)` numbers
`d j` of children, of the value at `∑ j, d j` fresh roots to depth `l`, by at most `4 C` times the
probability that two roots are at distance at most `l + 2`. -/
private theorem abs_rootMean_succ_sub_tsum_le (hg : Measurable (uncurry g)) {m n : ℕ}
    {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) (q : I) (l : ℕ) :
    |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) q (l + 1) Sum.inl Φ -
      ∑' d : Fin m → ℕ, (Measure.pi fun _ : Fin m => Bin(n, q)).real {d} *
        if ∑ j, d j ≤ n then rootMean ρ g m₀ (V := Fin (∑ j, d j) ⊕ Fin (n - ∑ j, d j)) q l
          Sum.inl (childTest ρ g Φ d) else 0| ≤
      4 * C * G(Fin m ⊕ Fin n, q).real (⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)}) := by
  classical
  have h0C : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => 0)
  set B : (Fin m → ℕ) → ℝ := fun d =>
    if ∑ j, d j ≤ n then rootMean ρ g m₀ (V := Fin (∑ j, d j) ⊕ Fin (n - ∑ j, d j)) q l
      Sum.inl (childTest ρ g Φ d) else 0 with hB
  have hBC : ∀ d, |B d| ≤ C := abs_ite_rootMean_le hC q l n
  set w : (Fin m → ℕ) → ℝ := fun d => (Measure.pi fun _ : Fin m => Bin(n, q)).real {d} with hw
  set A : Set (SimpleGraph (Fin m ⊕ Fin n)) := ⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
    {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)} with hA
  -- the edges at the roots, and the value given the neighbourhoods of the roots
  set S : (Fin m × Fin n → Prop) → Fin m → Finset (Fin n) := fun X j => {b | X (j, b)} with hS
  set F : (Fin m × Fin n → Prop) → ℝ := fun X =>
    ∫ H, ∫ ω : Fin m ⊕ Fin n → Ω, Φ (fun j => g (ω (.inl j))
      (∑ b ∈ S X j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b))
      ∂(Measure.pi fun _ => ρ) ∂G(Fin n, q) with hF
  set dX : (Fin m × Fin n → Prop) → Fin m → ℕ := fun X j => #(S X j) with hdX
  set μX : Measure (Fin m × Fin n → Prop) := Measure.infinitePi fun _ => Ber(True, False, q)
    with hμX
  set Dis : (Fin m × Fin n → Prop) → Prop := fun X =>
    ∀ j j', j ≠ j' → Disjoint {b | X (j, b)} {b | X (j', b)} with hDis
  have hFC : ∀ X, |F X| ≤ C := fun X => abs_integral_le_of_forall_abs_le _ fun H =>
    abs_integral_le_of_forall_abs_le _ fun _ => hC _
  have h1 : |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) q (l + 1) Sum.inl Φ - ∫ X, F X ∂μX| ≤
      2 * C * G(Fin m ⊕ Fin n, q).real A :=
    abs_rootMean_succ_sub_integral_le hC q l S fun X j b => by simp [hS]
  -- for disjoint neighbourhoods the value only depends on their sizes
  have hFB : ∀ X, Dis X → F X = B (dX X) := by
    intro X hX
    have hX' : ∀ j j', j ≠ j' → Disjoint (S X j) (S X j') := fun j j' h => by
      rw [← Finset.disjoint_coe]
      simpa [hS] using hX j j' h
    have hcard : ∑ j, #(S X j) ≤ n := by
      simpa using sum_card_le_card_of_pairwiseDisjoint (s := univ) fun j _ j' _ h => hX' j j' h
    simp only [hB, hdX, ite_eq_left hcard]
    exact integral_integral_eq_rootMean_of_pairwise_disjoint hg hΦ hC q l (S X) hX'
  -- the roots rarely share a neighbour
  have h3 : |∫ X, F X ∂μX - ∫ X, B (dX X) ∂μX| ≤ 2 * C * G(Fin m ⊕ Fin n, q).real A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_sub_integral_le_of_ae_eq_off (C := 2 * C)
      (integrable_of_forall_abs_le (measurable_of_countable _) hFC)
      (integrable_of_forall_abs_le (measurable_of_countable _) fun X => hBC _)
      (measure_lt_top _ {X | ¬Dis X})
      (ae_of_all _ fun X hX => hFB X (not_not.1 hX)) (ae_of_all _ fun X _ => ?_)).trans ?_
    · rw [Real.norm_eq_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hFC _) (hBC _))
    · exact mul_le_mul_of_nonneg_left (measureReal_not_pairwise_disjoint_le q l) (by positivity)
  rw [show ∫ X, B (dX X) ∂μX = ∑' d, w d * B d from
    integral_card_infinitePi_bernoulli hBC q S fun X j b => by simp [hS]] at h3
  refine (abs_sub_le _ (∫ X, F X ∂μX) _).trans ?_
  linarith

/-- The iterates of the recursive distributional equation, started from a Dirac mass, are
probability measures. -/
private theorem isProbabilityMeasure_iterate_map_poisson (hg : Measurable (uncurry g)) (c : ℝ≥0)
    (k : ℕ) : IsProbabilityMeasure ((fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
      (Measure.infinitePi fun _ : ℕ => ν)).map
        fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[k] (Measure.dirac m₀)) := by
  induction k with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_node_sum_range hg).aemeasurable).2 inferInstance

omit [MeasurableSpace M] [MeasurableAdd₂ M] [IsProbabilityMeasure ρ] in
/-- A limit for `K` roots and `k` other vertices, `k → ∞`, is a limit for `n` vertices in all. -/
private theorem tendsto_ite_rootMean {p : ℕ → I} {l K : ℕ} {Ψ : (Fin K → M) → ℝ} {a : ℝ}
    (h : Tendsto (fun k => rootMean ρ g m₀ (V := Fin K ⊕ Fin k) (p (k + K)) l Sum.inl Ψ) atTop
      (𝓝 a)) :
    Tendsto (fun n => if K ≤ n then rootMean ρ g m₀ (V := Fin K ⊕ Fin (n - K)) (p n) l Sum.inl Ψ
      else 0) atTop (𝓝 a) := by
  refine (tendsto_add_atTop_iff_nat K).1 (h.congr fun k => ?_)
  have key : ∀ n, n = k → rootMean ρ g m₀ (V := Fin K ⊕ Fin n) (p (k + K)) l Sum.inl Ψ =
      rootMean ρ g m₀ (V := Fin K ⊕ Fin k) (p (k + K)) l Sum.inl Ψ := by
    rintro n rfl
    rfl
  simp only [ite_eq_left (Nat.le_add_left K k)]
  exact (key _ (Nat.add_sub_cancel k K)).symm

/-- **The induction.** The values at `m` roots of `G(Fin m ⊕ Fin n, p n)` become independent. -/
private theorem tendsto_rootMean_inl (hg : Measurable (uncurry g)) (c : ℝ≥0) (l : ℕ) :
    ∀ (p : ℕ → I), Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c) →
      ∀ (m : ℕ) (Φ : (Fin m → M) → ℝ), Measurable Φ → ∀ C : ℝ, (∀ y, |Φ y| ≤ C) →
      Tendsto (fun n => rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) l Sum.inl Φ) atTop
        (𝓝 (∫ y, Φ y ∂Measure.pi fun _ : Fin m =>
          (fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
            (Measure.infinitePi fun _ : ℕ => ν)).map
              fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[l] (Measure.dirac m₀))) := by
  induction l with
  | zero =>
    intro p _ m Φ hΦ C _
    refine tendsto_const_nhds.congr fun n => ?_
    have h : (Measure.pi fun _ : Fin m => Measure.dirac m₀) = Measure.dirac fun _ => m₀ := by
      rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]
    rw [Function.iterate_zero_apply, h,
      integral_dirac' _ _ hΦ.stronglyMeasurable]
    simp [rootMean]
  | succ l ih =>
    intro p hp m Φ hΦ C hC
    set T := fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
      (Measure.infinitePi fun _ : ℕ => ν)).map
        fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i) with hT
    set ν := T^[l] (Measure.dirac m₀) with hν
    have hνp : IsProbabilityMeasure ν := isProbabilityMeasure_iterate_map_poisson hg c l
    -- the value of the neighbours, for given numbers of neighbours
    set B : ℕ → (Fin m → ℕ) → ℝ := fun n d =>
      if ∑ j, d j ≤ n then rootMean ρ g m₀ (V := Fin (∑ j, d j) ⊕ Fin (n - ∑ j, d j)) (p n) l
        Sum.inl (childTest ρ g Φ d) else 0 with hB
    have hBC : ∀ n d, |B n d| ≤ C := fun n => abs_ite_rootMean_le hC (p n) l n
    have hBlim : ∀ d, Tendsto (fun n => B n d) atTop
        (𝓝 (∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν)) := fun d =>
      tendsto_ite_rootMean (ih _ (tendsto_natCast_mul_comp_add hp _) _ _
        (measurable_childTest hg hΦ d) C (abs_childTest_le hC d))
    -- the numbers of neighbours of the roots are independent binomial variables
    set w : ℕ → (Fin m → ℕ) → ℝ := fun n d => (Measure.pi fun _ : Fin m => Bin(n, p n)).real {d}
      with hw
    have hwsum : ∀ (μ : Measure (Fin m → ℕ)) [IsProbabilityMeasure μ],
        HasSum (fun d => μ.real {d}) 1 := fun μ _ => by
      simpa using hasSum_measureReal_preimage_singleton μ measurable_id
    have hsum : Tendsto (fun n => ∑' d, w n d * B n d) atTop
        (𝓝 (∑' d : Fin m → ℕ, (Measure.pi fun _ : Fin m => poissonMeasure c).real {d} *
          ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν)) := by
      refine tendsto_tsum_smul_of_tendsto_of_hasSum (C := C) (fun n d => measureReal_nonneg)
        (fun n => hwsum _) (hwsum _) tendsto_const_nhds (fun d => ?_) hBC hBlim
      simp only [hw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact tendsto_finsetProd _ fun j _ => tendsto_binomial_real_singleton tendsto_id hp (d j)
    rw [iterate_succ_apply', ← hν, hT,
      integral_pi_map_eq_tsum hg c ν hΦ hC]
    -- the error: two roots at distance at most `l + 2`
    have hdiff : Tendsto (fun n => rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ -
        ∑' d, w n d * B n d) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => abs_rootMean_succ_sub_tsum_le hg hΦ hC (p n) l) (by
        simpa using (tendsto_binomialRandom_real_roots_close hp m l).const_mul (4 * C))
    simpa using hdiff.add hsum

/-- **Sparse random graphs are locally Poisson Galton–Watson trees, independent at distinct
vertices.** Let `n p n → c` and let `e n` place `m` distinct roots in `Fin (n + 1)`. The values of
the depth-`l` recursion at the roots in `G(n + 1, p (n + 1))` converge to independent copies of the
`l`-th iterate of the recursive distributional equation with `Poisson c` many children. -/
theorem tendsto_integral_selfAvoidingRecursion_binomialRandom (hg : Measurable (uncurry g))
    {c : ℝ≥0} {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {m : ℕ}
    (e : ∀ n, Fin m → Fin (n + 1)) (he : ∀ᶠ n in atTop, Injective (e n)) (l : ℕ)
    {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω,
        Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ (e n j))
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ y, Φ y ∂Measure.pi fun _ : Fin m =>
        (fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
          (Measure.infinitePi fun _ : ℕ => ν)).map
            fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[l] (Measure.dirac m₀))) := by
  have hcore := tendsto_rootMean_inl (ρ := ρ) (m₀ := m₀) hg c l (fun k => p (k + m))
    (tendsto_natCast_mul_comp_add hp m) m Φ hΦ C hC
  have hshift : Tendsto (fun n : ℕ => n + 1 - m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + m, fun n hn => by omega⟩
  have key : Tendsto (fun n => rootMean ρ g m₀ (V := Fin m ⊕ Fin (n + 1 - m)) (p (n + 1)) l
      Sum.inl Φ) atTop (𝓝 (∫ y, Φ y ∂Measure.pi fun _ : Fin m =>
        (fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
          (Measure.infinitePi fun _ : ℕ => ν)).map
            fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[l] (Measure.dirac m₀))) := by
    refine (hcore.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    simp only [Function.comp_apply]
    rw [Nat.sub_add_cancel (by omega)]
  refine key.congr' (he.mono fun n hn => ?_)
  have := rootMean_eq_inl (ρ := ρ) (m₀ := m₀) hg (⟨e n, hn⟩ : Fin m ↪ Fin (n + 1)) (p (n + 1)) l hΦ
  rw [Fintype.card_fin] at this
  exact this.symm

end SimpleGraph
