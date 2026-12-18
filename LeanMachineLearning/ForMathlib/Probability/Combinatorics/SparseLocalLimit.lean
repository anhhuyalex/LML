/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.Scheffe
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SelfAvoidingRecursion
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import Mathlib.Probability.Distributions.Poisson.Basic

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
  set F : SimpleGraph W → ℝ := fun H => ∫ ω : W → Ω,
    Φ (fun j => H.selfAvoidingRecursion (fun w => g (ω w)) m₀ l ∅ (e j))
      ∂(Measure.pi fun _ => ρ) with hF
  have hmarks := Measure.map_pi_comp_injective (fun _ : V => ρ) τ.injective
  have hinner : ∀ G : SimpleGraph V, ∫ ω : V → Ω,
      Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ ((τ ∘ e) j))
        ∂(Measure.pi fun _ => ρ) = F (G.comap τ.toEmbedding) := fun G => by
    have hm : Measurable fun ω : V → Ω => fun w => ω (τ w) :=
      .of_eval fun w => measurable_pi_apply (τ w)
    simp only [hF, Function.comp_apply, hτ G]
    rw [← hmarks]
    exact (integral_map hm.aemeasurable
      (hΦ.comp (measurable_values hg _ l e)).aestronglyMeasurable).symm
  simp only [rootMean, hinner, ← hF]
  rw [← map_comap_binomialRandom (p := p) τ.toEmbedding,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]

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

omit [MeasurableAdd₂ M] in
/-- A bounded function has a bounded mean. -/
private theorem abs_integral_le_of_forall_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h x))

omit [MeasurableSpace M] [MeasurableAdd₂ M] in
private theorem abs_rootMean_le {V α : Type*} [Fintype V] (p : I) (l : ℕ) (e : α → V)
    {Φ : (α → M) → ℝ} {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) : |rootMean ρ g m₀ p l e Φ| ≤ C :=
  abs_integral_le_of_forall_abs_le fun _ => abs_integral_le_of_forall_abs_le fun _ => hC _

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
  abs_integral_le_of_forall_abs_le fun _ => hC _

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
  have hFm : Measurable F := by
    have hs : Measurable fun q : ℕ × (ℕ → M) => ∑ i ∈ range q.1, q.2 i :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_sum (range n) fun i _ => measurable_pi_apply i
    exact hg.comp ((measurable_snd.comp measurable_fst).prodMk
      (hs.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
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
        ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν := by
    intro d
    -- the children used by the roots are independent copies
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
    have hswap : ∫ ω, ∫ y, Ψ d ω y ∂Measure.pi (fun _ => ν') ∂Measure.pi (fun _ => ρ) =
        ∫ y, ∫ ω, Ψ d ω y ∂Measure.pi (fun _ => ρ) ∂Measure.pi fun _ => ν' := by
      exact integral_integral_swap (.of_bound (hΨd d).aestronglyMeasurable C
        (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hC _)))
    have hym : Measurable fun y : Fin m → ℕ → M =>
        ∫ ω, Ψ d ω y ∂Measure.pi fun _ => ρ :=
      ((hΨd d).stronglyMeasurable.integral_prod_left'
        (μ := Measure.pi fun _ : Fin m => ρ)).measurable
    rw [hswap, hpi, integral_map hcurry.aemeasurable hym.aestronglyMeasurable, ← hrestr,
      integral_map hrm.aemeasurable
        (measurable_childTest hg hΦ d).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hΨ, hsum]
  rw [hstep, integral_prod _ hint, integral_prod _ hint.integral_prod_left,
    integral_countable hint.integral_prod_left.integral_prod_left]
  exact tsum_congr fun d => congrArg _ (hfix d)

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
      classical
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.dirac_apply' _ (.univ_pi hs)]
      simp_rw [Measure.dirac_apply' _ (hs _), Set.indicator_apply, Set.mem_univ_pi, Pi.one_apply]
      rw [prod_boole]
      simp
    rw [Function.iterate_zero_apply, h,
      integral_dirac' _ _ hΦ.stronglyMeasurable]
    simp [rootMean]
  | succ l ih =>
    intro p hp m Φ hΦ C hC
    set T := fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
      (Measure.infinitePi fun _ : ℕ => ν)).map
        fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i) with hT
    set ν := T^[l] (Measure.dirac m₀) with hν
    have hTm : ∀ μ : Measure M, IsProbabilityMeasure μ → IsProbabilityMeasure (T μ) := by
      intro μ _
      have hs : Measurable fun q : ℕ × (ℕ → M) => ∑ i ∈ range q.1, q.2 i :=
        measurable_from_prod_countable_right fun n =>
          Finset.measurable_sum (range n) fun i _ => measurable_pi_apply i
      exact (Measure.isProbabilityMeasure_map_iff (hg.comp ((measurable_snd.comp
        measurable_fst).prodMk (hs.comp ((measurable_fst.comp measurable_fst).prodMk
          measurable_snd)))).aemeasurable).2 inferInstance
    have hνp : IsProbabilityMeasure ν := by
      have : ∀ k, IsProbabilityMeasure (T^[k] (Measure.dirac m₀)) := fun k => by
        induction k with
        | zero => exact Measure.dirac.isProbabilityMeasure
        | succ k ihk => rw [iterate_succ_apply']; exact hTm _ ihk
      exact this l
    have h0C : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => 0)
    have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
      have := hp.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [Function.comp_apply]
      field_simp
    -- the value of the neighbours, for given numbers of neighbours
    set B : ℕ → (Fin m → ℕ) → ℝ := fun n d =>
      if ∑ j, d j ≤ n then rootMean ρ g m₀ (V := Fin (∑ j, d j) ⊕ Fin (n - ∑ j, d j)) (p n) l
        Sum.inl (childTest ρ g Φ d) else 0 with hB
    have hBC : ∀ n d, |B n d| ≤ C := fun n d => by
      simp only [hB]
      split_ifs
      · exact abs_rootMean_le _ _ _ (abs_childTest_le hC d)
      · simpa using h0C
    have hBlim : ∀ d, Tendsto (fun n => B n d) atTop
        (𝓝 (∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν)) := by
      intro d
      set K := ∑ j, d j with hK
      have hpK : Tendsto (fun k : ℕ => (k : ℝ) * p (k + K)) atTop (𝓝 c) := by
        have h1 := hp.comp (tendsto_add_atTop_nat K)
        have h2 := (hp0.comp (tendsto_add_atTop_nat K)).const_mul (K : ℝ)
        rw [mul_zero] at h2
        have := h1.sub h2
        rw [sub_zero] at this
        refine this.congr fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add]
        ring
      have := ih (fun k => p (k + K)) hpK K (childTest ρ g Φ d) (measurable_childTest hg hΦ d) C
        (abs_childTest_le hC d)
      refine (tendsto_add_atTop_iff_nat K).1 (this.congr fun k => ?_)
      have key : ∀ n, n = k → rootMean ρ g m₀ (V := Fin K ⊕ Fin n) (p (k + K)) l Sum.inl
          (childTest ρ g Φ d) = rootMean ρ g m₀ (V := Fin K ⊕ Fin k) (p (k + K)) l Sum.inl
          (childTest ρ g Φ d) := by
        rintro n rfl
        rfl
      simp only [hB, ← hK, ite_eq_left (Nat.le_add_left K k)]
      exact (key _ (Nat.add_sub_cancel k K)).symm
    -- the numbers of neighbours of the roots are independent binomial variables
    set bin : ℕ → Measure ℕ := fun n => (setBer((Set.univ : Set (Fin n)), p n)).map Set.ncard
      with hbin
    have hbinp : ∀ n, IsProbabilityMeasure (bin n) := fun n =>
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        inferInstance
    have hbin_lim : ∀ k, Tendsto (fun n => (bin n).real {k}) atTop
        (𝓝 ((poissonMeasure c).real {k})) := by
      intro k
      rw [poissonMeasure_real_singleton]
      refine (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hp).congr fun n => ?_
      have h1 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.2 (p n).2.2
      have h0 : 0 ≤ (p n : ℝ) := (p n).2.1
      rw [hbin, measureReal_def, map_ncard_setBernoulli_singleton Set.finite_univ,
        Set.ncard_univ, Nat.card_fin, ENNReal.toReal_ofReal (by positivity)]
    set w : ℕ → (Fin m → ℕ) → ℝ := fun n d => (Measure.pi fun _ : Fin m => bin n).real {d}
      with hw
    have hwsum : ∀ (μ : Measure (Fin m → ℕ)) [IsProbabilityMeasure μ],
        HasSum (fun d => μ.real {d}) 1 := fun μ _ => by
      have h : ∑' d, μ {d} = 1 := by
        have := μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
        simpa using this
      have h2 := ENNReal.hasSum_toReal (f := fun d => μ {d}) (by rw [h]; exact ENNReal.one_ne_top)
      rwa [← ENNReal.tsum_toReal_eq fun d => measure_ne_top μ {d}, h, ENNReal.toReal_one] at h2
    have hsum : Tendsto (fun n => ∑' d, w n d * B n d) atTop
        (𝓝 (∑' d : Fin m → ℕ, (Measure.pi fun _ : Fin m => poissonMeasure c).real {d} *
          ∫ z, childTest ρ g Φ d z ∂Measure.pi fun _ => ν)) := by
      refine tendsto_tsum_mul_of_tendsto_of_hasSum_one (C := C) (fun n d => measureReal_nonneg)
        (fun n => hwsum _) (hwsum _) (fun d => ?_) hBC hBlim
      simp only [hw, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact tendsto_finsetProd _ fun j _ => hbin_lim (d j)
    rw [iterate_succ_apply', ← hν, hT,
      integral_pi_map_eq_tsum hg c ν hΦ hC]
    -- the error: two roots at distance at most `l + 2`
    set A : ∀ n, Set (SimpleGraph (Fin m ⊕ Fin n)) := fun n =>
      ⋃ jj ∈ (univ : Finset (Fin m)).offDiag,
        {G | G.edist (.inl jj.1) (.inl jj.2) ≤ (l + 2 : ℕ)} with hA
    have hAlim : Tendsto (fun n => G(Fin m ⊕ Fin n, p n).real (A n)) atTop (𝓝 0) := by
      have hbound : ∀ n, G(Fin m ⊕ Fin n, p n).real (A n) ≤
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
    have herr : ∀ n, |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ -
        ∑' d, w n d * B n d| ≤ 4 * C * G(Fin m ⊕ Fin n, p n).real (A n) := by
      intro n
      classical
      -- the edges at the roots, and the rest of the graph
      set cross : SimpleGraph (Fin m ⊕ Fin n) → (Fin m × Fin n → Prop) :=
        fun G ab => G.Adj (.inl ab.1) (.inr ab.2) with hcross
      set S : (Fin m × Fin n → Prop) → Fin m → Finset (Fin n) :=
        fun X j => {b | X (j, b)} with hS
      set Ψ : (Fin m × Fin n → Prop) → SimpleGraph (Fin n) → (Fin m ⊕ Fin n → Ω) → ℝ :=
        fun X H ω => Φ fun j => g (ω (.inl j))
          (∑ b ∈ S X j, H.selfAvoidingRecursion (fun b => g (ω (.inr b))) m₀ l ∅ b) with hΨ
      set F : (Fin m × Fin n → Prop) → ℝ := fun X =>
        ∫ H, ∫ ω, Ψ X H ω ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p n) with hF
      set dX : (Fin m × Fin n → Prop) → Fin m → ℕ := fun X j => #(S X j) with hdX
      set μX : Measure (Fin m × Fin n → Prop) :=
        Measure.infinitePi fun _ => Ber(True, False, p n) with hμX
      set Dis : (Fin m × Fin n → Prop) → Prop := fun X =>
        ∀ j j', j ≠ j' → Disjoint (S X j) (S X j') with hDis
      -- on the good event the recursion goes through the neighbours of the roots
      have hgood : ∀ G ∉ A n, ∀ ω : Fin m ⊕ Fin n → Ω,
          Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ (l + 1) ∅ (.inl j)) =
            Ψ (cross G) (G.comap Sum.inr) ω := by
        intro G hG ω
        have hfar : ∀ j j', j ≠ j' → ((l + 2 : ℕ) : ℕ∞) < G.edist (.inl j) (.inl j') := by
          intro j j' hne
          refine lt_of_not_ge fun h => hG (Set.mem_iUnion₂.2 ⟨(j, j'), ?_, h⟩)
          simpa using hne
        refine congrArg Φ (funext fun j => ?_)
        rw [selfAvoidingRecursion_succ]
        refine congrArg (g (ω (.inl j))) ?_
        have hnb : ({k | G.Adj (.inl j) k ∧ k ∉ (∅ : Finset (Fin m ⊕ Fin n))} :
            Finset (Fin m ⊕ Fin n)) = (S (cross G) j).map .inr := by
          ext k
          rcases k with j' | b
          · simp only [mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true,
              Finset.mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
              iff_false]
            intro hadj
            have hne : j ≠ j' := fun h => hadj.ne (congrArg Sum.inl h)
            have h1 := hfar j j' hne
            rw [edist_eq_one_iff_adj.2 hadj] at h1
            exact absurd h1 (not_lt.2 (by exact_mod_cast (by omega : 1 ≤ l + 2)))
          · simp [hS, hcross]
        rw [hnb, sum_map]
        refine sum_congr rfl fun b hb => ?_
        have hadj : G.Adj (.inl j) (.inr b) := by simpa [hS, hcross] using hb
        set R : Finset (Fin m ⊕ Fin n) := univ.map .inl with hR
        have hjR : insert (Sum.inl j : Fin m ⊕ Fin n) ∅ ⊆ R := by simp [hR]
        have h1 := G.selfAvoidingRecursion_eq_of_lt_edist (fun v => g (ω v)) m₀ l hjR
          (v := .inr b) fun r hr hrj => by
          obtain ⟨j', -, rfl⟩ := mem_map.1 hr
          have hne : j ≠ j' := fun h => hrj (by simp [h])
          have h2 := hfar j j' hne
          have h3 : G.edist (.inl j) (.inl j') ≤ 1 + G.edist (.inr b) (.inl j') := by
            refine (G.edist_triangle (v := .inr b)).trans_eq ?_
            rw [edist_eq_one_iff_adj.2 hadj]
          have h4 := h2.trans_le h3
          rw [show ((l + 2 : ℕ) : ℕ∞) = ((l + 1 : ℕ) : ℕ∞) + 1 by push_cast; ring,
            add_comm (1 : ℕ∞)] at h4
          exact lt_trans (by exact_mod_cast Nat.lt_succ_self l)
            ((ENat.add_lt_add_iff_right ENat.one_ne_top).1 h4)
        rw [Function.Embedding.inr_apply, h1]
        exact G.selfAvoidingRecursion_eq_comap (fun v => g (ω v)) m₀ .inr l (A := R) (B := ∅)
          (fun x => by rcases x with a | b <;> simp [hR]) (notMem_empty b)
      -- the split of the graph into the edges at the roots and the rest
      have hlaw : G(Fin m ⊕ Fin n, p n).map (fun G => (cross G, G.comap Sum.inr)) =
          μX.prod G(Fin n, p n) := map_adj_comap_binomialRandom
      have hsplitm : Measurable fun G : SimpleGraph (Fin m ⊕ Fin n) =>
          (cross G, G.comap Sum.inr) := measurable_of_countable _
      set T' : (Fin m × Fin n → Prop) × SimpleGraph (Fin n) → ℝ := fun q =>
        ∫ ω, Ψ q.1 q.2 ω ∂Measure.pi fun _ => ρ with hT'
      have hT'm : Measurable T' := measurable_of_countable _
      have hT'C : ∀ q, |T' q| ≤ C := fun q => abs_integral_le_of_forall_abs_le fun _ => hC _
      have hFC : ∀ X, |F X| ≤ C := fun X => abs_integral_le_of_forall_abs_le fun H => hT'C (X, H)
      have h1 : |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ -
          ∫ X, F X ∂μX| ≤ 2 * C * G(Fin m ⊕ Fin n, p n).real (A n) := by
        have h2 : ∫ X, F X ∂μX =
            ∫ G, T' (cross G, G.comap Sum.inr) ∂G(Fin m ⊕ Fin n, p n) := by
          rw [← integral_map hsplitm.aemeasurable hT'm.aestronglyMeasurable, hlaw,
            integral_prod _ (integrable_of_forall_abs_le hT'm hT'C)]
        rw [h2, rootMean, ← integral_sub (.of_finite) (.of_finite)]
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (μ := G(Fin m ⊕ Fin n, p n)) (.of_finite)
          (((integrable_const (2 * C)).indicator (s := A n) (Set.toFinite _).measurableSet))
          fun G => ?_).trans_eq ?_
        · by_cases hG : G ∈ A n
          · rw [Set.indicator_of_mem hG, two_mul]
            exact (abs_sub _ _).trans (add_le_add
              (abs_integral_le_of_forall_abs_le fun _ => hC _) (hT'C _))
          · rw [Set.indicator_of_notMem hG]
            simp only [hT', hgood G hG, sub_self, abs_zero, le_refl]
        · rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm]
      -- for disjoint neighbourhoods the value only depends on their sizes
      have hFB : ∀ X, Dis X → F X = B n (dX X) := by
        intro X hX
        set d := dX X with hd
        have hdisj : (Set.univ : Set (Fin m)).PairwiseDisjoint (S X) := fun j _ j' _ h => hX j j' h
        have hKn : ∑ j, d j ≤ n := by
          have := card_le_univ (univ.biUnion (S X))
          rw [card_biUnion (by simpa using hdisj), Fintype.card_fin] at this
          exact this
        set ι : Fin (∑ j, d j) → Fin n := fun x =>
          (S X (finSigmaFinEquiv.symm x).1).equivFin.symm (finSigmaFinEquiv.symm x).2 with hι
        have hmemS : ∀ x, ι x ∈ S X (finSigmaFinEquiv.symm x).1 := fun x => by
          simp only [hι]
          exact Subtype.prop _
        have hinj : Injective ι := by
          intro x y h
          apply finSigmaFinEquiv.symm.injective
          have hx := hmemS x
          have hy := hmemS y
          rw [h] at hx
          have h1 : (finSigmaFinEquiv.symm x).1 = (finSigmaFinEquiv.symm y).1 := by
            by_contra hne
            exact Finset.disjoint_left.1 (hX _ _ hne) hx hy
          have key : ∀ a b : (j : Fin m) × Fin (d j), a.1 = b.1 →
              (((S X a.1).equivFin.symm a.2 : Fin n) = (S X b.1).equivFin.symm b.2) → a = b := by
            rintro ⟨j, i⟩ ⟨j', i'⟩ h1 h2
            dsimp only at h1
            subst h1
            have := (S X j).equivFin.symm.injective (Subtype.ext h2)
            subst this
            rfl
          exact key _ _ h1 h
        have hsumS : ∀ (j : Fin m) (f : Fin n → M),
            ∑ b ∈ S X j, f b = ∑ i : Fin (d j), f (ι (finSigmaFinEquiv ⟨j, i⟩)) := by
          intro j f
          rw [← sum_coe_sort]
          refine (Fintype.sum_equiv (S X j).equivFin.symm _ _ fun i => ?_).symm
          have h : ∀ a : (j : Fin m) × Fin (d j), a = ⟨j, i⟩ →
              ((S X a.1).equivFin.symm a.2 : Fin n) = (S X j).equivFin.symm i := by
            rintro a rfl
            rfl
          exact congrArg f (h _ (Equiv.symm_apply_apply _ _))
        have hroot : F X = rootMean ρ g m₀ (p n) l (⟨ι, hinj⟩ : Fin (∑ j, d j) ↪ Fin n)
            (childTest ρ g Φ d) := by
          refine integral_congr_ae (ae_of_all _ fun H => ?_)
          have hmp := measurePreserving_sumPiEquivProdPi
            (X := fun _ : Fin m ⊕ Fin n => Ω) fun _ => ρ
          set Θ : (Fin m → Ω) × (Fin n → Ω) → ℝ := fun q =>
            Φ fun j => g (q.1 j) (∑ b ∈ S X j,
              H.selfAvoidingRecursion (fun b => g (q.2 b)) m₀ l ∅ b) with hΘ
          have hrec : ∀ b : Fin n, Measurable fun ω : Fin n → Ω =>
              H.selfAvoidingRecursion (fun b => g (ω b)) m₀ l ∅ b := fun b =>
            (measurable_pi_apply b).comp (measurable_values hg H l id)
          have hΘm : Measurable Θ := hΦ.comp (.of_eval fun j => measurable_node hg
            ((measurable_pi_apply j).comp measurable_fst)
            (Finset.measurable_sum _ fun b _ => (hrec b).comp measurable_snd))
          have hΘi : Integrable Θ ((Measure.pi fun _ : Fin m => ρ).prod
              (Measure.pi fun _ : Fin n => ρ)) := integrable_of_forall_abs_le hΘm fun _ => hC _
          calc ∫ ω, Ψ X H ω ∂Measure.pi (fun _ => ρ)
              = ∫ q, Θ q ∂(Measure.pi fun _ : Fin m => ρ).prod (Measure.pi fun _ : Fin n => ρ) := by
                rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
                  hΘm.aestronglyMeasurable]
                rfl
            _ = ∫ ω', ∫ ω, Θ (ω, ω') ∂(Measure.pi fun _ => ρ) ∂Measure.pi fun _ => ρ :=
                integral_prod_symm _ hΘi
            _ = _ := by
                refine integral_congr_ae (ae_of_all _ fun ω' => ?_)
                refine integral_congr_ae (ae_of_all _ fun ω => ?_)
                simp only [hΘ, hsumS, Function.Embedding.coeFn_mk]
        rw [hroot, rootMean_eq_inl hg _ (p n) l (measurable_childTest hg hΦ d), Fintype.card_fin]
        simp only [hB, ite_eq_left hKn]
      -- the roots rarely share a neighbour
      have hnd : μX.real {X | ¬Dis X} ≤ G(Fin m ⊕ Fin n, p n).real (A n) := by
        have h2 : μX = G(Fin m ⊕ Fin n, p n).map cross := by
          have := congrArg (fun μ => Measure.map Prod.fst μ) hlaw
          simp only [Measure.map_map measurable_fst hsplitm] at this
          rw [Measure.map_fst_prod, measure_univ, one_smul] at this
          exact this.symm
        rw [h2, map_measureReal_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
        refine measureReal_mono (fun G hG => ?_) (measure_ne_top _ _)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hDis] at hG
        push Not at hG
        obtain ⟨j, j', hne, hnot⟩ := hG
        obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 hnot
        have e1 : G.Adj (.inl j) (.inr b) := by simpa [hS, hcross] using hb
        have e2 : G.Adj (.inr b) (.inl j') := by
          have : G.Adj (.inl j') (.inr b) := by simpa [hS, hcross] using hb'
          exact this.symm
        refine Set.mem_iUnion₂.2 ⟨(j, j'), by simpa using hne, ?_⟩
        refine (edist_le (Walk.cons e1 (Walk.cons e2 Walk.nil))).trans ?_
        exact_mod_cast (by simp : (Walk.cons e1 (Walk.cons e2 Walk.nil)).length ≤ l + 2)
      have h3 : |∫ X, F X ∂μX - ∫ X, B n (dX X) ∂μX| ≤
          2 * C * G(Fin m ⊕ Fin n, p n).real (A n) := by
        have hFm : Measurable F := measurable_of_countable _
        have hBm : Measurable fun X => B n (dX X) := measurable_of_countable _
        rw [← integral_sub (integrable_of_forall_abs_le hFm hFC)
          (integrable_of_forall_abs_le hBm fun X => hBC n _)]
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (μ := μX) (.of_finite)
          (((integrable_const (2 * C)).indicator (s := {X | ¬Dis X})
            (Set.toFinite _).measurableSet)) fun X => ?_).trans ?_
        · by_cases hX : Dis X
          · rw [Set.indicator_of_notMem (by simpa using hX), hFB X hX, sub_self, abs_zero]
          · rw [Set.indicator_of_mem (by simpa using hX), two_mul]
            exact (abs_sub _ _).trans (add_le_add (hFC _) (hBC _ _))
        · rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hnd (by positivity)
      -- the law of the numbers of neighbours
      have h4 : ∫ X, B n (dX X) ∂μX = ∑' d, w n d * B n d := by
        have hdm : Measurable dX := measurable_of_countable _
        have hlawd : μX.map dX = Measure.pi fun _ : Fin m => bin n := by
          have hcur : (Measure.infinitePi fun _ : Fin m × Fin n =>
              Ber(True, False, p n)).map (fun X j b => X (j, b)) =
              Measure.pi fun _ : Fin m => Measure.infinitePi fun _ : Fin n =>
                Ber(True, False, p n) := by
            rw [← Measure.infinitePi_eq_pi]
            exact Measure.infinitePi_map_curry
              (fun (_ : Fin m) (_ : Fin n) => Ber(True, False, p n))
          have hone : (Measure.infinitePi fun _ : Fin n => Ber(True, False, p n)).map
              (fun q => Set.ncard {b | q b}) = bin n := by
            have hu : (fun _ : Fin n => Ber(True, False, p n)) =
                fun b : Fin n => Ber(b ∈ (Set.univ : Set (Fin n)), False, p n) := by
              simp
            rw [hbin, hu]
            change _ = Measure.map Set.ncard setBer((Set.univ : Set (Fin n)), p n)
            have hset : Measurable fun q : Fin n → Prop => {i | q i} :=
              MeasurableEquiv.setOfPred.measurable
            rw [setBernoulli_eq_map, Measure.map_map (measurable_of_countable _) hset]
            rfl
          have hfac : dX = (fun x : Fin m → Fin n → Prop => fun j => Set.ncard {b | x j b}) ∘
              fun X j b => X (j, b) := by
            funext X j
            simp only [hdX, hS, Function.comp_apply]
            rw [← Set.ncard_coe_finset, coe_filter_univ]
          rw [hμX, hfac, ← Measure.map_map (measurable_of_countable _)
            (measurable_of_countable _), hcur,
            Measure.pi_map_pi (f := fun _ : Fin m => fun q : Fin n → Prop => Set.ncard {b | q b})
              fun _ => (measurable_of_countable _).aemeasurable]
          simp only [hone]
        have hBn : Measurable (B n) := measurable_of_countable _
        rw [← integral_map hdm.aemeasurable hBn.aestronglyMeasurable, hlawd,
          integral_countable (integrable_of_forall_abs_le hBn (hBC n))]
        rfl
      rw [h4] at h3
      calc |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ - ∑' d, w n d * B n d|
          ≤ |rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ - ∫ X, F X ∂μX| +
              |∫ X, F X ∂μX - ∑' d, w n d * B n d| := abs_sub_le _ _ _
        _ ≤ 4 * C * G(Fin m ⊕ Fin n, p n).real (A n) := by linarith
    have hdiff : Tendsto (fun n => rootMean ρ g m₀ (V := Fin m ⊕ Fin n) (p n) (l + 1) Sum.inl Φ -
        ∑' d, w n d * B n d) atTop (𝓝 0) := by
      refine squeeze_zero_norm herr ?_
      simpa using hAlim.const_mul (4 * C)
    simpa using hdiff.add hsum

/-- **Sparse random graphs are locally Poisson Galton–Watson trees, independent at distinct
vertices.** Let `n p n → c` and let `e n` place `m` distinct roots in `Fin n`. The values of the
depth-`l` recursion at the roots converge to independent copies of the `l`-th iterate of the
recursive distributional equation with `Poisson c` many children. -/
theorem tendsto_integral_selfAvoidingRecursion_binomialRandom (hg : Measurable (uncurry g))
    {c : ℝ≥0} {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {m : ℕ}
    (e : ∀ n, Fin m → Fin n) (he : ∀ᶠ n in atTop, Injective (e n)) (l : ℕ)
    {Φ : (Fin m → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin n → Ω,
        Φ (fun j => G.selfAvoidingRecursion (fun v => g (ω v)) m₀ l ∅ (e n j))
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p n)) atTop
      (𝓝 (∫ y, Φ y ∂Measure.pi fun _ : Fin m =>
        (fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
          (Measure.infinitePi fun _ : ℕ => ν)).map
            fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[l] (Measure.dirac m₀))) := by
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    have := hp.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [Function.comp_apply]
    field_simp
  have hpm : Tendsto (fun k : ℕ => (k : ℝ) * p (k + m)) atTop (𝓝 c) := by
    have h1 := hp.comp (tendsto_add_atTop_nat m)
    have h2 := (hp0.comp (tendsto_add_atTop_nat m)).const_mul (m : ℝ)
    rw [mul_zero] at h2
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add]
    ring
  have hcore := tendsto_rootMean_inl (ρ := ρ) (m₀ := m₀) hg c l (fun k => p (k + m)) hpm m Φ hΦ C hC
  have key : Tendsto (fun n => rootMean ρ g m₀ (V := Fin m ⊕ Fin (n - m)) (p n) l Sum.inl Φ)
      atTop (𝓝 (∫ y, Φ y ∂Measure.pi fun _ : Fin m =>
        (fun ν : Measure M => (((poissonMeasure c).prod ρ).prod
          (Measure.infinitePi fun _ : ℕ => ν)).map
            fun q => g q.1.2 (∑ i ∈ range q.1.1, q.2 i))^[l] (Measure.dirac m₀))) :=
    (tendsto_add_atTop_iff_nat m).1 (hcore.congr fun k => by rw [Nat.add_sub_cancel])
  refine key.congr' (he.mono fun n hn => ?_)
  have := rootMean_eq_inl (ρ := ρ) (m₀ := m₀) hg (⟨e n, hn⟩ : Fin m ↪ Fin n) (p n) l hΦ
  rw [Fintype.card_fin] at this
  exact this.symm

end SimpleGraph
