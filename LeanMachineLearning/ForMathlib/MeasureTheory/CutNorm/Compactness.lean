/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.Counting
public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.Regularity
public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.WeakLimit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The compactness theorem of Lovász and Szegedy for the cut norm

Let `W N (x, y)`, `N = 0, 1, …`, be functions of two variables on products of standard Borel
probability spaces, with values in a compact metrizable space `X`. After measure preserving changes
of the two variables, a subsequence converges in the cut norm. The limit is described by one
function `U ((u, v), x)` on `[0, 1]³` with values in `X`: for every continuous function `g` on `X`,
the functions `g ∘ W N` converge to the average of `g (U ((u, v), x))` over the last variable. The
last variable describes the oscillations of `W N` that do not vanish in the limit. In general, it is
not possible to have a limit without it.

The proof uses the weak regularity lemma for a countable dense set of functions `g` and for all
precisions at the same time. It gives codes of the points `x` and `y`, which are sequences of words
in finite alphabets. The alphabets do not depend on `N`, so the space of codes is compact, and the
laws of the triples (code of `x`, code of `y`, value `W N (x, y)`) have a weak limit along a
subsequence. The conditional law of the value under the limit law defines `U`. The cut norm is
determined by continuous test functions of the codes, so the precision of the regularity lemma is
preserved in the limit, and the change of variables is given by measure preserving maps that respect
finitely many codes. No nested partitions and no martingales are necessary.

## Main results

* `exists_strictMono_tendsto_cutNorm`: the compactness theorem.
* `exists_strictMono_tendsto_cutNorm_pow`: the case of values in `[0, 1]` with the powers of `W N`,
  which is the form of the theorem in the book of Panchenko for functions of two variables.
* `exists_strictMono_tendsto_integral_prod`: the joint moments of the sampled arrays converge along
  the subsequence to the joint moments of the array `U ((u r, v c), x r c)`.
* `exists_measurePreserving_tendsto_cutNorm`: if the codes and the values converge in law, there are
  changes of variables that work for all continuous functions of the values at the same time.
* `fst_eq_prod_of_tendsto_codes`: the law of the pair of codes in the limit is a product.

## References

* [L. Lovász, B. Szegedy, *Limits of dense graph sequences*, JCTB 96, 2006].
* [L. Lovász, B. Szegedy, *Szemerédi's lemma for the analyst*, GAFA 17, 2007].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem A.2.
-/

@[expose] public section

open Filter ProbabilityTheory TopologicalSpace
open scoped unitInterval Topology ENNReal

namespace MeasureTheory

/-- The space of the codes: for every `j = (k, m)` a word of length `m + 1`. -/
local macro "Codes" : term => `(∀ j : ℕ × ℕ, Fin (j.2 + 1) → Bool)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] {α β : ℕ → Type*} [∀ N, MeasurableSpace (α N)] [∀ N, MeasurableSpace (β N)]
  {μ : ∀ N, Measure (α N)} {ν : ∀ N, Measure (β N)} [∀ N, IsProbabilityMeasure (μ N)]
  [∀ N, IsProbabilityMeasure (ν N)] {W : ∀ N, α N × β N → X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- A compact metrizable space is Polish. -/
private theorem polishSpace_of_compactSpace_of_metrizableSpace : PolishSpace X := by
  let _ := metrizableSpaceMetric X
  infer_instance

/-- **The codes and their limit.** Let `h k` be continuous functions on `X` with values in `[0, 1]`.
The regularity lemma for `h k ∘ W N` with the precision `2 / √(m + 1)` gives the component `(k, m)`
of the codes `a N` and `b N`. Along a subsequence, the laws `L` of the codes and of the values of
`W N` converge weakly, and the functions `h k ∘ W N` are close to functions `G (k, m)` of the codes
that do not depend on `N`. -/
theorem exists_codes_tendsto (hW : ∀ N, Measurable (W N)) (h : ℕ → C(X, I)) :
    ∃ (a : ∀ N, α N → Codes)
      (b : ∀ N, β N → Codes)
      (G : ∀ j : ℕ × ℕ, (Fin (j.2 + 1) → Bool) × (Fin (j.2 + 1) → Bool) → I) (φ : ℕ → ℕ)
      (L : ℕ → ProbabilityMeasure ((Codes × Codes) × X))
      (P : ProbabilityMeasure ((Codes × Codes) × X)),
      (∀ N, Measurable (a N)) ∧ (∀ N, Measurable (b N)) ∧ StrictMono φ ∧
      (∀ i, (L i : Measure ((Codes × Codes) × X)) = ((μ (φ i)).prod (ν (φ i))).map
          fun z => ((a (φ i) z.1, b (φ i) z.2), W (φ i) z)) ∧
      Tendsto L atTop (𝓝 P) ∧
      ∀ j : ℕ × ℕ, ∀ δ > 0, ∀ᶠ i in atTop, cutNorm (μ (φ i)) (ν (φ i))
        (fun z => (h j.1 (W (φ i) z) : ℝ) - G j (a (φ i) z.1 j, b (φ i) z.2 j)) ≤
          2 / √(j.2 + 1) + δ := by
  have h1 : ∀ N (j : ℕ × ℕ), ∃ (a : α N → Fin (j.2 + 1) → Bool) (b : β N → Fin (j.2 + 1) → Bool)
      (H : (Fin (j.2 + 1) → Bool) × (Fin (j.2 + 1) → Bool) → I), Measurable a ∧ Measurable b ∧
      cutNorm (μ N) (ν N) (fun z => (h j.1 (W N z) : ℝ) - H (a z.1, b z.2)) ≤ 2 / √(j.2 + 1) :=
    fun N j => by
      simpa using exists_cutNorm_sub_comp_le (μ := μ N) (ν := ν N)
        ((h j.1).continuous.measurable.comp (hW N)) j.2.succ_pos
  choose a b H ha hb hH using h1
  have ha' : ∀ N, Measurable fun x j => a N j x := fun N => .of_eval fun j => ha N j
  have hb' : ∀ N, Measurable fun y j => b N j y := fun N => .of_eval fun j => hb N j
  let L : ℕ → ProbabilityMeasure ((Codes × Codes) × X) := fun N =>
    ⟨((μ N).prod (ν N)).map fun z => (((fun j => a N j z.1), fun j => b N j z.2), W N z),
      inferInstance⟩
  obtain ⟨φ₁, P, hφ₁, -, hP⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one
    isCompact_univ L fun N => measure_univ
  obtain ⟨G, φ₂, hφ₂, hG⟩ := CompactSpace.tendsto_subseq fun i => H (φ₁ i)
  refine ⟨fun N x j => a N j x, fun N y j => b N j y, G, φ₁ ∘ φ₂, L ∘ φ₁ ∘ φ₂, P, ha', hb',
    hφ₁.comp hφ₂, fun i => rfl, hP.comp hφ₂.tendsto_atTop, fun j δ hδ => ?_⟩
  have h2 : ∀ᶠ i in atTop, ∀ c, |(H (φ₁ (φ₂ i)) j c : ℝ) - G j c| ≤ δ :=
    eventually_all.2 fun c => by
      have h3 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hG j) c
      have h4 := ((continuous_subtypeVal.tendsto _).comp h3).sub_const (G j c : ℝ)
      rw [sub_self] at h4
      exact (h4.abs.eventually_le_const (by simpa using hδ)).mono fun i hi => hi
  filter_upwards [h2] with i hi
  set N := φ₁ (φ₂ i)
  have hHm : Measurable fun z : α N × β N => H N j (a N j z.1, b N j z.2) :=
    (measurable_of_finite (H N j)).comp (((ha N j).comp measurable_fst).prodMk
      ((hb N j).comp measurable_snd))
  have hGm : Measurable fun z : α N × β N => G j (a N j z.1, b N j z.2) :=
    (measurable_of_finite (G j)).comp (((ha N j).comp measurable_fst).prodMk
      ((hb N j).comp measurable_snd))
  have hhm : Measurable fun z => h j.1 (W N z) := (h j.1).continuous.measurable.comp (hW N)
  refine (cutNorm_sub_le (integrable_coe_unitInterval hhm) (integrable_coe_unitInterval hHm)
    (integrable_coe_unitInterval hGm)).trans (add_le_add (hH N j) ?_)
  refine (cutNorm_le_integral_norm ((integrable_coe_unitInterval hHm).sub
    (integrable_coe_unitInterval hGm))).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun z => norm_nonneg _) (integrable_const δ)
    (.of_forall fun z => hi _)).trans (by simp)

omit [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
/-- **The codes of the two variables are independent in the limit.** If `L i` is the law of the
codes of `x` and `y` together with the value `W (x, y)`, then its marginals are the laws of the
codes, and the law of the pair of the codes under a weak limit of the laws `L i` is a product. -/
theorem fst_eq_prod_of_tendsto_codes [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hW : ∀ N, Measurable (W N)) {a : ∀ N, α N → Codes} {b : ∀ N, β N → Codes}
    (ha : ∀ N, Measurable (a N)) (hb : ∀ N, Measurable (b N)) {φ : ℕ → ℕ}
    {L : ℕ → ProbabilityMeasure ((Codes × Codes) × X)}
    {P : ProbabilityMeasure ((Codes × Codes) × X)}
    (hL : ∀ i, (L i : Measure ((Codes × Codes) × X)) = ((μ (φ i)).prod (ν (φ i))).map
      fun z => ((a (φ i) z.1, b (φ i) z.2), W (φ i) z)) (hP : Tendsto L atTop (𝓝 P)) :
    (∀ i, (((L i).map fun y => y.1.1 : ProbabilityMeasure Codes) : Measure Codes) =
        (μ (φ i)).map (a (φ i))) ∧
      (∀ i, (((L i).map fun y => y.1.2 : ProbabilityMeasure Codes) : Measure Codes) =
        (ν (φ i)).map (b (φ i))) ∧
      (P : Measure ((Codes × Codes) × X)).fst =
        ((P.map fun y => y.1.1 : ProbabilityMeasure Codes) : Measure Codes).prod
          (P.map fun y => y.1.2 : ProbabilityMeasure Codes) := by
  have hp (i) : (((L i).map fun y => y.1.1 : ProbabilityMeasure Codes) : Measure Codes) =
      (μ (φ i)).map (a (φ i)) := by
    rw [ProbabilityMeasure.toMeasure_map, hL, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (Measure.map_map (ha _) measurable_fst).symm.trans (by rw [measurePreserving_fst.map_eq])
  have hq (i) : (((L i).map fun y => y.1.2 : ProbabilityMeasure Codes) : Measure Codes) =
      (ν (φ i)).map (b (φ i)) := by
    rw [ProbabilityMeasure.toMeasure_map, hL, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (Measure.map_map (hb _) measurable_snd).symm.trans (by rw [measurePreserving_snd.map_eq])
  refine ⟨hp, hq, ?_⟩
  have h1 (i) : (L i).map Prod.fst =
      ((L i).map fun y => y.1.1).prod ((L i).map fun y => y.1.2) := by
    refine Subtype.ext (Eq.trans ?_ (congrArg₂ Measure.prod (hp i) (hq i)).symm)
    rw [Measure.map_prod_map _ _ (ha _) (hb _)]
    exact (congrArg (Measure.map Prod.fst) (hL i)).trans
      (Measure.map_map (by fun_prop) (by fun_prop))
  have h2 : (P : Measure ((Codes × Codes) × X)).map Prod.fst =
      (((P : Measure ((Codes × Codes) × X)).map Prod.fst).map Prod.fst).prod
        (((P : Measure ((Codes × Codes) × X)).map Prod.fst).map Prod.snd) :=
    congrArg Subtype.val (ProbabilityMeasure.eq_prod_of_tendsto
      ((ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_fst).congr h1))
  rwa [Measure.map_map measurable_fst measurable_fst,
    Measure.map_map measurable_snd measurable_fst] at h2

/-- **Approximation of finitely many functions.** There are a subsequence, two laws `p`, `q` on the
space of the codes and a Markov kernel `κ` with the following property. For finitely many of the
functions `h k` and all large `i` there are measure preserving changes of the variables such that
the distances in the cut norm between `h k ∘ W (φ i)` and the function `(s, t) ↦ ∫ h k dκ(s, t)` are
small. -/
theorem exists_forall_eventually_exists_cutNorm_le [∀ N, StandardBorelSpace (α N)]
    [∀ N, StandardBorelSpace (β N)] (hW : ∀ N, Measurable (W N)) (h : ℕ → C(X, I)) :
    ∃ (φ : ℕ → ℕ) (p q : ProbabilityMeasure Codes) (κ : Kernel (Codes × Codes) X),
      StrictMono φ ∧ IsMarkovKernel κ ∧ ∀ K : ℕ, ∀ ε > 0, ∀ᶠ i in atTop,
        ∃ (T : Codes × I → α (φ i)) (T' : Codes × I → β (φ i)),
          MeasurePreserving T ((p : Measure Codes).prod volume) (μ (φ i)) ∧
          MeasurePreserving T' ((q : Measure Codes).prod volume) (ν (φ i)) ∧
          ∀ k < K, cutNorm ((p : Measure Codes).prod volume) ((q : Measure Codes).prod volume)
            (fun z => (h k (W (φ i) (T z.1, T' z.2)) : ℝ) -
              ∫ x, (h k x : ℝ) ∂κ (z.1.1, z.2.1)) ≤ ε := by
  obtain ⟨a, b, G, φ, L, P, ha, hb, hφ, hL, hP, hG⟩ := exists_codes_tendsto (μ := μ) (ν := ν) hW h
  have : Nonempty X := (nonempty_of_isProbabilityMeasure ((μ 0).prod (ν 0))).map (W 0)
  have : PolishSpace X := polishSpace_of_compactSpace_of_metrizableSpace
  let p : ProbabilityMeasure Codes := P.map fun y => y.1.1
  let q : ProbabilityMeasure Codes := P.map fun y => y.1.2
  obtain ⟨hp, hq, hpq⟩ := fst_eq_prod_of_tendsto_codes hW ha hb hL hP
  have hpl : Tendsto (fun i => (L i).map fun y => y.1.1) atTop (𝓝 p) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP (by fun_prop)
  have hql : Tendsto (fun i => (L i).map fun y => y.1.2) atTop (𝓝 q) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP (by fun_prop)
  let κ := (P : Measure ((Codes × Codes) × X)).condKernel
  have hκ : (P : Measure ((Codes × Codes) × X)) = ((p : Measure Codes).prod q) ⊗ₘ κ :=
    hpq ▸ ((P : Measure ((Codes × Codes) × X)).disintegrate _).symm
  refine ⟨φ, p, q, κ, hφ, inferInstance, fun K ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 / √((m : ℝ) + 1) ≤ ε / 8 := by
    have h1 : Tendsto (fun m : ℕ => 2 / √((m : ℝ) + 1)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)).const_div_atTop 2
    exact (h1.eventually_le_const (by positivity)).exists
  let r : Codes → Fin K → Fin (m + 1) → Bool := fun s k => s (k, m)
  have hr : Continuous r := by fun_prop
  have hε' : 0 < ENNReal.ofReal (ε / 8) := by simpa using hε
  filter_upwards [
    eventually_exists_measurePreserving_measure_ne_lt (fun i => ha (φ i)) hp hpl hr hε',
    eventually_exists_measurePreserving_measure_ne_lt (fun i => hb (φ i)) hq hql hr hε',
    eventually_all.2 fun k : Fin K => hG (k, m) (ε / 8) (by positivity)] with i hT hT' hi
  obtain ⟨T, hT, hT1⟩ := hT
  obtain ⟨T', hT', hT1'⟩ := hT'
  refine ⟨T, T', hT, hT', fun k hk => ?_⟩
  let Gk : C(Codes × Codes, I) := ⟨fun y => G (k, m) (y.1 (k, m), y.2 (k, m)),
    continuous_of_discreteTopology.comp (by fun_prop)⟩
  have h1 : cutNorm (p : Measure Codes) (q : Measure Codes) (fun z => (Gk z : ℝ) -
      ∫ x, (h k x : ℝ) ∂κ z) ≤ 2 / √((m : ℝ) + 1) :=
    cutNorm_sub_integral_le_of_tendsto (fun i => ha (φ i)) (fun i => hb (φ i))
      (fun i => hW (φ i)) hL hP hκ (h k) Gk (hG (k, m))
  have h2 := cutNorm_comp_sub_comp_fst_le (p := (p : Measure Codes)) (q := (q : Measure Codes))
    (ha (φ i)) (hb (φ i)) (f := fun z => (h k (W (φ i) z) : ℝ))
    (integrable_coe_unitInterval ((h k).continuous.measurable.comp (hW _)))
    (g := fun z => ∫ x, (h k x : ℝ) ∂κ z)
    (integrable_integral_kernel_coe_unitInterval κ _ (h k).continuous.measurable)
    Gk.continuous.measurable hr.measurable hr.measurable
    (fun s s' t t' h3 h4 => congrArg (G (k, m)) (Prod.ext (congrFun h3 ⟨k, hk⟩)
      (congrFun h4 ⟨k, hk⟩))) hT hT'
  have h3 : ((p : Measure Codes).prod volume).real {x | r x.1 ≠ r (a (φ i) (T x))} ≤ ε / 8 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hT1.le
  have h4 : ((q : Measure Codes).prod volume).real {x | r x.1 ≠ r (b (φ i) (T' x))} ≤ ε / 8 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hT1'.le
  have h5 : cutNorm (μ (φ i)) (ν (φ i)) (fun z => (h k (W (φ i) z) : ℝ) -
      Gk (a (φ i) z.1, b (φ i) z.2)) ≤ 2 / √((m : ℝ) + 1) + ε / 8 := hi ⟨k, hk⟩
  linarith

omit [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A continuous real function on a compact space is an affine function of a continuous function
with values in `[0, 1]`. -/
theorem _root_.ContinuousMap.exists_unitInterval_eq_mul_sub (g : C(X, ℝ)) :
    ∃ f : C(X, I), ∀ x, g x = 2 * (‖g‖ + 1) * ((f x : ℝ) - 1 / 2) := by
  have hc : 0 < 2 * (‖g‖ + 1) := by positivity
  have hmem (x) : g x / (2 * (‖g‖ + 1)) + 1 / 2 ∈ I := by
    have h1 := abs_le.1 (g.norm_coe_le_norm x)
    have h2 : -(1 / 2) ≤ g x / (2 * (‖g‖ + 1)) := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : g x / (2 * (‖g‖ + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]
      linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨fun x => ⟨_, hmem x⟩, Continuous.subtype_mk (by fun_prop) hmem⟩, fun x => ?_⟩
  simp only [ContinuousMap.coe_mk]
  field_simp
  ring

omit [MetrizableSpace X] in
/-- **A dense set of test functions is sufficient.** Let `V i (x, y)` be functions with values in a
compact space `X`, and let `κ` be a Markov kernel. If the functions `h k ∘ V i` converge to the
function `z ↦ ∫ h k dκ z` in the cut norm for a dense sequence of continuous functions `h k` with
values in `[0, 1]`, then this holds for all continuous real functions. -/
theorem tendsto_cutNorm_of_denseRange {ι Y Y' : Type*} {l : Filter ι} [MeasurableSpace Y]
    [MeasurableSpace Y'] {p : Measure Y} {q : Measure Y'} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {V : ι → Y × Y' → X} (hV : ∀ i, Measurable (V i))
    {κ : Kernel (Y × Y') X} [IsMarkovKernel κ] {J : Type*} {h : J → C(X, I)} (hh : DenseRange h)
    (hlim : ∀ k, Tendsto (fun i => cutNorm p q fun z => (h k (V i z) : ℝ) - ∫ x, (h k x : ℝ) ∂κ z) l
      (𝓝 0)) (g : C(X, ℝ)) :
    Tendsto (fun i => cutNorm p q fun z => g (V i z) - ∫ x, g x ∂κ z) l (𝓝 0) := by
  set c := 2 * (‖g‖ + 1)
  have hc : 0 < c := by positivity
  obtain ⟨f, hf⟩ := g.exists_unitInterval_eq_mul_sub
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le cutNorm_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ x, |(f x : ℝ) - h k x| ≤ ε / (4 * c) := by
    obtain ⟨k, hk⟩ := hh.exists_dist_lt f (ε := ε / (4 * c)) (by positivity)
    exact ⟨k, fun x => (ContinuousMap.dist_apply_le_dist x).trans hk.le⟩
  filter_upwards [((hlim k).const_mul c).eventually_lt_const (u := ε / 2) (by simpa using hε)]
    with i hi
  have hκi : ∀ (e : C(X, I)) z, Integrable (fun x => (e x : ℝ)) (κ z) := fun e z =>
    integrable_coe_unitInterval e.continuous.measurable
  have hei : ∀ e : C(X, I), Integrable (fun z => (e (V i z) : ℝ) - ∫ x, (e x : ℝ) ∂κ z)
      (p.prod q) := fun e =>
    (integrable_coe_unitInterval (e.continuous.measurable.comp (hV i))).sub
      (integrable_integral_kernel_coe_unitInterval κ _ e.continuous.measurable)
  have h1 : (fun z => g (V i z) - ∫ x, g x ∂κ z) =
      c • fun z => (f (V i z) : ℝ) - ∫ x, (f x : ℝ) ∂κ z := by
    ext z
    simp_rw [hf]
    rw [integral_const_mul, integral_sub (hκi f z) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, Pi.smul_apply]
    ring
  have h2 := cutNorm_add_le (hei (h k)) ((hei f).sub (hei (h k)))
  rw [add_sub_cancel] at h2
  have h3 : cutNorm p q ((fun z => (f (V i z) : ℝ) - ∫ x, (f x : ℝ) ∂κ z) -
      fun z => (h k (V i z) : ℝ) - ∫ x, (h k x : ℝ) ∂κ z) ≤ ε / (2 * c) := by
    refine (cutNorm_le_integral_norm ((hei f).sub (hei (h k)))).trans ?_
    refine (integral_mono_of_nonneg (.of_forall fun z => norm_nonneg _)
      (integrable_const (ε / (2 * c))) (.of_forall fun z => ?_)).trans (by simp)
    have h4 : ‖∫ x, ((f x : ℝ) - h k x) ∂κ z‖ ≤ ε / (4 * c) := by
      simpa using norm_integral_le_of_norm_le_const (μ := κ z)
        (f := fun x => (f x : ℝ) - h k x) (.of_forall hk)
    rw [integral_sub (hκi f z) (hκi (h k) z)] at h4
    have h5 : ((f (V i z) : ℝ) - ∫ x, (f x : ℝ) ∂κ z) - (h k (V i z) - ∫ x, (h k x : ℝ) ∂κ z) =
        (f (V i z) - h k (V i z)) - ((∫ x, (f x : ℝ) ∂κ z) - ∫ x, (h k x : ℝ) ∂κ z) := by ring
    simp only [Pi.sub_apply]
    rw [h5]
    refine (norm_sub_le _ _).trans ((add_le_add (hk (V i z)) h4).trans_eq ?_)
    field_simp
    norm_num
  rw [h1, cutNorm_const_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc c * cutNorm p q (fun z => (f (V i z) : ℝ) - ∫ x, (f x : ℝ) ∂κ z)
      ≤ c * (cutNorm p q (fun z => (h k (V i z) : ℝ) - ∫ x, (h k x : ℝ) ∂κ z) +
          ε / (2 * c)) := by gcongr; exact h2.trans (by gcongr)
    _ = c * cutNorm p q (fun z => (h k (V i z) : ℝ) - ∫ x, (h k x : ℝ) ∂κ z) + ε / 2 := by
        field_simp
    _ < ε := by linarith

/-- **Approximation of all functions of a sequence.** There are a subsequence, two laws on the space
of the codes, a Markov kernel `κ` and one sequence of measure preserving changes of the variables
such that all functions `h k ∘ W (φ i)` converge to `(s, t) ↦ ∫ h k dκ(s, t)` in the cut norm. -/
theorem exists_measurePreserving_tendsto_cutNorm [∀ N, StandardBorelSpace (α N)]
    [∀ N, StandardBorelSpace (β N)] (hW : ∀ N, Measurable (W N)) (h : ℕ → C(X, I)) :
    ∃ (φ : ℕ → ℕ) (p q : ProbabilityMeasure Codes) (κ : Kernel (Codes × Codes) X),
      StrictMono φ ∧ IsMarkovKernel κ ∧
      ∃ (T : ∀ i, Codes × I → α (φ i)) (T' : ∀ i, Codes × I → β (φ i)),
        (∀ i, MeasurePreserving (T i) ((p : Measure Codes).prod volume) (μ (φ i))) ∧
        (∀ i, MeasurePreserving (T' i) ((q : Measure Codes).prod volume) (ν (φ i))) ∧
        ∀ k, Tendsto (fun i => cutNorm ((p : Measure Codes).prod volume)
          ((q : Measure Codes).prod volume) fun z => (h k (W (φ i) (T i z.1, T' i z.2)) : ℝ) -
            ∫ x, (h k x : ℝ) ∂κ (z.1.1, z.2.1)) atTop (𝓝 0) := by
  obtain ⟨φ, p, q, κ, hφ, hκ, hT⟩ :=
    exists_forall_eventually_exists_cutNorm_le (μ := μ) (ν := ν) hW h
  -- the pairs of measure preserving maps for the index `i`
  let A : ℕ → Type _ := fun i => {T : (Codes × I → α (φ i)) × (Codes × I → β (φ i)) //
    MeasurePreserving T.1 ((p : Measure Codes).prod volume) (μ (φ i)) ∧
      MeasurePreserving T.2 ((q : Measure Codes).prod volume) (ν (φ i))}
  let d : ℕ → ∀ i, A i → ℝ := fun k i T => cutNorm ((p : Measure Codes).prod volume)
    ((q : Measure Codes).prod volume) fun z => (h k (W (φ i) (T.val.1 z.1, T.val.2 z.2)) : ℝ) -
      ∫ x, (h k x : ℝ) ∂κ (z.1.1, z.2.1)
  have hA : ∀ i, Nonempty (A i) := fun i => by
    obtain ⟨T, hT, -⟩ := exists_measurePreserving_ae_eq (P := (p : Measure Codes)) (μ := μ (φ i))
      (p := fun _ => ()) (a := fun _ => ()) measurable_const measurable_const
      (by simp [Measure.map_const])
    obtain ⟨T', hT', -⟩ := exists_measurePreserving_ae_eq (P := (q : Measure Codes))
      (μ := ν (φ i)) (p := fun _ => ()) (a := fun _ => ()) measurable_const measurable_const
      (by simp [Measure.map_const])
    exact ⟨⟨(T, T'), hT, hT'⟩⟩
  obtain ⟨T, hT⟩ := Filter.exists_forall_eventually_atTop (A := A)
    (P := fun k i T => ∀ n ≤ k, d n i T ≤ 1 / ((k : ℝ) + 1)) fun K => by
      filter_upwards [hT K (1 / ((K : ℝ) + 1)) (by positivity)] with i ⟨T, T', h1, h2, h3⟩
      refine ⟨⟨(T, T'), h1, h2⟩, fun k hk n hn => (h3 n (hn.trans_lt hk)).trans ?_⟩
      gcongr
  have hd : ∀ k, Tendsto (fun i => d k i (T i)) atTop (𝓝 0) := fun k => by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le cutNorm_nonneg,
      fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [hT (max k n)] with i hi
    refine ((hi k (le_max_left _ _)).trans ?_).trans_lt hn
    gcongr
    exact le_max_right _ _
  exact ⟨φ, p, q, κ, hφ, hκ, fun i => (T i).val.1, fun i => (T i).val.2,
    fun i => (T i).property.1, fun i => (T i).property.2, hd⟩

/-- **The compactness theorem of Lovász and Szegedy** (Panchenko, Theorem A.2, without the random
parameter). Let `W N` be measurable functions on products of standard Borel probability spaces with
values in a compact metrizable space `X`. There are a subsequence `φ`, a measurable function `U` on
`[0, 1]³` and measure preserving maps `T i`, `T' i` from `[0, 1]` to the two factors such that, for
every continuous real function `g` on `X`, the functions `(u, v) ↦ g (W (φ i) (T i u, T' i v))`
converge to the function `(u, v) ↦ ∫ g (U ((u, v), x)) dx` in the cut norm. -/
theorem exists_strictMono_tendsto_cutNorm [∀ N, StandardBorelSpace (α N)]
    [∀ N, StandardBorelSpace (β N)] (hW : ∀ N, Measurable (W N)) :
    ∃ (φ : ℕ → ℕ) (U : (I × I) × I → X) (T : ∀ i, I → α (φ i)) (T' : ∀ i, I → β (φ i)),
      StrictMono φ ∧ Measurable U ∧ (∀ i, MeasurePreserving (T i) volume (μ (φ i))) ∧
      (∀ i, MeasurePreserving (T' i) volume (ν (φ i))) ∧
      ∀ g : C(X, ℝ), Tendsto (fun i => cutNorm (volume : Measure I) (volume : Measure I) fun z =>
        g (W (φ i) (T i z.1, T' i z.2)) - ∫ x, g (U (z, x))) atTop (𝓝 0) := by
  have : Nonempty C(X, I) := ⟨.const X 0⟩
  have : Nonempty X := (nonempty_of_isProbabilityMeasure ((μ 0).prod (ν 0))).map (W 0)
  have : PolishSpace X := polishSpace_of_compactSpace_of_metrizableSpace
  obtain ⟨φ, p, q, κ, hφ, hκ, T, T', hT, hT', hd⟩ :=
    exists_measurePreserving_tendsto_cutNorm (μ := μ) (ν := ν) hW (denseSeq C(X, I))
  obtain ⟨R, hRm, hR⟩ := ((p : Measure Codes).prod (volume : Measure I)).exists_measurable_map_eq
  obtain ⟨R', hRm', hR'⟩ := ((q : Measure Codes).prod (volume : Measure I)).exists_measurable_map_eq
  obtain ⟨f, hf, hfκ⟩ := κ.exists_measurable_map_eq_unitInterval
  have hRp : MeasurePreserving R volume ((p : Measure Codes).prod volume) := ⟨hRm, hR⟩
  have hRq : MeasurePreserving R' volume ((q : Measure Codes).prod volume) := ⟨hRm', hR'⟩
  refine ⟨φ, fun y => f ((R y.1.1).1, (R' y.1.2).1) y.2, fun i => T i ∘ R,
    fun i => T' i ∘ R', hφ, ?_, fun i => (hT i).comp hRp,
    fun i => (hT' i).comp hRq, fun g => ?_⟩
  · exact hf.comp (f := fun y : (I × I) × I => (((R y.1.1).1, (R' y.1.2).1), y.2)) (by fun_prop)
  have hTi : ∀ i, Measurable fun z : (Codes × I) × (Codes × I) =>
      W (φ i) (T i z.1, T' i z.2) := fun i => (hW _).comp
    (((hT i).measurable.comp measurable_fst).prodMk
      ((hT' i).measurable.comp measurable_snd))
  have h1 := tendsto_cutNorm_of_denseRange (p := (p : Measure Codes).prod (volume : Measure I))
    (q := (q : Measure Codes).prod (volume : Measure I))
    (V := fun i z => W (φ i) (T i z.1, T' i z.2)) hTi
    (κ := κ.comap (fun z : (Codes × I) × (Codes × I) => (z.1.1, z.2.1)) (by fun_prop))
    (denseRange_denseSeq C(X, I)) hd g
  refine h1.congr fun i => ?_
  rw [← cutNorm_comp_prodMap hRp hRq]
  · refine congrArg _ (funext fun z => ?_)
    have h2 : ∫ x, g (f ((R z.1).1, (R' z.2).1) x) = ∫ x, g x ∂κ ((R z.1).1, (R' z.2).1) := by
      rw [← hfκ, integral_map hf.of_uncurry_left.aemeasurable
        g.continuous.stronglyMeasurable.aestronglyMeasurable]
    rw [h2]
    rfl
  · refine .sub (.of_bound (g.continuous.measurable.comp (hTi i)).aestronglyMeasurable ‖g‖
      (.of_forall fun z => g.norm_coe_le_norm _)) (.of_bound ?_ ‖g‖ (.of_forall fun z => ?_))
    · exact (StronglyMeasurable.integral_kernel_prod_right' (f := fun y : _ × X => g y.2)
        (by fun_prop)).aestronglyMeasurable
    · exact (norm_integral_le_of_norm_le_const (.of_forall fun x => g.norm_coe_le_norm x)).trans_eq
        (by rw [probReal_univ, mul_one])

/-- **The compactness theorem for functions with values in `[0, 1]`** (Panchenko, Theorem A.2,
without the random parameter). After measure preserving changes of the variables, all the powers of
`W (φ i)` converge to the moments of one function `U` with respect to its last variable. -/
theorem exists_strictMono_tendsto_cutNorm_pow [∀ N, StandardBorelSpace (α N)]
    [∀ N, StandardBorelSpace (β N)] {W : ∀ N, α N × β N → I} (hW : ∀ N, Measurable (W N)) :
    ∃ (φ : ℕ → ℕ) (U : (I × I) × I → I) (T : ∀ i, I → α (φ i)) (T' : ∀ i, I → β (φ i)),
      StrictMono φ ∧ Measurable U ∧ (∀ i, MeasurePreserving (T i) volume (μ (φ i))) ∧
      (∀ i, MeasurePreserving (T' i) volume (ν (φ i))) ∧
      ∀ k : ℕ, Tendsto (fun i => cutNorm (volume : Measure I) (volume : Measure I) fun z =>
        (W (φ i) (T i z.1, T' i z.2) : ℝ) ^ k - ∫ x, (U (z, x) : ℝ) ^ k) atTop (𝓝 0) := by
  obtain ⟨φ, U, T, T', hφ, hU, hT, hT', h⟩ :=
    exists_strictMono_tendsto_cutNorm (μ := μ) (ν := ν) hW
  exact ⟨φ, U, T, T', hφ, hU, hT, hT', fun k => h ⟨fun x => (x : ℝ) ^ k, by fun_prop⟩⟩

/-- **The limit of the joint moments of sampled arrays.** Sample independent points `u r` and `v c`
with the laws `μ N` and `ν N`, and look at the array with the entries `W N (u r, v c)`. Along a
subsequence, all the joint moments of the array converge to those of the array
`U ((u r, v c), x r c)`, where all the variables are independent and uniform on `[0, 1]`. This is
the representation of Aldous and Hoover for the limit of the arrays, without the common variable. -/
theorem exists_strictMono_tendsto_integral_prod [∀ N, StandardBorelSpace (α N)]
    [∀ N, StandardBorelSpace (β N)] (hW : ∀ N, Measurable (W N)) :
    ∃ (φ : ℕ → ℕ) (U : (I × I) × I → X), StrictMono φ ∧ Measurable U ∧
      ∀ (R C : Type) [Fintype R] [Fintype C] (g : R × C → C(X, I)),
        Tendsto (fun i => ∫ p, ∏ e, (g e (W (φ i) (p.1 e.1, p.2 e.2)) : ℝ)
            ∂(Measure.pi fun _ : R => μ (φ i)).prod (Measure.pi fun _ : C => ν (φ i))) atTop
          (𝓝 (∫ p : (R → I) × (C → I), ∏ e, ∫ x, (g e (U ((p.1 e.1, p.2 e.2), x)) : ℝ))) := by
  obtain ⟨φ, U, T, T', hφ, hU, hT, hT', h⟩ :=
    exists_strictMono_tendsto_cutNorm (μ := μ) (ν := ν) hW
  refine ⟨φ, U, hφ, hU, fun R C _ _ g => ?_⟩
  have hm : ∀ e, Measurable fun y : (I × I) × I => (g e (U y) : ℝ) := fun e =>
    ((g e).continuous.measurable.comp hU).subtypeVal
  refine tendsto_integral_prod_of_tendsto_cutNorm hT hT'
    (F := fun i e z => (g e (W (φ i) z) : ℝ)) (G := fun e z => ∫ x, (g e (U (z, x)) : ℝ))
    (fun i e => ((g e).continuous.measurable.comp (hW _)).subtypeVal)
    (fun e => (hm e).stronglyMeasurable.integral_prod_right'.measurable)
        (fun i e z => (g e _).property)
    (fun e z => ⟨integral_nonneg fun x => (g e _).property.1, ?_⟩) fun e => ?_
  · exact (integral_mono (integrable_coe_unitInterval
      (((g e).continuous.measurable.comp hU).comp (by fun_prop))) (integrable_const (1 : ℝ))
      fun x => (g e _).property.2).trans (by simp)
  · exact h ⟨fun x => (g e x : ℝ), by fun_prop⟩

end MeasureTheory
