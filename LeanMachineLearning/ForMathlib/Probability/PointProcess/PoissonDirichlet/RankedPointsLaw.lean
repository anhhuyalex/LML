/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedAtoms
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.RankedSequenceLaw

/-!
# The ranked points of the Poisson process behind the Poisson-Dirichlet distribution

Let `0 < ζ < 1`. The points of the Poisson process on `(0, ∞)` with intensity `ζ x ^ (-1 - ζ) dx`
can be put in decreasing order `u₀ > u₁ > …`. The law of this sequence is `rankedZetaPoissonLaw ζ`,
and the law of the normalized sequence `vₙ = uₙ / ∑ₘ uₘ` is the Poisson-Dirichlet distribution
`poissonDirichletLaw ζ`, called `PD(ζ)`. A theorem about the points has the hypothesis
`HasLaw u (rankedZetaPoissonLaw ζ) P`, which does not mention a construction of the process.

## Main results

* `ProbabilityTheory.HasLaw.ae_rankedZetaPoissonLaw`: the points are almost surely strictly
  decreasing, positive and summable.
* `ProbabilityTheory.HasLaw.sum_dirac_rankedZetaPoissonLaw`: their counting measure is the Poisson
  process.
* `ProbabilityTheory.exists_equiv_hasLaw_rankedZetaPoissonLaw`: if random points with marks, indexed
  by any countable type, form a Poisson process with intensity `ζ x ^ (-1 - ζ) dx ⊗ τ`, then in
  decreasing order they are the ranked points with independent marks of law `τ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω T α : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {ζ : ℝ}

/-- The law of the points `u₀ > u₁ > …` of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`,
in decreasing order, as random elements of `[0, ∞]`. For `0 < ζ < 1` the points are almost surely
positive, finite, distinct and summable. -/
noncomputable def rankedZetaPoissonLaw (ζ : ℝ) : Measure (ℕ → ℝ≥0∞) :=
  (poissonProcessLaw (zetaPoissonMeasure ζ)).map fun M n => nthLargestAtom n M

/-- The sequence of the ranked atoms is a measurable function of the measure. -/
theorem measurable_nthLargestAtom_pi :
    Measurable fun (M : Measure ℝ) (n : ℕ) => nthLargestAtom n M :=
  measurable_pi_iff.2 measurable_nthLargestAtom

instance isProbabilityMeasure_rankedZetaPoissonLaw :
    IsProbabilityMeasure (rankedZetaPoissonLaw ζ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_nthLargestAtom_pi.aemeasurable).2 inferInstance

/-- The set of the sequences that are strictly decreasing, positive, finite and summable, is
measurable. -/
private theorem measurableSet_strictAnti_summable :
    MeasurableSet {u : ℕ → ℝ≥0∞ | StrictAnti u ∧ (∀ n, 0 < u n) ∧ ∑' n, u n < ∞} := by
  change MeasurableSet ({u | StrictAnti u} ∩ ({u | ∀ n, 0 < u n} ∩ {u | ∑' n, u n < ∞}))
  refine .inter ?_ (.inter ?_ ?_)
  · have : {u : ℕ → ℝ≥0∞ | StrictAnti u} = ⋂ n, {u | u (n + 1) < u n} := by
      ext u; simpa using ⟨fun h n => h n.lt_succ_self, strictAnti_nat_of_succ_lt⟩
    rw [this]
    exact .iInter fun n => measurableSet_lt (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact .iInter fun n => measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- The process on the line and its ranked points: almost surely the points are strictly decreasing,
positive and summable, and their counting measure is the process. -/
private theorem ae_poissonProcessLaw_zeta (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (M : Ω' → Measure ℝ),
      HasLaw M (poissonProcessLaw (zetaPoissonMeasure ζ)) Q ∧
      ∀ᵐ ω ∂Q, (StrictAnti fun n => nthLargestAtom n (M ω)) ∧
        (∀ n, 0 < nthLargestAtom n (M ω)) ∧ ∑' n, nthLargestAtom n (M ω) < ∞ ∧
        (M ω).map ENNReal.ofReal = Measure.sum fun n => Measure.dirac (nthLargestAtom n (M ω)) := by
  obtain ⟨ν, r, _, hμ⟩ := exists_probabilityMeasure_sum_smul_eq (zetaPoissonMeasure ζ)
  obtain ⟨Q, hQ, hm, hB, hlaw⟩ := exists_poissonBlocks ν r
  refine ⟨_, _, Q, _, hasLaw_poissonCountingMeasure hB hlaw hμ, ?_⟩
  filter_upwards [ae_exists_equiv_nthLargestAtom hζ0 hζ1 hB hlaw hμ,
    ae_poissonDirichletWeight ν r hζ0 hζ1 hB hlaw hμ fun _ => rfl] with ω ⟨e, he, hpos, hinj⟩ h
  refine ⟨(antitone_nthLargestAtom _).strictAnti_of_injective fun m n hmn => ?_, h.1, h.2.1, ?_⟩
  · simp only [he] at hmn
    exact e.symm.injective
      (hinj ((ENNReal.ofReal_eq_ofReal_iff (hpos _).le (hpos _).le).1 hmn))
  · simp only [he]
    rw [poissonCountingMeasure_eq_sum_dirac, Measure.map_sum (by fun_prop)]
    simp only [Measure.map_dirac' ENNReal.measurable_ofReal]
    exact (Measure.sum_comp_equiv e.symm fun q : {q : ℕ × ℕ // q.2 < (ω q.1).1} =>
      Measure.dirac (ENNReal.ofReal ((ω q.1.1).2 q.1.2))).symm

/-- Almost surely the ranked points are strictly decreasing, positive and summable. -/
theorem HasLaw.ae_rankedZetaPoissonLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    ∀ᵐ ω ∂P, StrictAnti (u ω) ∧ (∀ n, 0 < u ω n) ∧ ∑' n, u ω n < ∞ := by
  obtain ⟨Ω', _, Q, M, hM, h⟩ := ae_poissonProcessLaw_zeta hζ0 hζ1
  have h1 : HasLaw (fun ω n => nthLargestAtom n (M ω)) (rankedZetaPoissonLaw ζ) Q :=
    HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM
  exact (h1.identDistrib hu).ae_snd measurableSet_strictAnti_summable
    (h.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.1⟩)

/-- **The ranked points form the Poisson process.** -/
theorem HasLaw.sum_dirac_rankedZetaPoissonLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    HasLaw (fun ω => Measure.sum fun n => Measure.dirac (u ω n))
      (poissonProcessLaw ((zetaPoissonMeasure ζ).map ENNReal.ofReal)) P := by
  obtain ⟨Ω', _, Q, M, hM, h⟩ := ae_poissonProcessLaw_zeta hζ0 hζ1
  have h1 : HasLaw (fun ω n => nthLargestAtom n (M ω)) (rankedZetaPoissonLaw ζ) Q :=
    HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM
  have h2 : HasLaw (fun ω => (M ω).map ENNReal.ofReal)
      (poissonProcessLaw ((zetaPoissonMeasure ζ).map ENNReal.ofReal)) Q :=
    HasLaw.comp ⟨(Measure.measurable_map _ ENNReal.measurable_ofReal).aemeasurable,
      poissonProcessLaw_map ENNReal.measurable_ofReal⟩ hM
  have h3 := h2.congr (h.mono fun ω hω => hω.2.2.2.symm)
  have hs : Measurable fun x : ℕ → ℝ≥0∞ => Measure.sum fun n => Measure.dirac (x n) :=
    Measure.measurable_sum_dirac
  exact ((h1.identDistrib hu).comp hs).hasLaw h3

/-! ### The normalized points -/

/-- **The Poisson-Dirichlet distribution `PD(ζ)`**, as a law of sequences of real numbers: the law
of the weights `vₙ = uₙ / ∑ₘ uₘ`, where `u₀ > u₁ > …` are the points of the Poisson process with
intensity `ζ x ^ (-1 - ζ) dx`. -/
noncomputable def poissonDirichletLaw (ζ : ℝ) : Measure (ℕ → ℝ) :=
  (rankedZetaPoissonLaw ζ).map fun u n => (u n / ∑' m, u m).toReal

/-- The normalized points have the law `PD(ζ)`. -/
theorem HasLaw.normalize_rankedZetaPoissonLaw {u : Ω → ℕ → ℝ≥0∞}
    (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    HasLaw (fun ω n => (u ω n / ∑' m, u ω m).toReal) (poissonDirichletLaw ζ) P :=
  HasLaw.comp ⟨(by fun_prop : Measurable fun (u : ℕ → ℝ≥0∞) n =>
    (u n / ∑' m, u m).toReal).aemeasurable, rfl⟩ hu

instance isProbabilityMeasure_poissonDirichletLaw :
    IsProbabilityMeasure (poissonDirichletLaw ζ) :=
  (HasLaw.id (μ := rankedZetaPoissonLaw ζ)).normalize_rankedZetaPoissonLaw
    |>.isProbabilityMeasure_iff.1 inferInstance

/-- Almost surely the weights with the law `PD(ζ)` are strictly decreasing and positive, and their
sum is one. -/
theorem HasLaw.ae_poissonDirichletLaw (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {v : Ω → ℕ → ℝ}
    (hv : HasLaw v (poissonDirichletLaw ζ) P) :
    ∀ᵐ ω ∂P, StrictAnti (v ω) ∧ (∀ n, 0 < v ω n) ∧ ∑' n, ENNReal.ofReal (v ω n) = 1 := by
  have hs : MeasurableSet {x : ℕ → ℝ | StrictAnti x ∧ (∀ n, 0 < x n) ∧
      ∑' n, ENNReal.ofReal (x n) = 1} := by
    simp only [StrictAnti, Set.ofPred_and, Set.ofPred_forall]
    exact .inter (.iInter fun a => .iInter fun b => .iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)) (.inter (.iInter fun n =>
        measurableSet_lt measurable_const (by fun_prop)) (measurableSet_eq_fun
          (Measurable.tsum fun n => by fun_prop) measurable_const))
  refine (ae_map_iff hv.aemeasurable hs).1 ?_
  rw [hv.map_eq, poissonDirichletLaw, ae_map_iff (Measurable.aemeasurable (by fun_prop)) hs]
  refine (HasLaw.id.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun u ⟨hanti, hpos, hsum⟩ => ?_
  have h0 : ∑' m, u m ≠ 0 := fun h => (hpos 0).ne' (tsum_eq_zero_iff.1 h 0)
  have hfin (n : ℕ) : u n / ∑' m, u m ≠ ∞ :=
    ENNReal.div_ne_top (ne_top_of_tsum_ne_top hsum.ne n) h0
  refine ⟨fun a b hab => (ENNReal.toReal_lt_toReal (hfin b) (hfin a)).2
    (ENNReal.div_lt_div_right h0 hsum.ne (hanti hab)), fun n => ENNReal.toReal_pos
      (ENNReal.div_pos (hpos n).ne' hsum.ne).ne' (hfin n), ?_⟩
  rw [tsum_congr fun n => ENNReal.ofReal_toReal (hfin n)]
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h0 hsum.ne

/-- The weights `poissonDirichletWeight n M` of a Poisson process `M` with intensity
`ζ x ^ (-1 - ζ) dx` have the law `PD(ζ)`. -/
theorem hasLaw_poissonDirichletWeight {M : Ω → Measure ℝ}
    (hM : HasLaw M (poissonProcessLaw (zetaPoissonMeasure ζ)) P) :
    HasLaw (fun ω n => poissonDirichletWeight n (M ω)) (poissonDirichletLaw ζ) P :=
  (HasLaw.comp ⟨measurable_nthLargestAtom_pi.aemeasurable, rfl⟩ hM).normalize_rankedZetaPoissonLaw

/-! ### Recognition of the ranked points -/

/-- The intensity above a positive level is finite. -/
theorem zetaPoissonMeasure_map_ofReal_Ici_lt_top (hζ : 0 < ζ) {s : ℝ≥0∞} (hs : 0 < s) :
    (zetaPoissonMeasure ζ).map ENNReal.ofReal (Ici s) < ∞ := by
  rw [Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ici]
  obtain ⟨q, hq0, hqs⟩ := ENNReal.lt_iff_exists_real_btwn.1 hs
  have hq : 0 < q := by simpa using hqs.1
  refine (measure_mono (t := Ioi q) fun x hx => ?_).trans_lt
    (zetaPoissonMeasure_Ioi hζ hq ▸ ENNReal.ofReal_lt_top)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0).1 (hqs.2.trans_le hx)

/-- A random sequence of points with marks, which form a Poisson process with intensity
`ζ x ^ (-1 - ζ) dx ⊗ τ`, is infinite, and finitely many points are as high as any given one. -/
theorem infinite_and_ae_finite_of_hasLaw_sum_dirac [Countable α] (hζ : 0 < ζ) {τ : Measure T}
    [IsProbabilityMeasure τ] {x : Ω → α → ℝ≥0∞} {y : Ω → α → T}
    (h : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (x ω a, y ω a))
      (poissonProcessLaw (((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ)) P) :
    Infinite α ∧ ∀ᵐ ω ∂P, ∀ a, {b | x ω a ≤ x ω b}.Finite := by
  have := h.isProbabilityMeasure
  constructor
  · have htop : ((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ univ = ∞ := by
      rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := τ), mul_one,
        Measure.map_apply ENNReal.measurable_ofReal .univ]
      exact top_le_iff.1 (zetaPoissonMeasure_Ioi_zero hζ ▸ measure_mono (subset_univ _))
    obtain ⟨ω, hω⟩ := (h.ae_poissonProcessLaw_apply_eq_top .univ htop).exists
    rw [sum_dirac_apply _ .univ] at hω
    simpa [encard_eq_top_iff, infinite_univ_iff] using hω
  · have hpos : ∀ᵐ z ∂((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ, 0 < z.1 :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff (by fun_prop) measurableSet_Ioi).2
        ((ae_pos_zetaPoissonMeasure ζ).mono fun t ht => ENNReal.ofReal_pos.2 ht))
    have hlevel : ∀ᵐ ω ∂P, ∀ k : ℕ, (Measure.sum fun a => Measure.dirac (x ω a, y ω a))
        (Ici ((k : ℝ≥0∞) + 1)⁻¹ ×ˢ univ) < ∞ := ae_all_iff.2 fun k => by
      refine h.ae_poissonProcessLaw_apply_lt_top ?_
      rw [Measure.prod_prod, measure_univ (μ := τ), mul_one]
      exact (zetaPoissonMeasure_map_ofReal_Ici_lt_top hζ
        (ENNReal.inv_pos.2 (by finiteness))).ne
    filter_upwards [hlevel, h.ae_ae_poissonProcessLaw hpos] with ω h1 h2 a
    have ha : 0 < x ω a := by
      rw [Measure.ae_sum_iff] at h2
      exact (ae_dirac_iff (measurableSet_Ioi.preimage measurable_fst)).1 (h2 a)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt ha.ne'
    have h3 := h1 k
    rw [sum_dirac_apply _ (measurableSet_Ici.prod .univ)] at h3
    have h4 : {b | (x ω b, y ω b) ∈ Ici ((k : ℝ≥0∞) + 1)⁻¹ ×ˢ univ}.Finite :=
      encard_lt_top_iff.1 (by exact_mod_cast h3)
    exact h4.subset fun b hb =>
      ⟨((ENNReal.inv_le_inv.2 le_self_add).trans hk.le).trans hb, trivial⟩

/-- **The points with marks of a Poisson process that depends on a parameter, in decreasing order.**
Let `D` be a random parameter with law `ν`, and let `V` be independent of it. For almost every value
`d` of the parameter, let the points `(x d V a, y d V a)`, `a ∈ α`, form a Poisson process with
intensity `ζ x ^ (-1 - ζ) dx ⊗ τ d`. There is a random enumeration `e` of `α` that puts the numbers
`x D V a` in decreasing order. In this order they are the ranked points of the `ζ`-process, and they
are independent of the parameter and the marks together. Given the parameter `d`, the marks are
i.i.d. with law `τ d`. -/
theorem exists_equiv_hasLaw_rankedZetaPoissonLaw_compProd [Countable α] (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {𝒟 𝒱 : Type*} [MeasurableSpace 𝒟] [MeasurableSpace 𝒱] {ν : Measure 𝒟} {ρ : Measure 𝒱}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {D : Ω → 𝒟} {V : Ω → 𝒱}
    (hDV : HasLaw (fun ω => (D ω, V ω)) (ν.prod ρ) P) {x : 𝒟 → 𝒱 → α → ℝ≥0∞} {y : 𝒟 → 𝒱 → α → T}
    (hx : Measurable fun p : 𝒟 × 𝒱 => x p.1 p.2) (hy : Measurable fun p : 𝒟 × 𝒱 => y p.1 p.2)
    {τ : 𝒟 → Measure T} [∀ d, IsProbabilityMeasure (τ d)] {K : Kernel 𝒟 (ℕ → T)} [IsMarkovKernel K]
    (hK : ∀ d, K d = Measure.infinitePi fun _ : ℕ => τ d)
    (h : ∀ᵐ d ∂ν, HasLaw (fun v => Measure.sum fun a => Measure.dirac (x d v a, y d v a))
      (poissonProcessLaw (((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod (τ d))) ρ) :
    ∃ e : Ω → ℕ ≃ α, (∀ n a, MeasurableSet {ω | e ω n = a}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => x (D ω) (V ω) (e ω n)) ∧
      HasLaw (fun ω => (fun n => x (D ω) (V ω) (e ω n), (D ω, fun n => y (D ω) (V ω) (e ω n))))
        ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)) P := by
  have hxa (a : α) : Measurable fun p : 𝒟 × 𝒱 => x p.1 p.2 a := (measurable_pi_apply a).comp hx
  have hya (a : α) : Measurable fun p : 𝒟 × 𝒱 => y p.1 p.2 a := (measurable_pi_apply a).comp hy
  -- the points with the parameter as an additional mark, and the model for their ranked sequence
  let F : 𝒟 × 𝒱 → Measure (ℝ≥0∞ × T × 𝒟) := fun p =>
    Measure.sum fun a => Measure.dirac (x p.1 p.2 a, (y p.1 p.2 a, p.1))
  let F' : (ℕ → ℝ≥0∞) × 𝒟 × (ℕ → T) → Measure (ℝ≥0∞ × T × 𝒟) := fun w =>
    Measure.sum fun n => Measure.dirac (w.1 n, (w.2.2 n, w.2.1))
  have hF : Measurable F := Measure.measurable_sum_dirac.comp
    (measurable_pi_iff.2 fun a => (hxa a).prodMk ((hya a).prodMk measurable_fst))
  have hF' : Measurable F' := Measure.measurable_sum_dirac.comp (by fun_prop)
  have hlaw : (ν.prod ρ).map F = ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)).map F' := by
    ext A hA
    rw [Measure.map_apply hF hA, Measure.map_apply hF' hA, Measure.prod_apply (hF hA),
      Measure.prod_apply_symm (hF' hA),
      Measure.lintegral_compProd (measurable_measure_prodMk_right (hF' hA))]
    refine lintegral_congr_ae (h.mono fun d hd => ?_)
    have hm : Measurable fun q : ℝ≥0∞ × T => (q.1, (q.2, d)) := by fun_prop
    have hu := (hasLaw_fst_prod (rankedZetaPoissonLaw ζ) (K d))
    have hY : HasLaw Prod.snd (Measure.infinitePi fun _ : ℕ => τ d)
      ((rankedZetaPoissonLaw ζ).prod (K d)) := hK d ▸ hasLaw_snd_prod _ _
    have hmodel := hasLaw_sum_dirac_marks hu.aemeasurable
      (hu.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1) hY
      ((indepFun_iff_hasLaw_prodMk_prod hu hY).2 (hK d ▸ HasLaw.id))
    have h1 := ((hd.identDistrib hmodel).comp (Measure.measurable_map _ hm)).measure_mem_eq hA
    simp only [Function.comp_def, Measure.map_sum_dirac hm] at h1
    refine h1.trans (Measure.prod_apply_symm ?_)
    exact (hF'.comp (f := fun w : (ℕ → ℝ≥0∞) × (ℕ → T) => (w.1, (d, w.2))) (by fun_prop)) hA
  -- finitely many points are as high as a given one
  have hfin : ∀ᵐ ω ∂P, ∀ a, {b | x (D ω) (V ω) a ≤ x (D ω) (V ω) b}.Finite := by
    have hcard (p : 𝒟 × 𝒱) (a : α) : {b | x p.1 p.2 a ≤ x p.1 p.2 b}.Finite ↔
        ∑' b, {p : 𝒟 × 𝒱 | x p.1 p.2 a ≤ x p.1 p.2 b}.indicator (1 : 𝒟 × 𝒱 → ℝ≥0∞) p < ∞ := by
      rw [← encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← ENNReal.tsum_set_one,
        tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
      rfl
    have hmeas : MeasurableSet {p : 𝒟 × 𝒱 | ∀ a, {b | x p.1 p.2 a ≤ x p.1 p.2 b}.Finite} := by
      simp only [hcard, ofPred_forall]
      exact .iInter fun a => measurableSet_lt (.tsum fun b => measurable_one.indicator
        (measurableSet_le (hxa a) (hxa b))) measurable_const
    exact (hDV.ae_iff (measurableSet_setOfPred.1 hmeas)).2 ((Measure.ae_prod_iff_ae_ae hmeas).2
      (h.mono fun d hd => (infinite_and_ae_finite_of_hasLaw_sum_dirac hζ0 hd).2))
  have : Infinite α := by
    obtain ⟨d, hd⟩ := h.exists
    exact (infinite_and_ae_finite_of_hasLaw_sum_dirac hζ0 hd).1
  have hanti : ∀ᵐ w ∂(rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K), StrictAnti w.1 :=
    ((hasLaw_fst_prod _ (ν ⊗ₘ K)).ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun w hw => hw.1
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_identDistrib_of_identDistrib_sum_dirac
    (h := Prod.fst) (z := fun a ω => (x (D ω) (V ω) a, (y (D ω) (V ω) a, D ω)))
    (z' := fun n (w : (ℕ → ℝ≥0∞) × 𝒟 × (ℕ → T)) => (w.1 n, (w.2.2 n, w.2.1)))
    measurable_fst (fun a => ((hxa a).prodMk ((hya a).prodMk measurable_fst)).comp_aemeasurable
      hDV.aemeasurable) (fun n => by fun_prop) hfin hanti
    (((hasLaw_map hF.aemeasurable).comp hDV).identDistrib (hlaw ▸ hasLaw_map hF'.aemeasurable))
  have hunzip : Measurable fun w : ℕ → ℝ≥0∞ × T × 𝒟 =>
      (fun n => (w n).1, ((w 0).2.2, fun n => (w n).2.1)) := by fun_prop
  have hQ : HasLaw (fun w : (ℕ → ℝ≥0∞) × 𝒟 × (ℕ → T) => (fun n => w.1 n, (w.2.1, fun n => w.2.2 n)))
      ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)) ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)) := HasLaw.id
  exact ⟨e, he, hanti, (hlaw.comp hunzip).symm.hasLaw hQ⟩

/-- **The points with marks of a Poisson process, in decreasing order.** Let `(x a, y a)`, `a ∈ α`,
be random points of `[0, ∞] × T`, which form a Poisson process with intensity
`ζ x ^ (-1 - ζ) dx ⊗ τ`. There is a random enumeration `e` of `α` that puts the numbers `x a` in
decreasing order. In this order they are the ranked points of the `ζ`-process, and the marks are
i.i.d. with law `τ` and independent of them. -/
theorem exists_equiv_hasLaw_rankedZetaPoissonLaw [Countable α] (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {τ : Measure T} [IsProbabilityMeasure τ] {x : Ω → α → ℝ≥0∞} {y : Ω → α → T}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (h : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (x ω a, y ω a))
      (poissonProcessLaw (((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ)) P) :
    ∃ e : Ω → ℕ ≃ α, (∀ n a, MeasurableSet {ω | e ω n = a}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => x ω (e ω n)) ∧
      HasLaw (fun ω => (fun n => x ω (e ω n), fun n => y ω (e ω n)))
        ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P := by
  have := h.isProbabilityMeasure
  have hxy := hx.prodMk hy
  have := (Measure.isProbabilityMeasure_map_iff hxy).2 ‹_›
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_hasLaw_rankedZetaPoissonLaw_compProd hζ0 hζ1
    (ν := Measure.dirac ()) (ρ := P.map fun ω => (x ω, y ω)) (D := fun _ => ())
    (V := fun ω => (x ω, y ω)) ⟨by fun_prop, by
      rw [Measure.dirac_prod, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hxy]; rfl⟩
    (x := fun _ v => v.1) (y := fun _ v => v.2) (by fun_prop) (by fun_prop)
    (K := Kernel.const _ (Measure.infinitePi fun _ : ℕ => τ)) (fun _ => rfl)
    (.of_forall fun _ => HasLaw.comp_of_hasLaw_comp (Y := id)
      (f := fun v : (α → ℝ≥0∞) × (α → T) => Measure.sum fun a => Measure.dirac (v.1 a, v.2 a))
      (Measure.measurable_sum_dirac.comp (by fun_prop)).aemeasurable (hasLaw_map hxy) HasLaw.id h)
  refine ⟨e, he, hanti, HasLaw.comp (Y := Prod.map id Prod.snd) ⟨by fun_prop, ?_⟩ hlaw⟩
  rw [Measure.compProd_const, ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    Measure.map_id, (hasLaw_snd_prod _ _).map_eq]

end ProbabilityTheory
