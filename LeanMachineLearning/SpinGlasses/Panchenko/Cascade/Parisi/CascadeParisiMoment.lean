/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralPowJensen
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedMarks
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Parisi.CascadeParisiTree
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeData

/-!
# Moments of the marked partition sum

The vertex data model for the cascade: positivity of all ranked atoms, measurability of the marked
partition sum, and the finiteness of its `a`-th moment, by induction on the depth. With the mark one
at the leaves this gives Lemma 2.4: the total mass of the cascade is finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- A finite `a`-th moment, `a > 0`, forces almost sure finiteness (for an almost everywhere
measurable `S`). -/
theorem ae_lt_top_of_lintegral_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ≥0∞} (hS : AEMeasurable S P) {a : ℝ} (ha : 0 < a)
    (h : ∫⁻ ω, S ω ^ a ∂P < ∞) : ∀ᵐ ω ∂P, S ω < ∞ := by
  filter_upwards [ae_lt_top' (hS.pow_const a) h.ne] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos ha).1 hω

/-- In the vertex data model all ranked atoms of all vertices are positive and finite almost
surely. -/
theorem ae_cascadeData_atoms_pos_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℕ → ℝ) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
    (rate : (p : ℕ) → ℕ → ℝ≥0)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))
    (hDlaw : ∀ v, HasLaw (D v) ((Measure.infinitePi fun k =>
      Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)) P) :
    ∀ᵐ ω ∂P, ∀ (v : Σ p : ℕ, Fin p → ℕ) (m : ℕ),
      nthLargestAtom m (poissonCountingMeasure
        (fun k => ((D v ω).1 k).1) (fun k l => ((D v ω).1 k).2 l)) ≠ 0 ∧
      nthLargestAtom m (poissonCountingMeasure
        (fun k => ((D v ω).1 k).1) (fun k l => ((D v ω).1 k).2 l)) ≠ ∞ := by
  refine ae_all_iff.2 fun v => ?_
  obtain ⟨hB, hlaw⟩ := iIndepFun_hasLaw_of_hasLaw_infinitePi_prod (hDlaw v)
  exact (ae_injective_nthLargestAtom_pos_finite (hζ0 v.1) (hζ1 v.1) hB hlaw (hmu v.1)).mono
    fun _ h => h.2

/-- **Existence of the vertex data.**  For every sequence of parameters `ζ` and every law `ρ` of the
marks there are independent Poisson blocks with the intensities `zetaPoissonMeasure (ζ p)`, together
with i.i.d. marks, for all vertices of the tree. -/
theorem exists_cascadeData_measure {Ξ : Type*} [MeasurableSpace Ξ] (ζ : ℕ → ℝ) (ρ : Measure Ξ)
    [IsProbabilityMeasure ρ] :
    ∃ (nu : ℕ → ℕ → Measure ℝ) (rate : ℕ → ℕ → ℝ≥0)
      (P : Measure ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))),
      (∀ p k, IsProbabilityMeasure (nu p k)) ∧ IsProbabilityMeasure P ∧
      (∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k) ∧
      iIndepFun (fun v (ω : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) => ω v) P ∧
      ∀ v : Σ p : ℕ, Fin p → ℕ, HasLaw (fun ω => ω v) ((Measure.infinitePi fun k =>
        Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k)).prod
          (Measure.infinitePi fun _ : ℕ => ρ)) P := by
  choose nu rate hnu hmu using fun p =>
    exists_probabilityMeasure_sum_smul_eq (zetaPoissonMeasure (ζ p))
  exact ⟨nu, rate, Measure.infinitePi fun v : Σ p : ℕ, Fin p → ℕ => (Measure.infinitePi fun k =>
    Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k)).prod
      (Measure.infinitePi fun _ : ℕ => ρ), hnu, inferInstance, hmu,
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    fun v => hasLaw_eval_infinitePi (fun v : Σ p : ℕ, Fin p → ℕ => (Measure.infinitePi fun k =>
      Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)) v⟩

/-- The `m`-th largest atom at a vertex is a measurable function of the vertex data. -/
theorem measurable_cascadeAtom (v : Σ p : ℕ, Fin p → ℕ) (m : ℕ) :
    Measurable fun d : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) =>
      nthLargestAtom m (poissonCountingMeasure
        (fun k => ((d v).1 k).1) (fun k l => ((d v).1 k).2 l)) := by
  have h1 : Measurable fun d : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) =>
      (d v).1 := measurable_fst.comp (measurable_pi_apply v)
  exact (measurable_nthLargestAtom m).comp (measurable_poissonCountingMeasure.comp h1)

/-- The marked partition sum is jointly measurable in a parameter of the exponent function and
the vertex data. -/
theorem measurable_cascadeMarkedSum_param {α : Type*} [MeasurableSpace α] (r : ℕ)
    {X : α → (Fin r → Ξ) → ℝ} (hX : Measurable (Function.uncurry X))
    {g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun q : α × ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) =>
      cascadeMarkedSum r (X q.1) g q.2 := by
  simp only [cascadeMarkedSum_def]
  refine Measurable.tsum fun α' => ?_
  have hw : Measurable fun q : α × ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) =>
      cascadeBranchWeight (fun p γ m => nthLargestAtom m (poissonCountingMeasure
        (fun k => ((q.2 ⟨p, γ⟩).1 k).1) (fun k l => ((q.2 ⟨p, γ⟩).1 k).2 l))) α' :=
    Finset.measurable_prod _ fun i _ => (measurable_cascadeAtom (Ξ := Ξ) _ _).comp measurable_snd
  have hgm : Measurable fun q : α × ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) =>
      g (q.2 ⟨r, α'⟩) := hg.comp ((measurable_pi_apply _).comp measurable_snd)
  have hpath : Measurable fun q : α × ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) =>
      (fun i : Fin r => (q.2 ⟨i, Fin.take i i.isLt.le α'⟩).2 (α' i)) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (α' i)).comp
      (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
  have hXq : Measurable fun q : α × ((Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) =>
      X q.1 (fun i : Fin r => (q.2 ⟨i, Fin.take i i.isLt.le α'⟩).2 (α' i)) :=
    hX.comp (measurable_fst.prodMk hpath)
  exact (hw.mul hgm).mul (ENNReal.measurable_ofReal.comp hXq.exp)

/-- The marked partition sum is a measurable function of the vertex data. -/
theorem measurable_cascadeMarkedSum (r : ℕ) {X : (Fin r → Ξ) → ℝ} (hX : Measurable X)
    {g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun d : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) =>
      cascadeMarkedSum r X g d := by
  have hX' : Measurable (Function.uncurry fun _ : Unit => X) := hX.comp measurable_snd
  have h := measurable_cascadeMarkedSum_param r hX' hg
  exact h.of_uncurry_left (f := fun (_ : Unit) d => cascadeMarkedSum r X g d) (x := ())

omit [MeasurableSpace Ξ] in
/-- A positive total weight: if all atoms and all leaf marks are nonzero, so is the marked sum. -/
theorem cascadeMarkedSum_ne_zero (r : ℕ) (X : (Fin r → Ξ) → ℝ)
    (g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞)
    (d : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))
    (hu : ∀ (p : ℕ) (γ : Fin p → ℕ) (m : ℕ), nthLargestAtom m (poissonCountingMeasure
      (fun k => ((d ⟨p, γ⟩).1 k).1) (fun k l => ((d ⟨p, γ⟩).1 k).2 l)) ≠ 0)
    (hg : ∀ α : Fin r → ℕ, g (d ⟨r, α⟩) ≠ 0) : cascadeMarkedSum r X g d ≠ 0 := by
  intro h
  have hle := le_tsum (f := fun α : Fin r → ℕ => cascadeBranchWeight
    (fun p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((d ⟨p, γ⟩).1 k).1) (fun k l => ((d ⟨p, γ⟩).1 k).2 l))) α * g (d ⟨r, α⟩) *
    ENNReal.ofReal (Real.exp (X fun i : Fin r =>
      (d ⟨i, Fin.take i i.isLt.le α⟩).2 (α i)))) (fun _ => 0)
  have hz : (cascadeBranchWeight
    (fun p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((d ⟨p, γ⟩).1 k).1) (fun k l => ((d ⟨p, γ⟩).1 k).2 l))) (fun _ : Fin r => 0) *
      g (d ⟨r, fun _ => 0⟩) * ENNReal.ofReal (Real.exp (X fun i : Fin r =>
        (d ⟨i, Fin.take i i.isLt.le (fun _ => 0)⟩).2 0))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (hg _)) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact Finset.prod_ne_zero_iff.2 fun i _ => hu _ _ _
  have hle' : _ ≤ cascadeMarkedSum r X g d := hle
  rw [h] at hle'
  exact hz (le_zero_iff.1 hle')

/-- **Moment of the marked partition sum.** In the vertex data model with strictly increasing
exponents, the `a`-th moment of `∑_α w_α g(d (r, α))` is finite for `0 < a < ζ 0` as soon as the
leaf mark `g` has a finite `b`-th moment, where `b ≥ ζ (r - 1)` for `r ≥ 1` and `b ≥ a` for
`r = 0`. -/
theorem lintegral_cascadeMarkedSum_rpow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) :
    ∀ (ζ : ℕ → ℝ), (∀ p, 0 < ζ p) → (∀ p, ζ p < 1) → StrictMono ζ →
    ∀ (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
      (rate : (p : ℕ) → ℕ → ℝ≥0),
    (∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k) →
    ∀ (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))),
    (∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)) →
    ∀ (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)), (∀ v, Measurable (D v)) →
    iIndepFun D P → (∀ v, HasLaw (D v) (𝔡 v.1) P) →
    ∀ (g : (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) → ℝ≥0∞), Measurable g →
    ∀ (a b : ℝ), 0 < a → a < ζ 0 → (r = 0 → a ≤ b) → (∀ k, r = k + 1 → ζ k ≤ b) →
    ∫⁻ x, g x ^ b ∂𝔡 r < ∞ →
    ∫⁻ ω, (cascadeMarkedSum r (fun _ => (0 : ℝ)) g (fun v => D v ω)) ^ a ∂P < ∞ := by
  induction r with
  | zero =>
    intro ζ hζ0 hζ1 hmono nu _ rate hmu ρ _ 𝔡 h𝔡 D hDm hD hDlaw g hg a b ha0 haζ hab hbζ
      hgb
    have hS : ∀ ω, cascadeMarkedSum 0 (fun _ => (0 : ℝ)) g (fun v => D v ω) =
        g (D ⟨0, fun i => i.elim0⟩ ω) := by
      intro ω
      simp only [cascadeMarkedSum, tsum_fintype, cascadeBranchWeight_zero, Real.exp_zero,
        ENNReal.ofReal_one, mul_one, one_mul]
      exact Fintype.sum_unique _ |>.trans (congrArg (fun γ => g (D ⟨0, γ⟩ ω))
        (Subsingleton.elim _ _))
    have hprob : IsProbabilityMeasure (𝔡 0) := by rw [h𝔡 0]; infer_instance
    simp_rw [hS]
    rw [(hDlaw ⟨0, fun i => i.elim0⟩).lintegral_comp (f := fun x => g x ^ a)
      (hg.pow_const a).aemeasurable]
    exact lintegral_rpow_lt_top_of_exponent_le ha0.le (hab rfl) hgb
  | succ r ih =>
    intro ζ hζ0 hζ1 hmono nu _ rate hmu ρ _ 𝔡 h𝔡 D hDm hD hDlaw g hg a b ha0 haζ hab hbζ
      hgb
    have h𝔡p : ∀ p, IsProbabilityMeasure (𝔡 p) := fun p => by rw [h𝔡 p]; infer_instance
    have hF : Measurable fun d : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ) =>
        cascadeMarkedSum r (fun _ => (0 : ℝ)) g d :=
      measurable_cascadeMarkedSum r measurable_const hg
    -- the induction hypothesis for the subtree below child `0`, with exponent `ζ 0`
    have hih := ih (fun p => ζ (p + 1)) (fun p => hζ0 _) (fun p => hζ1 _)
      (fun p q h => hmono (Nat.succ_lt_succ h)) (fun p k => nu (p + 1) k)
      (fun p k => rate (p + 1) k) (fun p => hmu (p + 1)) ρ (fun p => 𝔡 (p + 1))
      (fun p => h𝔡 (p + 1)) (fun v => D ⟨v.1 + 1, Fin.cons 0 v.2⟩) (fun v => hDm _)
      (iIndepFun_cascadeChildData D hD 0) (fun v => hDlaw _) g hg (ζ 0) b
      (hζ0 0) (hmono Nat.zero_lt_one) (fun hr => hbζ 0 (by omega))
      (fun k hk => hbζ (k + 1) (by omega)) hgb
    -- the root blocks and the subtree totals have a product law
    have hlaw := hasLaw_cascadeRoot_subtreeMap D hDm hD 𝔡 hDlaw measurable_fst hF
    rw [h𝔡 0, Measure.map_fst_prod, measure_univ, one_smul] at hlaw
    have hprob := (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi
      fun v : Σ p : ℕ, Fin p → ℕ => 𝔡 (v.1 + 1)) hF.aemeasurable).2 inferInstance
    simp_rw [cascadeMarkedSum_succ]
    refine lintegral_ranked_marked_sum_rpow_lt_top ha0 haζ (hζ1 0) (hmu 0) hlaw ?_
    rw [lintegral_map (by fun_prop) hF, ← (hasLaw_cascadeSubtreeData D hDm hD 𝔡 hDlaw
      0).lintegral_comp (hF.pow_const _).aemeasurable]
    exact hih.ne

/-- **Lemma 2.4 (Panchenko).** The total mass of the Ruelle cascade is almost surely positive and
finite. The labels may have any law on any measurable space. -/
theorem ae_cascadeMass_pos_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) (ζ : ℕ → ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ)
    [∀ p k, IsProbabilityMeasure (nu p k)] (rate : (p : ℕ) → ℕ → ℝ≥0)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)))
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))
    (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l))) :
    ∀ᵐ ω ∂P, (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α) ≠ 0 ∧
      (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α) < ∞ := by
  subst hu
  have hmom := lintegral_cascadeMarkedSum_rpow_lt_top (P := P) r ζ hζ0 hζ1 hmono nu rate hmu
    ρ 𝔡 h𝔡 D hDm hD hDlaw (fun _ => 1) measurable_const (ζ 0 / 2) 1 (half_pos (hζ0 0))
    (half_lt_self (hζ0 0)) (fun _ => by linarith [hζ1 0, hζ0 0])
    (fun k _ => (hζ1 k).le) (by simp [h𝔡])
  have hmeas := (measurable_cascadeMarkedSum r (X := fun _ : Fin r → Ξ => (0 : ℝ))
    measurable_const (g := fun _ => 1) measurable_const).comp (measurable_pi_iff.2 hDm)
  have hatoms := ae_cascadeData_atoms_pos_finite ζ hζ0 hζ1 nu rate hmu ρ D
    fun v => by rw [← h𝔡 v.1]; exact hDlaw v
  filter_upwards [ae_lt_top_of_lintegral_rpow_lt_top hmeas.aemeasurable (half_pos (hζ0 0)) hmom,
    hatoms] with ω h1 h2
  have hS : cascadeMarkedSum r (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω) =
      ∑' α : Fin r → ℕ, cascadeBranchWeight (fun p γ m => nthLargestAtom m
        (poissonCountingMeasure (fun k => ((D ⟨p, γ⟩ ω).1 k).1)
          (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l))) α := by
    simp [cascadeMarkedSum]
  rw [← hS]
  exact ⟨cascadeMarkedSum_ne_zero r (fun _ => (0 : ℝ)) (fun _ => 1) (fun v => D v ω)
    (fun p γ m => (h2 ⟨p, γ⟩ m).1) fun _ => one_ne_zero, h1⟩

/-- **Lemma 2.4, normalized form.** Almost surely the normalized weights of the leaves of the Ruelle
cascade are not zero and have sum one. -/
theorem ae_cascadeRankedMass_div_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℕ) (ζ : ℕ → ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ)
    [∀ p k, IsProbabilityMeasure (nu p k)] (rate : (p : ℕ) → ℕ → ℝ≥0)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)))
    (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ))
    (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l))) :
    ∀ᵐ ω ∂P, (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α /
        ∑' β : Fin r → ℕ, cascadeBranchWeight (u ω) β) = 1 ∧
      ∀ α : Fin r → ℕ, cascadeBranchWeight (u ω) α /
        (∑' β : Fin r → ℕ, cascadeBranchWeight (u ω) β) ≠ 0 := by
  have hatoms := ae_cascadeData_atoms_pos_finite ζ hζ0 hζ1 nu rate hmu ρ D
    fun v => by rw [← h𝔡 v.1]; exact hDlaw v
  have hmass := ae_cascadeMass_pos_finite r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu
  subst hu
  exact ae_cascadeBranchWeight_div_probability _ r (hmass.mono fun _ h => h.2)
    (hatoms.mono fun _ h p γ m => (h ⟨p, γ⟩ m).1) (hatoms.mono fun _ h p γ m => (h ⟨p, γ⟩ m).2)

end SpinGlasses
