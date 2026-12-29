/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ConnectedFibers
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.FirstExit
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingRandomCluster
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.FKG
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# The wired random-cluster measure in infinite volume

For `β ≥ 0` and `p = 1 - exp (-2 β)` the wired random-cluster measure on the bonds of `ℤ^d`, with
two colours, is obtained from the plus state of the Ising model by opening, independently with
probability `p`, the bonds whose ends carry the same spin (Edwards and Sokal). Its finite
cylinder probabilities are the limits of those of the wired volumes, and the probability that the
origin lies in an infinite cluster is the wired percolation density `θ (p)`. The lower bound
compares a box with the larger volumes; the upper bound is the FKG inequality, by which the wired
connection probabilities decrease with the volume.

## Main results

* `TauCeti.tendsto_wiredMean`: convergence of the wired volumes to the percolated plus state.
* `TauCeti.wiredMean_inter_wiredBonds_le`: increasing functions have means that decrease with the
  volume.
* `TauCeti.measureReal_infinite_cluster_eq_wiredPercolationDensity`: `θ (p)` is the probability
  that the origin lies in an infinite cluster.

## References

* R. G. Edwards, A. D. Sokal, Phys. Rev. D 38 (1988), 2009-2012.
* G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorem 4.19 and Proposition 5.11.
-/

public section

open Finset Filter MeasureTheory Real SimpleGraph TauCeti ProbabilityTheory
open scoped Topology ENNReal

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- The independent coins on the bonds. -/
local notation "Coins[" d ", " p "]" =>
  (Measure.infinitePi fun _ : Sym2 (Site d) ↦ Ber(True, False, p))

/-- The probability, given the spins `σ`, that the open bonds among `E` satisfy `F`. -/
local notation "g[" p ", " E ", " F ", " σ "]" =>
  (∑ C ∈ Finset.powerset E,
    (∏ e ∈ C, (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0) *
      (∏ e ∈ E \ C, (1 - (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0)) * F C)

/-- The bonds of `ℤ^d` that are open for the spins `σ` and the coins `b`: a bond is open if its coin
is and its ends carry the same spin. -/
def openBonds (σ : Site d → Bool) (b : Sym2 (Site d) → Prop) : Set (Sym2 (Site d)) :=
  {e | e ∈ (latticeGraph d).edgeSet ∧ b e ∧ (e.map σ).IsDiag}

theorem mem_openBonds {σ : Site d → Bool} {b : Sym2 (Site d) → Prop} {e : Sym2 (Site d)} :
    e ∈ openBonds σ b ↔ e ∈ (latticeGraph d).edgeSet ∧ b e ∧ (e.map σ).IsDiag :=
  Iff.rfl

/-- The law of the open bonds: the spins drawn from `μ`, then the coins. -/
noncomputable def percolatedMeasure (p : unitInterval) (μ : Measure (IsingConfig d)) :
    Measure (Set (Sym2 (Site d))) :=
  (μ.prod Coins[d, p]).map fun x ↦ openBonds x.fst.val x.snd

private lemma measurable_openBonds :
    Measurable fun x : IsingConfig d × (Sym2 (Site d) → Prop) ↦ openBonds x.fst.val x.snd := by
  refine measurable_set_iff.2 fun e ↦ ?_
  have hdiag : Measurable fun x : IsingConfig d × (Sym2 (Site d) → Prop) ↦
      (e.map x.fst.val).IsDiag := by
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact measurableSet_setOfPred.1 (measurableSet_eq_fun
        ((measurable_pi_apply a).comp (measurable_subtypeVal.comp measurable_fst))
        ((measurable_pi_apply b).comp (measurable_subtypeVal.comp measurable_fst)))
  exact measurable_const.and (((measurable_pi_apply e).comp measurable_snd).and hdiag)

instance (p : unitInterval) (μ : Measure (IsingConfig d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (percolatedMeasure p μ) :=
  ⟨by rw [percolatedMeasure, Measure.map_apply measurable_openBonds .univ, Set.preimage_univ,
    measure_univ]⟩

/-- The probability that the open bonds among `E` are exactly `C`, given the spins. -/
private lemma coins_real_filter_eq (p : unitInterval) (σ : Site d → Bool)
    {E C : Finset (Sym2 (Site d))} (hE : ∀ e ∈ E, e ∈ (latticeGraph d).edgeSet) (hC : C ⊆ E) :
    Coins[d, p].real {b | ∀ e ∈ E, (e ∈ openBonds σ b ↔ e ∈ C)} =
      (∏ e ∈ C, (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0) *
        ∏ e ∈ E \ C, (1 - (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0) := by
  classical
  have hset : {b : Sym2 (Site d) → Prop | ∀ e ∈ E, (e ∈ openBonds σ b ↔ e ∈ C)} =
      Set.pi E fun e ↦ {c : Prop | c ∧ (e.map σ).IsDiag ↔ e ∈ C} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_pi, SetLike.mem_coe, mem_openBonds]
    exact forall₂_congr fun e he ↦ by rw [and_iff_right (hE e he)]
  have hfac (e : Sym2 (Site d)) :
      (Ber(True, False, p)).real {c : Prop | c ∧ (e.map σ).IsDiag ↔ e ∈ C} =
        if e ∈ C then (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0
        else 1 - (p : ℝ) * ite (Sym2.IsDiag (Sym2.map σ e)) 1 0 := by
    by_cases hd : (e.map σ).IsDiag <;> by_cases he : e ∈ C <;>
      simp [hd, he]
  rw [hset, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete,
    ENNReal.toReal_prod]
  simp only [← measureReal_def, hfac]
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, inter_eq_right.2 hC]

open scoped Classical in
/-- The mean over the coins of a function of the open bonds among `E`. -/
private lemma integral_coins_filter (p : unitInterval) (σ : Site d → Bool)
    {E : Finset (Sym2 (Site d))} (hE : ∀ e ∈ E, e ∈ (latticeGraph d).edgeSet)
    (F : Finset (Sym2 (Site d)) → ℝ) :
    ∫ b, F (E.filter (· ∈ openBonds σ b)) ∂Coins[d, p] = g[p, E, F, σ] := by
  have hmeas (C : Finset (Sym2 (Site d))) :
      MeasurableSet {b : Sym2 (Site d) → Prop | ∀ e ∈ E, (e ∈ openBonds σ b ↔ e ∈ C)} := by
    have hset : {b : Sym2 (Site d) → Prop | ∀ e ∈ E, (e ∈ openBonds σ b ↔ e ∈ C)} =
        ⋂ e ∈ E, (fun b : Sym2 (Site d) → Prop ↦ b e) ⁻¹'
          {c : Prop | c ∧ (e.map σ).IsDiag ↔ e ∈ C} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, mem_openBonds]
      exact forall₂_congr fun e he ↦ by rw [and_iff_right (hE e he)]
    rw [hset]
    exact .biInter E.countable_toSet fun e _ ↦ measurable_pi_apply e .of_discrete
  have hsum (b : Sym2 (Site d) → Prop) : F (E.filter (· ∈ openBonds σ b)) =
      ∑ C ∈ E.powerset,
        {b : Sym2 (Site d) → Prop | ∀ e ∈ E, (e ∈ openBonds σ b ↔ e ∈ C)}.indicator
          (fun _ ↦ F C) b := by
    rw [sum_eq_single_of_mem _ (mem_powerset.2 (filter_subset (· ∈ openBonds σ b) E))]
    · rw [Set.indicator_of_mem]
      intro e he
      simp [he]
    intro C hC hne
    refine Set.indicator_of_notMem (fun h ↦ hne (Finset.ext fun e ↦ ?_)) _
    by_cases he : e ∈ E
    · rw [mem_filter, ← h e he, and_iff_right he]
    · exact iff_of_false (fun h' ↦ he (mem_powerset.1 hC h')) fun h' ↦ he (mem_filter.1 h').1
  simp only [hsum]
  rw [integral_finsetSum _ fun C _ ↦ (integrable_const (F C)).indicator (hmeas C)]
  refine sum_congr rfl fun C hC ↦ ?_
  rw [integral_indicator_const _ (hmeas C), smul_eq_mul,
    coins_real_filter_eq p σ hE (mem_powerset.1 hC)]

/-- Enlarging the set of bonds does not change the law of a function of the bonds among `E`. -/
private lemma sum_powerset_inter (p : unitInterval) (σ : Site d → Bool)
    {E E' : Finset (Sym2 (Site d))} (hE' : ∀ e ∈ E', e ∈ (latticeGraph d).edgeSet)
    (h : E ⊆ E') (F : Finset (Sym2 (Site d)) → ℝ) :
    g[p, E', (fun C ↦ F (C ∩ E)), σ] = g[p, E, F, σ] := by
  classical
  rw [← integral_coins_filter p σ hE' fun C ↦ F (C ∩ E),
    ← integral_coins_filter p σ (fun e he ↦ hE' e (h he)) F]
  refine integral_congr_ae (.of_forall fun b ↦ congrArg F ?_)
  ext e
  simp only [mem_inter, mem_filter]
  exact ⟨fun h' ↦ ⟨h'.2, h'.1.2⟩, fun h' ↦ ⟨⟨h h'.1, h'.2⟩, h'.1⟩⟩

private lemma continuous_sum_powerset (p : unitInterval) (E : Finset (Sym2 (Site d)))
    (F : Finset (Sym2 (Site d)) → ℝ) :
    Continuous fun ω : IsingConfig d ↦ g[p, E, F, ω.val] := by
  have hsite (a : Site d) : Continuous fun ω : IsingConfig d ↦ ω.val a :=
    (continuous_apply a).comp continuous_subtypeVal
  have h (e : Sym2 (Site d)) :
      Continuous fun ω : IsingConfig d ↦ ite (Sym2.IsDiag (Sym2.map ω.val e)) (1 : ℝ) 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      have h2 : Continuous fun x : Bool × Bool ↦ ite (x.fst = x.snd) (1 : ℝ) 0 :=
        continuous_of_discreteTopology
      exact h2.comp ((hsite a).prodMk (hsite b))
  exact continuous_finsetSum _ fun C _ ↦ ((continuous_finsetProd _ fun e _ ↦
    continuous_const.mul (h e)).mul (continuous_finsetProd _ fun e _ ↦
    continuous_const.sub (continuous_const.mul (h e)))).mul continuous_const

open scoped Classical in
private lemma measurable_filter_mem {α : Type*} [Countable α] (E : Finset α) :
    Measurable fun ω : Set α ↦ E.filter (· ∈ ω) := by
  classical
  refine measurable_to_countable' fun C ↦ ?_
  have : (fun ω : Set α ↦ E.filter (· ∈ ω)) ⁻¹' {C} =
      {ω | (∀ e ∈ E, (e ∈ ω ↔ e ∈ C)) ∧ C ⊆ E} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨fun e he ↦ by simp [he], filter_subset _ _⟩
    · rintro ⟨h, hC⟩
      ext e
      rw [mem_filter]
      exact ⟨fun h' ↦ (h e h'.1).1 h'.2, fun h' ↦ ⟨hC h', (h e (hC h')).2 h'⟩⟩
  rw [this]
  refine measurableSet_setOfPred.2 (.and (.forall fun e ↦ .forall fun _ ↦ ?_) measurable_const)
  exact (measurable_set_mem e).iff measurable_const

private lemma measurableSet_connectedOutside_inter (Λ : Finset (Site d)) (x : Site d)
    (E : Finset (Sym2 (Site d))) :
    MeasurableSet {ω : Set (Sym2 (Site d)) | ConnectedOutside Λ x (ω ∩ E)} := by
  classical
  have h : {ω : Set (Sym2 (Site d)) | ConnectedOutside Λ x (ω ∩ E)} =
      (fun ω ↦ E.filter (· ∈ ω)) ⁻¹' {C | ConnectedOutside Λ x C} := by
    ext ω
    refine iff_of_eq (congrArg (ConnectedOutside Λ x) ?_)
    ext e
    simp [and_comm]
  rw [h]
  exact measurable_filter_mem E
    (Set.to_countable {C : Finset (Sym2 (Site d)) | ConnectedOutside Λ x C}).measurableSet

open scoped Classical in
/-- The percolated measure of an event that depends on the bonds among `E`. -/
private lemma integral_percolatedMeasure (p : unitInterval) (μ : Measure (IsingConfig d))
    [IsProbabilityMeasure μ] {E : Finset (Sym2 (Site d))}
    (hE : ∀ e ∈ E, e ∈ (latticeGraph d).edgeSet) (F : Finset (Sym2 (Site d)) → ℝ) :
    ∫ ω, F (E.filter (· ∈ ω)) ∂percolatedMeasure p μ = ∫ σ, g[p, E, F, σ.val] ∂μ := by
  have hfilter := measurable_filter_mem E
  have hm : Measurable fun ω : Set (Sym2 (Site d)) ↦ F (E.filter (· ∈ ω)) :=
    (measurable_of_countable F).comp hfilter
  have hbound : ∀ x : IsingConfig d × (Sym2 (Site d) → Prop),
      ‖F (E.filter (· ∈ openBonds x.fst.val x.snd))‖ ≤ ∑ C ∈ E.powerset, ‖F C‖ := fun x ↦
    single_le_sum (f := fun C ↦ ‖F C‖) (fun _ _ ↦ norm_nonneg _)
      (mem_powerset.2 (filter_subset _ _))
  rw [percolatedMeasure, integral_map measurable_openBonds.aemeasurable
    hm.aestronglyMeasurable, integral_prod]
  · exact integral_congr_ae (.of_forall fun σ ↦ integral_coins_filter p σ.val hE F)
  exact .of_bound (hm.comp measurable_openBonds).aestronglyMeasurable _ (.of_forall hbound)

private lemma sum_finset_coe_sort {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (F : Finset α → M) :
    ∑ A : Finset s, F (A.map (Function.Embedding.subtype _)) = ∑ C ∈ s.powerset, F C := by
  classical
  refine sum_bij' (fun A _ ↦ A.map (Function.Embedding.subtype _))
    (fun C _ ↦ C.subtype (· ∈ s)) (fun A _ ↦ mem_powerset.2 fun e he ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun A _ ↦ ?_) (fun C hC ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨i, -, rfl⟩ := mem_map.1 he
    exact i.property
  · ext i
    simp
  · exact subtype_map_of_mem fun e he ↦ mem_powerset.1 hC he

/-- A sum over the sets of open bonds of a volume, as a sum over sets of bonds of `ℤ^d`. -/
private lemma sum_openBonds_powerset {α : Type*} [DecidableEq α] (s : Finset α) (q : α → ℝ)
    (F : Finset α → ℝ) :
    ∑ A : Finset s, (∏ i ∈ A, q i.val) * (∏ i ∈ Aᶜ, (1 - q i.val)) *
        F (A.map (Function.Embedding.subtype _)) =
      ∑ C ∈ s.powerset, (∏ e ∈ C, q e) * (∏ e ∈ s \ C, (1 - q e)) * F C := by
  rw [← sum_finset_coe_sort]
  refine sum_congr rfl fun A _ ↦ ?_
  have hcompl : s \ A.map (Function.Embedding.subtype _) =
      Aᶜ.map (Function.Embedding.subtype _) := by
    rw [compl_eq_univ_sdiff, map_sdiff, univ_eq_attach, attach_map_val]
  rw [hcompl, prod_map, prod_map]
  rfl

/-- Two sites carry the same spin after extension by plus spins if and only if the corresponding
vertices of the wired volume do. -/
private lemma isDiag_map_updateFinset {Δ : Finset (Site d)} (σ : Δ → ℤˣ) (e : Sym2 (Site d)) :
    (e.map (Function.updateFinset ⊥ Δ fun v ↦ decide (σ v = -1))).IsDiag ↔
      ((e.map (wiredVertex Δ)).map fun o ↦ Option.elim o (1 : ℤˣ) σ).IsDiag := by
  have hsite : (Function.updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) =
      (fun s : ℤˣ ↦ decide (s = -1)) ∘ (fun o ↦ Option.elim o (1 : ℤˣ) σ) ∘ wiredVertex Δ := by
    funext v
    rw [Function.updateFinset_def]
    by_cases hv : v ∈ Δ
    · simp [hv, wiredVertex_of_mem hv]
    · simp [hv, wiredVertex_of_notMem hv, show (1 : ℤˣ) ≠ -1 by decide]
  have hinj : Function.Injective fun s : ℤˣ ↦ decide (s = -1) := fun a b h ↦ by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp_all [show (1 : ℤˣ) ≠ -1 by decide]
  rw [hsite, ← Sym2.map_map, Sym2.isDiag_map hinj, ← Sym2.map_map]

/-- The mean in a wired volume, of a function of the bonds among `E`, as an Ising mean. -/
private lemma wiredMean_filter_eq_integral {p : unitInterval}
    (hp : (p : ℝ) = 1 - exp (-2 * β)) {Δ : Finset (Site d)} {E : Finset (Sym2 (Site d))}
    (hE : E ⊆ wiredBonds Δ) (F : Finset (Sym2 (Site d)) → ℝ) :
    wiredMean 2 p Δ (fun ω ↦ F (ω ∩ E)) =
      ∫ x, g[p, E, F, x] ∂(isingPotential d β 0).gibbsDistribution Δ ⊥ := by
  classical
  have h := RandomCluster.sum_weight_mul_div_eq_integral
    (fun e : wiredBonds Δ ↦ e.val.map (wiredVertex Δ)) (fun _ ↦ β)
    fun A ↦ F (A.map (Function.Embedding.subtype _) ∩ E)
  have hH := funext fun σ : Δ → ℤˣ ↦ sum_wiredBonds_eq_isingEnergy (d := d) β σ
  rw [hH, ← hp] at h
  rw [wiredMean_def]
  refine h.trans ((integral_congr_ae (.of_forall fun σ ↦ ?_)).trans
    (integral_gibbsDistribution_isingPotential_bot Δ fun x ↦ g[p, E, F, x]).symm)
  simp only [← isDiag_map_updateFinset]
  exact (sum_openBonds_powerset (wiredBonds Δ) (fun e ↦ (p : ℝ) *
      ite (Sym2.IsDiag (Sym2.map (Function.updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) e)) 1 0)
    fun C ↦ F (C ∩ E)).trans (sum_powerset_inter p _
      (fun e he ↦ (mem_wiredBonds.1 he).1) hE F)

/-- **The wired volumes converge to the percolated plus state** on the events that depend on
finitely many bonds. -/
theorem tendsto_wiredMean {p : unitInterval} (hp : (p : ℝ) = 1 - exp (-2 * β))
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) {Δ : ℕ → Finset (Site d)}
    (hΔ : Tendsto Δ atTop atTop) {E : Finset (Sym2 (Site d))}
    (hE : ∀ e ∈ E, e ∈ (latticeGraph d).edgeSet) (F : Finset (Sym2 (Site d)) → ℝ) :
    Tendsto (fun n ↦ wiredMean 2 p (Δ n) fun ω ↦ F (ω ∩ E)) atTop
      (𝓝 (∫ σ, g[p, E, F, σ.val] ∂μ)) := by
  have := hμ.isProbabilityMeasure
  have hsub : ∀ᶠ n in atTop, E ⊆ wiredBonds (Δ n) := by
    have hv : ∀ e ∈ E, ∃ v : Site d, v ∈ e := fun e _ ↦
      Sym2.ind (fun a b ↦ ⟨a, Sym2.mem_mk_left a b⟩) e
    choose! v hv using hv
    filter_upwards [hΔ.eventually_ge_atTop (E.image v)] with n hn e he
    exact mem_wiredBonds.2 ⟨hE e he, v e, hn (mem_image_of_mem v he), hv e he⟩
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (IsPlusState.tendsto (μ := ⟨μ, this⟩) hμ hΔ))
      (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_sum_powerset p E F⟩)
  refine hw.congr' ?_
  filter_upwards [hsub] with n hn
  refine (integral_isingKernel (β := β) (h := 0) (Δ n) (plusConfig d)
    fun ω ↦ g[p, E, F, ω.val]).trans ?_
  rw [plusConfig_val]
  exact (wiredMean_filter_eq_integral hp hn F).symm

theorem ConnectedOutside.mono {Λ Λ' : Finset (Site d)} {x : Site d} {ω ω' : Set (Sym2 (Site d))}
    (h : ConnectedOutside Λ' x ω) (hΛ : Λ ⊆ Λ') (hω : ω ⊆ ω') : ConnectedOutside Λ x ω' := by
  rw [connectedOutside_def] at h ⊢
  obtain ⟨y, hy, hr⟩ := h
  exact ⟨y, fun h' ↦ hy (hΛ h'), hr.mono (fromEdgeSet_mono hω)⟩

/-- A connection to the outside of `Λ` only uses bonds with an end in `Λ`. -/
theorem connectedOutside_inter_wiredBonds {Λ : Finset (Site d)} {x : Site d}
    {ω : Set (Sym2 (Site d))} (hω : ω ⊆ (latticeGraph d).edgeSet) :
    ConnectedOutside Λ x (ω ∩ wiredBonds Λ) ↔ ConnectedOutside Λ x ω := by
  rw [connectedOutside_def, connectedOutside_def]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.mono (fromEdgeSet_mono Set.inter_subset_left)⟩,
    fun ⟨y, hy, h⟩ ↦ ?_⟩
  by_cases hx : x ∈ Λ
  swap
  · exact ⟨x, hx, .refl x⟩
  obtain ⟨u, hu, v, hv, huv, hr⟩ := h.exists_adj_boundary (S := (Λ : Set (Site d))) hx hy
  have hmem {a b : Site d} (ha : a ∈ Λ) (hab : s(a, b) ∈ ω) :
      s(a, b) ∈ ω ∩ wiredBonds Λ :=
    ⟨hab, mem_wiredBonds.2 ⟨hω hab, a, ha, Sym2.mem_mk_left _ _⟩⟩
  have hle : SimpleGraph.fromEdgeSet ω ⊓ SimpleGraph.fromEdgeSet (Λ : Set (Site d)).sym2 ≤
      SimpleGraph.fromEdgeSet (ω ∩ wiredBonds Λ) := fun a b h ↦ by
    obtain ⟨h1, h2⟩ := h
    rw [fromEdgeSet_adj] at h1 h2 ⊢
    exact ⟨hmem (Set.mk_mem_sym2_iff.1 h2.1).1 h1.1, h1.2⟩
  rw [fromEdgeSet_adj] at huv
  refine ⟨v, hv, (hr.mono hle).trans (Adj.reachable ?_)⟩
  exact (fromEdgeSet_adj _).2 ⟨hmem hu huv.1, huv.2⟩

/-- Two vertices of `Δ` with the same image in `Λ` are joined if all the sites of `Δ` outside `Λ`
are joined to the ghost. -/
private lemma reachable_of_elim_wiredVertex_eq {Λ Δ : Finset (Site d)}
    {G : SimpleGraph (Option Δ)}
    (hghost : ∀ v ∈ Δ, v ∉ Λ → G.Reachable (wiredVertex Δ v) none) {a b : Option Δ}
    (hab : (a.elim none fun v ↦ wiredVertex Λ v.val) =
      b.elim none fun v ↦ wiredVertex Λ v.val) : G.Reachable a b := by
  set f : Option Δ → Option Λ := fun o ↦ o.elim none fun v ↦ wiredVertex Λ v.val with hf
  have hnone : ∀ o, f o = none → G.Reachable o none := by
    rintro (_ | ⟨v, hv⟩) ho
    · exact .refl _
    have hvΛ : v ∉ Λ := fun h' ↦ by
      simp [hf, wiredVertex_of_mem h'] at ho
    rw [← wiredVertex_of_mem hv]
    exact hghost v hv hvΛ
  change f a = f b at hab
  rcases hb : f b with _ | u
  · exact (hnone a (hab.trans hb)).trans (hnone b hb).symm
  have key : ∀ o, f o = some u → o = wiredVertex Δ u.val := by
    rintro (_ | ⟨v, hv⟩) ho
    · simp [hf] at ho
    by_cases hvΛ : v ∈ Λ
    swap
    · simp [hf, wiredVertex_of_notMem hvΛ] at ho
    simp only [hf, Option.elim_some, wiredVertex_of_mem hvΛ, Option.some.injEq] at ho
    rw [← ho, wiredVertex_of_mem hv]
  rw [key a (hab.trans hb), key b hb]

/-- **Domain comparison of clusters**: if all the sites of `Δ` outside `Λ` are joined to the ghost
by open bonds without an end in `Λ`, the volume `Δ` with these bonds has the clusters of `Λ`. -/
private lemma natCard_connectedComponent_wired {Λ Δ : Finset (Site d)} (h : Λ ⊆ Δ)
    (C : Finset (Sym2 (Site d)))
    (hghost : ∀ v ∈ Δ, v ∉ Λ → (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' ↑(wiredBonds Δ \ wiredBonds Λ))).Reachable
        (wiredVertex Δ v) none) :
    Nat.card (SimpleGraph.fromEdgeSet (Sym2.map (wiredVertex Δ) ''
        ↑(C ∪ (wiredBonds Δ \ wiredBonds Λ)))).ConnectedComponent =
      Nat.card (SimpleGraph.fromEdgeSet
        (Sym2.map (wiredVertex Λ) '' (C : Set (Sym2 (Site d))))).ConnectedComponent := by
  set f : Option Δ → Option Λ := fun o ↦ o.elim none fun v ↦ wiredVertex Λ v.val with hf
  have hfv (v : Site d) : f (wiredVertex Δ v) = wiredVertex Λ v := by
    by_cases hv : v ∈ Δ
    · rw [wiredVertex_of_mem hv]
      rfl
    · rw [wiredVertex_of_notMem hv, wiredVertex_of_notMem fun h' ↦ hv (h h')]
      rfl
  refine natCard_connectedComponent_eq_of_surjective (f := f) ?_ (fun a b hab ↦ ?_)
    (fun x y hxy ↦ ?_) fun a b ↦ reachable_of_elim_wiredVertex_eq fun v hv hv' ↦
      (hghost v hv hv').mono (fromEdgeSet_mono (Set.image_mono
        (coe_subset.2 subset_union_right)))
  · rintro (_ | ⟨u, hu⟩)
    · exact ⟨none, rfl⟩
    exact ⟨wiredVertex Δ u, (hfv u).trans (wiredVertex_of_mem hu)⟩
  · obtain ⟨⟨e, he, heq⟩, -⟩ := (fromEdgeSet_adj _).1 hab
    have hmap : (e.map (wiredVertex Λ)) = s(f a, f b) := by
      rw [show wiredVertex Λ = f ∘ wiredVertex Δ from funext fun v ↦ (hfv v).symm,
        ← Sym2.map_map, heq, Sym2.map_mk]
    rcases eq_or_ne (f a) (f b) with h' | h'
    · rw [h']
    refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, ?_, hmap⟩, h'⟩)
    rcases mem_union.1 he with he | he
    · exact he
    refine absurd ?_ h'
    have hout : ∀ v ∈ e, wiredVertex Λ v = none := fun v hv ↦ wiredVertex_of_notMem fun hv' ↦
      (mem_sdiff.1 he).2 (mem_wiredBonds.2
        ⟨(mem_wiredBonds.1 (mem_sdiff.1 he).1).1, v, hv', hv⟩)
    have hall : ∀ z ∈ s(f a, f b), z = none := fun z hz ↦ by
      rw [← hmap, Sym2.mem_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact hout v hv
    rw [hall _ (Sym2.mem_mk_left _ _), hall _ (Sym2.mem_mk_right _ _)]
  · obtain ⟨⟨e, he, heq⟩, -⟩ := (fromEdgeSet_adj _).1 hxy
    induction e using Sym2.ind with
    | _ v w =>
      rw [Sym2.map_mk] at heq
      have hadj : (SimpleGraph.fromEdgeSet (Sym2.map (wiredVertex Δ) ''
          ↑(C ∪ (wiredBonds Δ \ wiredBonds Λ)))).Reachable (wiredVertex Δ v)
            (wiredVertex Δ w) := by
        rcases eq_or_ne (wiredVertex Δ v) (wiredVertex Δ w) with h' | h'
        · rw [h']
        exact Adj.reachable ((fromEdgeSet_adj _).2
          ⟨⟨s(v, w), mem_union_left _ he, rfl⟩, h'⟩)
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, (hfv v).trans h1, (hfv w).trans h2, hadj⟩
      · exact ⟨_, _, (hfv w).trans h2, (hfv v).trans h1, hadj.symm⟩

/-- The bonds of the volume `Δ` with wired boundary. -/
local notation "E[" Δ "]" =>
  (fun e : ↥(wiredBonds Δ) ↦ Sym2.map (wiredVertex Δ) (Subtype.val e))

/-- The open bonds of `ℤ^d` given by a set of open bonds of a volume. -/
local notation "ω[" A "]" => (Finset.map (Function.Embedding.subtype _) A)

/-- The weight of the set `C` of open bonds of `ℤ^d` in the wired volume `Δ`, with bond weights
`p`. -/
local notation "w[" p ", " q ", " Δ ", " C "]" =>
  ((∏ e ∈ C, p e) * (∏ e ∈ wiredBonds Δ \ C, (1 - p e)) *
    q ^ Nat.card (SimpleGraph.ConnectedComponent (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' SetLike.coe C))))

open scoped Classical in
private lemma sum_weight_mul_eq_sum_powerset (p : Sym2 (Site d) → ℝ) (q : ℝ)
    (Δ : Finset (Site d)) (F : Finset (Sym2 (Site d)) → ℝ) :
    ∑ A, RandomCluster.weight E[Δ] (fun e ↦ p e.val) q A * F ω[A] =
      ∑ C ∈ (wiredBonds Δ).powerset, w[p, q, Δ, C] * F C := by
  rw [← sum_finset_coe_sort]
  refine sum_congr rfl fun A _ ↦ ?_
  have hcompl : wiredBonds Δ \ ω[A] = Aᶜ.map (Function.Embedding.subtype _) := by
    rw [compl_eq_univ_sdiff, map_sdiff, univ_eq_attach, attach_map_val]
  have himage : Sym2.map (wiredVertex Δ) '' SetLike.coe ω[A] = E[Δ] '' SetLike.coe A := by
    rw [coe_map, Set.image_image]
    rfl
  rw [RandomCluster.weight_def, hcompl, himage, prod_map, prod_map]
  rfl

open scoped Classical in
/-- The wired mean as a ratio of sums over sets of bonds of `ℤ^d`. -/
private lemma wiredMean_eq_sum_powerset (q p : ℝ) (Δ : Finset (Site d))
    (f : Finset (Sym2 (Site d)) → ℝ) :
    wiredMean q p Δ f =
      (∑ C ∈ (wiredBonds Δ).powerset, w[fun _ ↦ p, q, Δ, C] * f C) /
        ∑ C ∈ (wiredBonds Δ).powerset, w[fun _ ↦ p, q, Δ, C] := by
  have h1 := sum_weight_mul_eq_sum_powerset (fun _ ↦ p) q Δ fun _ ↦ 1
  simp only [mul_one] at h1
  rw [wiredMean_def, sum_weight_mul_eq_sum_powerset (fun _ ↦ p) q Δ f, h1]

/-- The wired mean is monotone in the function. -/
theorem wiredMean_mono {q p : ℝ} (hq : 1 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Finset (Site d)} {f g : Finset (Sym2 (Site d)) → ℝ} (h : ∀ C ⊆ wiredBonds Δ, f C ≤ g C) :
    wiredMean q p Δ f ≤ wiredMean q p Δ g := by
  classical
  rw [wiredMean_def, wiredMean_def]
  refine div_le_div_of_nonneg_right (sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
    (h _ fun e he ↦ ?_) (RandomCluster.weight_nonneg (fun _ ↦ hp0) (fun _ ↦ hp1)
      (zero_le_one.trans hq) A)) (sum_nonneg fun A _ ↦ RandomCluster.weight_nonneg (fun _ ↦ hp0)
        (fun _ ↦ hp1) (zero_le_one.trans hq) A)
  obtain ⟨i, -, rfl⟩ := mem_map.1 he
  exact i.property

/-- With the bonds of `Δ` without an end in `Λ` all open, the sums over the volume `Δ` are those
over the volume `Λ`. -/
private lemma sum_weight_ite_eq {Λ Δ : Finset (Site d)} (h : Λ ⊆ Δ) (p q : ℝ)
    (hghost : ∀ v ∈ Δ, v ∉ Λ → (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' ↑(wiredBonds Δ \ wiredBonds Λ))).Reachable
        (wiredVertex Δ v) none)
    (f : Finset (Sym2 (Site d)) → ℝ) :
    ∑ C ∈ (wiredBonds Δ).powerset,
        w[fun e ↦ ite (e ∈ wiredBonds Λ) p 1, q, Δ, C] * f (C ∩ wiredBonds Λ) =
      ∑ C ∈ (wiredBonds Λ).powerset, w[fun _ ↦ p, q, Λ, C] * f C := by
  have hsub : wiredBonds Λ ⊆ wiredBonds Δ := fun e he ↦ by
    obtain ⟨he, v, hv, hve⟩ := mem_wiredBonds.1 he
    exact mem_wiredBonds.2 ⟨he, v, h hv, hve⟩
  set O := wiredBonds Δ \ wiredBonds Λ with hO
  have hdisj {D : Finset (Sym2 (Site d))} (hD : D ⊆ wiredBonds Λ) : Disjoint D O :=
    disjoint_of_subset_left hD disjoint_sdiff
  have hcancel {D : Finset (Sym2 (Site d))} (hD : D ⊆ wiredBonds Λ) : (D ∪ O) \ O = D :=
    union_sdiff_cancel_right (hdisj hD)
  have hinter {D : Finset (Sym2 (Site d))} (hD : D ⊆ wiredBonds Λ) :
      (D ∪ O) ∩ wiredBonds Λ = D := by
    rw [union_inter_distrib_right, inter_eq_left.2 hD, hO, sdiff_inter_self, union_empty]
  have hinj : Set.InjOn (· ∪ O) (wiredBonds Λ).powerset := fun D hD D' hD' hDD ↦ by
    rw [← hcancel (mem_powerset.1 hD), ← hcancel (mem_powerset.1 hD')]
    exact congrArg (· \ O) hDD
  rw [← sum_subset (s₁ := (wiredBonds Λ).powerset.image (· ∪ O)), sum_image hinj]
  · refine sum_congr rfl fun D hD ↦ ?_
    have hD := mem_powerset.1 hD
    have hcompl : wiredBonds Δ \ (D ∪ O) = wiredBonds Λ \ D := by
      rw [union_comm, ← sdiff_sdiff_left, hO, Finset.sdiff_sdiff_eq_self hsub]
    have hopen : ∏ e ∈ D ∪ O, ite (e ∈ wiredBonds Λ) p 1 = ∏ _e ∈ D, p := by
      rw [prod_union (hdisj hD), prod_congr rfl fun e he ↦ ite_eq_left (hD he),
        prod_eq_one (s := O) fun e he ↦ ite_eq_right (mem_sdiff.1 he).2, mul_one]
    have hclosed : ∏ e ∈ wiredBonds Λ \ D, (1 - ite (e ∈ wiredBonds Λ) p 1) =
        ∏ _e ∈ wiredBonds Λ \ D, (1 - p) :=
      prod_congr rfl fun e he ↦ by rw [ite_eq_left (mem_sdiff.1 he).1]
    rw [hcompl, hopen, hclosed, hinter hD, natCard_connectedComponent_wired h D hghost]
  · refine image_subset_iff.2 fun D hD ↦ mem_powerset.2 ?_
    exact union_subset ((mem_powerset.1 hD).trans hsub) sdiff_subset
  intro C hC hC'
  have hmiss : ¬O ⊆ C := fun hOC ↦ hC' (mem_image.2 ⟨C ∩ wiredBonds Λ,
    mem_powerset.2 inter_subset_right, by
      refine (union_subset inter_subset_left hOC).antisymm fun e he ↦ ?_
      by_cases heΛ : e ∈ wiredBonds Λ
      · exact mem_union_left _ (mem_inter.2 ⟨he, heΛ⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_powerset.1 hC he, heΛ⟩)⟩)
  obtain ⟨e, heO, heC⟩ := not_subset.1 hmiss
  have h0 : ∏ e ∈ wiredBonds Δ \ C, (1 - ite (e ∈ wiredBonds Λ) p 1) = 0 :=
    prod_eq_zero (mem_sdiff.2 ⟨(mem_sdiff.1 heO).1, heC⟩)
      (by rw [ite_eq_right (mem_sdiff.1 heO).2, sub_self])
  rw [h0, mul_zero, zero_mul, zero_mul]

/-- **Comparison of wired volumes**: for `q ≥ 1` the mean of an increasing function of the bonds
with an end in `Λ` decreases when the volume grows, provided the sites of `Δ` outside `Λ` are
joined to the ghost by bonds without an end in `Λ`. -/
theorem wiredMean_inter_wiredBonds_le {q p : ℝ} (hq : 1 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Λ Δ : Finset (Site d)} (h : Λ ⊆ Δ)
    (hghost : ∀ v ∈ Δ, v ∉ Λ → (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' ↑(wiredBonds Δ \ wiredBonds Λ))).Reachable
        (wiredVertex Δ v) none)
    {f : Finset (Sym2 (Site d)) → ℝ} (hf : Monotone f) :
    wiredMean q p Δ (fun C ↦ f (C ∩ wiredBonds Λ)) ≤ wiredMean q p Λ f := by
  classical
  set p' : Sym2 (Site d) → ℝ := fun e ↦ ite (e ∈ wiredBonds Λ) p 1 with hp'
  have hle := RandomCluster.sum_weight_mul_div_le_of_le E[Δ] (p := fun _ ↦ p)
    (p' := fun e ↦ p' e.val) (q := q) (fun _ ↦ hp0)
    (fun e ↦ by simp only [hp']; split_ifs <;> [exact le_rfl; exact hp1])
    (fun e ↦ by simp only [hp']; split_ifs <;> [exact hp1; exact le_rfl]) hq
    (f := fun A ↦ f (ω[A] ∩ wiredBonds Λ))
    (fun A B hAB ↦ hf (inter_subset_inter_right (map_subset_map.2 hAB)))
  rw [wiredMean_def]
  refine hle.trans_eq ?_
  have h1 := sum_weight_mul_eq_sum_powerset p' q Δ fun _ ↦ 1
  have h2 := sum_weight_ite_eq h p q hghost fun _ ↦ 1
  simp only [mul_one] at h1 h2
  rw [sum_weight_mul_eq_sum_powerset p' q Δ fun C ↦ f (C ∩ wiredBonds Λ),
    sum_weight_ite_eq h p q hghost f, h1, h2, wiredMean_eq_sum_powerset]

/-- The sites of `Δ` outside `Λ` are joined to the ghost by a lattice path that avoids `Λ` and
leaves `Δ`. -/
private lemma reachable_wiredVertex_none_of_path {Λ Δ : Finset (Site d)} (γ : ℕ → Site d)
    (hγ : ∀ k, (latticeGraph d).Adj (γ k) (γ (k + 1))) (hΛ : ∀ k, γ k ∉ Λ)
    (hΔ : ∃ k, γ k ∉ Δ) :
    (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' ↑(wiredBonds Δ \ wiredBonds Λ))).Reachable
        (wiredVertex Δ (γ 0)) none := by
  obtain ⟨n, hn⟩ := hΔ
  rw [← wiredVertex_of_notMem hn]
  clear hn
  induction n with
  | zero => exact .refl _
  | succ k ih =>
    refine ih.trans ?_
    by_cases h : wiredVertex Δ (γ k) = wiredVertex Δ (γ (k + 1))
    · rw [h]
    have hend : ∃ v ∈ Δ, v ∈ s(γ k, γ (k + 1)) := by
      by_cases hk : γ k ∈ Δ
      · exact ⟨_, hk, Sym2.mem_mk_left _ _⟩
      by_cases hk' : γ (k + 1) ∈ Δ
      · exact ⟨_, hk', Sym2.mem_mk_right _ _⟩
      exact absurd ((wiredVertex_of_notMem hk).trans (wiredVertex_of_notMem hk').symm) h
    refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨s(γ k, γ (k + 1)), mem_sdiff.2
      ⟨mem_wiredBonds.2 ⟨hγ k, hend⟩, fun h' ↦ ?_⟩, rfl⟩, h⟩)
    obtain ⟨-, v, hv, hve⟩ := mem_wiredBonds.1 h'
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    exacts [hΛ k hv, hΛ (k + 1) hv]

/-- The box `[-n, n]^d`. -/
local notation "B[" d ", " n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

private lemma reachable_wiredVertex_none_of_notMem_box {n : ℕ} {Δ : Finset (Site d)}
    {v : Site d} (hv : v ∉ B[d, n]) :
    (SimpleGraph.fromEdgeSet
      (Sym2.map (wiredVertex Δ) '' ↑(wiredBonds Δ \ wiredBonds B[d, n]))).Reachable
        (wiredVertex Δ v) none := by
  obtain ⟨i, hi⟩ : ∃ i, ¬(-(n : ℤ) ≤ v i ∧ v i ≤ n) := by
    simpa only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] using hv
  obtain ⟨u, hu, hvu⟩ : ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ (u = 1 ↔ 0 ≤ v i) := by
    by_cases h : 0 ≤ v i
    · exact ⟨1, .inl rfl, iff_of_true rfl h⟩
    · exact ⟨-1, .inr rfl, iff_of_false (by decide) h⟩
  set γ : ℕ → Site d := fun k ↦ v + Pi.single i (u * k) with hγ
  have hγi (k : ℕ) : γ k i = v i + u * k := by simp [hγ]
  have h0 : γ 0 = v := by simp [hγ]
  rw [← h0]
  refine reachable_wiredVertex_none_of_path γ (fun k ↦ ?_) (fun k hk ↦ ?_) ?_
  · have hstep : γ (k + 1) = γ k + Pi.single i u := by
      simp only [hγ, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Pi.single_add, add_assoc]
    refine latticeGraph_adj_iff_exists.2 ⟨i, ?_⟩
    rcases hu with rfl | rfl
    · exact .inl hstep
    · exact .inr (by rw [hstep, Pi.single_neg, ← sub_eq_add_neg])
  · have hk := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
    rw [hγi] at hk
    rcases hu with rfl | rfl
    · have := hvu.1 rfl
      omega
    · have : ¬0 ≤ v i := fun h ↦ absurd (hvu.2 h) (by decide)
      omega
  · have hinj : Function.Injective γ := fun a b hab ↦ by
      have h := congrFun hab i
      rw [hγi, hγi, add_right_inj] at h
      have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
      exact_mod_cast mul_left_cancel₀ hu0 h
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset Δ
    exact ⟨k, hy⟩

private lemma monotone_box (d : ℕ) : Monotone fun n : ℕ ↦ B[d, n] := fun a b hab ↦
  Fintype.piFinset_subset _ _ fun _ ↦
    Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast hab)) (by exact_mod_cast hab)

private lemma tendsto_box_atTop (d : ℕ) : Tendsto (fun n : ℕ ↦ B[d, n]) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (monotone_box d) fun v ↦ ⟨∑ i, (v i).natAbs, ?_⟩
  refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 ?_)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast single_le_sum (f := fun j ↦ (v j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- A cluster is infinite if and only if it leaves every box. -/
private lemma infinite_reachable_iff (ω : Set (Sym2 (Site d))) :
    {y | (SimpleGraph.fromEdgeSet ω).Reachable 0 y}.Infinite ↔
      ∀ n, ConnectedOutside B[d, n] 0 ω := by
  simp only [connectedOutside_def]
  refine ⟨fun h n ↦ ?_, fun h hfin ↦ ?_⟩
  · obtain ⟨y, hy, hyn⟩ := h.exists_notMem_finset B[d, n]
    exact ⟨y, hyn, hy⟩
  obtain ⟨n, hn⟩ := ((tendsto_box_atTop d).eventually_ge_atTop hfin.toFinset).exists
  obtain ⟨y, hyn, hy⟩ := h n
  exact hyn (hn (hfin.mem_toFinset.2 hy))

/-- The event that the origin is connected to the outside of the box by bonds of the box. -/
local notation "S[" d ", " n "]" => (Set.ofPred fun ω : Set (Sym2 (Site d)) ↦
  ConnectedOutside B[d, n] 0 (Min.min ω (SetLike.coe (wiredBonds B[d, n]))))

private lemma antitone_connectedOutside_box (d : ℕ) : Antitone fun n ↦ S[d, n] :=
  fun n m hnm ω (h : ConnectedOutside _ _ _) ↦ by
    have hedge : ω ∩ wiredBonds B[d, m] ⊆ (latticeGraph d).edgeSet :=
      fun _ he ↦ (mem_wiredBonds.1 he.2).1
    exact ((connectedOutside_inter_wiredBonds hedge).2
      (h.mono (monotone_box d hnm) fun _ he ↦ he)).mono Subset.rfl
        (Set.inter_subset_inter_left _ Set.inter_subset_left)

/-- Under the percolated measure the cluster of the origin is infinite if and only if it leaves
every box by bonds of the box. -/
private lemma infinite_cluster_ae_eq (p : unitInterval) (μ : Measure (IsingConfig d)) :
    {ω | {y | (SimpleGraph.fromEdgeSet ω).Reachable 0 y}.Infinite} =ᵐ[percolatedMeasure p μ]
      ⋂ n, S[d, n] := by
  have hsub : ∀ᵐ ω ∂percolatedMeasure p μ, ω ⊆ (latticeGraph d).edgeSet := by
    refine (ae_map_iff measurable_openBonds.aemeasurable ?_).2
      (.of_forall fun x e he ↦ (mem_openBonds.1 he).1)
    exact measurableSet_setOfPred.2 (.forall fun e ↦ (measurable_set_mem e).imp measurable_const)
  filter_upwards [hsub] with ω hω
  refine (infinite_reachable_iff ω).trans ?_
  change _ ↔ ω ∈ ⋂ n, S[d, n]
  rw [Set.mem_iInter]
  exact forall_congr' fun n ↦ (connectedOutside_inter_wiredBonds hω).symm

open scoped Classical in
/-- The box events lie between the percolation density and the connection probabilities of the
boxes: the lower bound compares with the larger boxes by inclusion of events, the upper bound by
the comparison of volumes. -/
private lemma le_measureReal_box_le {p : unitInterval} (hp : (p : ℝ) = 1 - exp (-2 * β))
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) {θ : ℝ}
    (hθ : Tendsto (fun n ↦ wiredConnectionProb p B[d, n] 0) atTop (𝓝 θ)) (n : ℕ) :
    θ ≤ (percolatedMeasure p μ).real S[d, n] ∧
      (percolatedMeasure p μ).real S[d, n] ≤ wiredConnectionProb p B[d, n] 0 := by
  have := hμ.isProbabilityMeasure
  set F : Finset (Sym2 (Site d)) → ℝ :=
    fun C ↦ if ConnectedOutside B[d, n] 0 C then 1 else 0 with hF
  have hedge : ∀ e ∈ wiredBonds B[d, n], e ∈ (latticeGraph d).edgeSet :=
    fun e he ↦ (mem_wiredBonds.1 he).1
  have hmono : Monotone F := fun C D hCD ↦ by
    simp only [hF]
    split_ifs with h1 h2 <;> norm_num
    exact absurd (h1.mono Subset.rfl (coe_subset.2 hCD)) h2
  have hlim : Tendsto (fun m ↦ wiredMean 2 p B[d, m] fun C ↦ F (C ∩ wiredBonds B[d, n]))
      atTop (𝓝 ((percolatedMeasure p μ).real S[d, n])) := by
    have h : (percolatedMeasure p μ).real S[d, n] =
        ∫ ω, F ((wiredBonds B[d, n]).filter (· ∈ ω)) ∂percolatedMeasure p μ := by
      rw [← integral_indicator_one (measurableSet_connectedOutside_inter _ _ _)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hcoe : ((wiredBonds B[d, n]).filter (· ∈ ω) : Set (Sym2 (Site d))) =
          Min.min ω (SetLike.coe (wiredBonds B[d, n])) := by
        ext e
        rw [coe_filter]
        exact and_comm
      simp only [hF, hcoe, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [h, integral_percolatedMeasure p μ hedge]
    exact tendsto_wiredMean hp hμ (tendsto_box_atTop d) hedge F
  refine ⟨le_of_tendsto_of_tendsto hθ hlim ?_, le_of_tendsto hlim ?_⟩
  all_goals
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [wiredConnectionProb_def]
  · refine wiredMean_mono one_le_two p.property.left p.property.right fun C hC ↦ ?_
    have hCe : (C : Set (Sym2 (Site d))) ⊆ (latticeGraph d).edgeSet :=
      fun e he ↦ (mem_wiredBonds.1 (hC he)).1
    have himp : ConnectedOutside B[d, m] 0 C →
        ConnectedOutside B[d, n] 0 ↑(C ∩ wiredBonds B[d, n]) := fun h ↦ by
      rw [coe_inter, connectedOutside_inter_wiredBonds hCe]
      exact h.mono (monotone_box d hm) Subset.rfl
    simp only [hF]
    split_ifs with h1 h2 <;> norm_num
    exact absurd (himp h1) h2
  · exact wiredMean_inter_wiredBonds_le one_le_two p.property.left p.property.right
      (monotone_box d hm) (fun v _ hv ↦ reachable_wiredVertex_none_of_notMem_box hv) hmono

open scoped Classical in
/-- **The percolation density of the wired random-cluster model** with two colours is the
probability that the origin lies in an infinite cluster under the percolated plus state. -/
theorem measureReal_infinite_cluster_eq_wiredPercolationDensity {p : unitInterval}
    (hp : (p : ℝ) = 1 - exp (-2 * β)) {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) :
    (percolatedMeasure p μ).real {ω | {y | (SimpleGraph.fromEdgeSet ω).Reachable 0 y}.Infinite} =
      wiredPercolationDensity d p := by
  have := hμ.isProbabilityMeasure
  have hθ : Tendsto (fun n ↦ wiredConnectionProb p B[d, n] 0) atTop
      (𝓝 (wiredPercolationDensity d p)) := by
    have h := hμ.tendsto_wiredConnectionProb 0
    rw [← hp] at h
    rw [wiredPercolationDensity_def, h.limUnder_eq]
    exact h.comp (tendsto_box_atTop d)
  have htend : Tendsto (fun n ↦ (percolatedMeasure p μ).real S[d, n]) atTop
      (𝓝 ((percolatedMeasure p μ).real (⋂ n, S[d, n]))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_connectedOutside_inter _ _ _).nullMeasurableSet)
      (antitone_connectedOutside_box d) ⟨0, measure_ne_top _ _⟩)
  rw [measureReal_congr (infinite_cluster_ae_eq p μ)]
  exact tendsto_nhds_unique htend (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hθ (fun n ↦ (le_measureReal_box_le hp hμ hθ n).1) fun n ↦ (le_measureReal_box_le hp hμ hθ n).2)

end TauCeti
