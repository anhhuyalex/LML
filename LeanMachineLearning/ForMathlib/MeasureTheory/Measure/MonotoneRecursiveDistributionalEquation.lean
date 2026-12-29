/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotoneConcave
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RecursiveDistributionalEquation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Integral.ContinuousMap
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction

/-!
# Monotone recursive distributional equations

A recursive distributional equation `μ = law (F ω (u 0, ..., u (n - 1)))`, `u i ∼ μ` i.i.d., with
`F ω` continuous and monotone on a compact set of reals, has a solution above any law `μ₀` which
the recursion moves up: `μ₀ ≤ T μ₀` in the stochastic order. No contraction is needed, so this
gives solutions in the regimes where there are several of them (compare
`MeasureTheory.existsUnique_isFixedPt_map_prod_infinitePi`).

The stochastic order is written out: `∫ g ∂μ ≤ ∫ g ∂ν` for all continuous monotone `g`.

When `F ω` is moreover concave on `[0, b] ^ ι` and `r * b ≤ F ω 0`, there is only one solution on
`[0, b]`, although the recursion need not contract: two copies started at `0` and at `b` and driven
by the same randomness satisfy `(1 - (1 - r) ^ n) * y ≤ x ≤ y` after `n` steps.

## Main results

* `MeasureTheory.integral_pi_le_integral_pi_of_monotone`: products preserve the stochastic order;
* `MeasureTheory.exists_isFixedPt_map_prod_pi_of_monotone`: the solution above `μ₀`;
* `MeasureTheory.IsMonotoneConcaveRecursion.existsUnique_isFixedPt`: uniqueness in the concave
  case, with geometric convergence
  (`MeasureTheory.IsMonotoneConcaveRecursion.transportCost_iterate_le`);
* `MeasureTheory.IsMonotoneConcaveRecursion.transportCost_le_of_sub_le`: the solution depends on
  the recursion in a Lipschitz way.
-/

@[expose] public section

open TauCeti

open Filter Function
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory

/-- **Product measures preserve the stochastic order.** -/
theorem integral_pi_le_integral_pi_of_monotone {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [Preorder E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    {μ ν : Fin n → Measure E} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i (g : E → ℝ), Continuous g → Monotone g → ∫ x, g x ∂μ i ≤ ∫ x, g x ∂ν i)
    {G : (Fin n → E) → ℝ} (hGc : Continuous G) (hGm : Monotone G) :
    ∫ u, G u ∂Measure.pi μ ≤ ∫ u, G u ∂Measure.pi ν := by
  induction n with
  | zero => rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    have hc : Continuous fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n + 1) → E) :=
      continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_snd
    have hcons : Continuous fun p : E × (Fin n → E) => G (Fin.cons p.1 p.2) := hGc.comp hc
    have hct : ∀ t : E, Continuous fun u : Fin n → E => G (Fin.cons t u) := fun t =>
      hGc.comp (hc.comp (continuous_const.prodMk continuous_id))
    have hsplit : ∀ (κ : Fin (n + 1) → Measure E) [∀ i, IsProbabilityMeasure (κ i)],
        ∫ u, G u ∂Measure.pi κ =
          ∫ t, ∫ u, G (Fin.cons t u) ∂Measure.pi (fun j => κ (Fin.succ j)) ∂κ 0 := by
      intro κ _
      have hmp := measurePreserving_piFinSuccAbove κ 0
      simp only [Fin.succAbove_zero] at hmp
      rw [← integral_prod (fun p : E × (Fin n → E) => G (Fin.cons p.1 p.2))
          hcons.integrable_of_compactSpace,
        ← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [MeasurableEquiv.piFinSuccAbove_apply]
    have hmono : ∀ t, Monotone fun u : Fin n → E => G (Fin.cons t u) := fun t u v huv =>
      hGm fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using huv j
    obtain ⟨C, hC⟩ : ∃ C, ∀ u, ‖G u‖ ≤ C :=
      ⟨‖BoundedContinuousFunction.mkOfCompact ⟨G, hGc⟩‖, fun u =>
        (BoundedContinuousFunction.mkOfCompact ⟨G, hGc⟩).norm_coe_le_norm u⟩
    -- integrating out all coordinates but the first is continuous
    have hpc : ∀ (κ : Measure (Fin n → E)) [IsFiniteMeasure κ],
        Continuous fun t => ∫ u, G (Fin.cons t u) ∂κ := fun κ _ =>
      continuous_of_dominated (fun t => (hct t).aestronglyMeasurable)
        (fun t => ae_of_all _ fun u => hC _) (integrable_const C)
        (ae_of_all _ fun u => hcons.comp (continuous_id.prodMk continuous_const))
    set H := fun t => ∫ u, G (Fin.cons t u) ∂Measure.pi (fun j => ν (Fin.succ j)) with hH
    have hHc : Continuous H := hpc _
    have hHm : Monotone H := fun t t' htt => by
      refine integral_mono (hct t).integrable_of_compactSpace
        (hct t').integrable_of_compactSpace fun u => hGm fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using htt
      · simp
    rw [hsplit μ, hsplit ν]
    refine le_trans (integral_mono (hpc _).integrable_of_compactSpace
      hHc.integrable_of_compactSpace fun t => ?_) (h 0 H hHc hHm)
    exact ih (fun i => h _) (hct t) (hmono t)

/-- A Lipschitz function on a set of reals is the difference of two monotone Lipschitz functions,
`f = (f + L x) - L x`; hence integrals against probability measures on a compact set which converge
for every continuous monotone function converge weakly. -/
theorem ProbabilityMeasure.tendsto_of_forall_monotone_integral_tendsto {K : Set ℝ} [CompactSpace K]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m : ι → ProbabilityMeasure K}
    {μ : ProbabilityMeasure K}
    (h : ∀ g : K → ℝ, Continuous g → Monotone g →
      Tendsto (fun k => ∫ x, g x ∂(m k : Measure K)) l (𝓝 (∫ x, g x ∂(μ : Measure K)))) :
    Tendsto m l (𝓝 μ) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f _ ⟨L, hL⟩ => ?_
  have hval : Continuous fun x : K => (L : ℝ) * (x : ℝ) :=
    continuous_const.mul continuous_subtypeVal
  have hvalm : Monotone fun x : K => (L : ℝ) * (x : ℝ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left hxy L.val_nonneg
  have hsumm : Monotone fun x : K => f x + (L : ℝ) * (x : ℝ) := fun x y hxy => by
    have hd : dist x y = y - x := by
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy))]
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq, hd] at h1
    dsimp only
    linarith [(le_abs_self _).trans h1]
  have hsplit : ∀ μ : ProbabilityMeasure K, ∫ x, f x ∂(μ : Measure K) =
      ∫ x, (f x + (L : ℝ) * (x : ℝ)) ∂(μ : Measure K) -
        ∫ x, (L : ℝ) * (x : ℝ) ∂(μ : Measure K) := fun μ => by
    rw [integral_add hL.continuous.integrable_of_compactSpace hval.integrable_of_compactSpace,
      add_sub_cancel_right]
  simp only [hsplit]
  exact (h _ (hL.continuous.add hval) hsumm).sub (h _ hval hvalm)

/-- **Increasing sequences for the stochastic order converge.** If the integrals of every continuous
monotone function against the laws `m k` on a compact set of reals increase with `k`, then `m k`
converges weakly to a law above all of them. -/
theorem ProbabilityMeasure.exists_tendsto_of_forall_monotone_integral {K : Set ℝ} [CompactSpace K]
    {m : ℕ → ProbabilityMeasure K}
    (h : ∀ g : K → ℝ, Continuous g → Monotone g → Monotone fun k => ∫ x, g x ∂(m k : Measure K)) :
    ∃ μ : ProbabilityMeasure K, Tendsto m atTop (𝓝 μ) ∧ ∀ g : K → ℝ, Continuous g → Monotone g →
      ∀ k, ∫ x, g x ∂(m k : Measure K) ≤ ∫ x, g x ∂(μ : Measure K) := by
  obtain ⟨μ, φ, hφ, hsub⟩ := CompactSpace.tendsto_subseq m
  -- along the whole sequence, the integrals of monotone functions converge
  have hfull : ∀ g : K → ℝ, Continuous g → Monotone g →
      Tendsto (fun k => ∫ x, g x ∂(m k : Measure K)) atTop (𝓝 (∫ x, g x ∂(μ : Measure K))) :=
    fun g hg hgm => (tendsto_iff_tendsto_subseq_of_monotone (h g hg hgm) hφ.tendsto_atTop).2
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hsub) (.mkOfCompact ⟨g, hg⟩))
  exact ⟨μ, tendsto_of_forall_monotone_integral_tendsto hfull, fun g hg hgm =>
    (h g hg hgm).ge_of_tendsto (hfull g hg hgm)⟩

/-- **A continuous random recursion is weakly continuous in the law of its arguments.** If `F ω` is
continuous on the power `K ^ n` of a compact space, and `m k → μ` weakly, then the laws of `F`
applied to i.i.d. copies of `m k` converge weakly, against every bounded continuous function. -/
private theorem tendsto_integral_integral_pi {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {K : Set ℝ} [CompactSpace K] {n : ℕ} {F : Ω → (Fin n → K) → K}
    (hF : Measurable fun p : Ω × (Fin n → K) => F p.1 p.2) (hFc : ∀ ω, Continuous (F ω))
    {m : ℕ → ProbabilityMeasure K} {μ : ProbabilityMeasure K} (hm : Tendsto m atTop (𝓝 μ))
    (f : BoundedContinuousFunction K ℝ) :
    Tendsto (fun k => ∫ ω, ∫ u, f (F ω u) ∂Measure.pi (fun _ : Fin n => (m k : Measure K)) ∂ρ) atTop
      (𝓝 (∫ ω, ∫ u, f (F ω u) ∂Measure.pi (fun _ : Fin n => (μ : Measure K)) ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun k => ?_)
    (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · exact (f.continuous.measurable.comp hF).stronglyMeasurable.integral_prod_right'
      |>.aestronglyMeasurable
  · simpa using norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun _ : Fin n => (m k : Measure K))
      (ae_of_all _ fun u => f.norm_coe_le_norm (F ω u))
  · have hpi : Tendsto (fun k => ProbabilityMeasure.pi fun _ : Fin n => m k) atTop
        (𝓝 (ProbabilityMeasure.pi fun _ : Fin n => μ)) :=
      (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ => hm)
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpi)
      (.mkOfCompact ⟨fun u => f (F ω u), f.continuous.comp (hFc ω)⟩)

/-- The iterates of a monotone random recursion from a law which it moves up increase in the
stochastic order: `hT` says that `T μ` is the law of `F` applied to i.i.d. copies of `μ`. -/
private theorem integral_iterate_le_integral_iterate_succ {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {K : Set ℝ} [CompactSpace K] {n : ℕ}
    {F : Ω → (Fin n → K) → K} (hF : Measurable fun p : Ω × (Fin n → K) => F p.1 p.2)
    (hFc : ∀ ω, Continuous (F ω)) (hFm : ∀ ω, Monotone (F ω))
    {T : ProbabilityMeasure K → ProbabilityMeasure K}
    (hT : ∀ μ (g : K → ℝ), Continuous g → ∫ x, g x ∂(T μ : Measure K) =
      ∫ ω, ∫ u, g (F ω u) ∂Measure.pi (fun _ : Fin n => (μ : Measure K)) ∂ρ)
    {μ₀ : ProbabilityMeasure K} (h0 : ∀ g : K → ℝ, Continuous g → Monotone g →
      ∫ x, g x ∂(μ₀ : Measure K) ≤ ∫ x, g x ∂(T μ₀ : Measure K)) (k : ℕ) :
    ∀ g : K → ℝ, Continuous g → Monotone g →
      ∫ x, g x ∂(T^[k] μ₀ : Measure K) ≤ ∫ x, g x ∂(T^[k + 1] μ₀ : Measure K) := by
  have hsm : ∀ (μ : ProbabilityMeasure K) (g : K → ℝ), Continuous g →
      Integrable (fun p : Ω × (Fin n → K) => g (F p.1 p.2))
        (ρ.prod (Measure.pi fun _ : Fin n => (μ : Measure K))) := fun μ g hg =>
    hg.integrable_of_compactSpace.comp_measurable hF
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro g hg hgm
    rw [iterate_succ_apply' T (k + 1), hT _ g hg]
    conv_lhs => rw [iterate_succ_apply' T k, hT _ g hg]
    refine integral_mono (hsm _ g hg).integral_prod_left (hsm _ g hg).integral_prod_left
      fun ω => ?_
    exact integral_pi_le_integral_pi_of_monotone (fun _ => ih) (hg.comp (hFc ω))
      (hgm.comp (hFm ω))

/-- **A monotone recursive distributional equation has a solution above every law which it moves
up.** Let `F ω` be continuous and monotone on a compact set `K` of reals, and let `μ₀` be smaller
than the law of `F` applied to i.i.d. copies of `μ₀`, in the stochastic order. Then some law which
reproduces itself lies above `μ₀`: it is the limit of the iteration from `μ₀`. -/
theorem exists_isFixedPt_map_prod_pi_of_monotone {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {K : Set ℝ} [CompactSpace K] {n : ℕ} {F : Ω → (Fin n → K) → K}
    (hF : Measurable fun p : Ω × (Fin n → K) => F p.1 p.2) (hFc : ∀ ω, Continuous (F ω))
    (hFm : ∀ ω, Monotone (F ω)) (μ₀ : Measure K) [IsProbabilityMeasure μ₀]
    (h0 : ∀ g : K → ℝ, Continuous g → Monotone g → ∫ x, g x ∂μ₀ ≤
      ∫ x, g x ∂(ρ.prod (Measure.pi fun _ : Fin n => μ₀)).map (fun p => F p.1 p.2)) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧
      (ρ.prod (Measure.pi fun _ : Fin n => μ)).map (fun p => F p.1 p.2) = μ ∧
      ∀ g : K → ℝ, Continuous g → Monotone g → ∫ x, g x ∂μ₀ ≤ ∫ x, g x ∂μ := by
  set T : ProbabilityMeasure K → ProbabilityMeasure K := fun μ =>
    ⟨(ρ.prod (Measure.pi fun _ : Fin n => (μ : Measure K))).map (fun p => F p.1 p.2),
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance⟩ with hT
  have hTint : ∀ (μ : ProbabilityMeasure K) (g : K → ℝ), Continuous g →
      ∫ x, g x ∂(T μ : Measure K) =
        ∫ ω, ∫ u, g (F ω u) ∂Measure.pi (fun _ : Fin n => (μ : Measure K)) ∂ρ :=
    fun μ g hg => by
      change ∫ x, g x ∂(ρ.prod _).map _ = _
      rw [integral_map hF.aemeasurable hg.aestronglyMeasurable]
      exact integral_prod _ (hg.integrable_of_compactSpace.comp_measurable hF)
  set m : ℕ → ProbabilityMeasure K := fun k => T^[k] ⟨μ₀, inferInstance⟩ with hm
  have hmsucc : ∀ k, m (k + 1) = T (m k) := fun k => iterate_succ_apply' T k _
  obtain ⟨μs, hconv, hle⟩ := ProbabilityMeasure.exists_tendsto_of_forall_monotone_integral
    fun g hg hgm => monotone_nat_of_le_succ fun k =>
      integral_iterate_le_integral_iterate_succ hF hFc hFm hTint (μ₀ := ⟨μ₀, inferInstance⟩) h0 k
        g hg hgm
  -- the recursion is weakly continuous
  have hTconv : Tendsto (fun k => T (m k)) atTop (𝓝 (T μs)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simp only [hTint _ _ f.continuous]
    exact tendsto_integral_integral_pi hF hFc hconv f
  have hfix : T μs = μs := by
    refine tendsto_nhds_unique hTconv ?_
    simp only [← hmsucc]
    exact hconv.comp (tendsto_add_atTop_nat 1)
  exact ⟨μs, inferInstance, congrArg Subtype.val hfix, fun g hg hgm => hle g hg hgm 0⟩

/-- A random recursion `F ω` which is monotone and concave on `[0, b] ^ ι`, takes values at least
`r * b` at `0` and at most `b` at `b`. -/
structure IsMonotoneConcaveRecursion {Ω ι : Type*} (F : Ω → (ι → ℝ) → ℝ) (b r : ℝ) : Prop where
  concaveOn : ∀ ω, ConcaveOn ℝ (Set.Icc 0 fun _ => b) (F ω)
  monotoneOn : ∀ ω, MonotoneOn (F ω) (Set.Icc 0 fun _ => b)
  le_map_zero : ∀ ω, r * b ≤ F ω 0
  map_top_le : ∀ ω, F ω (fun _ => b) ≤ b

namespace IsMonotoneConcaveRecursion

open ProbabilityTheory
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {F G : Ω → (ι → ℝ) → ℝ} {b r δ : ℝ}

/-- Pairs `(x, y)` in `[0, b]²` with `t * y ≤ x ≤ y`. -/
private def ratioSet (b t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 b ∧ p.2 ∈ Set.Icc 0 b ∧ t * p.2 ≤ p.1 ∧ p.1 ≤ p.2}

private theorem measurableSet_ratioSet (b t : ℝ) : MeasurableSet (ratioSet b t) :=
  (measurable_fst measurableSet_Icc).inter <| (measurable_snd measurableSet_Icc).inter <|
    (measurableSet_le (measurable_snd.const_mul t) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)

omit [MeasurableSpace Ω] [Countable ι] in
/-- One step of two recursions `G ≤ F`, `(1 - ε) * F ≤ G`, driven by the same randomness. -/
private theorem mem_ratioSet_step (hG : IsMonotoneConcaveRecursion G b r)
    (hF : IsMonotoneConcaveRecursion F b r) (hb : 0 ≤ b) (hr : 0 ≤ r) {ε t : ℝ}
    (hle : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), G ω u ≤ F ω u)
    (hge : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), (1 - ε) * F ω u ≤ G ω u)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) (w : ι → ℝ × ℝ) (hw : ∀ i, w i ∈ ratioSet b t) :
    (G ω fun i => (w i).1, F ω fun i => (w i).2) ∈
      ratioSet b (t * (1 - ε) + (1 - t) * r) := by
  set u := fun i => (w i).1 with hu
  set v := fun i => (w i).2 with hv
  have hum : u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun i => (hw i).1.1, fun i => (hw i).1.2⟩
  have hvm : v ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun i => (hw i).2.1.1,
    fun i => (hw i).2.1.2⟩
  have h00 : (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨le_rfl, fun _ => hb⟩
  have htop : (fun _ => b) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun _ => hb, le_rfl⟩
  have hGu0 : 0 ≤ G ω u :=
    (mul_nonneg hr hb).trans ((hG.le_map_zero ω).trans (hG.monotoneOn ω h00 hum hum.1))
  have hFvb : F ω v ≤ b := (hF.monotoneOn ω hvm htop hvm.2).trans (hF.map_top_le ω)
  have huv : G ω u ≤ F ω v :=
    (hle ω u hum).trans (hF.monotoneOn ω hum hvm fun i => (hw i).2.2.2)
  refine ⟨⟨hGu0, huv.trans hFvb⟩, ⟨hGu0.trans huv, hFvb⟩, ?_, huv⟩
  exact (hG.concaveOn ω).smul_le_map_of_smul_le (hG.monotoneOn ω) (b := b) (s := 1 - ε)
    (hG.le_map_zero ω) hr hFvb (hge ω v hvm) ht.1 ht.2 hum hvm fun i => (hw i).2.2.1

/-- **Coupled population dynamics.** Iterating two recursions with the same randomness from a
coupling preserves the ratio sets, and has the two iterations as marginals. -/
private theorem exists_coupling_iterate (hGm : Measurable fun p : Ω × (ι → ℝ) => G p.1 p.2)
    (hFm : Measurable fun p : Ω × (ι → ℝ) => F p.1 p.2)
    (hG : IsMonotoneConcaveRecursion G b r) (hF : IsMonotoneConcaveRecursion F b r)
    (hb : 0 ≤ b) (hr : 0 ≤ r) {ε : ℝ}
    (hle : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), G ω u ≤ F ω u)
    (hge : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), (1 - ε) * F ω u ≤ G ω u)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hts : ∀ n, t (n + 1) = t n * (1 - ε) + (1 - t n) * r) (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] (hπ : π (ratioSet b (t 0)) = 1) (n : ℕ) :
    ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ γ (ratioSet b (t n)) = 1 ∧
      γ.fst = (fun μ => (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map
        fun p => G p.1 p.2)^[n] π.fst ∧
      γ.snd = (fun μ => (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map
        fun p => F p.1 p.2)^[n] π.snd := by
  induction n with
  | zero => exact ⟨π, ‹_›, hπ, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨γ, hγ, hγR, h1, h2⟩ := ih
    set S : Ω × (ι → ℝ × ℝ) → ℝ × ℝ := fun p =>
      (G p.1 fun i => (p.2 i).1, F p.1 fun i => (p.2 i).2) with hS
    have hfst : Measurable fun p : Ω × (ι → ℝ × ℝ) => (p.1, fun i => (p.2 i).1) :=
      measurable_fst.prodMk (.of_eval fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    have hsnd : Measurable fun p : Ω × (ι → ℝ × ℝ) => (p.1, fun i => (p.2 i).2) :=
      measurable_fst.prodMk (.of_eval fun i =>
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
    have hSm : Measurable S := (hGm.comp hfst).prodMk (hFm.comp hsnd)
    refine ⟨(ρ.prod (Measure.infinitePi fun _ : ι => γ)).map S,
      (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
    · refine map_prod_infinitePi_apply_eq_one (F := fun ω w =>
        (G ω fun i => (w i).1, F ω fun i => (w i).2)) hSm (measurableSet_ratioSet b (t n))
        (measurableSet_ratioSet b (t (n + 1))) (fun ω w hw => ?_) γ hγR
      rw [hts]
      exact mem_ratioSet_step hG hF hb hr hle hge (ht n) ω w hw
    · simp only [Function.iterate_succ_apply', ← h1]
      rw [Measure.fst, Measure.map_map measurable_fst hSm, Measure.fst,
        map_prod_infinitePi_map_comp hGm measurable_fst γ]
      rfl
    · simp only [Function.iterate_succ_apply', ← h2]
      rw [Measure.snd, Measure.map_map measurable_snd hSm, Measure.snd,
        map_prod_infinitePi_map_comp hFm measurable_snd γ]
      rfl

/-- On the ratio set the two coordinates are within `(1 - t) * b` of each other. -/
private theorem integral_sub_of_ratioSet {t : ℝ} (ht : t ≤ 1)
    {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] (hγ : γ (ratioSet b t) = 1) :
    transportCost (fun z => edist z.1 z.2) γ.fst γ.snd ≤
        ENNReal.ofReal (∫ x, x ∂γ.snd - ∫ x, x ∂γ.fst) ∧
      ∫ x, x ∂γ.snd - ∫ x, x ∂γ.fst ≤ (1 - t) * b ∧ ∫ x, x ∂γ.fst ≤ ∫ x, x ∂γ.snd := by
  have hae : ∀ᵐ p ∂γ, p ∈ ratioSet b t :=
    (mem_ae_iff_prob_eq_one (measurableSet_ratioSet b t)).2 hγ
  have hbdd : ∀ f : ℝ × ℝ → ℝ, Measurable f → (∀ p ∈ ratioSet b t, f p ∈ Set.Icc 0 b) →
      Integrable f γ := fun f hf h => .of_bound hf.aestronglyMeasurable b <| hae.mono fun p hp => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h p hp).1]
    exact (h p hp).2
  have h1 := hbdd Prod.fst measurable_fst fun p hp => hp.1
  have h2 := hbdd Prod.snd measurable_snd fun p hp => hp.2.1
  have hsnd : ∫ x, x ∂γ.snd = ∫ p, p.2 ∂γ :=
    integral_map measurable_snd.aemeasurable aestronglyMeasurable_id
  have hfst : ∫ x, x ∂γ.fst = ∫ p, p.1 ∂γ :=
    integral_map measurable_fst.aemeasurable aestronglyMeasurable_id
  have hsub : ∫ x, x ∂γ.snd - ∫ x, x ∂γ.fst = ∫ p, (p.2 - p.1) ∂γ := by
    rw [hsnd, hfst, integral_sub h2 h1]
  have hnn : 0 ≤ᵐ[γ] fun p => p.2 - p.1 := hae.mono fun p hp => sub_nonneg.2 hp.2.2.2
  rw [← sub_nonneg (a := ∫ x, x ∂γ.snd), hsub]
  refine ⟨(transportCost_le_lintegral (π := γ) ⟨rfl, rfl⟩ _).trans_eq ?_, ?_,
    integral_nonneg_of_ae hnn⟩
  · rw [ofReal_integral_eq_lintegral_ofReal (f := fun p : ℝ × ℝ => p.2 - p.1) (h2.sub h1) hnn]
    refine lintegral_congr_ae (hae.mono fun p hp => ?_)
    simp only [edist_comm p.1 p.2, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hp.2.2.2)]
  · refine (integral_mono_ae (h2.sub h1) (integrable_const ((1 - t) * b))
      (hae.mono fun p hp => ?_)).trans_eq (by simp)
    simp only [Pi.sub_apply]
    nlinarith [hp.2.2.1, mul_le_mul_of_nonneg_left hp.2.1.2 (sub_nonneg.2 ht)]

omit [MeasurableSpace Ω] [Countable ι] in
private theorem le_one (hF : IsMonotoneConcaveRecursion F b r) (hb : 0 < b) (ω : Ω) :
    r ≤ 1 := by
  have h00 : (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨le_rfl, fun _ => hb.le⟩
  have htop : (fun _ => b) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun _ => hb.le, le_rfl⟩
  have := (hF.le_map_zero ω).trans ((hF.monotoneOn ω h00 htop htop.1).trans (hF.map_top_le ω))
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hb

/-- **The extreme populations close up**: any iteration is within `b * (1 - r) ^ n` of the one
started at `0`, whatever its start on `[0, b]`. -/
private theorem transportCost_iterate_dirac_le
    (hFm : Measurable fun p : Ω × (ι → ℝ) => F p.1 p.2) (hF : IsMonotoneConcaveRecursion F b r)
    (hb : 0 < b) (hr : 0 ≤ r) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 b) = 1) (n : ℕ) :
    transportCost (fun z => edist z.1 z.2)
        ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n]
          (Measure.dirac 0))
        ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] μ) ≤
      ENNReal.ofReal (b * (1 - r) ^ n) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ρ
  have hr1 := hF.le_one hb (Classical.arbitrary Ω)
  set t : ℕ → ℝ := fun n => 1 - (1 - r) ^ n with ht
  have htm : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hr1) (sub_le_self _ hr)),
      sub_le_self _ (pow_nonneg (sub_nonneg.2 hr1) n)⟩
  have h0b : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb.le⟩
  have hbb : b ∈ Set.Icc 0 b := ⟨hb.le, le_rfl⟩
  have hcoup : ∀ (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      (∀ᵐ x ∂α, ∀ᵐ y ∂β, x ∈ Set.Icc 0 b ∧ y ∈ Set.Icc 0 b ∧ x ≤ y) →
      ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ γ (ratioSet b (t n)) = 1 ∧
        γ.fst = (fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map
          fun p => F p.1 p.2)^[n] α ∧
        γ.snd = (fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map
          fun p => F p.1 p.2)^[n] β := by
    intro α β _ _ h
    have hR : (α.prod β) (ratioSet b (t 0)) = 1 := by
      refine (mem_ae_iff_prob_eq_one (measurableSet_ratioSet b _)).1 ?_
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_ratioSet b _)).2 ?_
      refine h.mono fun x hx => hx.mono fun y hy => ⟨hy.1, hy.2.1, ?_, hy.2.2⟩
      simpa [ht] using hy.1.1
    have := exists_coupling_iterate (ρ := ρ) hFm hFm hF hF hb.le hr (ε := 0) (fun _ _ _ => le_rfl)
      (fun _ _ _ => by rw [sub_zero, one_mul]) htm
      (fun n => by simp only [ht, pow_succ]; ring) (α.prod β) hR n
    simpa only [Measure.fst_prod, Measure.snd_prod] using this
  have haeμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 b := (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ
  have hae0 : ∀ {P : ℝ → Prop} (a : ℝ), P a → ∀ᵐ x ∂Measure.dirac a, P x := fun a ha => by
    rwa [ae_dirac_eq]
  obtain ⟨γ1, _, hR1, h11, h12⟩ := hcoup (Measure.dirac 0) μ
    (hae0 0 (haeμ.mono fun y hy => ⟨h0b, hy, hy.1⟩))
  obtain ⟨γ2, _, hR2, h21, h22⟩ := hcoup μ (Measure.dirac b)
    (haeμ.mono fun x hx => hae0 b ⟨hx, hbb, hx.2⟩)
  obtain ⟨γ3, _, hR3, h31, h32⟩ := hcoup (Measure.dirac 0) (Measure.dirac b)
    (hae0 0 (hae0 b ⟨h0b, hbb, hb.le⟩))
  have c1 := integral_sub_of_ratioSet (htm n).2 hR1
  have c2 := integral_sub_of_ratioSet (htm n).2 hR2
  have c3 := integral_sub_of_ratioSet (htm n).2 hR3
  rw [← h11, ← h12]
  refine c1.1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmean2 := c2.2.2
  have e : (1 - t n) * b = b * (1 - r) ^ n := by simp only [ht]; ring
  have h3 := c3.2.1
  rw [h31, h32, e] at h3
  rw [h21, h22] at hmean2
  rw [h11, h12]
  linarith

/-- **Geometric convergence of population dynamics** for monotone concave recursions: any two
iterations from laws on `[0, b]` are within `2 b (1 - r) ^ n`. -/
theorem transportCost_iterate_le (hFm : Measurable fun p : Ω × (ι → ℝ) => F p.1 p.2)
    (hF : IsMonotoneConcaveRecursion F b r) (hb : 0 < b) (hr : 0 ≤ r) (n : ℕ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 b) = 1) (hν : ν (Set.Icc 0 b) = 1) :
    transportCost (fun z => edist z.1 z.2)
        ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] μ)
        ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] ν) ≤
      ENNReal.ofReal (2 * b * (1 - r) ^ n) := by
  have hinv : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ] (n : ℕ), IsProbabilityMeasure
      ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] κ) := by
    intro κ _ n
    induction n with
    | zero => assumption
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  have h1 := transportCost_iterate_dirac_le (ρ := ρ) hFm hF hb hr μ hμ n
  have h2 := transportCost_iterate_dirac_le (ρ := ρ) hFm hF hb hr ν hν n
  have := hinv (Measure.dirac 0) n
  rw [transportCost_edist_comm] at h1
  have htri := transportCost_edist_triangle
    ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] μ)
    ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n]
      (Measure.dirac 0))
    ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] ν)
  refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
  have hr1 : r ≤ 1 := by
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure ρ
    exact hF.le_one hb (Classical.arbitrary Ω)
  have h0 : 0 ≤ b * (1 - r) ^ n := mul_nonneg hb.le (pow_nonneg (sub_nonneg.2 hr1) n)
  rw [← ENNReal.ofReal_add h0 h0]
  congr 1
  ring

/-- The error `c (1 - r) ^ n` of `n` steps of the recursion tends to `0`. -/
private theorem tendsto_ofReal_mul_one_sub_pow (c : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (c * (1 - r) ^ n)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hr1)
    (sub_lt_self _ hr)).const_mul c

/-- **Uniqueness without contraction.** A monotone concave recursion with `0 < r` which is
Lipschitz on average with a finite constant has exactly one solution on `[0, b]`. -/
theorem existsUnique_isFixedPt (hFm : Measurable fun p : Ω × (ι → ℝ) => F p.1 p.2)
    (hF : IsMonotoneConcaveRecursion F b r) (hb : 0 < b) (hr : 0 < r) {q : ι → ℝ≥0∞}
    (hq : ∑' i, q i ≠ ∞)
    (hFL : ∀ u v, (∀ i, u i ∈ Set.Icc 0 b) → (∀ i, v i ∈ Set.Icc 0 b) →
      ∫⁻ ω, edist (F ω u) (F ω v) ∂ρ ≤ ∑' i, q i * edist (u i) (v i)) :
    ∃! μ : Measure ℝ, (IsProbabilityMeasure μ ∧ μ (Set.Icc 0 b) = 1) ∧
      (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map (fun p => F p.1 p.2) = μ := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ρ
  have hr1 := hF.le_one hb (Classical.arbitrary Ω)
  have hFK : ∀ ω u, (∀ i, u i ∈ Set.Icc 0 b) → F ω u ∈ Set.Icc 0 b := fun ω u hu => by
    have hum : u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun i => (hu i).1, fun i => (hu i).2⟩
    have h00 : (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨le_rfl, fun _ => hb.le⟩
    have htop : (fun _ => b) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨fun _ => hb.le, le_rfl⟩
    exact ⟨(mul_nonneg hr.le hb.le).trans
      ((hF.le_map_zero ω).trans (hF.monotoneOn ω h00 hum hum.1)),
      (hF.monotoneOn ω hum htop hum.2).trans (hF.map_top_le ω)⟩
  refine existsUnique_isFixedPt_of_transportCost_iterate isCompact_Icc
    (Set.nonempty_Icc.2 hb.le) hq (tendsto_ofReal_mul_one_sub_pow (2 * b) hr hr1) (fun μ _ hμ => ⟨
      (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance,
      map_prod_infinitePi_apply_eq_one hFm measurableSet_Icc measurableSet_Icc hFK μ hμ⟩)
    (fun μ ν _ _ hμ hν => transportCost_map_prod_infinitePi_le hFm measurableSet_Icc hFL hq
      μ ν hμ hν)
    fun n μ ν _ _ hμ hν => hF.transportCost_iterate_le hFm hb hr.le n μ ν hμ hν

omit [MeasurableSpace Ω] [Countable ι] in
/-- A lower bound `F - δ ≤ G` is a relative one, `(1 - δ / (r b)) F ≤ G`, since `F ≥ r b`. -/
private theorem one_sub_mul_le_of_sub_le (hF : IsMonotoneConcaveRecursion F b r) (hb : 0 < b)
    (hr : 0 < r) (hδ : 0 ≤ δ)
    (hGF : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), F ω u - δ ≤ G ω u) (ω : Ω) (u : ι → ℝ)
    (hu : u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b)) : (1 - δ / (r * b)) * F ω u ≤ G ω u := by
  have hFu : r * b ≤ F ω u :=
    (hF.le_map_zero ω).trans (hF.monotoneOn ω ⟨le_rfl, fun _ => hb.le⟩ hu hu.1)
  have : δ ≤ δ / (r * b) * F ω u := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hFu (div_nonneg hδ (mul_pos hr hb).le))
    rw [div_mul_cancel₀ _ (mul_pos hr hb).ne']
  linarith [hGF ω u hu]

/-- **The solution depends on the recursion in a Lipschitz way.** If `F - δ ≤ G ≤ F` on
`[0, b] ^ ι`, then solutions of the two equations are within `δ / r ^ 2`. -/
theorem transportCost_le_of_sub_le (hGm : Measurable fun p : Ω × (ι → ℝ) => G p.1 p.2)
    (hFm : Measurable fun p : Ω × (ι → ℝ) => F p.1 p.2)
    (hG : IsMonotoneConcaveRecursion G b r) (hF : IsMonotoneConcaveRecursion F b r)
    (hb : 0 < b) (hr : 0 < r)
    (hGF : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), G ω u ∈ Set.Icc (F ω u - δ) (F ω u))
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 b) = 1) (hν : ν (Set.Icc 0 b) = 1)
    (hμfix : (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map (fun p => G p.1 p.2) = μ)
    (hνfix : (ρ.prod (Measure.infinitePi fun _ : ι => ν)).map (fun p => F p.1 p.2) = ν) :
    transportCost (fun z => edist z.1 z.2) μ ν ≤ ENNReal.ofReal (δ / r ^ 2) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure ρ
  have hr1 := hF.le_one hb (Classical.arbitrary Ω)
  have h00 : (0 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) (fun _ => b) := ⟨le_rfl, fun _ => hb.le⟩
  have hδ : 0 ≤ δ :=
    (sub_le_self_iff _).1 (Set.nonempty_Icc.1 ⟨_, hGF (Classical.arbitrary Ω) 0 h00⟩)
  set ε := δ / (r * b) with hε
  have hε0 : 0 ≤ ε := div_nonneg hδ (mul_nonneg hr.le hb.le)
  set t := r / (r + ε) with ht
  have htm : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have hge : ∀ ω, ∀ u ∈ Set.Icc (0 : ι → ℝ) (fun _ => b), (1 - ε) * F ω u ≤ G ω u :=
    hF.one_sub_mul_le_of_sub_le hb hr hδ fun ω u hu => (hGF ω u hu).1
  have hδ0 : (Measure.dirac (0 : ℝ)) (Set.Icc 0 b) = 1 :=
    Measure.dirac_apply_of_mem ⟨le_rfl, hb.le⟩
  have hR : (Measure.dirac ((0 : ℝ), (0 : ℝ))) (ratioSet b t) = 1 :=
    Measure.dirac_apply_of_mem ⟨⟨le_rfl, hb.le⟩, ⟨le_rfl, hb.le⟩, (mul_zero t).le, le_rfl⟩
  have hstep : ∀ n : ℕ, transportCost (fun z => edist z.1 z.2) μ ν ≤
      ENNReal.ofReal (b * (1 - r) ^ n) + ENNReal.ofReal (δ / r ^ 2) +
        ENNReal.ofReal (b * (1 - r) ^ n) := fun n => by
    obtain ⟨γ, _, hγR, h1, h2⟩ := exists_coupling_iterate (ρ := ρ) hGm hFm hG hF hb.le hr.le
      (fun ω u hu => (hGF ω u hu).2) hge (t := fun _ => t) (fun _ => htm)
      (fun _ => by rw [ht]; field_simp; ring) (Measure.dirac (0, 0)) hR n
    rw [show (Measure.dirac ((0 : ℝ), (0 : ℝ))).fst = Measure.dirac 0 from
      Measure.map_dirac' measurable_fst _] at h1
    rw [show (Measure.dirac ((0 : ℝ), (0 : ℝ))).snd = Measure.dirac 0 from
      Measure.map_dirac' measurable_snd _] at h2
    have c := integral_sub_of_ratioSet htm.2 hγR
    have hmid : transportCost (fun z => edist z.1 z.2) γ.fst γ.snd ≤ ENNReal.ofReal
        (δ / r ^ 2) := by
      refine c.1.trans (ENNReal.ofReal_le_ofReal (c.2.1.trans ?_))
      have e1 : (1 - t) * b = ε * b / (r + ε) := by rw [ht]; field_simp; ring
      have e2 : δ / r ^ 2 = ε * b / r := by rw [hε]; field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_left (mul_nonneg hε0 hb.le) hr (le_add_of_nonneg_right hε0)
    have a1 := transportCost_iterate_dirac_le (ρ := ρ) hGm hG hb hr.le μ hμ n
    have a2 := transportCost_iterate_dirac_le (ρ := ρ) hFm hF hb hr.le ν hν n
    have eμ : (fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map
        fun p => G p.1 p.2)^[n] μ = μ := Function.iterate_fixed (by exact hμfix) n
    have eν : (fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map
        fun p => F p.1 p.2)^[n] ν = ν := Function.iterate_fixed (by exact hνfix) n
    rw [eμ, ← h1, transportCost_edist_comm] at a1
    rw [eν, ← h2] at a2
    refine (transportCost_edist_triangle μ γ.snd ν).trans (add_le_add ?_ a2)
    exact (transportCost_edist_triangle μ γ.fst γ.snd).trans (add_le_add a1 hmid)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (b * (1 - r) ^ n) +
      ENNReal.ofReal (δ / r ^ 2) + ENNReal.ofReal (b * (1 - r) ^ n)) atTop
      (𝓝 (ENNReal.ofReal (δ / r ^ 2))) := by
    have h := tendsto_ofReal_mul_one_sub_pow b hr hr1
    simpa using (h.add_const _).add h
  exact ge_of_tendsto' hlim hstep

end IsMonotoneConcaveRecursion

end MeasureTheory
