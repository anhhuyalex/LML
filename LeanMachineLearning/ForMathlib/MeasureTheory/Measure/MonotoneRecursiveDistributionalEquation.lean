/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Monotone recursive distributional equations

A recursive distributional equation `μ = law (F ω (u 0, ..., u (n - 1)))`, `u i ∼ μ` i.i.d., with
`F ω` continuous and monotone on a compact set of reals, has a solution above any law `μ₀` which
the recursion moves up: `μ₀ ≤ T μ₀` in the stochastic order. No contraction is needed, so this
gives solutions in the regimes where there are several of them (compare
`MeasureTheory.existsUnique_isFixedPt_map_prod_infinitePi`).

The stochastic order is written out: `∫ g ∂μ ≤ ∫ g ∂ν` for all continuous monotone `g`.

## Main results

* `MeasureTheory.integral_pi_le_integral_pi_of_monotone`: products preserve the stochastic order;
* `MeasureTheory.exists_isFixedPt_map_prod_pi_of_monotone`: the solution above `μ₀`.
-/

@[expose] public section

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
  have hci : ∀ {X : Type _} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      [OpensMeasurableSpace X] (κ : Measure X) [IsFiniteMeasure κ] {f : X → ℝ}, Continuous f →
      Integrable f κ := fun κ _ _ hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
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
      rw [← integral_prod (fun p : E × (Fin n → E) => G (Fin.cons p.1 p.2)) (hci _ hcons),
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
      refine integral_mono (hci _ (hct t)) (hci _ (hct t')) fun u => hGm fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using htt
      · simp
    rw [hsplit μ, hsplit ν]
    refine le_trans (integral_mono (hci _ (hpc _)) (hci _ hHc) fun t => ?_) (h 0 H hHc hHm)
    exact ih (fun i => h _) (hct t) (hmono t)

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
  have hci : ∀ {X : Type _} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      [OpensMeasurableSpace X] (κ : Measure X) [IsFiniteMeasure κ] {f : X → ℝ}, Continuous f →
      Integrable f κ := fun κ _ _ hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set T : ProbabilityMeasure K → ProbabilityMeasure K := fun μ =>
    ⟨(ρ.prod (Measure.pi fun _ : Fin n => (μ : Measure K))).map (fun p => F p.1 p.2),
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance⟩ with hT
  have hbdd : ∀ g : K → ℝ, Continuous g → ∃ C, ∀ x, ‖g x‖ ≤ C := fun g hg =>
    ⟨‖BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩‖, fun x =>
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).norm_coe_le_norm x⟩
  have hsm : ∀ (μ : ProbabilityMeasure K) (g : K → ℝ), Continuous g →
      Integrable (fun p : Ω × (Fin n → K) => g (F p.1 p.2))
        (ρ.prod (Measure.pi fun _ : Fin n => (μ : Measure K))) := fun μ g hg => by
    obtain ⟨C, hC⟩ := hbdd g hg
    exact .of_bound (hg.measurable.comp hF).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have hTint : ∀ (μ : ProbabilityMeasure K) (g : K → ℝ), Continuous g →
      ∫ x, g x ∂(T μ : Measure K) =
        ∫ ω, ∫ u, g (F ω u) ∂Measure.pi (fun _ : Fin n => (μ : Measure K)) ∂ρ :=
    fun μ g hg => by
      change ∫ x, g x ∂(ρ.prod _).map _ = _
      rw [integral_map hF.aemeasurable hg.aestronglyMeasurable, integral_prod _ (hsm μ g hg)]
  set m : ℕ → ProbabilityMeasure K := fun k => T^[k] ⟨μ₀, inferInstance⟩ with hm
  have hm0 : (m 0 : Measure K) = μ₀ := rfl
  have hmsucc : ∀ k, m (k + 1) = T (m k) := fun k => iterate_succ_apply' T k _
  -- the iterates increase
  have hchain : ∀ k (g : K → ℝ), Continuous g → Monotone g →
      ∫ x, g x ∂(m k : Measure K) ≤ ∫ x, g x ∂(m (k + 1) : Measure K) := by
    intro k
    induction k with
    | zero => exact fun g hg hgm => h0 g hg hgm
    | succ k ih =>
      intro g hg hgm
      conv_lhs => rw [hmsucc k]
      rw [hmsucc (k + 1), hTint _ g hg, hTint _ g hg]
      refine integral_mono (hsm _ g hg).integral_prod_left (hsm _ g hg).integral_prod_left
        fun ω => ?_
      exact integral_pi_le_integral_pi_of_monotone (fun _ => ih) (hg.comp (hFc ω))
        (hgm.comp (hFm ω))
  have hmono : ∀ g : K → ℝ, Continuous g → Monotone g →
      Monotone fun k => ∫ x, g x ∂(m k : Measure K) := fun g hg hgm =>
    monotone_nat_of_le_succ fun k => hchain k g hg hgm
  obtain ⟨μs, φ, hφ, hsub⟩ := CompactSpace.tendsto_subseq m
  have hsubint : ∀ g : K → ℝ, Continuous g →
      Tendsto (fun k => ∫ x, g x ∂(m (φ k) : Measure K)) atTop
        (𝓝 (∫ x, g x ∂(μs : Measure K))) := fun g hg =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hsub)
      (.mkOfCompact ⟨g, hg⟩)
  -- along the whole sequence, the integrals of monotone functions converge
  have hfull : ∀ g : K → ℝ, Continuous g → Monotone g →
      Tendsto (fun k => ∫ x, g x ∂(m k : Measure K)) atTop (𝓝 (∫ x, g x ∂(μs : Measure K))) := by
    intro g hg hgm
    obtain ⟨C, hC⟩ := hbdd g hg
    have hb : BddAbove (Set.range fun k => ∫ x, g x ∂(m k : Measure K)) := by
      refine ⟨C, Set.forall_mem_range.2 fun k => (le_abs_self _).trans ?_⟩
      rw [← Real.norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const (μ := (m k : Measure K)) (ae_of_all _ hC)
    have hlim := tendsto_atTop_ciSup (hmono g hg hgm) hb
    rwa [tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) (hsubint g hg)] at hlim
  -- every Lipschitz function is a difference of monotone ones, so the iterates converge
  have hconv : Tendsto m atTop (𝓝 μs) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f _ ⟨L, hL⟩ => ?_
    have hval : Continuous fun x : K => (L : ℝ) * (x : ℝ) :=
      continuous_const.mul continuous_subtype_val
    have hvalm : Monotone fun x : K => (L : ℝ) * (x : ℝ) := fun x y hxy =>
      mul_le_mul_of_nonneg_left hxy L.2
    have hsumm : Monotone fun x : K => f x + (L : ℝ) * (x : ℝ) := fun x y hxy => by
      have h1 := hL.dist_le_mul x y
      have h2 : dist x y = (y : ℝ) - x := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hxy))]
      rw [Real.dist_eq, h2] at h1
      have h3 := (le_abs_self _).trans h1
      dsimp only
      linarith
    have hsplit : ∀ μ : ProbabilityMeasure K, ∫ x, f x ∂(μ : Measure K) =
        ∫ x, (f x + (L : ℝ) * (x : ℝ)) ∂(μ : Measure K) -
          ∫ x, (L : ℝ) * (x : ℝ) ∂(μ : Measure K) := fun μ => by
      rw [integral_add (hci _ hL.continuous) (hci _ hval), add_sub_cancel_right]
    simp only [hsplit]
    exact (hfull _ (hL.continuous.add hval) hsumm).sub (hfull _ hval hvalm)
  -- the recursion is weakly continuous
  have hTconv : Tendsto (fun k => T (m k)) atTop (𝓝 (T μs)) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simp only [hTint _ _ f.continuous]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (hsm (m k) _ f.continuous).integral_prod_left.aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simpa using norm_integral_le_of_norm_le_const
        (μ := Measure.pi fun _ : Fin n => (m k : Measure K))
        (ae_of_all _ fun u => f.norm_coe_le_norm (F ω u))
    · have hpi : Tendsto (fun k => ProbabilityMeasure.pi fun _ : Fin n => m k) atTop
          (𝓝 (ProbabilityMeasure.pi fun _ : Fin n => μs)) :=
        (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ => hconv)
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpi)
        (.mkOfCompact ⟨fun u => f (F ω u), f.continuous.comp (hFc ω)⟩)
  have hfix : T μs = μs := by
    refine tendsto_nhds_unique hTconv ?_
    simp only [← hmsucc]
    exact hconv.comp (tendsto_add_atTop_nat 1)
  refine ⟨μs, inferInstance, congrArg Subtype.val hfix, fun g hg hgm => ?_⟩
  exact (hmono g hg hgm).ge_of_tendsto (hfull g hg hgm) 0

end MeasureTheory
