/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UrysohnsLemma

/-!
# Vague convergence to a probability measure is weak convergence

Let `X` be a second countable locally compact Hausdorff space. If probability measures converge to a
**probability** measure when tested against compactly supported continuous functions, then they
converge against all bounded continuous functions: no mass can escape, as the limit already carries
all of it.

* `tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport`: the statement for random
  probability measures, with convergence in mean.
* `ProbabilityMeasure.tendsto_of_forall_integral_tendsto_of_hasCompactSupport`: the deterministic
  statement, as convergence in `ProbabilityMeasure X`.
-/

@[expose] public section

open ProbabilityTheory Filter Topology

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **No loss of mass for random probability measures.** If `E |∫ χ dμᵢ - ∫ χ dρ| → 0` and
`E ‖∫ g dμᵢ - ∫ g dρ‖ → 0` for all compactly supported continuous `χ : X → ℝ` and `g : X → E`, where
the limit `ρ` is a probability measure, then `E ‖∫ f dμᵢ - ∫ f dρ‖ → 0` for every bounded
continuous `f`. -/
theorem tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {μ : (i : ι) → Ω i → Measure X} [∀ i ω, IsProbabilityMeasure (μ i ω)] {ρ : Measure X}
    [IsProbabilityMeasure ρ] (hμ : ∀ i, Measurable (μ i))
    (hχ : ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun i => ∫ ω, ‖∫ x, χ x ∂μ i ω - ∫ x, χ x ∂ρ‖ ∂P i) l (𝓝 0))
    (hg : ∀ g : X → E, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ ω, ‖∫ x, g x ∂μ i ω - ∫ x, g x ∂ρ‖ ∂P i) l (𝓝 0))
    {f : X → E} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ∂P i) l (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary X))
  have hint : ∀ (m : Measure X) [IsProbabilityMeasure m] (g : X → E), Continuous g →
      (∀ x, ‖g x‖ ≤ C) → Integrable g m := fun m _ g hg hgC =>
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  set κ : (i : ι) → Kernel (Ω i) X := fun i => ⟨μ i, hμ i⟩ with hκ
  have : ∀ i, IsMarkovKernel (κ i) := fun i =>
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (μ i ω))⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set δ' : ℝ := δ / (8 * (C + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  -- a cutoff carrying all but `δ'` of the mass of the limit
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 - δ' < ρ.real (compactCovering X n) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ρ) (s := compactCovering X)
      fun a b hab => compactCovering_subset X hab
    rw [iUnion_compactCovering, measure_univ] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    rw [ENNReal.toReal_one] at h2
    exact (h2.eventually (eventually_gt_nhds (by linarith : 1 - δ' < 1))).exists
  obtain ⟨χ, hχ1, -, hχc, hχ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_compactCovering X n) isClosed_empty (Set.disjoint_empty _)
  have hχn : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  have hχm : ∀ (m : Measure X) [IsProbabilityMeasure m], Integrable χ m := fun m _ =>
    Integrable.of_bound χ.continuous.aestronglyMeasurable 1 (ae_of_all _ hχn)
  have hKm : MeasurableSet (compactCovering X n) :=
    (isCompact_compactCovering X n).isClosed.measurableSet
  have hρχ : 1 - δ' < ∫ x, χ x ∂ρ := by
    refine hn.trans_le ?_
    rw [← integral_indicator_one hKm]
    refine integral_mono ((integrable_const 1).indicator hKm) (hχm ρ) fun x => ?_
    by_cases hx : x ∈ compactCovering X n
    · rw [Set.indicator_of_mem hx]
      exact (hχ1 hx).ge
    · rw [Set.indicator_of_notMem hx]
      exact (hχ01 x).1
  -- the truncated test function
  set g : X → E := fun x => χ x • f x with hgdef
  have hgc : Continuous g := χ.continuous.smul hf
  have hgs : HasCompactSupport g := hχc.smul_right
  have hgC : ∀ x, ‖g x‖ ≤ C := fun x => by
    rw [hgdef]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (hχ01 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans (hC x)
  have htail : ∀ (m : Measure X) [IsProbabilityMeasure m],
      ‖∫ x, f x ∂m - ∫ x, g x ∂m‖ ≤ C * (1 - ∫ x, χ x ∂m) := fun m _ => by
    have h1 : Integrable (fun x => C * (1 - χ x)) m :=
      ((integrable_const 1).sub (hχm m)).const_mul C
    rw [← integral_sub (hint m f hf hC) (hint m g hgc hgC)]
    refine (norm_integral_le_of_norm_le h1 (ae_of_all _ fun x => ?_)).trans_eq ?_
    · rw [hgdef]
      simp only
      rw [show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hχ01 x).2), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 (hχ01 x).2)
    · rw [integral_const_mul, integral_sub (integrable_const 1) (hχm m), integral_const,
        probReal_univ, one_smul]
  filter_upwards [Metric.tendsto_nhds.1 (hg g hgc hgs) (δ / 4) (by positivity),
    Metric.tendsto_nhds.1 (hχ χ χ.continuous hχc) δ' hδ'0] with i hi hiχ
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)] at hi hiχ
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  set G : Ω i → ℝ := fun ω => ‖∫ x, g x ∂μ i ω - ∫ x, g x ∂ρ‖ with hG
  set Y : Ω i → ℝ := fun ω => ‖∫ x, χ x ∂μ i ω - ∫ x, χ x ∂ρ‖ with hY
  have hGi : Integrable G (P i) := by
    refine Integrable.of_bound ((hgc.stronglyMeasurable.integral_kernel (κ := κ i)).sub
      stronglyMeasurable_const).norm.aestronglyMeasurable (C + C) (ae_of_all _ fun ω => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hgC)).trans_eq ?_
      rw [probReal_univ, mul_one]
  have hYi : Integrable Y (P i) := by
    refine Integrable.of_bound ((χ.continuous.stronglyMeasurable.integral_kernel (κ := κ i)).sub
      stronglyMeasurable_const).norm.aestronglyMeasurable (1 + 1) (ae_of_all _ fun ω => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hχn)).trans_eq ?_
      rw [probReal_univ, mul_one]
  have hpoint : ∀ ω, ‖∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ‖ ≤
      G ω + C * Y ω + (C * δ' + C * δ') := by
    intro ω
    have h3 : ∫ x, f x ∂μ i ω - ∫ x, f x ∂ρ = (∫ x, f x ∂μ i ω - ∫ x, g x ∂μ i ω) +
        (∫ x, g x ∂μ i ω - ∫ x, g x ∂ρ) - (∫ x, f x ∂ρ - ∫ x, g x ∂ρ) := by abel
    have h4 : 1 - ∫ x, χ x ∂μ i ω ≤ Y ω + δ' := by
      have := (le_abs_self _).trans_eq (Real.norm_eq_abs
        (∫ x, χ x ∂ρ - ∫ x, χ x ∂μ i ω)).symm
      rw [norm_sub_rev] at this
      simp only [hY]
      linarith
    have h5 : 1 - ∫ x, χ x ∂ρ ≤ δ' := by linarith
    have h6 := (htail (μ i ω)).trans (mul_le_mul_of_nonneg_left h4 hC0)
    have h7 := (htail ρ).trans (mul_le_mul_of_nonneg_left h5 hC0)
    rw [h3]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [hG] at h6 ⊢
    linarith
  have hr : Integrable (fun ω => G ω + C * Y ω + (C * δ' + C * δ')) (P i) :=
    (hGi.add (hYi.const_mul C)).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hr
    (ae_of_all _ hpoint)).trans_lt ?_
  have h8 : ∫ ω, (G ω + C * Y ω + (C * δ' + C * δ')) ∂P i =
      (∫ ω, G ω ∂P i) + C * (∫ ω, Y ω ∂P i) + (C * δ' + C * δ') := by
    have h9 : Integrable (fun ω => G ω + C * Y ω) (P i) := hGi.add (hYi.const_mul C)
    rw [integral_add h9 (integrable_const _), integral_add hGi (hYi.const_mul C),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have h10 : (C + 1) * δ' = δ / 8 := by
    rw [hδ']
    field_simp
  have h11 : C * δ' ≤ δ / 8 := h10 ▸ mul_le_mul_of_nonneg_right (by linarith) hδ'0.le
  have h12 : C * (∫ ω, Y ω ∂P i) ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_left hiχ.le hC0).trans h11
  rw [h8]
  linarith

/-- **Vague convergence of probability measures to a probability measure is weak convergence.** -/
theorem ProbabilityMeasure.tendsto_of_forall_integral_tendsto_of_hasCompactSupport {ι : Type*}
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => ∫ x, g x ∂(μs i : Measure X)) l (𝓝 (∫ x, g x ∂(μ : Measure X)))) :
    Tendsto μs l (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h' : ∀ g : X → ℝ, Continuous g → HasCompactSupport g → Tendsto
      (fun i => ∫ _ : Unit, ‖∫ x, g x ∂(μs i : Measure X) - ∫ x, g x ∂(μ : Measure X)‖
        ∂Measure.dirac ()) l (𝓝 0) := fun g hg hgs => by
    simpa only [integral_dirac] using tendsto_iff_norm_sub_tendsto_zero.1 (h g hg hgs)
  have hf := tendsto_integral_norm_integral_sub_of_forall_hasCompactSupport
    (P := fun _ : ι => Measure.dirac ()) (μ := fun i _ => (μs i : Measure X))
    (ρ := (μ : Measure X)) (fun _ => measurable_const) h' h' f.continuous f.norm_coe_le_norm
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [integral_dirac] using hf)

end MeasureTheory
