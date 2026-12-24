/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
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

/-- A probability measure gives a compactly supported continuous cutoff a mass as close to `1` as
wanted. -/
theorem exists_continuous_hasCompactSupport_lt_integral (ρ : Measure X) [IsProbabilityMeasure ρ]
    {a : ℝ} (ha : a < 1) :
    ∃ χ : C(X, ℝ), HasCompactSupport χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧ a < ∫ x, χ x ∂ρ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a < ρ.real (compactCovering X n) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ρ) (s := compactCovering X)
      fun a b hab => compactCovering_subset X hab
    rw [iUnion_compactCovering, measure_univ] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    rw [ENNReal.toReal_one] at h2
    exact (h2.eventually (eventually_gt_nhds ha)).exists
  obtain ⟨χ, hχ1, -, hχc, hχ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_compactCovering X n) isClosed_empty (Set.disjoint_empty _)
  have hKm : MeasurableSet (compactCovering X n) :=
    (isCompact_compactCovering X n).isClosed.measurableSet
  refine ⟨χ, hχc, hχ01, hn.trans_le ?_⟩
  rw [← integral_indicator_one hKm]
  refine integral_mono ((integrable_const 1).indicator hKm)
    (χ.continuous.integrable_of_hasCompactSupport hχc) fun x => ?_
  exact Set.indicator_le' (fun x hx => (hχ1 hx).ge) (fun x _ => (hχ01 x).1) x

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
/-- **Comparison through a cutoff.** For `0 ≤ χ ≤ 1` and `‖f‖ ≤ C`, the integrals of `f` against
two probability measures differ by at most the difference for `χ • f`, plus `C` times that for `χ`,
plus twice `C` times the mass which `χ` misses under the second measure. -/
theorem norm_integral_sub_integral_le_of_cutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {χ : X → ℝ} (hχ : StronglyMeasurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    {f : X → E} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (μ ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ρ‖ ≤ ‖∫ x, χ x • f x ∂μ - ∫ x, χ x • f x ∂ρ‖ +
      C * ‖∫ x, χ x ∂μ - ∫ x, χ x ∂ρ‖ + 2 * C * (1 - ∫ x, χ x ∂ρ) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.arbitrary X))
  have hχn : ∀ x, ‖χ x‖ ≤ 1 := fun x => (Real.norm_of_nonneg (hχ01 x).1).trans_le (hχ01 x).2
  have htail : ∀ (m : Measure X) [IsProbabilityMeasure m],
      ‖∫ x, f x ∂m - ∫ x, χ x • f x ∂m‖ ≤ C * (1 - ∫ x, χ x ∂m) := fun m _ => by
    have hχi : Integrable χ m := .of_bound hχ.aestronglyMeasurable 1 (ae_of_all _ hχn)
    have hfi : Integrable f m := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hgi : Integrable (fun x => χ x • f x) m :=
      hfi.bdd_smul 1 hχ.aestronglyMeasurable (ae_of_all _ hχn)
    rw [← integral_sub hfi hgi]
    refine (norm_integral_le_of_norm_le (((integrable_const 1).sub hχi).const_mul C)
      (ae_of_all _ fun x => ?_)).trans_eq ?_
    · rw [show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hχ01 x).2), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 (hχ01 x).2)
    · simp only [Pi.sub_apply]
      rw [integral_const_mul, integral_sub (integrable_const 1) hχi]
      simp only [integral_const, probReal_univ, one_smul]
  have h1 := dist_triangle4 (∫ x, f x ∂μ) (∫ x, χ x • f x ∂μ) (∫ x, χ x • f x ∂ρ) (∫ x, f x ∂ρ)
  rw [dist_comm (∫ x, χ x • f x ∂ρ)] at h1
  simp only [dist_eq_norm] at h1
  have h2 : ∫ x, χ x ∂ρ - ∫ x, χ x ∂μ ≤ ‖∫ x, χ x ∂μ - ∫ x, χ x ∂ρ‖ := by
    rw [norm_sub_rev]
    exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left h2 hC0
  linarith [htail μ, htail ρ]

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
  set κ : (i : ι) → Kernel (Ω i) X := fun i => ⟨μ i, hμ i⟩ with hκ
  have : ∀ i, IsMarkovKernel (κ i) := fun i =>
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (μ i ω))⟩
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  -- a cutoff carrying almost all the mass of the limit
  obtain ⟨χ, hχc, hχ01, hχ1⟩ := exists_continuous_hasCompactSupport_lt_integral ρ
    (sub_lt_self (1 : ℝ) (by positivity : 0 < δ / (2 * C + 1)))
  have hχn : ∀ x, ‖χ x‖ ≤ 1 := fun x => (Real.norm_of_nonneg (hχ01 x).1).trans_le (hχ01 x).2
  have hr : 2 * C * (1 - ∫ x, χ x ∂ρ) < δ := by
    have h1 : 1 - ∫ x, χ x ∂ρ < δ / (2 * C + 1) := by linarith
    have h2 := (lt_div_iff₀ (by positivity)).1 h1
    have h3 : ∫ x, χ x ∂ρ ≤ 1 := by
      simpa using integral_mono (.of_bound χ.continuous.aestronglyMeasurable 1 (ae_of_all _ hχn))
        (integrable_const (μ := ρ) (1 : ℝ)) fun x => (hχ01 x).2
    linarith
  have hgc : Continuous fun x => χ x • f x := χ.continuous.smul hf
  have hgC : ∀ x, ‖χ x • f x‖ ≤ C := fun x => by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχn x)).trans (hC x)
  have hlim := ((hg _ hgc hχc.smul_right).add ((hχ χ χ.continuous hχc).const_mul C)).add_const
    (2 * C * (1 - ∫ x, χ x ∂ρ))
  rw [mul_zero, add_zero, zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hr] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  have hGi : Integrable (fun ω => ‖∫ x, χ x • f x ∂μ i ω - ∫ x, χ x • f x ∂ρ‖) (P i) :=
    ((integrable_integral_of_bound (κ := κ i)
      (hgc.stronglyMeasurable.integral_kernel (κ := κ i)).aestronglyMeasurable C
      (ae_of_all _ fun _ => ae_of_all _ hgC)).sub (integrable_const _)).norm
  have hYi : Integrable (fun ω => ‖∫ x, χ x ∂μ i ω - ∫ x, χ x ∂ρ‖) (P i) :=
    ((integrable_integral_of_bound (κ := κ i)
      (χ.continuous.stronglyMeasurable.integral_kernel (κ := κ i)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => ae_of_all _ hχn)).sub (integrable_const _)).norm
  have hGYi := hGi.add (hYi.const_mul C)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _)
    (hGYi.add (integrable_const _)) (ae_of_all _ fun ω =>
      norm_integral_sub_integral_le_of_cutoff χ.continuous.stronglyMeasurable hχ01
        hf.stronglyMeasurable hC (μ i ω) ρ)).trans_lt (hi.trans_eq' ?_)
  simp only [Pi.add_def] at hGYi ⊢
  rw [integral_add hGYi (integrable_const _),
    integral_add hGi (hYi.const_mul C), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]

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
