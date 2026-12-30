/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# Integrability of the integral of a bounded function against random probability measures

If `κ ω` is a probability measure for every `ω` and `|f ω x| ≤ C`, the function
`ω ↦ ∫ f ω x d(κ ω)(x)` is bounded by the same constant, so it is integrable against a finite
measure as soon as it is a.e. strongly measurable. This is the bounded-observable step for Gibbs or
replica averages, where `κ ω` is a random Gibbs measure or a power of one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

/-- A bounded measurable real function against a finite measure is integrable.
This is Mathlib's `Integrable.of_bound` combined with `Real.norm_eq_abs`. -/
theorem integrable_of_measurable_bound {β : Type*} [MeasurableSpace β] {m : Measure β}
    [IsFiniteMeasure m] {G : β → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, |G x| ≤ M) :
    Integrable G m :=
  (integrable_const M).mono' hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)

/-- An integrand bounded by a constant, integrated against random measures of mass at most one,
gives an integrable function of the randomness, once that function is a.e. strongly measurable. The
integrand can depend on the randomness, all bounds need only hold almost everywhere, and the values
may lie in any normed space. -/
theorem integrable_integral_of_bound_of_measure_univ_le_one {Ω α E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {κ : Ω → Measure α} (hκ : ∀ᵐ ω ∂P, κ ω Set.univ ≤ 1)
    {f : Ω → α → E} (hm : AEStronglyMeasurable (fun ω => ∫ x, f ω x ∂κ ω) P) (C : ℝ)
    (hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂κ ω, ‖f ω x‖ ≤ C) :
    Integrable (fun ω => ∫ x, f ω x ∂κ ω) P := by
  refine Integrable.of_bound hm |C| ?_
  filter_upwards [hκ, hC] with ω hω hCω
  have : IsFiniteMeasure (κ ω) := ⟨hω.trans_lt ENNReal.one_lt_top⟩
  have h1 : (κ ω).real Set.univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hω
  exact (norm_integral_le_of_norm_le_const (hCω.mono fun x hx => hx.trans (le_abs_self C))).trans
    (mul_le_of_le_one_right (abs_nonneg C) h1)

/-- An integrand bounded by a constant, integrated against random probability measures, gives an
integrable function of the randomness, once that function is a.e. strongly measurable. The zero
measure is allowed, so that the statement applies to tilted measures without an integrability
assumption on the weight. -/
theorem integrable_integral_of_bound {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {κ : Ω → Measure α}
    [∀ ω, IsZeroOrProbabilityMeasure (κ ω)] {f : Ω → α → E}
    (hm : AEStronglyMeasurable (fun ω => ∫ x, f ω x ∂κ ω) P) (C : ℝ)
    (hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂κ ω, ‖f ω x‖ ≤ C) :
    Integrable (fun ω => ∫ x, f ω x ∂κ ω) P :=
  integrable_integral_of_bound_of_measure_univ_le_one (ae_of_all _ fun _ => prob_le_one) hm C hC

/-- **The partial mean of a bounded function is integrable.** Let `F` be strongly measurable with
`‖F‖ ≤ C`, let `g` be jointly measurable, and let `P` and `κ` be finite measures. Then
`ω ↦ ∫ F (g ω x) ∂κ` is integrable with respect to `P`. -/
theorem integrable_integral_comp_of_bound {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {κ : Measure α} [IsFiniteMeasure κ] {F : β → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C) {g : Ω → α → β}
    (hg : Measurable fun p : Ω × α => g p.1 p.2) :
    Integrable (fun ω => ∫ x, F (g ω x) ∂κ) P :=
  (Integrable.of_bound (hF.comp_measurable hg).aestronglyMeasurable C
    (ae_of_all (P.prod κ) fun _ => hC _)).integral_prod_left

/-- An `L^p` envelope of random observables, integrated against random probability measures, also
dominates their averages. The outer measure need not be finite. -/
theorem memLp_integral_of_norm_le {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {κ : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (κ ω)] {p : ℝ≥0∞} {Φ : Ω → α → E}
    (hm : AEStronglyMeasurable (fun ω => ∫ x, Φ ω x ∂κ ω) μ) {B : Ω → ℝ} (hB : MemLp B p μ)
    (hbound : ∀ᵐ ω ∂μ, ∀ᵐ x ∂κ ω, ‖Φ ω x‖ ≤ B ω) :
    MemLp (fun ω => ∫ x, Φ ω x ∂κ ω) p μ :=
  hB.mono' hm <| hbound.mono fun ω h => by
    exact norm_integral_le_of_ae_norm_le (μ := κ ω) h

/-- A finite sum of functions depending on both the outer and inner variables can be moved
through an inner integral against a measure depending on the outer variable, then through the
outer integral. Only integrability of the summands is needed. -/
theorem integral_integral_finset_sum_dep {Ω α ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (κ : Ω → Measure α) (s : Finset ι) (f : ι → Ω → α → E)
    (hinner : ∀ i ∈ s, ∀ ω, Integrable (f i ω) (κ ω))
    (houter : ∀ i ∈ s, Integrable (fun ω => ∫ x, f i ω x ∂κ ω) P) :
    ∫ ω, ∫ x, ∑ i ∈ s, f i ω x ∂κ ω ∂P =
      ∑ i ∈ s, ∫ ω, ∫ x, f i ω x ∂κ ω ∂P := by
  have h (ω : Ω) : ∫ x, ∑ i ∈ s, f i ω x ∂κ ω =
      ∑ i ∈ s, ∫ x, f i ω x ∂κ ω :=
    integral_finsetSum s fun i hi => hinner i hi ω
  simp_rw [h]
  exact integral_finsetSum s houter

/-- A finite sum can be moved through an inner integral against a measure that depends on the
outer variable, then through the outer integral. Only integrability of the summands is needed. -/
theorem integral_integral_finset_sum {Ω α ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (κ : Ω → Measure α) (s : Finset ι) (f : ι → α → E)
    (hinner : ∀ i ∈ s, ∀ ω, Integrable (f i) (κ ω))
    (houter : ∀ i ∈ s, Integrable (fun ω => ∫ x, f i x ∂κ ω) P) :
    ∫ ω, ∫ x, ∑ i ∈ s, f i x ∂κ ω ∂P =
      ∑ i ∈ s, ∫ ω, ∫ x, f i x ∂κ ω ∂P :=
  integral_integral_finset_sum_dep P κ s (fun i _ x => f i x) hinner houter

/-- A finite sum with scalar coefficients, of vector-valued functions, can be moved through an
inner integral against a measure depending on the outer variable, then through the outer
integral. The coefficients lie in any normed field `𝕜` acting on `E` compatibly with `ℝ`. -/
theorem integral_integral_finset_sum_smul {Ω α ι 𝕜 E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (P : Measure Ω) (κ : Ω → Measure α) (s : Finset ι) (c : ι → 𝕜) (f : ι → α → E)
    (hinner : ∀ i ∈ s, ∀ ω, Integrable (f i) (κ ω))
    (houter : ∀ i ∈ s, Integrable (fun ω => ∫ x, f i x ∂κ ω) P) :
    ∫ ω, ∫ x, ∑ i ∈ s, c i • f i x ∂κ ω ∂P =
      ∑ i ∈ s, c i • ∫ ω, ∫ x, f i x ∂κ ω ∂P := by
  have h2 : ∀ i ∈ s, Integrable (fun ω => ∫ x, c i • f i x ∂κ ω) P := fun i hi => by
    simp_rw [integral_smul]
    exact (houter i hi).smul (c i)
  have hlin := integral_integral_finset_sum P κ s (fun i x => c i • f i x)
    (fun i hi ω => (hinner i hi ω).smul (c i)) h2
  simpa only [integral_smul] using hlin

/-- If finitely many functions have the same iterated integral, then that common value is the
iterated integral of their average. -/
theorem integral_integral_eq_inv_card_smul_sum_of_forall_eq {Ω α ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (κ : Ω → Measure α) (f : ι → α → E) (i₀ : ι)
    (h : ∀ i, ∫ ω, ∫ x, f i x ∂κ ω ∂P = ∫ ω, ∫ x, f i₀ x ∂κ ω ∂P)
    (hin : ∀ i ω, Integrable (f i) (κ ω))
    (hout : ∀ i, Integrable (fun ω => ∫ x, f i x ∂κ ω) P) :
    ∫ ω, ∫ x, f i₀ x ∂κ ω ∂P = ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i x ∂κ ω ∂P := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  simp_rw [Finset.smul_sum]
  rw [integral_integral_finset_sum_smul P κ Finset.univ _ f (fun i _ => hin i)
    (fun i _ => hout i)]
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]

/-- For finite measures and a.e. strongly measurable bounded functions, swapping a double
integral with a finite sum requires only that the outer integrals are integrable. -/
theorem integral_integral_finset_sum_of_norm_le {Ω α ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω)
    (κ : Ω → Measure α) [∀ ω, IsFiniteMeasure (κ ω)] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, ∀ ω, AEStronglyMeasurable (f i) (κ ω))
    (hfb : ∀ i ∈ s, ∃ M, ∀ x, ‖f i x‖ ≤ M)
    (houter : ∀ i ∈ s, Integrable (fun ω => ∫ x, f i x ∂κ ω) P) :
    ∫ ω, ∫ x, ∑ i ∈ s, f i x ∂κ ω ∂P =
      ∑ i ∈ s, ∫ ω, ∫ x, f i x ∂κ ω ∂P :=
  integral_integral_finset_sum P κ s f
    (fun i hi ω => Integrable.of_bound (hf i hi ω) (hfb i hi).choose
      (ae_of_all _ (hfb i hi).choose_spec)) houter

/-- For a kernel of finite measures and bounded measurable functions, swapping a double integral
with a finite sum requires only that the outer integrals are integrable. -/
theorem integral_integral_finset_sum_of_bound {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) (κ : Ω → Measure α) [∀ ω, IsFiniteMeasure (κ ω)]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i))
    (hfb : ∀ i ∈ s, ∃ M, ∀ x, |f i x| ≤ M)
    (houter : ∀ i ∈ s, Integrable (fun ω => ∫ x, f i x ∂κ ω) P) :
    ∫ ω, ∫ x, ∑ i ∈ s, f i x ∂κ ω ∂P =
      ∑ i ∈ s, ∫ ω, ∫ x, f i x ∂κ ω ∂P :=
  integral_integral_finset_sum_of_norm_le P κ s f
    (fun i hi _ => (hf i hi).aestronglyMeasurable)
    (fun i hi => by simpa only [Real.norm_eq_abs] using hfb i hi) houter

/-- A double finite sum can be moved through an inner integral against a kernel of finite
measures, then through the outer integral, for bounded measurable functions. -/
theorem integral_integral_sum_sum_of_bound {Ω α ι κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ι] [Fintype κ] (P : Measure Ω) (Q : Ω → Measure α)
    [∀ ω, IsFiniteMeasure (Q ω)] (f : ι → κ → α → ℝ)
    (hf : ∀ i j, Measurable (f i j)) (hfb : ∀ i j, ∃ M, ∀ x, |f i j x| ≤ M)
    (houter : ∀ i j, Integrable (fun ω => ∫ x, f i j x ∂Q ω) P) :
    ∫ ω, ∫ x, ∑ i, ∑ j, f i j x ∂Q ω ∂P =
      ∑ i, ∑ j, ∫ ω, ∫ x, f i j x ∂Q ω ∂P := by
  have := integral_integral_finset_sum_of_bound P Q (Finset.univ : Finset (ι × κ))
    (fun p x => f p.1 p.2 x) (fun p _ => hf p.1 p.2) (fun p _ => hfb p.1 p.2)
    (fun p _ => houter p.1 p.2)
  simpa only [Fintype.sum_prod_type] using this

/-- If `w • X` is integrable for a positive weight `w`, then so is `g • X` for every measurable
factor `g` with `|g| ≤ C w`. -/
theorem Integrable.smul_of_abs_le_mul {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w g : α → ℝ} {X : α → V}
    (h : Integrable (fun a => w a • X a) μ) (hw : ∀ a, 0 < w a) (hwm : AEStronglyMeasurable w μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ a, |g a| ≤ C * w a) :
    Integrable (fun a => g a • X a) μ :=
  (h.bdd_smul C (hg.div₀ hwm) (ae_of_all _ fun a => by
    rw [Pi.div_apply, norm_div, Real.norm_of_nonneg (hw a).le, div_le_iff₀ (hw a)]
    exact hC a)).congr (ae_of_all _ fun a => by
      simp only [Pi.smul_apply', Pi.div_apply, smul_smul, div_mul_cancel₀ _ (hw a).ne'])

/-- Polynomial growth of order `k` dominated by a `k`-th moment gives integrability. -/
theorem integrable_of_norm_le_one_add_norm_pow {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} {k : ℕ} (hX : MemLp X k μ) {g : Ω → F}
    (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ᵐ z ∂μ, ‖g z‖ ≤ C * (1 + ‖X z‖) ^ k) :
    Integrable g μ := by
  have hW : MemLp (fun z => 1 + ‖X z‖) k μ := (memLp_const 1).add hX.norm
  have hi : Integrable (fun z => (1 + ‖X z‖) ^ k) μ := by
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    · refine (hW.integrable_norm_pow hk).congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)]
  exact (hi.const_mul C).mono' hg hC

/-- Polynomial growth of order `k` and a `k`-th moment make the average of
`f (a + b • X)` continuous in `(a, b)` over any normed field `𝕜`. -/
theorem continuous_integral_comp_add_smul_of_norm_le_pow {Ω 𝕜 E F : Type*} [MeasurableSpace Ω]
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} {k : ℕ} (hX : MemLp X k μ) {f : E → F} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Continuous fun p : E × 𝕜 => ∫ z, f (p.1 + p.2 • X z) ∂μ := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hC 0)
  refine continuous_iff_continuousAt.2 fun p => ?_
  set A := ‖p‖ + 1
  have hdom : Integrable (fun z => C * (1 + A * (1 + ‖X z‖)) ^ k) μ := by
    have hW : MemLp (fun z => 1 + A * (1 + ‖X z‖)) k μ :=
      (memLp_const 1).add (((memLp_const 1).add hX.norm).const_mul A)
    refine Integrable.const_mul ?_ C
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    · refine (hW.integrable_norm_pow hk).congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)]
  refine continuousAt_of_dominated (bound := fun z => C * (1 + A * (1 + ‖X z‖)) ^ k)
    (Filter.Eventually.of_forall fun w => ?_) ?_ hdom (Filter.Eventually.of_forall fun z => ?_)
  · exact hf.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hX.aestronglyMeasurable.const_smul w.2))
  · filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with w hw
    refine Filter.Eventually.of_forall fun z => (hC _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) k) hC0)
    have hw' : ‖w‖ ≤ A := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w p]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, mul_add, mul_one]
    exact add_le_add ((norm_fst_le w).trans hw')
      (mul_le_mul_of_nonneg_right ((norm_snd_le w).trans hw') (norm_nonneg _))
  · exact (hf.comp (show Continuous fun w : E × 𝕜 => w.1 + w.2 • X z by fun_prop)).continuousAt

/-- A continuous function, with values in a normed space, of a map that takes almost all its values
in a compact set is integrable for a finite measure. For a bounded map into a proper space the
compact set is a closed ball. -/
theorem integrable_comp_of_ae_mem_isCompact {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [TopologicalSpace E] [NormedAddCommGroup F] {S : Set E} (hS : IsCompact S)
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) (hXS : ∀ᵐ ω ∂μ, X ω ∈ S) {f : E → F}
    (hf : Continuous f) : Integrable (fun ω => f (X ω)) μ := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.comp_aestronglyMeasurable hX) B (hXS.mono fun ω hω => hB _ hω)

/-- A function that is continuous on a compact set `S`, composed with a map that takes almost all
its values in `S`, is integrable for a finite measure. If the function is continuous everywhere,
then `MeasureTheory.integrable_comp_of_ae_mem_isCompact` applies in every topological space. -/
theorem _root_.ContinuousOn.integrable_comp_of_isCompact {Ω E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [NormedAddCommGroup F] {S : Set E} {f : E → F}
    (hf : ContinuousOn f S) (hS : IsCompact S) {X : Ω → E} (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ᵐ ω ∂μ, X ω ∈ S) : Integrable (fun ω => f (X ω)) μ := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  exact .of_bound (hf.comp_aestronglyMeasurable hX hXS) B (hXS.mono fun ω hω => hB _ hω)

/-- **Strict monotonicity of the integral**: for a nonzero measure, a function that is almost
everywhere below another one has the smaller integral. -/
theorem integral_lt_integral_of_ae_lt {β : Type*} [MeasurableSpace β] {m : Measure β} [NeZero m]
    {f g : β → ℝ} (hf : Integrable f m) (hg : Integrable g m) (h : ∀ᵐ x ∂m, f x < g x) :
    ∫ x, f x ∂m < ∫ x, g x ∂m := by
  rw [← sub_pos, ← integral_sub hg hf]
  exact (integral_pos_iff_support_of_nonneg_ae (h.mono fun x hx => (sub_pos.2 hx).le)
    (hg.sub hf)).2 (pos_iff_ne_zero.2 (frequently_ae_iff.1
      (h.mono fun x hx => (sub_pos.2 hx).ne').frequently))

end MeasureTheory
