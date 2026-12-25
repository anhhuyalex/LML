/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInDistributionUniform
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Slutsky, tightness and tail bounds on varying probability spaces

A Slutsky theorem for random variables living on index-dependent probability spaces
(`TendstoInDistribution.prodMk_of_tendsto_measure_norm_sub_const`), a uniform norm radius from
tightness, and Markov tail bounds for empirical averages of i.i.d. samples.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Matrix Complex
open scoped BigOperators MatrixOrder RealInnerProductSpace Kronecker ENNReal NNReal

/-! ### Varying-Space Slutsky and Subtraction Theorems

Mathlib's existing Slutsky theorems (`prodMk_of_tendstoInMeasure_const` and
`continuous_comp_prodMk_of_tendstoInMeasure_const`) require a single fixed source
probability measure. In parameter initialization and neural network limits, random
variables live on width-dependent probability spaces `(Ω n, μ n)`.

The theorems below generalize Mathlib's Slutsky API to varying source spaces `(Ω n, μ n)`
under tail convergence in measure to a deterministic constant `c`, with no NTK-specific
assumptions. -/

namespace MeasureTheory

open Filter ProbabilityTheory _root_.BoundedContinuousFunction Topology

variable {ι E E' F Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {mE : MeasurableSpace E} [SeminormedAddCommGroup E]
  [SecondCountableTopology E] [BorelSpace E]
  {l : Filter ι} [l.IsCountablyGenerated]

omit [SecondCountableTopology E] [BorelSpace E] in
/-- If `X n` converges in distribution to `Z` along `l`, `Y n - X n` converges in measure to 0
under varying spaces `(Ω n, μ n)`, and `Y n` is almost everywhere measurable, then `Y n`
converges in distribution to `Z`. This is
`TendstoInDistribution.of_tendsto_asymptoticallyLikely_uniformity` for a seminorm. -/
lemma tendstoInDistribution_of_tendsto_measure_norm_sub [OpensMeasurableSpace E]
    (X : (i : ι) → Ω i → E) (Y : (i : ι) → Ω i → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : ∀ ε > 0, Filter.Tendsto (fun i => μ i {ω | ε ≤ ‖Y i ω - X i ω‖}) l (nhds 0))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) :
    TendstoInDistribution Y l Z μ μ' := by
  refine hXZ.of_tendsto_asymptoticallyLikely_uniformity hY
    (Metric.uniformity_basis_dist.tendsto_right_iff.2 fun ε hε => ?_)
  refine eventually_asymptoticallyLikely_iff.2 ((hXY ε hε).congr fun i => ?_)
  simp [dist_eq_norm_sub']

omit [SecondCountableTopology E] in
/-- **Varying-space Slutsky's theorem**: if `X n` converges in distribution to `Z` along `l`
under `μ n`, and `Y n` converges in measure to a deterministic constant `c` under `μ n`, then
the joint pair `(X n, Y n)` converges in distribution to `(Z, c)`. -/
theorem TendstoInDistribution.prodMk_of_tendsto_measure_norm_sub_const
    {mE' : MeasurableSpace E'} [SeminormedAddCommGroup E']
    [SecondCountableTopology E'] [BorelSpace E']
    {X : (i : ι) → Ω i → E} {Y : (i : ι) → Ω i → E'} {Z : Ω' → E}
    {c : E'} (hXZ : TendstoInDistribution X l Z μ μ')
    (hY : ∀ ε > 0, Filter.Tendsto (fun i => μ i {ω | ε ≤ ‖Y i ω - c‖}) l (nhds 0))
    (hY_meas : ∀ i, AEMeasurable (Y i) (μ i)) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) l (fun ω => (Z ω, c)) μ μ' := by
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_norm_sub (X := fun n ω => (X n ω, c))
    (fun n ω => (X n ω, Y n ω)) (fun ω => (Z ω, c)) ?_ ?_ (fun i => (hX i).prodMk (hY_meas i))
  · exact hXZ.continuous_comp (g := fun x => (x, c)) (by fun_prop)
  · intro ε hε
    have h_norm : ∀ i ω, ‖(X i ω, Y i ω) - (X i ω, c)‖ = ‖Y i ω - c‖ := by
      intro i ω
      simp only [Prod.sub_def, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    simp_rw [h_norm]
    exact hY ε hε

omit [SecondCountableTopology E] [l.IsCountablyGenerated] in
/-- Subtraction of a deterministic constant preserves convergence in distribution. -/
theorem TendstoInDistribution.sub_const
    (X : (i : ι) → Ω i → E) (Z : Ω' → E) (c : E)
    (hXZ : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution (fun n ω => X n ω - c) l (fun ω => Z ω - c) μ μ' :=
  hXZ.continuous_comp (continuous_sub_right c)

end MeasureTheory

/-! ### Uniform Norm Radius from Tightness

Generic `L²`-integrability and tightness-to-radius results with no NTK-specific assumptions. -/

namespace MeasureTheory

/-- Under a finite measure, a real function whose self-product lies in `L²` itself lies in `L²`
(the fourth moment controls the second). -/
theorem memLp_two_of_memLp_two_mul_self {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : MemLp (fun x => f x * f x) 2 μ) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf]
  simpa [sq] using h.integrable one_le_two

/-- **Uniform radius from tightness.** If the laws `(μ i).map (X i)` all lie in a tight set `S`
of measures on a normed space, then for every `ε > 0` a single deterministic radius `R ≥ 0` bounds
the tail probabilities `μ i {‖X i‖ > R}` by `ε`, uniformly in `i`. -/
theorem exists_forall_measure_norm_gt_le_of_isTightMeasureSet_map
    {ι E : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {mE : MeasurableSpace E}
    [NormedAddCommGroup E] [OpensMeasurableSpace E]
    {μ : (i : ι) → Measure (Ω i)} {X : (i : ι) → Ω i → E} (hX : ∀ i, AEMeasurable (X i) (μ i))
    {S : Set (Measure E)} (hS : IsTightMeasureSet S) (hmem : ∀ i, (μ i).map (X i) ∈ S)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, μ i {ω | R < ‖X i ω‖} ≤ ε := by
  obtain ⟨R, hR⟩ :=
    ((tendsto_measure_norm_gt_of_isTightMeasureSet hS).eventually (gt_mem_nhds hε)).exists
  refine ⟨max R 0, le_max_right _ _, fun i => ?_⟩
  have hopen : MeasurableSet {x : E | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  calc μ i {ω | max R 0 < ‖X i ω‖}
      ≤ μ i {ω | R < ‖X i ω‖} :=
        measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω => lt_of_le_of_lt (le_max_left R 0) hω)
    _ = (μ i).map (X i) {x : E | R < ‖x‖} :=
        (Measure.map_apply_of_aemeasurable (hX i) hopen).symm
    _ ≤ ε := (le_iSup₂ (f := fun ν (_ : ν ∈ S) => ν {x : E | R < ‖x‖}) _ (hmem i)).trans hR.le

/-- **Markov's inequality in high-probability form.** A nonnegative (a.e.) integrable function
whose integral is at most `τ * δ` is at most `τ` with probability at least `1 - δ`. No measurability
beyond the a.e.-strong measurability carried by integrability is needed. -/
theorem measureReal_fun_le_ge_one_sub_of_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {F : α → ℝ}
    (hint : Integrable F μ) (hnn : 0 ≤ᵐ[μ] F) {τ δ : ℝ} (hτ : 0 < τ)
    (hv : ∫ x, F x ∂μ ≤ τ * δ) : μ.real {x | F x ≤ τ} ≥ 1 - δ := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hint τ
  have hbad : μ.real {x | τ ≤ F x} ≤ δ := by
    have h1 : τ * μ.real {x | τ ≤ F x} ≤ τ * δ := hmarkov.trans hv
    exact le_of_mul_le_mul_left h1 hτ
  have hbad_meas : NullMeasurableSet {x | τ ≤ F x} μ :=
    nullMeasurableSet_le aemeasurable_const hint.aemeasurable
  have hsub : {x | τ ≤ F x}ᶜ ⊆ {x | F x ≤ τ} := fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    exact hx.le
  calc μ.real {x | F x ≤ τ} ≥ μ.real {x | τ ≤ F x}ᶜ := measureReal_mono hsub
    _ = 1 - μ.real {x | τ ≤ F x} := probReal_compl_eq_one_sub₀ hbad_meas
    _ ≥ 1 - δ := sub_le_sub_left hbad 1

/-- **Markov bound for an i.i.d. empirical average.** For a nonnegative observable `g` that is
integrable under a probability law `μ`, the empirical average `n⁻¹ ∑ᵢ g (xᵢ)` over `n` independent
samples is at most `τ` with probability at least `1 - δ`, as soon as `E g ≤ τ δ`. The threshold does
not depend on `n`, and `n = 0` is allowed (the average is then `0 ≤ τ`). -/
theorem measureReal_pi_average_le_ge_one_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} {g : α → ℝ}
    (hint : Integrable g μ) (hnn : ∀ x, 0 ≤ g x) {τ δ : ℝ} (hτ : 0 < τ)
    (hv : ∫ x, g x ∂μ ≤ τ * δ) :
    (Measure.pi fun _ : Fin n => μ).real {x | (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) ≤ τ} ≥ 1 - δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right ((integral_nonneg hnn).trans hv) hτ
    have hset : {x : Fin 0 → α | ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0, g (x i) ≤ τ} = Set.univ :=
      Set.eq_univ_of_forall fun x => by simp [hτ.le]
    rw [hset, probReal_univ]
    linarith
  have hmp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → α => x i)
      (Measure.pi fun _ : Fin n => μ) μ := fun i => measurePreserving_eval (fun _ : Fin n => μ) i
  have hterm : ∀ i : Fin n, Integrable (fun x : Fin n → α => g (x i))
      (Measure.pi fun _ : Fin n => μ) := fun i =>
    ((hmp i).integrable_comp hint.aestronglyMeasurable).2 hint
  set F : (Fin n → α) → ℝ := fun x => (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) with hF
  have hFint : Integrable F (Measure.pi fun _ : Fin n => μ) :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ => hterm i) _
  have hFnn : ∀ x, 0 ≤ F x := fun x => by
    have : 0 ≤ ∑ i : Fin n, g (x i) := Finset.sum_nonneg fun i _ => hnn _
    positivity
  have hFint_eq : ∫ x, F x ∂(Measure.pi fun _ : Fin n => μ) = ∫ x, g x ∂μ := by
    rw [hF, integral_const_mul, integral_finsetSum _ fun i _ => hterm i]
    simp only [(hmp _).integral_comp_of_aestronglyMeasurable hint.aestronglyMeasurable,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact measureReal_fun_le_ge_one_sub_of_integral_le _ hFint
    (Filter.Eventually.of_forall hFnn) hτ (hFint_eq ▸ hv)
/-- **Markov's inequality for an empirical average.** If each of the maps `f i` has law `μ`, the
average of a nonnegative `g` over them is at least `τ` with probability at most `E g / τ`. No
independence is needed. -/
theorem measureReal_le_average_comp_le {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {P : Measure Ω} {μ : Measure α} {f : ι → Ω → α}
    (hf : ∀ i, MeasurePreserving (f i) P μ) {g : α → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    {τ : ℝ} (hτ : 0 < τ) :
    P.real {ω | τ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (f i ω)} ≤ (∫ x, g x ∂μ) / τ := by
  have hterm (i : ι) : Integrable (fun ω => g (f i ω)) P :=
    ((hf i).integrable_comp hg.aestronglyMeasurable).2 hg
  have hint : Integrable (fun ω => (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (f i ω)) P :=
    (integrable_finsetSum _ fun i _ => hterm i).const_mul _
  have hmean : ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i, g (f i ω) ∂P ≤ ∫ x, g x ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hterm i]
    simp only [(hf _).integral_comp_of_aestronglyMeasurable hg.aestronglyMeasurable,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (integral_nonneg hg0)
      (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))
  rw [le_div_iff₀' hτ]
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hg0 _)) hint τ).trans hmean

end MeasureTheory

end
