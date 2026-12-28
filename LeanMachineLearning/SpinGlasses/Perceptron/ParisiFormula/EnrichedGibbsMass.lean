/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
/-!
# The Gibbs mass of configurations with small weights

The enriched models are compared for two systems of weights of the configurations. By Jensen's
inequality, the mean Gibbs average of `log w' - log w` is at most the difference of the mean
log-partition functions. All mean log-partition functions are of order `N`. So a set of
configurations with weights at most `exp (-A)` has a mean Gibbs mass of order `N / A`.

This is used for the weights of the configurations with a given overlap with a teacher. The weights
of the other configurations have to be positive, and they are chosen as `exp (-N²)`.

## Main results

* `SpinGlasses.integral_enrichedGibbs_le_of_le_log_sub_log`: comparison of two systems of weights.
* `SpinGlasses.mul_integral_enrichedGibbs_fst_mem_le`: the Gibbs mass of configurations with small
  weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Two weights of the configurations.** If `e ≤ log w' - log w`, then the mean Gibbs average of
`e` for the weights `w` is at most the difference of the mean log-partition functions for `w'` and
`w`. This is Jensen's inequality. -/
theorem integral_enrichedGibbs_le_of_le_log_sub_log {r N : ℕ} {V : Type*} [DecidableEq V]
    (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {w w' e : (Fin N → ℤˣ) × L → ℝ} (he : ∀ x, e x ≤ Real.log (w' x) - Real.log (w x))
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    ∫ a, ∫ x, e x ∂enrichedGibbs[N, f, w, h, b, u, a.1, a.2]
        ∂((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) ≤
      enrichedMeanLogPartition (N := N) ρ f w' b t h u -
        enrichedMeanLogPartition (N := N) ρ f w b t h u := by
  have hpt (a : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) :
      ∫ x, e x ∂enrichedGibbs[N, f, w, h, b, u, a.1, a.2] ≤
        enrichedLogPartition f w' h b u a.1 a.2 - enrichedLogPartition f w h b u a.1 a.2 := by
    refine (integral_mono .of_finite .of_finite he).trans ?_
    refine (log_integral_exp_add_sub_log_integral_exp_mem_Icc (μ := Measure.count)
      (g := fun x : (Fin N → ℤˣ) × L => enrichedBaseEnergy w h b u a.2.1 x +
        ∑ j ∈ Finset.range a.1, f x.1 (a.2.2 j)) .of_finite .of_finite .of_finite).1.trans_eq ?_
    simp only [integral_count, enrichedLogPartition]
    refine congrArg (fun s => Real.log s - _) (Finset.sum_congr rfl fun x _ =>
      congrArg Real.exp ?_)
    simp only [enrichedBaseEnergy]
    ring
  have hint (w : (Fin N → ℤˣ) × L → ℝ) := (memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC
    w h0 hm hb hb0 hu (N * t).toNNReal).integrable one_le_two
  have hmG : Measurable fun a : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) =>
      enrichedGibbs[N, f, w, h, b, u, a.1, a.2] := by
    -- elaborated before it is unified with the goal, which is much cheaper
    have hm1 := (measurable_enrichedGibbs_uncurry (N := N) (Ω := Unit) (w := fun _ => w) hf
      (fun _ => measurable_const) h b u).comp (measurable_prodMk_left (x := ()))
    exact hm1
  have hI : Integrable (fun a : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) =>
      ∫ x, e x ∂enrichedGibbs[N, f, w, h, b, u, a.1, a.2])
      ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]) := by
    refine .of_bound (StronglyMeasurable.aestronglyMeasurable ?_)
      (∑ x, ‖e x‖) (ae_of_all _ fun a => ?_)
    · exact (measurable_of_finite e).stronglyMeasurable
        |>.integral_kernel (κ := ⟨_, hmG⟩)
    · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
        Finset.single_le_sum (f := fun x => ‖e x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ x))).trans_eq ?_
      simp
  refine (integral_mono hI ((hint w').sub (hint w)) hpt).trans_eq ?_
  rw [integral_sub' (hint w') (hint w), integral_prod _ (hint w'), integral_prod _ (hint w)]
  rfl

/-- The logarithm of the ratio of the uniform weights and of the weights `m₀`. -/
private theorem mul_indicator_sub_le_log_configWeight_sub_log {r N : ℕ} {L : Finset (Fin r → ℕ)}
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {B : Set (Fin N → ℤˣ)} {A : ℝ}
    (hB : ∀ σ ∈ B, m₀ σ ≤ Real.exp (-A)) {c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    [Nonempty L] (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, c; α)) (x : (Fin N → ℤˣ) × L) :
    A * {x : (Fin N → ℤˣ) × L | x.1 ∈ B}.indicator 1 x - N * Real.log 2 ≤
      Real.log (configWeight[fun _ : Fin N → ℤˣ => ((2 : ℝ) ^ N)⁻¹, L, c] x) -
        Real.log (configWeight[m₀, L, c] x) := by
  have hv := (truncatedCascadeWeight_pos (L := L) hpos x.2).ne'
  rw [Real.log_mul (by positivity) hv, Real.log_mul (hm₀.1 _).ne' hv, Real.log_inv, Real.log_pow]
  by_cases hx : x.1 ∈ B
  · have := (Real.log_le_log (hm₀.1 _) (hB _ hx)).trans_eq (Real.log_exp _)
    rw [Set.indicator_of_mem (by exact hx)]
    simp only [Pi.one_apply]
    linarith
  · have := Real.log_nonpos (hm₀.1 x.1).le
      ((Finset.single_le_sum (fun σ _ => (hm₀.1 σ).le) (Finset.mem_univ x.1)).trans_eq hm₀.2)
    rw [Set.indicator_of_notMem (by exact hx)]
    linarith

/-- **Configurations with exponentially small weights have a small Gibbs mass.** If the weight `m₀`
of every configuration in a set `B` is at most `exp (-A)`, then the mean Gibbs mass of `B`
is at most `A⁻¹ N` up to constants. -/
theorem mul_integral_enrichedGibbs_fst_mem_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {B : Set (Fin N → ℤˣ)} {A : ℝ}
    (hB : ∀ σ ∈ B, m₀ σ ≤ Real.exp (-A)) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    A * ∫ a, (enrichedGibbs[N, f, configWeight[m₀, L, a.1], h, b, u, a.2.1, a.2.2]).real
        {x | x.1 ∈ B}
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤
      N * Real.log 2 + 2 * (C * N * t + 3 / 2 * N * h (Fin.last r) + 2 * K ^ 2 *
    ∑' p, b p ^ 2) := by
  have hmB : MeasurableSet {x : (Fin N → ℤˣ) × L | x.1 ∈ B} := Set.toFinite _ |>.measurableSet
  have hmG := measurable_enrichedGibbs_uncurry (N := N) hf (measurable_configWeight m₀ L) h b u
  have hI : Integrable (fun a : (_ × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳)))) => (enrichedGibbs[N, f, configWeight[m₀, L, a.1], h, b, u, a.2.1, a.2.2]).real
        {x | x.1 ∈ B})
      (cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) :=
    .of_bound (((Measure.measurable_coe hmB).comp hmG).ennreal_toReal.aestronglyMeasurable) 1
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact
        measureReal_le_one)
  rw [integral_prod _ hI, ← integral_const_mul]
  refine (integral_mono_ae (g := fun _ => N * Real.log 2 + 2 * (C * N * t +
    3 / 2 * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2)) (hI.integral_prod_left.const_mul A)
    (integrable_const _) ?_).trans_eq (by simp)
  filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono, hI.prod_right_ae]
    with c ⟨hpos, _⟩ hc
  have hw := configWeight_pos_and_sum_eq_one (L := L) hm₀ hpos
  have hw' := configWeight_pos_and_sum_eq_one (L := L) (uniform_pos_and_sum_eq_one (N := N)) hpos
  have h1 := abs_le.1 (abs_enrichedMeanLogPartition_le_of_prob (ρ := ρ) hN hf hC hw.1 hw.2 h0 hm hb
    hb0 hu ht)
  have h2 := abs_le.1 (abs_enrichedMeanLogPartition_le_of_prob (ρ := ρ) hN hf hC hw'.1 hw'.2 h0 hm
    hb hb0 hu ht)
  have hle := mul_indicator_sub_le_log_configWeight_sub_log (L := L) hm₀ hB hpos
  have hJ := integral_enrichedGibbs_le_of_le_log_sub_log (ρ := ρ) hN hf hC hle h0 hm hb hb0 hu t
  have havg (a : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) :
      ∫ x, (A * {x : (Fin N → ℤˣ) × L | x.1 ∈ B}.indicator 1 x - N * Real.log 2)
        ∂enrichedGibbs[N, f, configWeight[m₀, L, c], h, b, u, a.1, a.2] =
      A * (enrichedGibbs[N, f, configWeight[m₀, L, c], h, b, u, a.1, a.2]).real {x | x.1 ∈ B} -
        N * Real.log 2 := by
    rw [integral_sub .of_finite (integrable_const _), integral_const_mul, integral_indicator_one
      hmB]
    simp
  simp only [havg] at hJ
  rw [integral_sub (hc.const_mul A) (integrable_const _), integral_const_mul] at hJ
  simp only [integral_const, probReal_univ, one_smul] at hJ
  linarith

end SpinGlasses
