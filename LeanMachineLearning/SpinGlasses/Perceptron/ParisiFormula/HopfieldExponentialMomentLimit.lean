/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import Mathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AeTendstoMetric
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldFreeEnergyConcentration
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldPatternComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The Hopfield model with unbounded entries

`HopfieldFreeEnergyConcentration.lean` proves that the free energy per spin of the Hopfield model
converges in `L¹` for patterns with independent bounded entries of mean `0` and variance `1`, if one
pattern has the entries `±1`. This file replaces the bound for the entries by the condition that
`𝔼 exp (K |x|)` is bounded for every `K`, uniformly in the entry `x`.

Every entry `x` is replaced by a bounded function of `x` with the same mean and variance. The
difference is sub-exponential with small parameters, so the replacement changes the free energy per
spin only a little, in mean and up to events of probability `2 exp (-N)`.

## Main results

* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_integral_exp_le`: the
  limit in `L¹`.
* `SpinGlasses.ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_integral_exp_le`: the almost sure
  limit.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Corollary 1.5: the limit for random signs. No source was found for
  unbounded entries.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {b : ℝ}

/-- The choice of the parameters `δ` and `K` in the comparison of two families of patterns. -/
private theorem exists_comparison_parameters (hb : 0 ≤ b) {A G ε : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hε : 0 < ε) : ∃ δ > 0, ∃ K > 0,
      b / 2 * (δ * A + (1 + δ⁻¹) * (16 / K ^ 2 * G)) ≤ ε := by
  have hbA : 0 ≤ b * A := mul_nonneg hb hA
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, b * A * δ ≤ ε := by
    refine ⟨ε / (b * A + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set T := b / 2 * (1 + δ⁻¹) * 16 * G with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨δ, hδ0, max 1 (2 * T / ε), by positivity, ?_⟩
  set K := max 1 (2 * T / ε)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 * T ≤ K * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
  have h1 : T / K ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ K * ε)]
  have h2 : b / 2 * (δ * A + (1 + δ⁻¹) * (16 / K ^ 2 * G)) = b * A * δ / 2 + T / K ^ 2 := by
    rw [hT]
    ring
  linarith

/-- **Replacement of the entries by bounded variables.** Let the entries `x` of the patterns have
mean `0`, variance `1` and bounded exponential moments of every order, uniformly in the entry and
in `N`. For every `ε > 0` there are laws `ρ` with mean `0` and variance `1` on one interval
`[-R, R]`, and maps `G N` of the patterns that change the laws of the entries from `μ` to `ρ`, such
that the Hopfield free energies of `x` and `G N x` differ in mean by at most `ε N`, and by more than
`ε N` with probability at most `2 exp (-N)`, for all large `N`. -/
private theorem exists_bounded_entries {α : ℝ} {M : ℕ → ℕ} (hb : 0 ≤ b)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1)
    (hD : ∀ K : ℝ, ∃ D, ∀ N a i, Integrable (fun y => Real.exp (K * |y|)) (μ N a i) ∧
      ∫ y, Real.exp (K * |y|) ∂μ N a i ≤ D) (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (R : ℝ) (ρ : ∀ N, ℕ → Fin N → Measure ℝ)
      (G : ∀ N, (Fin (M N) → Fin N → ℝ) → Fin (M N) → Fin N → ℝ),
      (∀ N a i, IsProbabilityMeasure (ρ N a i)) ∧ (∀ N a i, ∫ y, y ∂ρ N a i = 0) ∧
      (∀ N a i, ∫ y, y ^ 2 ∂ρ N a i = 1) ∧ (∀ N a i, ∀ᵐ y ∂ρ N a i, |y| ≤ R) ∧
      (∀ N i, ∀ᵐ y ∂ρ N 0 i, |y| = 1) ∧
      (∀ N, MeasurePreserving (G N) (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i)
        (Measure.pi fun a : Fin (M N) => Measure.pi fun i => ρ N a i)) ∧
      ∀ᶠ N : ℕ in atTop,
        Integrable (fun x => perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
          perceptronFreeEnergy (fun t => b / 2 * t ^ 2) (G N x))
            (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) ∧
        ∫ x, |perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
            perceptronFreeEnergy (fun t => b / 2 * t ^ 2) (G N x)|
              ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) ≤ ε * N ∧
        (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i).real {x |
          ε * N < |perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
            perceptronFreeEnergy (fun t => b / 2 * t ^ 2) (G N x)|} ≤ 2 * Real.exp (-N) := by
  obtain ⟨D₁, hD₁⟩ := hD 1
  have hsub (N a) (i : Fin N) : HasSubexponentialMGF id (8 * D₁ ^ 2) (1 / 2 : ℝ)⁻¹ (μ N a i) := by
    have h := hasSubexponentialMGF_sub_integral_of_integral_exp_le (X := id) (c := 0)
      (μ := μ N a i) aemeasurable_id one_pos (by simpa using (hD₁ N a i).1)
      (by simpa using (hD₁ N a i).2)
    simpa [h0, Function.id_def] using h
  set c := α + 1
  obtain ⟨δ, hδ, K, hK, hδK⟩ := exists_comparison_parameters hb
    (A := 16 / (1 / 2) ^ 2 *
      (4 + (Real.log 2 + c * Real.log 5 + 8 * D₁ ^ 2 * (1 / 2) ^ 2 / 2) ^ 2))
    (G := 4 + (Real.log 2 + c * Real.log 5 + 1 / 2) ^ 2) (by positivity) (by positivity) hε
  obtain ⟨D₂, hD₂⟩ := hD (4 * K + 2)
  obtain ⟨R, hR⟩ := exists_forall_exists_truncation_hasSubexponentialMGF hK
    (V := (K ^ 2)⁻¹) (by positivity) D₂
  choose g hg hgR hg0 hg1 hgs hgV using fun N a (i : Fin N) =>
    hR (μ N a i) (h0 N a i) (h1 N a i) (hD₂ N a i).1 (hD₂ N a i).2
  have hν (N a) (i : Fin N) : IsProbabilityMeasure ((μ N a i).map (g N a i)) :=
    (Measure.isProbabilityMeasure_map_iff (hg N a i).aemeasurable).2 inferInstance
  refine ⟨R, fun N a i => (μ N a i).map (g N a i), fun N x a i => g N a i (x a i), hν,
    fun N a i => (integral_map (hg N a i).aemeasurable (by fun_prop)).trans (hg0 N a i),
    fun N a i => (integral_map (hg N a i).aemeasurable (by fun_prop)).trans (hg1 N a i),
    fun N a i => (ae_map_iff (hg N a i).aemeasurable (measurableSet_le (by fun_prop)
      (by fun_prop))).2 (.of_forall (hgR N a i)), fun N i => ?_, fun N => ?_, ?_⟩
  · refine (ae_map_iff (hg N 0 i).aemeasurable
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 ?_
    filter_upwards [hs N i, hgs N 0 i (hs N i)] with y hy hy'
    rwa [hy']
  · exact measurePreserving_pi _ _ (f := fun (a : Fin (M N)) (y : Fin N → ℝ) i => g N a i (y i))
      fun a => measurePreserving_pi _ _ fun i => (hg N a i).measurePreserving _
  filter_upwards [hM.eventually_le_const (lt_add_one α), eventually_ne_atTop 0] with N hMN hN
  obtain ⟨h2, h3, h4⟩ := integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_comp_le
    (μ := fun (a : Fin (M N)) i => μ N a i) (g := fun a i => g N a i) hb hδ (by positivity)
    one_half_pos (by positivity) hK (fun a i => hsub N a i) (fun a i => hg N a i)
    (fun a i => hgV N a i) hN
    ((div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))).1 hMN)
  rw [inv_mul_cancel₀ (by positivity : K ^ 2 ≠ 0)] at h3 h4
  have h5 := mul_le_mul_of_nonneg_right hδK (N.cast_nonneg (α := ℝ))
  exact ⟨h2, h3.trans h5, le_trans (measureReal_mono (fun x hx => h5.trans_lt (mem_ofPred.1 hx))
    (measure_ne_top _ _)) h4⟩

private theorem abs_inv_mul_sub_le {N : ℕ} (u v P : ℝ) :
    |(N : ℝ)⁻¹ * u - P| ≤ (N : ℝ)⁻¹ * |u - v| + |(N : ℝ)⁻¹ * v - P| := by
  have h : (N : ℝ)⁻¹ * |u - v| = |(N : ℝ)⁻¹ * u - (N : ℝ)⁻¹ * v| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  rw [h]
  exact abs_sub_le _ _ _

/-- **The free energy of the Hopfield model with unbounded entries and one pattern of signs.** Let
`b ≥ 0` and `M N / N → α > 0`. Let the entries `x` of the patterns be independent with mean `0` and
variance `1`, and let `𝔼 exp (K |x|)` be bounded for every `K`, uniformly in the entry and in `N`.
Let the entries of the first pattern be `±1`. The laws may depend on the entry and on `N`. Then the
free energy per spin converges in `L¹` to the limit `P` for bounded entries. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_integral_exp_le {α : ℝ}
    {M : ℕ → ℕ} (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1)
    (hD : ∀ K : ℝ, ∃ D, ∀ N a i, Integrable (fun y => Real.exp (K * |y|)) (μ N a i) ∧
      ∫ y, Real.exp (K * |y|) ∂μ N a i ≤ D) (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i : Fin N => μ N a i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, ρ, G, hρ, hρ0, hρ1, hρR, hρs, hmp, hcomp⟩ :=
    exists_bounded_entries hb hM h0 h1 hD hs (half_pos hε)
  have hlim := tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_abs_le hb hP hα hM
    hρ0 hρ1 hρR hρs
  filter_upwards [hcomp, hlim.eventually_lt_const (half_pos hε), eventually_ne_atTop 0]
    with N hN hN2 hN0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  let F : (Fin (M N) → Fin N → ℝ) → ℝ := perceptronFreeEnergy fun y => b / 2 * y ^ 2
  have hF : Measurable F := measurable_perceptronFreeEnergy (by fun_prop)
  have hFi : Integrable F (Measure.pi fun a : Fin (M N) => Measure.pi fun i => ρ N a i) :=
    integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
      (fun a i => .of_bound (by fun_prop) (R ^ 2) ((hρR N a i).mono fun y hy => by
        rw [Real.norm_of_nonneg (sq_nonneg y)]
        exact sq_le_sq.2 (hy.trans (le_abs_self R)))) b
  have hGP : Integrable (fun x => |(N : ℝ)⁻¹ * F (G N x) - P|)
      (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) :=
    (hmp N).integrable_comp_of_integrable ((hFi.const_mul _).sub (integrable_const P)).abs
  have hN3 : ∫ x, |(N : ℝ)⁻¹ * F (G N x) - P|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) < ε / 2 := by
    refine Eq.trans_lt ?_ hN2
    rw [← (hmp N).map_eq]
    exact (integral_map (hmp N).measurable.aemeasurable
      (by fun_prop : Measurable fun x => |(N : ℝ)⁻¹ * F x - P|).aestronglyMeasurable).symm
  have hle (x : Fin (M N) → Fin N → ℝ) := abs_inv_mul_sub_le (N := N) (F x) (F (G N x)) P
  have hi := (hN.1.abs.const_mul (N : ℝ)⁻¹).add hGP
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc _ ≤ _ := integral_mono (hi.mono' (by fun_prop) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hle x)) hi hle
    _ = (N : ℝ)⁻¹ * ∫ x, |F x - F (G N x)|
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) +
        ∫ x, |(N : ℝ)⁻¹ * F (G N x) - P|
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) := by
        rw [← integral_const_mul]
        exact integral_add (hN.1.abs.const_mul _) hGP
    _ < (N : ℝ)⁻¹ * (ε / 2 * N) + ε / 2 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hN.2.1 (by positivity)) hN3
    _ = ε := by
        field_simp
        ring

/-- **Almost sure convergence of the free energy of the Hopfield model with unbounded entries.** Let
the patterns for all `N` be random variables on one probability space, with the laws in
`tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_of_integral_exp_le`. The joint law for
different `N` is arbitrary. Then the free energy per spin converges to `P` almost surely. -/
theorem ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_integral_exp_le {α : ℝ} {M : ℕ → ℕ}
    (hb : 0 ≤ b) {P : ℝ}
    (hP : Tendsto (fun K : ℝ => ⨆ s : Ioo (-1 : ℝ) 1, (teacherParisiValue (Measure.dirac ())
      (fun _ _ y => min (b / 2 * y ^ 2) K) α s + b / 2 * (s : ℝ) ^ 2)) atTop (𝓝 P)) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {μ : ∀ N, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] (h0 : ∀ N a i, ∫ y, y ∂μ N a i = 0)
    (h1 : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1)
    (hD : ∀ K : ℝ, ∃ D, ∀ N a i, Integrable (fun y => Real.exp (K * |y|)) (μ N a i) ∧
      ∫ y, Real.exp (K * |y|) ∂μ N a i ≤ D) (hs : ∀ N i, ∀ᵐ y ∂μ N 0 i, |y| = 1)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : ∀ N, Ω → Fin (M N) → Fin N → ℝ}
    (hX : ∀ N, HasLaw (X N) (Measure.pi fun a : Fin (M N) => Measure.pi fun i => μ N a i) ν) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2)
      (X N ω)) atTop (𝓝 P) := by
  have := (hX 0).isProbabilityMeasure
  refine ae_tendsto_iff_forall_ae_eventually_dist_lt.2 fun ε hε => ?_
  obtain ⟨R, ρ, G, hρ, hρ0, hρ1, hρR, hρs, hmp, hcomp⟩ :=
    exists_bounded_entries hb hM h0 h1 hD hs (half_pos hε)
  have hlim := ae_tendsto_perceptronFreeEnergy_half_mul_sq_of_abs_le hb hP hα hM hρ0 hρ1 hρR hρs
    fun N => (hmp N).hasLaw.comp (hX N)
  let F (N : ℕ) : (Fin (M N) → Fin N → ℝ) → ℝ := perceptronFreeEnergy fun y => b / 2 * y ^ 2
  have hF (N : ℕ) : Measurable (F N) := measurable_perceptronFreeEnergy (by fun_prop)
  have hrare := TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le (ν := ν)
    (s := fun N => X N ⁻¹' {x | ε / 2 * N < |F N x - F N (G N x)|})
    (Real.summable_exp_neg_nat.mul_left 2) (hcomp.mono fun N hN => by
      have hset : MeasurableSet {x | ε / 2 * N < |F N x - F N (G N x)|} :=
        have hG := (hmp N).measurable
        have hFN := hF N
        measurableSet_lt measurable_const (by fun_prop)
      rw [← map_measureReal_apply_of_aemeasurable (hX N).aemeasurable hset, (hX N).map_eq]
      exact hN.2.2)
  filter_upwards [hlim, hrare] with ω h2 h3
  filter_upwards [h3, (Metric.tendsto_nhds.1 h2) _ (half_pos hε), eventually_ne_atTop 0]
    with N h4 h5 hN0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  rw [Real.dist_eq] at h5
  have h6 : (N : ℝ)⁻¹ * |F N (X N ω) - F N (G N (X N ω))| ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hNpos, mul_comm]
    exact not_lt.1 h4
  rw [Real.dist_eq]
  exact (abs_inv_mul_sub_le (F N (X N ω)) (F N (G N (X N ω))) P).trans_lt
    ((add_lt_add_of_le_of_lt h6 h5).trans_eq (add_halves ε))

end SpinGlasses
