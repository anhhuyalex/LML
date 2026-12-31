/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpDotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldBoundedPatternLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldCondensedPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation

/-!
# The Hopfield model and Gaussian patterns with finitely many retained patterns

The energy of a configuration `σ` of the Hopfield model is `b / 2` times the sum of the squares of
the fields of `M N` independent patterns, with `M N / N → α > 0`. Most patterns can be replaced by
Gaussian patterns, but a pattern with a large overlap acts on the spins like an external field, and
the effect of a field depends on the whole law of the entries. This file proves that finitely many
patterns are enough to describe this effect. Let `G S` be the mean free energy per spin of the
model with `M N` Gaussian patterns and, in addition, the given patterns `x a` for `a ∈ S`. Then for
every `ε > 0` there is a `k` such that for all large `N` the mean free energy per spin of the
Hopfield model differs from the maximum of `G S` over the sets `S` with at most `k` elements by at
most `ε`.

The upper bound is in `HopfieldBoundedPatternLimit.lean`. The lower bound needs only third moments:
the squares of the fields outside `S` are truncated at a level `K`, these patterns are replaced by
Gaussian patterns, and the `k` additional patterns change the truncated energy by at most `k K`.

## Main results

* `SpinGlasses.eventually_forall_integral_integral_log_sum_exp_retained_le`: the lower bound.
* `SpinGlasses.exists_eventually_abs_integral_perceptronFreeEnergy_half_mul_sq_sub_sup'_le`: the
  comparison with the maximum over `S`.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Theorem 1.4: the case of random signs. No source was found for
  other laws of the entries.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {b α κ : ℝ} {M : ℕ → ℕ} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
  [∀ N a i, IsProbabilityMeasure (μ N a i)]

/-- **The lower bound by the models with retained patterns.** Let `b ≥ 0` and `M N / N → α > 0`. Let
the entries of the patterns be independent with mean `0`, variance `1` and third absolute moments at
most `κ`. For every `k`, every `ε > 0` and all large `N` the following holds for every set `S` of at
most `k` patterns: the mean free energy per spin of the model with `M N` Gaussian patterns and the
patterns `x a`, `a ∈ S`, is at most the one of the model with all patterns `x a`, plus `ε`. -/
theorem eventually_forall_integral_integral_log_sum_exp_retained_le (hb : 0 ≤ b)
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hκ : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ κ) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset (Fin (M N)), S.card ≤ k →
      ∫ x : Fin (M N) → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) ≤
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) + ε := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_eventually_integral_log_sum_exp_half_mul_sq_le_min_add hα hM b
  obtain ⟨K, hK, hCK⟩ : ∃ K, 0 < K ∧ C / K ≤ ε / 3 := ⟨3 * (C + 1) / ε, by positivity, by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith⟩
  have hlim : Tendsto (fun N : ℕ => k * K * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k * K)
  filter_upwards [hC K hK, eventually_forall_abs_integral_log_sum_exp_patternField_sub_gaussian_lt
    h3 hκ h1 h2 (f := fun y => min (b / 2 * y ^ 2) K) (by fun_prop) (abs_min_half_mul_sq_le hb K)
    (ae_of_all _ fun y => by fun_prop) (hM.eventually_le_const (lt_add_one α))
    (by positivity : 0 < ε / 3), hlim.eventually_le_const (by positivity : 0 < ε / 3)]
    with N hT hU hN S hS
  set ρ : Fin (M N) → Measure (Fin N → ℝ) := fun a => Measure.pi (μ N a)
  have hsq (a : Fin (M N)) (σ : Fin N → ℤˣ) :
      Integrable (fun y => b / 2 * patternField[N, σ, y] ^ 2) (ρ a) :=
    ((memLp_dotProduct_pi (fun i => (memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_of_integral_eq_one (h2 N a i))) _).integrable_sq).const_mul _
  -- the truncated energy of the patterns outside `S`, for one choice of the retained patterns
  let F (x : Fin (M N) → Fin N → ℝ) : ℝ := ∫ y, Real.log (∑ σ : Fin N → ℤˣ,
    Real.exp (-Real.log (2 ^ N) + (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
      ∑ a, min (b / 2 * patternField[N, σ, y a] ^ 2) K))) ∂Measure.pi ρ
  have hstep (x : Fin (M N) → Fin N → ℝ) :
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N] ≤
        (N : ℝ)⁻¹ * F x + 2 * (ε / 3) := by
    have h := (abs_lt.1 (hU fun σ => -Real.log (2 ^ N) +
      ∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2)).1
    have h' := hT fun σ => ∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2
    simp only [log_inv_two_pow_mul_sum_exp] at h' ⊢
    simp only [add_assoc] at h
    linarith
  obtain ⟨hFi, hF⟩ := integrable_and_integral_integral_log_sum_exp_retained_le (μ := ρ) S
    (f := fun _ (σ : Fin N → ℤˣ) y => b / 2 * patternField[N, σ, y] ^ 2)
    (g := fun _ σ y => min (b / 2 * patternField[N, σ, y] ^ 2) K) hsq
    (fun a σ => (hsq a σ).inf (integrable_const K)) (fun _ _ _ => min_le_left _ _)
    (fun _ _ _ => min_le_right _ _) fun _ => -Real.log (2 ^ N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 N.cast_nonneg
  have hSK : (N : ℝ)⁻¹ * (S.card * K) ≤ ε / 3 :=
    (mul_comm _ _).trans_le (le_trans (by gcongr) hN)
  refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg hN0 (integral_nonneg fun g =>
    Real.log_nonneg (Finset.one_le_inv_mul_sum_exp (by positivity) (by simp) fun σ _ =>
      by positivity))) ((hFi.const_mul (N : ℝ)⁻¹).add (integrable_const (2 * (ε / 3))))
    (.of_forall hstep)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hFi.const_mul _) (integrable_const _), integral_const_mul]
  simp only [perceptronFreeEnergy_eq_log_sum_exp, integral_const, probReal_univ, one_smul]
  linarith [mul_le_mul_of_nonneg_left hF hN0, mul_add (N : ℝ)⁻¹ (∫ x, Real.log (∑ σ : Fin N → ℤˣ,
    Real.exp (-Real.log (2 ^ N) + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) ∂Measure.pi ρ)
      (S.card * K)]

/-- **The Hopfield model with independent bounded entries and Gaussian patterns with finitely many
retained patterns.** Let `b ≥ 0` and `M N / N → α > 0`, and let the entries of the patterns be
independent with mean `0`, variance `1` and values in `[-R, R]`. For every `ε > 0` there is a `k`
such that for all large `N` the mean free energy per spin differs by at most `ε` from the maximum,
over the sets `S` of at most `k` patterns, of the mean free energies per spin of the models with
`M N` Gaussian patterns and the patterns `x a`, `a ∈ S`. -/
theorem exists_eventually_abs_integral_perceptronFreeEnergy_half_mul_sq_sub_sup'_le (hb : 0 ≤ b)
    {R : ℝ} (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R) (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0)
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, |(N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) -
      (Finset.univ.filter fun S : Finset (Fin (M N)) => S.card ≤ k).sup' ⟨∅, by simp⟩ fun S =>
        ∫ x : Fin (M N) → Fin N → ℝ, (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
          Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
            ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))| ≤ ε := by
  have hm (N a : ℕ) (i : Fin N) := integrable_and_integral_norm_pow_le_of_ae_norm_le
    (f := fun y : ℝ => y) (ν := μ N a i) (by fun_prop) (hR N a i) 3
  simp only [Real.norm_eq_abs] at hm
  obtain ⟨k, hk⟩ := exists_eventually_integral_perceptronFreeEnergy_half_mul_sq_le_of_retained hb
    hα hM R hε
  refine ⟨k, ?_⟩
  filter_upwards [hk, eventually_forall_integral_integral_log_sum_exp_retained_le hb
    (hm · · · |>.1) (hm · · · |>.2) h1 h2 hα hM k hε] with N hu hl
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 (Finset.sup'_le _ _
    fun S hS => hl S (Finset.mem_filter.1 hS).2)⟩
  exact hu (fun a i => μ N a i) (fun a i => h1 N a i) (fun a i => h2 N a i) (fun a i => hR N a i) _
    fun S hS => Finset.le_sup' (fun S : Finset (Fin (M N)) => ∫ x : Fin (M N) → Fin N → ℝ,
      (N : ℝ)⁻¹ * ∫ g, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ a ∈ S, b / 2 * patternField[N, σ, x a] ^ 2 +
          ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) ∂patternLaw[M N, N]
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) (Finset.mem_filter.2 ⟨by simp, hS⟩)

end SpinGlasses
