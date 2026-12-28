/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
public import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-!
# The logarithm of a Gaussian partition function over a finite measure space

Let `g` be a Gaussian process indexed by a finite measure space `(S, G)`, with `𝔼 g(s)² ≤ v`, and
let `X = log ∫ exp (g s) dG(s)`. Sums over finitely many sample points approximate `X` almost surely
(strong law of large numbers), so estimates for finite Gaussian families pass to `X`. A countable
set with summable weights is the special case of an atomic measure. The process need not be
centered.

## Main declarations

* `ProbabilityTheory.IsGaussianProcess.ae_integrable_exp_and_integrable_integral_exp`: the integral
  is almost surely finite, and integrable in `ω`.
* `ProbabilityTheory.IsGaussianProcess.exists_seq_ae_tendsto_log_sum_exp`: the finite approximation.
* `ProbabilityTheory.IsGaussianProcess.memLp_and_variance_log_integral_exp_le` and
  `ProbabilityTheory.IsGaussianProcess.memLp_and_variance_log_tsum_mul_exp_le`: `Var X ≤ v`, for a
  finite measure and for a series over a countable set.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2, Theorem 1.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

section FiniteMeasure

variable {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : Measure S} [IsFiniteMeasure G] {g : S → Ω → ℝ} {v : ℝ}

/-- **The partition function of a Gaussian process is finite** ([Panchenko, 2013, Eq. (1.40)]): for
a jointly measurable Gaussian process with `𝔼 g(s)² ≤ v` and a finite measure `G`, the function
`s ↦ exp (g s)` is almost surely `G`-integrable, and its integral is an integrable random
variable. -/
theorem IsGaussianProcess.ae_integrable_exp_and_integrable_integral_exp
    (hg : IsGaussianProcess g P) (hgm : Measurable (uncurry g))
    (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) :
    (∀ᵐ ω ∂P, Integrable (fun s => Real.exp (g s ω)) G) ∧
      Integrable (fun ω => ∫ s, Real.exp (g s ω) ∂G) P := by
  have hP := hg.isProbabilityMeasure
  have hm : Measurable (uncurry fun s ω => Real.exp (g s ω)) := hgm.exp
  have hint : Integrable (uncurry fun s ω => Real.exp (g s ω)) (G.prod P) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => by
      simpa using (hg.hasGaussianLaw_eval s).integrable_exp_mul_gaussianReal 1, ?_⟩
    refine Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Real.exp (√v + v / 2)) (ae_of_all _ fun s => ?_)
    simp only [uncurry_apply_pair, Real.norm_eq_abs, Real.abs_exp]
    rw [abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact (hg.hasGaussianLaw_eval s).integral_exp_le (hv s)
  exact ⟨hint.prod_left_ae, hint.integral_prod_right⟩

/-- **Finite approximation of `log ∫ exp g dG`:** there are points `c i` and constants `h n` with
`log ∑_{i ≤ n} exp (g (c i) + h n) → log ∫ exp (g s) dG(s)` almost surely. -/
theorem IsGaussianProcess.exists_seq_ae_tendsto_log_sum_exp [NeZero G]
    (hg : IsGaussianProcess g P) (hgm : Measurable (uncurry g))
    (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) :
    ∃ (c : ℕ → S) (h : ℕ → ℝ), ∀ᵐ ω ∂P,
      Tendsto (fun n => Real.log (∑ i : Fin (n + 1), Real.exp (g (c i) ω + h n))) atTop
        (𝓝 (Real.log (∫ s, Real.exp (g s ω) ∂G))) := by
  have hP := hg.isProbabilityMeasure
  have hi := (hg.ae_integrable_exp_and_integrable_integral_exp (G := G) hgm hv).1
  obtain ⟨c, hc⟩ := exists_seq_ae_tendsto_smul_sum P G (Ψ := fun ω s => Real.exp (g s ω))
    ((hgm.comp measurable_swap).exp) hi
  refine ⟨c, fun n => Real.log (G.real Set.univ / (n + 1 : ℕ)), ?_⟩
  filter_upwards [hi, hc] with ω hω hlim
  simp only [smul_eq_mul] at hlim
  have hM : 0 < G.real Set.univ := measureReal_univ_pos
  refine (((tendsto_add_atTop_iff_nat 1).2 hlim).log (integral_exp_pos hω).ne').congr fun n => ?_
  have hp : 0 < G.real Set.univ / (n + 1 : ℕ) := by positivity
  simp_rw [Real.exp_add, Real.exp_log hp, ← Finset.sum_mul]
  rw [mul_comm, Fin.sum_univ_eq_sum_range fun i => Real.exp (g (c i) ω)]

/-- **Variance of the logarithm of a Gaussian partition function** ([Panchenko, 2013, Theorem 1.2],
for an arbitrary finite measure space `(S, G)` instead of a countable set): for a jointly measurable
Gaussian process with `𝔼 g(s)² ≤ v` and a finite nonzero measure `G`, the variable
`X = log ∫ exp (g s) dG(s)` is square-integrable and `𝔼 (X - 𝔼 X)² ≤ v`.  The book has the constant
`8 v`.  The finite case is `variance_log_sum_exp_le_of_hasGaussianLaw`, and the variance is lower
semicontinuous under almost sure convergence. -/
theorem IsGaussianProcess.memLp_and_variance_log_integral_exp_le [NeZero G]
    (hg : IsGaussianProcess g P) (hgm : Measurable (uncurry g))
    (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) :
    MemLp (fun ω => Real.log (∫ s, Real.exp (g s ω) ∂G)) 2 P ∧
      Var[fun ω => Real.log (∫ s, Real.exp (g s ω) ∂G); P] ≤ v := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨c, h, hlim⟩ := hg.exists_seq_ae_tendsto_log_sum_exp (G := G) hgm hv
  have hn : ∀ n, HasGaussianLaw (fun ω (i : Fin (n + 1)) => g (c i) ω) P := fun n =>
    (hg.comp_right fun i : Fin (n + 1) => c i).hasGaussianLaw_pi
  have hL : ∀ n, MemLp (fun ω => Real.log (∑ i : Fin (n + 1), Real.exp (g (c i) ω + h n))) 2 P :=
    fun n => (hn n).memLp_log_sum_exp fun _ => h n
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv (c 0))
  have hle : evariance (fun ω => Real.log (∫ s, Real.exp (g s ω) ∂G)) P ≤ ENNReal.ofReal v := by
    refine (evariance_le_liminf_of_ae_tendsto (fun n => (hL n).aemeasurable) hlim).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    rw [← (hL n).ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal
      (variance_log_sum_exp_le_of_hasGaussianLaw (hn n) (fun i => hv (c i)) _)
  exact ⟨(evariance_lt_top_iff_memLp (aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hL n).aemeasurable) hlim).aestronglyMeasurable).1
      (hle.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal hv0 hle⟩

end FiniteMeasure

section Countable

variable {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g : α → Ω → ℝ} {v : ℝ}

/-- The partition function of a Gaussian process on a countable set, as an integral: the process has
a jointly measurable modification `f`, and `∑' a, G a exp (g a) = ∫ exp (f a) dγ(a)` almost surely
for the finite measure `γ` with weights `G`. -/
theorem IsGaussianProcess.exists_measurable_ae_integral_exp_eq_tsum [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hg : IsGaussianProcess g P)
    (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) {G : α → ℝ} (hG : ∀ a, 0 ≤ G a) (hGs : Summable G)
    (hG0 : ∃ a, 0 < G a) :
    ∃ (γ : Measure α) (f : α → Ω → ℝ), IsFiniteMeasure γ ∧ NeZero γ ∧ IsGaussianProcess f P ∧
      Measurable (uncurry f) ∧ (∀ a, ∫ ω, f a ω ^ 2 ∂P ≤ v) ∧
      ∀ᵐ ω ∂P, ∫ a, Real.exp (f a ω) ∂γ = ∑' a, G a * Real.exp (g a ω) := by
  set γ : Measure α := Measure.count.withDensity fun a => ENNReal.ofReal (G a) with hγ
  have hfin : IsFiniteMeasure γ := isFiniteMeasure_withDensity (by
    rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hG hGs]
    exact ENNReal.ofReal_ne_top)
  have hne : NeZero γ := ⟨fun h => by
    obtain ⟨a, ha⟩ := hG0
    have h1 : γ {a} = 0 := by simp [h]
    rw [hγ, withDensity_apply _ (measurableSet_singleton a)] at h1
    simp [Measure.restrict_singleton, ha.not_ge] at h1⟩
  have hae : ∀ a, g a =ᵐ[P] (hg.aemeasurable a).mk := fun a => (hg.aemeasurable a).ae_eq_mk
  have hf := hg.congr hae
  have hfm : Measurable (uncurry fun a => (hg.aemeasurable a).mk) :=
    measurable_from_prod_countable_right fun a => (hg.aemeasurable a).measurable_mk
  have hfv : ∀ a, ∫ ω, (hg.aemeasurable a).mk (g a) ω ^ 2 ∂P ≤ v := fun a => by
    rw [← integral_congr_ae ((hae a).mono fun ω hω => congrArg (· ^ 2) hω)]
    exact hv a
  refine ⟨γ, _, hfin, hne, hf, hfm, hfv, ?_⟩
  filter_upwards [(hf.ae_integrable_exp_and_integrable_integral_exp (G := γ) hfm hfv).1,
    ae_all_iff.2 hae] with ω hω hgω
  rw [integral_count_withDensity_ofReal hG hω]
  simp only [smul_eq_mul, hgω]

/-- **Variance of `log ∑ₐ G(a) exp (g a)` on a countable set** ([Panchenko, 2013, Theorem 1.2]): let
`G ≥ 0` be summable and not zero, and let `g` be a Gaussian process on a countable set with
`𝔼 g(a)² ≤ v`.  Then `X = log ∑ₐ G(a) exp (g a)` is square-integrable and `𝔼 (X - 𝔼 X)² ≤ v`.  The
book has the constant `8 v`. -/
theorem IsGaussianProcess.memLp_and_variance_log_tsum_mul_exp_le [Countable α]
    (hg : IsGaussianProcess g P) (hv : ∀ a, ∫ ω, g a ω ^ 2 ∂P ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) (hG0 : ∃ a, 0 < G a) :
    MemLp (fun ω => Real.log (∑' a, G a * Real.exp (g a ω))) 2 P ∧
      Var[fun ω => Real.log (∑' a, G a * Real.exp (g a ω)); P] ≤ v := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨γ, f, _, _, hf, hfm, hfv, hfg⟩ :=
    hg.exists_measurable_ae_integral_exp_eq_tsum hv hG hGs hG0
  have hlog := hfg.mono fun ω hω => congrArg Real.log hω
  obtain ⟨h1, h2⟩ := hf.memLp_and_variance_log_integral_exp_le (G := γ) hfm hfv
  exact ⟨(memLp_congr_ae hlog).1 h1, (variance_congr hlog).symm.trans_le h2⟩

end Countable

end ProbabilityTheory
