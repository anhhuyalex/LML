/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SmoothEnergyUniversality
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPoincareRademacher
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
public import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# The free energy of the Ising perceptron for general patterns

The limit of the free energy of the Ising perceptron is the same for all laws of the patterns with
independent entries of mean `0`, variance `1` and a finite third moment. The activation function is
bounded and measurable, and it is continuous at almost every point for the Gaussian law. The paper
states this for uniform random signs. The last condition is needed there, because the field of a
pattern with signs takes countably many values.

For a smooth activation function this is the Lindeberg replacement method. The same theorem for one
pattern and one configuration is the central limit theorem for the field, uniformly in the
configuration. The general case follows, since the mean free energy of a bounded activation function
is continuous in `L¹` of the law of the field.

## Main results

* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_sub_gaussian`: the comparison with Gaussian
  patterns, whenever `M N / N` is bounded.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_moments`,
  `SpinGlasses.tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments`,
  `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub_of_moments`: the limit of the mean, and
  the convergence in mean square and in probability.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_rademacher`: patterns with random signs.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ContDiff

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {α K : ℝ} {M : ℕ → ℕ}

/-- **The free energy of the perceptron does not depend on the law of the patterns,** for a smooth
activation function. For entries with mean `0`, variance `1` and a finite third moment, the mean
free energy differs from the one for Gaussian entries by at most `C M / √N`. -/
theorem exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ (S : Type) [Fintype S] [Nonempty S] (N M : ℕ) (h : S → ℝ)
      (σ : S → Fin N → ℤˣ),
      |(∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, f patternField[N, σ s, x a]))
          ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => μ)) -
        ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, f patternField[N, σ s, x a])) ∂patternLaw[M, N]| ≤
        C * M * (√N)⁻¹ := by
  obtain ⟨D, hD⟩ := hfc.exists_forall_hasDerivAt_abs_le hf
  have hG3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (by norm_num)
  have hG1 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hG2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at h
    simpa [hG1] using h.symm
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).2.1
  have hm (ν : Measure ℝ) : 0 ≤ ∫ x, |x| ^ 3 ∂ν := integral_nonneg fun x => by positivity
  refine ⟨(D + 6 * (D * D) + 6 * D ^ 3) / 6 * ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂gaussianReal 0 1),
    mul_nonneg (by positivity) (add_nonneg (hm _) (hm _)), fun S _ _ N M h σ => ?_⟩
  refine (abs_integral_log_sum_exp_comp_linear_sub_le h3 hG3 (h1.trans hG1.symm)
    (h2.trans hG2.symm) (fun t => (hD t).1.1) (fun t => (hD t).1.2.1) (fun t => (hD t).1.2.2)
    (fun t => (hD t).2.1) (fun t => (hD t).2.2.1) (fun t => (hD t).2.2.2) h
    (w := fun s i => (√(N : ℝ))⁻¹ * ((σ s i : ℤ) : ℝ)) (δ := (√(N : ℝ))⁻¹)
    fun s i => ?_).trans_eq ?_
  · rw [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg (by positivity)]
  · rw [Fintype.card_fin, Fintype.card_fin]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    have hN' : (√(N : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)).ne'
    have e : (N : ℝ) * (√(N : ℝ))⁻¹ ^ 3 = (√(N : ℝ))⁻¹ := by
      nth_rewrite 1 [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
      field_simp
    linear_combination ((M : ℝ) * ((D + 6 * (D * D) + 6 * D ^ 3) / 6 *
      ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂gaussianReal 0 1))) * e

/-- **The central limit theorem for the fields, uniformly in the configuration.** Let the entries of
a pattern be independent with mean `0`, variance `1` and a finite third moment. For a bounded
measurable function that is continuous at almost every point for the Gaussian law, the mean of the
function of the field is close to the Gaussian mean, uniformly over all configurations. -/
theorem eventually_forall_abs_integral_comp_patternField_sub_le
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ σ : Fin N → ℤˣ,
      |∫ x, f patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => μ) -
        ∫ y, f y ∂gaussianReal 0 1| ≤ ε := by
  -- the worst configuration for every `N`
  choose τ hτ using fun N : ℕ => Finite.exists_max fun σ : Fin N → ℤˣ =>
    |∫ x, f patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => μ) - ∫ y, f y ∂gaussianReal 0 1|
  let Λ : ℕ → ProbabilityMeasure ℝ := fun N =>
    ProbabilityMeasure.map ⟨Measure.pi fun _ : Fin N => μ, inferInstance⟩ fun x =>
      patternField[N, τ N, x]
  have hΛ (N : ℕ) {g : ℝ → ℝ} (hg : Measurable g) : ∫ y, g y ∂(Λ N : Measure ℝ) =
      ∫ x, g patternField[N, τ N, x] ∂(Measure.pi fun _ : Fin N => μ) := by
    simp only [Λ]
    exact integral_map (by fun_prop) hg.aestronglyMeasurable
  have hlim : Tendsto Λ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport
      fun g hg hgc => ?_
    obtain ⟨C, -, hC⟩ := exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le h3 h1 h2
      (hg.of_le (by norm_cast)) hgc
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_ne_atTop 0).mono fun N hN => ?_)
      (by simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
    have h := hC Unit N 1 (fun _ => 0) fun _ => τ N
    simp only [Fin.sum_univ_one, Nat.cast_one, mul_one] at h
    simp only [Finset.univ_unique, Finset.sum_singleton, zero_add, Real.log_exp] at h
    have e (ν : Measure ℝ) [IsProbabilityMeasure ν] :
        ∫ x : Fin 1 → Fin N → ℝ, g patternField[N, τ N, x 0]
          ∂(Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin N => ν) =
        ∫ x, g patternField[N, τ N, x] ∂(Measure.pi fun _ : Fin N => ν) :=
      integral_comp_eval (μ := fun _ : Fin 1 => Measure.pi fun _ : Fin N => ν) (i := 0)
        (f := fun x => g patternField[N, τ N, x])
        (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
    rw [e, e, integral_comp_patternField hN hg.continuous.aestronglyMeasurable] at h
    rw [Real.dist_eq, hΛ N hg.continuous.measurable]
    exact h
  have h := ProbabilityMeasure.tendsto_integral_of_ae_continuousAt hlim
    (fun _ => hf.aestronglyMeasurable) hc hK
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with N hN σ
  rw [Real.dist_eq, hΛ N hf] at hN
  exact (hτ N σ).trans hN.le

/-- **Universality of the free energy of the Ising perceptron** (OpenAI, Theorem 8.5, for general
laws). Let the entries of the patterns be independent with mean `0`, variance `1` and a finite
third moment. Let `f` be bounded, measurable and continuous at almost every point for the Gaussian
law, and let `M N / N` be bounded. Then the mean free energy per spin differs from the one for
Gaussian patterns by `o(1)`. -/
theorem tendsto_integral_perceptronFreeEnergy_sub_gaussian
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) {r : ℝ}
    (hr : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ r) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) -
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hr0 : 0 ≤ r := by
    obtain ⟨N, hN⟩ := hr.exists
    exact le_trans (by positivity) hN
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / (4 * (Real.exp (2 * K) * (r + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  -- a smooth function that is close to `f` for the Gaussian law
  obtain ⟨g, hg, hgc, hgb, hglim⟩ := (((locallyIntegrable_const K).mono hf.aestronglyMeasurable
    (ae_of_all _ fun x => (hK x).trans (le_abs_self K))) :
      LocallyIntegrable f volume).exists_seq_contDiff_tendsto_ae
  have hgK (n : ℕ) (x : ℝ) : |g n x| ≤ K := hgb n x K fun y _ => hK y
  have hgm (n : ℕ) : Measurable (g n) := (hg n).continuous.measurable
  have hFm (n : ℕ) : Measurable fun x => |f x - g n x| :=
    continuous_abs.measurable.comp (hf.sub (hgm n))
  have hFK (n : ℕ) (x : ℝ) : |(|f x - g n x|)| ≤ K + K := by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hK x) (hgK n x))
  obtain ⟨n, hn⟩ : ∃ n, ∫ y, |f y - g n y| ∂gaussianReal 0 1 < δ := by
    have h := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
      (F := fun n y => |f y - g n y|) (f := fun _ => 0) (fun _ => K + K)
      (fun n => (hFm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hFK n))
      (Eventually.mono ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hglim)
        fun y hy => by simpa using (hy.const_sub (f y)).abs)
    rw [integral_zero] at h
    exact (h.eventually (gt_mem_nhds hδ0)).exists
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_integral_log_sum_exp_field_sub_gaussian_le h3 h1 h2
    ((hg n).of_le (by norm_cast)) (hgc n)
  have hsmall : Tendsto (fun N : ℕ => r * C * (√(N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (r * C)
  -- replacing `f` by the smooth function, for any law of the entries
  have hrep (ν : Measure ℝ) [IsProbabilityMeasure ν] (N m : ℕ) {η : ℝ}
      (hη : ∀ σ : Fin N → ℤˣ, ∫ x, |f patternField[N, σ, x] - g n patternField[N, σ, x]|
        ∂(Measure.pi fun _ : Fin N => ν) ≤ η) :
      |(∫ x, perceptronFreeEnergy f x
          ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin N => ν)) -
        ∫ x, perceptronFreeEnergy (g n) x
          ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin N => ν)| ≤
        Real.exp (2 * K) * (m * η) := by
    have h := abs_integral_log_sum_exp_sub_le_of_integral_abs_sub_le
      (μ := fun _ : Fin m => Measure.pi fun _ : Fin N => ν)
      (g := fun _ (σ : Fin N → ℤˣ) x => f patternField[N, σ, x])
      (g' := fun _ σ x => g n patternField[N, σ, x]) (fun _ σ => hf.comp (by fun_prop))
      (fun _ σ => (hgm n).comp (by fun_prop)) (fun _ _ _ => hK _) (fun _ _ _ => hgK n _)
      (fun _ => hη) fun _ => -Real.log (2 ^ N)
    simpa only [← perceptronFreeEnergy_eq_log_sum_exp, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  filter_upwards [hr, eventually_ne_atTop 0, hsmall.eventually (gt_mem_nhds (by positivity :
    0 < ε / 4)), eventually_forall_abs_integral_comp_patternField_sub_le h3 h1 h2
      (hFm n) (hFK n)
      (hc.mono fun x hx => (hx.sub (hg n).continuous.continuousAt).abs) hδ0] with N hrN hN hsN hcN
  have hN0 : (0 : ℝ) < N := by positivity
  have e1 := hrep μ N (M N) (η := 2 * δ) fun σ => by
    have := (abs_le.1 (hcN σ)).2
    linarith
  have e2 := hrep (gaussianReal 0 1) N (M N) (η := δ) fun σ =>
    (integral_comp_patternField hN (hFm n).aestronglyMeasurable σ).trans_le hn.le
  have e3 := hC (Fin N → ℤˣ) N (M N) (fun _ => -Real.log (2 ^ N)) id
  simp only [id, ← perceptronFreeEnergy_eq_log_sum_exp] at e3
  rw [Real.dist_eq, sub_zero, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  set I₁ := ∫ x, perceptronFreeEnergy f x
    ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)
  set I₂ := ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]
  have e4 : |I₁ - I₂| ≤ M N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by
    rw [abs_le] at *
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have e5 : 3 * Real.exp (2 * K) * δ * (r + 1) = 3 * ε / 4 := by
    rw [hδ]; field_simp
  calc (N : ℝ)⁻¹ * |I₁ - I₂|
      ≤ (N : ℝ)⁻¹ * (M N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹)) := by gcongr
    _ = M N / N * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by ring
    _ ≤ r * (3 * Real.exp (2 * K) * δ + C * (√(N : ℝ))⁻¹) := by gcongr
    _ < ε := by
      have : 0 < 3 * Real.exp (2 * K) * δ := by positivity
      linarith

/-- **The Parisi formula for the Ising perceptron with general patterns** (OpenAI, Theorem 8.5, for
general laws). The entries of the patterns are independent with mean `0`, variance `1` and a
finite third moment, and `f` is bounded, measurable and continuous at almost every point for the
Gaussian law. The limit is the one for Gaussian patterns. -/
theorem tendsto_integral_perceptronFreeEnergy_of_moments
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  have hfO : f =O[⊤] fun x => 1 + |x| := isBigO_top.2 ⟨K, fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact (hK x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hK x))
      (le_add_of_nonneg_right (abs_nonneg x)))⟩
  simpa using (tendsto_integral_perceptronFreeEnergy_sub_gaussian h3 h1 h2 hf hK hc
    (hM.eventually_le_const (lt_add_one α))).add
      (tendsto_integral_perceptronFreeEnergy hf hfO hα hM)

/-- The free energy of a bounded activation function is square integrable, with a variance of at
most `K² M`, for independent patterns of any law. -/
theorem memLp_two_and_variance_perceptronFreeEnergy_le {N : ℕ} (ν : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ν] (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (m : ℕ) :
    MemLp (fun x => perceptronFreeEnergy f x) 2 (Measure.pi fun _ : Fin m => ν) ∧
      Var[fun x => perceptronFreeEnergy f x; Measure.pi fun _ : Fin m => ν] ≤ K ^ 2 * m := by
  have hg (a : Fin m) (σ : Fin N → ℤˣ) : Measurable fun x => f patternField[N, σ, x] :=
    hf.comp (by fun_prop)
  have hm (σ : Fin N → ℤˣ) (a : Fin m) : MemLp (fun x : Fin m → Fin N → ℝ =>
      f patternField[N, σ, x a]) 2 (Measure.pi fun _ : Fin m => ν) :=
    .of_bound ((hg a σ).comp (measurable_pi_apply a)).aestronglyMeasurable K
      (ae_of_all _ fun x => hK _)
  have h1 := memLp_two_log_sum_exp (μ := Measure.pi fun _ : Fin m => ν) fun σ : Fin N → ℤˣ =>
    (memLp_const (-Real.log (2 ^ N))).add (memLp_finsetSum Finset.univ fun a _ => hm σ a)
  have h2 := variance_log_sum_exp_add_sum_le_of_abs_le (μ := fun _ : Fin m => ν)
    (g := fun _ (σ : Fin N → ℤˣ) x => f patternField[N, σ, x]) hg (fun _ _ _ => hK _)
    fun _ => -Real.log (2 ^ N)
  rw [Fintype.card_fin] at h2
  have e := funext (perceptronFreeEnergy_eq_log_sum_exp (N := N) (M := m) f)
  exact ⟨by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- The free energy per spin converges in mean square for general patterns. -/
theorem tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α) ^ 2 ∂(Measure.pi fun _ : Fin (M N) =>
        Measure.pi fun _ : Fin N => μ)) atTop (𝓝 0) := by
  have hV (N : ℕ) := memLp_two_and_variance_perceptronFreeEnergy_le
    (Measure.pi fun _ : Fin N => μ) hf hK (M N)
  refine tendsto_integral_sq_sub_of_tendsto_variance
    (.of_forall fun N => (hV N).1.const_mul (N : ℝ)⁻¹)
    (by simpa only [integral_const_mul] using
      tendsto_integral_perceptronFreeEnergy_of_moments h3 h1 h2 hf hK hc hα hM)
    (squeeze_zero (fun N => variance_nonneg _ _) (fun N => ?_)
      (by simpa using (hM.mul tendsto_inv_atTop_nhds_zero_nat).const_mul (K ^ 2)))
  rw [variance_const_mul]
  exact (mul_le_mul_of_nonneg_left (hV N).2 (sq_nonneg _)).trans_eq (by ring)

/-- The free energy per spin converges in probability for general patterns. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub_of_moments
    (h3 : Integrable (fun x => |x| ^ 3) μ) (h1 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => μ).real
      {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_sq (.of_forall fun N =>
    ((memLp_two_and_variance_perceptronFreeEnergy_le (Measure.pi fun _ : Fin N => μ) hf hK
      (M N)).1.const_mul (N : ℝ)⁻¹).sub (memLp_const _))
    (tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments h3 h1 h2 hf hK hc hα hM) hε

/-- **Patterns with random signs** (OpenAI, Theorem 8.5): the free energy per spin has the same
limit as for Gaussian patterns. -/
theorem tendsto_integral_perceptronFreeEnergy_rademacher
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x)
    (hα : 0 ≤ α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
        ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
          rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ))) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  have : IsProbabilityMeasure (rademacher.map fun u : ℤˣ => ((u : ℤ) : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine tendsto_integral_perceptronFreeEnergy_of_moments ?_
    ((integral_map_rademacher fun x => x).trans (by norm_num))
    ((integral_map_rademacher fun x => x ^ 2).trans (by norm_num)) hf hK hc hα hM
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 .of_finite

end SpinGlasses
