/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Concentration.SubgaussianTail
public import TauCeti.Probability.Moments.SubGaussian.Basic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates

/-! # Lemmas about sub-Gaussian random variables

## Main statements

* `Kernel.HasSubgaussianMGF.mono`, `HasCondSubgaussianMGF.mono`, `HasSubgaussianMGF.mono`: a
  sub-Gaussian moment-generating function with parameter `c` is sub-Gaussian with any larger
  parameter.
* `ProbabilityTheory.hasSubgaussianMGF_eval_pi_gaussianReal`: the coordinates of a product of
  centered Gaussians are sub-Gaussian.
* `HasSubgaussianMGF.measureReal_exists_ge_le`: union bound for a finite maximum.
* `HasSubgaussianMGF.measure_le_le`, `HasSubgaussianMGF.measure_sum_le_le_of_iIndepFun`: lower
  tail bounds (**Hoeffding's inequality** for the lower tail).
* `HasSubgaussianMGF.measure_sum_le_sum_le`: bound on the probability that a sum of independent
  sub-Gaussian variables is smaller than another one, when its mean is larger.
* `HasSubgaussianMGF.integrable_and_integral_abs_comp_pow_le`: moments of `g ∘ X` for a
  sub-Gaussian `X` and `|g x| ≤ C exp (c |x|)`.
* `hasSubgaussianMGF_id_gaussianReal`, `measureReal_Ici_gaussianReal_le`,
  `measureReal_Iic_gaussianReal_le`: a centered real Gaussian of variance `v` is sub-Gaussian with
  parameter `v`, so `ℙ (X ≥ t) ≤ exp (-t² / (2 v))` for `t ≥ 0`, and the same bound holds for
  `ℙ (X ≤ t)` when `t ≤ 0`.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

namespace Kernel.HasSubgaussianMGF

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
  {κ : Kernel Ω' Ω} {X : Ω → ℝ} {c c' : ℝ≥0}

/-- A random variable with a sub-Gaussian moment-generating function with parameter `c` also has
a sub-Gaussian moment-generating function with any larger parameter. -/
lemma mono (h : Kernel.HasSubgaussianMGF X c κ ν) (hcc' : c ≤ c') :
    Kernel.HasSubgaussianMGF X c' κ ν where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le := by
    filter_upwards [h.mgf_le] with ω' h t
    refine (h t).trans ?_
    gcongr

end Kernel.HasSubgaussianMGF

namespace HasCondSubgaussianMGF

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {hm : m ≤ mΩ} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}

/-- A random variable with a conditionally sub-Gaussian moment-generating function with parameter
`c` also has a conditionally sub-Gaussian moment-generating function with any larger parameter. -/
lemma mono (h : HasCondSubgaussianMGF m hm X c μ) {c' : ℝ≥0} (hcc' : c ≤ c') :
    HasCondSubgaussianMGF m hm X c' μ :=
  Kernel.HasSubgaussianMGF.mono h hcc'

lemma ae_trim_condExp_exp_sub_le_one (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) :
    ∀ᵐ ω' ∂(μ.trim hm), (μ[fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)|m]) ω' ≤ 1 := by
  have h_le : ∀ᵐ ω' ∂(μ.trim hm), μ[fun ω ↦ exp (t * X ω)|m] ω' ≤ exp (c * t ^ 2 / 2) :=
    h.ae_trim_condExp_le t
  have h_eq : μ[fun ω ↦ exp (t * X ω) / exp (c * t ^ 2 / 2)|m] =ᵐ[μ.trim hm]
      fun ω ↦ μ[fun ω ↦ exp (t * X ω)|m] ω / exp (c * t ^ 2 / 2) := by
    refine ae_eq_trim_of_measurable _ ?_ ?_ ?_
    · exact stronglyMeasurable_condExp.measurable
    · refine Measurable.div_const ?_ _
      exact stronglyMeasurable_condExp.measurable
    simp_rw [div_eq_inv_mul]
    refine condExp_mul_of_stronglyMeasurable_left ?_ ?_ ?_
    · fun_prop
    · refine Integrable.const_mul ?_ _
      exact h.integrable_exp_mul _
    · exact h.integrable_exp_mul _
  filter_upwards [h_le, h_eq] with ω hω_le hω_eq
  simp_rw [exp_sub, hω_eq]
  rwa [div_le_one (by positivity)]

lemma ae_condExp_exp_sub_le_one (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) :
    ∀ᵐ ω' ∂μ, (μ[fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)|m]) ω' ≤ 1 :=
  ae_of_ae_trim hm (h.ae_trim_condExp_exp_sub_le_one t)

lemma memLp_exp_mul_sub (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)) p μ := by
  have h_lp := h.memLp_exp_mul t p
  simp_rw [sub_eq_add_neg, exp_add]
  exact h_lp.mul_const _

lemma integrable_exp_mul_sub (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω - c * t ^ 2 / 2)) μ := by
  have h_int := h.integrable_exp_mul t
  simp_rw [exp_sub]
  exact h_int.div_const _

end HasCondSubgaussianMGF

namespace HasSubgaussianMGF

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {c cX cY : ℝ≥0}

/-- A weighted sum of independent sub-Gaussian variables is sub-Gaussian, with variance proxy
the sum of the individual proxies times the squared weights. -/
lemma sum_const_mul_of_iIndepFun {ι : Type*} {Y : ι → Ω → ℝ} (hY : iIndepFun Y μ)
    {s : Finset ι} (a : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i ∈ s, HasSubgaussianMGF (Y i) (v i) μ) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, a i * Y i ω)
      (∑ i ∈ s, (a i ^ 2).toNNReal * v i) μ := by
  refine sum_of_iIndepFun (hY.comp (fun i x => a i * x) fun i => measurable_id.const_mul (a i))
    (fun i hi => ?_)
  rw [Real.toNNReal_of_nonneg (sq_nonneg (a i))]
  exact (hv i hi).const_mul (a i)

/-- **Union bound for the maximum** of finitely many sub-Gaussian variables with a common
parameter; no independence is assumed. -/
lemma measureReal_exists_ge_le {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ}
    (h : ∀ i, HasSubgaussianMGF (Y i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i, ε ≤ Y i ω} ≤ Fintype.card ι * exp (-ε ^ 2 / (2 * c)) := by
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (h i).measure_ge_le hε).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Chernoff bound on the left tail of a sub-Gaussian random variable. -/
lemma measure_le_le (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | X ω ≤ -ε} ≤ exp (-ε ^ 2 / (2 * c)) := by
  simp_rw [le_neg (b := ε), ← Pi.neg_apply]
  exact h.neg.measure_ge_le hε


/-- **Hoeffding inequality** for sub-Gaussian random variables. -/
lemma measure_sum_le_le_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ -ε} ≤ exp (-ε ^ 2 / (2 * ∑ i ∈ s, c i)) := by
  simp_rw [le_neg (b := ε), ← Finset.sum_neg_distrib, ← Pi.neg_apply (f := X _),
    ← Pi.neg_apply (f := X)]
  refine measure_sum_ge_le_of_iIndepFun (X := -X) (μ := μ) ?_ ?_ hε
  · exact h_indep.comp _ (fun _ ↦ measurable_neg)
  · exact fun i hi ↦ (h_subG i hi).neg

/-- **Hoeffding inequality** for sub-Gaussian random variables. -/
lemma measure_sum_range_le_le_of_iIndepFun {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    {n : ℕ} (h_subG : ∀ i < n, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ -ε} ≤ exp (-ε ^ 2 / (2 * n * c)) := by
  simp_rw [le_neg (b := ε), ← Finset.sum_neg_distrib, ← Pi.neg_apply (f := X _),
    ← Pi.neg_apply (f := X)]
  refine measure_sum_range_ge_le_of_iIndepFun (X := -X) (μ := μ) ?_ ?_ hε
  · exact h_indep.comp _ (fun _ ↦ measurable_neg)
  · exact fun i hi ↦ (h_subG i hi).neg

section Sum

variable {ι ι' : Type*} {X : ι → Ω → ℝ} {cX : ι → ℝ≥0} {s : Finset ι}
  {Y : ι' → Ω → ℝ} {cY : ι' → ℝ≥0} {t : Finset ι'}

lemma measure_sum_le_sum_le
    (hX_indep : iIndepFun X μ) (hY_indep : iIndepFun Y μ)
    (hX_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) (cX i) μ)
    (hY_subG : ∀ j ∈ t, HasSubgaussianMGF (fun ω ↦ Y j ω - μ[Y j]) (cY j) μ)
    (h_indep_sum : IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (fun ω ↦ ∑ j ∈ t, Y j ω) μ)
    (h_le : ∑ j ∈ t, μ[Y j] ≤ ∑ i ∈ s, μ[X i]) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ ∑ j ∈ t, Y j ω}
      ≤ exp (- (∑ j ∈ t, μ[Y j] - ∑ i ∈ s, μ[X i]) ^ 2
        / (2 * (∑ i ∈ s, cX i + ∑ j ∈ t, cY j))) := by
  have := hX_indep.isProbabilityMeasure
  have hX_int i (his : i ∈ s) : Integrable (X i) μ := by
    have h_int := (hX_subG i his).integrable
    simp_rw [sub_eq_add_neg, integrable_add_const_iff] at h_int
    exact h_int
  have hY_int j (his : j ∈ t) : Integrable (Y j) μ := by
    have h_int := (hY_subG j his).integrable
    simp_rw [sub_eq_add_neg, integrable_add_const_iff] at h_int
    exact h_int
  refine (measureReal_le_le_exp
    (cX := ∑ i ∈ s, cX i) (cY := ∑ j ∈ t, cY j) ?_ ?_ h_indep_sum ?_).trans_eq ?_
  · suffices HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - μ[X i])) (∑ i ∈ s, cX i) μ by
      convert this
      rw [integral_finsetSum _ hX_int, Finset.sum_sub_distrib]
    refine sum_of_iIndepFun ?_ hX_subG
    exact hX_indep.comp (g := fun i x ↦ x - μ[X i]) (by fun_prop)
  · suffices HasSubgaussianMGF (fun ω ↦ ∑ j ∈ t, (Y j ω - μ[Y j])) (∑ j ∈ t, cY j) μ by
      convert this
      rw [integral_finsetSum _ hY_int, Finset.sum_sub_distrib]
    refine sum_of_iIndepFun ?_ hY_subG
    exact hY_indep.comp (g := fun i x ↦ x - μ[Y i]) (by fun_prop)
  · rwa [integral_finsetSum _ hX_int, integral_finsetSum _ hY_int]
  · congr
    · rw [integral_finsetSum _ hY_int]
    · rw [integral_finsetSum _ hX_int]

lemma measure_sum_le_sum_le'
    (hX_indep : iIndepFun X μ) (hY_indep : iIndepFun Y μ)
    (hX_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) (cX i) μ)
    (hY_subG : ∀ j ∈ t, HasSubgaussianMGF (fun ω ↦ Y j ω - μ[Y j]) (cY j) μ)
    (h_indep_sum : IndepFun (fun ω ↦ (X · ω)) (fun ω ↦ (Y · ω)) μ)
    (h_le : ∑ j ∈ t, μ[Y j] ≤ ∑ i ∈ s, μ[X i]) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ ∑ j ∈ t, Y j ω}
      ≤ Real.exp (- (∑ j ∈ t, μ[Y j] - ∑ i ∈ s, μ[X i]) ^ 2
        / (2 * (∑ i ∈ s, cX i + ∑ j ∈ t, cY j))) := by
  refine measure_sum_le_sum_le hX_indep hY_indep hX_subG hY_subG ?_ h_le
  exact h_indep_sum.comp (φ := fun p ↦ ∑ i ∈ s, p i) (ψ := fun p ↦ ∑ j ∈ t, p j)
    (by fun_prop) (by fun_prop)

end Sum

end HasSubgaussianMGF

/-- A weighted sum of independent centered variables in `[-1, 1]` is sub-Gaussian
with variance proxy the sum of the squared weights. -/
theorem hasSubgaussianMGF_sum_const_mul_of_mem_Icc_of_integral_eq_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hind : iIndepFun X μ) {s : Finset ι} (a : ι → ℝ)
    (hm : ∀ i ∈ s, AEMeasurable (X i) μ) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, a i * X i ω)
      (∑ i ∈ s, (a i ^ 2).toNNReal) μ := by
  have h := HasSubgaussianMGF.sum_const_mul_of_iIndepFun hind (s := s) a
    (v := fun _ => 1) fun i hi =>
      (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i hi) (hb i hi) (h0 i hi)).mono
        (by rw [← NNReal.coe_le_coe]; norm_num [nnnorm])
  simpa only [mul_one] using h

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Exponential moments of `|X|`.**  If `X` is sub-Gaussian with parameter `c`,
then `exp (t |X|)` is integrable and `𝔼 exp (t |X|) ≤ 2 exp (c t² / 2)`. -/
theorem HasSubgaussianMGF.integral_exp_abs_mul_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * |X ω|)) μ ∧
      ∫ ω, Real.exp (t * |X ω|) ∂μ ≤ 2 * Real.exp (c * t ^ 2 / 2) := by
  have hle : ∀ ω, Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) := fun ω => by
    rcases le_total 0 (X ω) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, show t * -X ω = (-t) * X ω by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hint : Integrable (fun ω => Real.exp (t * X ω) + Real.exp ((-t) * X ω)) μ :=
    (h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))
  have hI : Integrable (fun ω => Real.exp (t * |X ω|)) μ :=
    hint.mono' (Real.continuous_exp.comp_aestronglyMeasurable
      (h.aemeasurable.aestronglyMeasurable.norm.const_mul t))
      (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hle ω)
  refine ⟨hI, (integral_mono hI hint hle).trans ?_⟩
  rw [integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t))]
  have h1 := h.mgf_le t
  have h2 := h.mgf_le (-t)
  rw [mgf] at h1 h2
  rw [neg_sq] at h2
  linarith

/-- `cosh X` is integrable for a sub-Gaussian `X`. -/
theorem HasSubgaussianMGF.integrable_two_cosh {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    Integrable (fun ω => 2 * Real.cosh (X ω)) μ := by
  have := (h.integrable_exp_mul 1).add (h.integrable_exp_mul (-1))
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, one_mul, neg_mul, Real.cosh_eq]
  ring

/-- `𝔼 2 cosh X ≤ 2 exp (c / 2)` for a sub-Gaussian `X` with parameter `c`. -/
theorem HasSubgaussianMGF.integral_two_cosh_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    ∫ ω, 2 * Real.cosh (X ω) ∂μ ≤ 2 * Real.exp (c / 2) := by
  have h1 := h.mgf_le 1
  have h2 := h.mgf_le (-1)
  rw [mgf] at h1 h2
  have : ∫ ω, 2 * Real.cosh (X ω) ∂μ =
      (∫ ω, Real.exp (1 * X ω) ∂μ) + ∫ ω, Real.exp ((-1) * X ω) ∂μ := by
    rw [← integral_add (h.integrable_exp_mul 1) (h.integrable_exp_mul (-1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [one_mul, neg_mul, Real.cosh_eq]
    ring
  rw [this]
  norm_num at h1 h2 ⊢
  linarith

/-- `𝔼 exp X ≤ exp (c / 2)` for a sub-Gaussian `X` with parameter `c`. -/
theorem HasSubgaussianMGF.integral_exp_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) :
    ∫ ω, Real.exp (X ω) ∂μ ≤ Real.exp (c / 2) := by
  have := h.mgf_le 1
  rw [mgf] at this
  simpa using this

/-- **Moment bounds for sub-Gaussian variables.** For `X` sub-Gaussian with parameter `c`,
any exponent `k` and any real scale parameter `w`: `w^k 𝔼 |X|^k ≤ 2 k! exp (c w² / 2)` (for
`w < 0` it follows from the case `|w|`). -/
theorem HasSubgaussianMGF.integral_pow_abs_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (k : ℕ) (w : ℝ) :
    Integrable (fun ω => |X ω| ^ k) μ ∧
      w ^ k * ∫ ω, |X ω| ^ k ∂μ ≤ 2 * Nat.factorial k * Real.exp (c * w ^ 2 / 2) := by
  suffices key : ∀ w : ℝ, 0 ≤ w → Integrable (fun ω => |X ω| ^ k) μ ∧
      w ^ k * ∫ ω, |X ω| ^ k ∂μ ≤ 2 * Nat.factorial k * Real.exp (c * w ^ 2 / 2) by
    obtain ⟨hI, hle⟩ := key |w| (abs_nonneg w)
    rw [sq_abs] at hle
    refine ⟨hI, le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hle⟩
    · exact (le_abs_self _).trans (abs_pow w k).le
    · exact integral_nonneg fun ω => pow_nonneg (abs_nonneg _) k
  intro w hw
  have hmeas : AEStronglyMeasurable (fun ω => |X ω| ^ k) μ :=
    (continuous_pow k).comp_aestronglyMeasurable h.aemeasurable.aestronglyMeasurable.norm
  have hpt : ∀ u : ℝ, 0 ≤ u → ∀ ω, u ^ k * |X ω| ^ k ≤
      (Nat.factorial k : ℝ) * Real.exp (u * |X ω|) := fun u hu ω => by
    rw [← mul_pow]
    exact Real.pow_le_factorial_mul_exp (mul_nonneg hu (abs_nonneg _)) k
  have hint : ∀ u : ℝ, 0 ≤ u → Integrable (fun ω => u ^ k * |X ω| ^ k) μ := fun u hu =>
    Integrable.mono' ((h.integral_exp_abs_mul_le u).1.const_mul (Nat.factorial k : ℝ))
      (hmeas.const_mul _) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu k)
          (pow_nonneg (abs_nonneg _) k))]
        exact hpt u hu ω)
  have hI : Integrable (fun ω => |X ω| ^ k) μ := by
    simpa using hint 1 zero_le_one
  refine ⟨hI, ?_⟩
  rcases hw.eq_or_lt with rfl | -
  · rcases eq_or_ne k 0 with rfl | hk
    · -- the total mass of `μ` is at most one
      have h0 := h.mgf_le 0
      simp only [mgf, zero_mul, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div] at h0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero]
      linarith
    · rw [zero_pow hk, zero_mul]
      positivity
  rw [← integral_const_mul]
  refine (integral_mono (hint w hw)
    ((h.integral_exp_abs_mul_le w).1.const_mul (Nat.factorial k : ℝ)) (hpt w hw)).trans ?_
  rw [integral_const_mul]
  nlinarith [(h.integral_exp_abs_mul_le w).2, Nat.cast_nonneg (α := ℝ) (Nat.factorial k)]

/-- **Moments of an exponentially bounded function of a sub-Gaussian variable.**  If `X` is
sub-Gaussian with parameter `w` and `|g x| ≤ C exp (c |x|)` with `C ≥ 0`, then `|g ∘ X|^m` is
integrable with `𝔼 |g X|^m ≤ C^m · 2 exp (w (m c)² / 2)`. -/
theorem HasSubgaussianMGF.integrable_and_integral_abs_comp_pow_le {X : Ω → ℝ} {w : ℝ≥0}
    (hX : HasSubgaussianMGF X w μ) {g : ℝ → ℝ} (hg : Measurable g) {C c : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |g x| ≤ C * exp (c * |x|)) (m : ℕ) :
    Integrable (fun ω => |g (X ω)| ^ m) μ ∧
      ∫ ω, |g (X ω)| ^ m ∂μ ≤ C ^ m * (2 * exp (w * (m * c) ^ 2 / 2)) := by
  obtain ⟨hi, hle⟩ := hX.integral_exp_abs_mul_le (m * c)
  have hpt : ∀ x, |g x| ^ m ≤ C ^ m * exp (m * c * |x|) := fun x => by
    calc |g x| ^ m ≤ (C * exp (c * |x|)) ^ m := pow_le_pow_left₀ (abs_nonneg _) (hb x) m
      _ = C ^ m * exp (m * c * |x|) := by rw [mul_pow, ← exp_natCast_mul]; ring_nf
  have hi' : Integrable (fun ω => C ^ m * exp (m * c * |X ω|)) μ := hi.const_mul _
  refine ⟨hi'.mono' ((((continuous_abs.measurable.comp hg).pow_const m).comp_aemeasurable
    hX.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt (X ω)), ?_⟩
  calc ∫ ω, |g (X ω)| ^ m ∂μ ≤ ∫ ω, C ^ m * exp (m * c * |X ω|) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) hi'
          (ae_of_all _ fun ω => hpt (X ω))
    _ ≤ C ^ m * (2 * exp (w * (m * c) ^ 2 / 2)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)

end Moments

/-- A centered real Gaussian of variance `w` has a sub-Gaussian moment generating function with
parameter `w`. -/
theorem hasSubgaussianMGF_id_gaussianReal (w : ℝ≥0) :
    HasSubgaussianMGF id w (gaussianReal 0 w) where
  integrable_exp_mul _ := integrable_exp_mul_gaussianReal _
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

/-- A coordinate of a vector of i.i.d. centered Gaussians of variance `w` has a sub-Gaussian
moment generating function with parameter `w`. -/
theorem hasSubgaussianMGF_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) (w : ℝ≥0) :
    HasSubgaussianMGF (fun g : ι → ℝ => g i) w (Measure.pi fun _ : ι => gaussianReal 0 w) := by
  refine (hasSubgaussianMGF_id_gaussianReal w).congr_identDistrib
    ⟨aemeasurable_id, (measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 w) i).map_eq).symm

/-- **Gaussian tail bound**: a centered real Gaussian of variance `v` exceeds `t ≥ 0` with
probability at most `exp (-t² / (2 v))`. -/
theorem measureReal_Ici_gaussianReal_le (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real (Set.Ici t) ≤ exp (-t ^ 2 / (2 * v)) := by
  simpa [Set.Ici_def] using (hasSubgaussianMGF_id_gaussianReal v).measure_ge_le ht

/-- **Gaussian tail bound, left side**: a centered real Gaussian of variance `v` is at most `t ≤ 0`
with probability at most `exp (-t² / (2 v))`. -/
theorem measureReal_Iic_gaussianReal_le (v : ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    (gaussianReal 0 v).real (Set.Iic t) ≤ exp (-t ^ 2 / (2 * v)) := by
  simpa [Set.Iic_def] using
    (hasSubgaussianMGF_id_gaussianReal v).measure_le_le (neg_nonneg.2 ht)

end ProbabilityTheory
