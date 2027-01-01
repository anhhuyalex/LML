/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.GammaUpperBounds
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CdfOrderComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.ExponentialMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Hypoexponential.Transforms

/-!
# The maximum of independent variables with sub-gamma tails

Let `X i`, for `i` in a finite set with `n` elements, be independent with
`ℙ(X i > h t) ≤ exp (-t)` for all `t ≥ 0`. Then the largest `X i` is stochastically smaller than
`h E`, where `E` is the largest of `n` independent exponential variables with mean `1`. By Rényi's
representation, `E` has the law of `∑ k ≤ n, E k / k` for independent `E k` with the exponential
law, so its mean is the harmonic number `H n`, its variance is at most `π ^ 2 / 6`, and its
logarithmic moment generating function is known.

For `h t = m + √(2 v t) + c t` this bounds the mean, the second moment and the exponential moments
of the maximum: up to a term that does not grow with `n`, the second moment is the square of the
bound for the mean.

## Main results

* `ProbabilityTheory.iIndepFun.cdf_map_hypoexponentialMeasure_le`: the stochastic comparison.
* `ProbabilityTheory.iIndepFun.integral_iSup_le_of_measureReal_gt_le`: the mean.
* `ProbabilityTheory.iIndepFun.integral_sq_posPart_iSup_le_of_measureReal_gt_le`: the second moment
  of the positive part.
* `ProbabilityTheory.iIndepFun.integral_exp_mul_iSup_le_of_measureReal_gt_le`: the moment
  generating function.
* `ProbabilityTheory.exp_lt_mgf_id_hypoexponentialMeasure_two`: the constant of the last bound
  cannot be lowered to the one in the book.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 12.13.
-/

public section

open MeasureTheory Real Set TauCeti.Probability

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ}

/-- **Comparison of a maximum with a maximum of exponential variables.** If `X i` are independent
and `ℙ(X i > h t) ≤ exp (-t)` for all `t ≥ 0`, then the distribution function of the largest `X i`
lies above that of `h E`, where `E` is the largest of as many exponential variables. -/
theorem iIndepFun.cdf_map_hypoexponentialMeasure_le [Nonempty ι] (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {h : ℝ → ℝ} (hh : Measurable h)
    (htail : ∀ i t, 0 ≤ t → P.real {ω | h t < X i ω} ≤ exp (-t)) (x : ℝ) :
    cdf ((hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1).map h) x ≤
      cdf (P.map fun ω ↦ ⨆ i, X i ω) x := by
  have := hX.isProbabilityMeasure
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (by positivity : 0 < (k : ℝ) + 1)
  have : IsProbabilityMeasure
      ((hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1).map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  have hM : AEMeasurable (fun ω ↦ ⨆ i, X i ω) P := .iSup hXm
  have : IsProbabilityMeasure (P.map fun ω ↦ ⨆ i, X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance
  have hpre : (fun ω ↦ ⨆ i, X i ω) ⁻¹' Iic x = ⋂ i ∈ Finset.univ, X i ⁻¹' Iic x := by
    ext ω
    simp [ciSup_le_iff (finite_range fun i ↦ X i ω).bddAbove]
  have hp (i : ι) : P.real (X i ⁻¹' Iic x) = 1 - P.real {ω | x < X i ω} := by
    have hc : X i ⁻¹' Iic x = (X i ⁻¹' Ioi x)ᶜ := by
      ext ω
      simp
    rw [hc, probReal_compl_eq_one_sub₀ ((hXm i).nullMeasurable measurableSet_Ioi)]
    rfl
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ P.real {ω | x < X i ω}
  obtain ⟨p, hp0⟩ : ∃ p, p = P.real {ω | x < X i₀ ω} := ⟨_, rfl⟩
  rw [← hp0] at hi₀
  have hpn : 0 ≤ p := hp0 ▸ measureReal_nonneg
  have hp1 : p ≤ 1 := hp0 ▸ measureReal_le_one
  have hprod : (1 - p) ^ Fintype.card ι ≤ cdf (P.map fun ω ↦ ⨆ i, X i ω) x := by
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hM measurableSet_Iic, hpre,
      measureReal_def]
    rw [hX.measure_inter_preimage_eq_mul _ fun _ _ ↦ measurableSet_Iic, ENNReal.toReal_prod,
      ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.2 hp1) fun i _ ↦ ?_
    rw [← measureReal_def, hp]
    exact sub_le_sub_left (hi₀ i) 1
  refine le_trans ?_ hprod
  have hle {t : ℝ} (ht : 0 ≤ t) (hx : h t ≤ x) : p ≤ exp (-t) :=
    hp0.trans_le ((measureReal_mono fun ω hω ↦ hx.trans_lt hω).trans (htail i₀ t ht))
  rcases hpn.eq_or_lt with h0 | h0
  · simpa only [← h0, sub_zero, one_pow] using cdf_le_one _ x
  have hp2 : 0 ≤ -log p := neg_nonneg.2 (log_nonpos hpn hp1)
  have hcdf := cdf_hypoexponentialMeasure_add_one_mul one_pos (Fintype.card ι) (-log p)
  simp only [mul_one, one_mul, neg_neg, exp_log h0, ite_eq_left hp2] at hcdf
  rw [← hcdf, cdf_eq_real, cdf_eq_real, map_measureReal_apply hh measurableSet_Iic]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (Filter.eventuallySubset_iff.2
    ((ae_pos_hypoexponentialMeasure _).mono fun t ht hx ↦ ?_)))
  exact le_neg_of_le_neg ((log_le_iff_le_exp h0).2 (hle ht.le hx))

/-- The moments of the sum of exponential variables with the rates `1, …, n` that are used below. -/
private theorem hypoexponentialMeasure_moments {n : ℕ} :
    (∫ x, x ∂hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) = harmonic n ∧
      Var[id; hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1] ≤ π ^ 2 / 6 := by
  have hp (k : Fin n) : 0 < (k : ℝ) + 1 := by positivity
  rw [integral_id_hypoexponentialMeasure hp, variance_id_hypoexponentialMeasure hp]
  refine ⟨by rw [harmonic]; push_cast; exact Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)⁻¹) n,
    ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) ^ 2)⁻¹) n]
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    one_div] at h
  simpa using sum_le_hasSum (Finset.range n) (fun k _ ↦ by positivity) h

/-- The logarithmic moment generating function of the sum of exponential variables with the rates
`1, …, n`. -/
private theorem cgf_hypoexponentialMeasure_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    cgf id (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) t ≤
      t * harmonic n + π ^ 2 / 6 * (t ^ 2 / (2 * (1 - t))) := by
  have hp (k : Fin n) : 0 < (k : ℝ) + 1 := by positivity
  have hk (k : Fin n) : (1 : ℝ) ≤ k + 1 := by simp
  have hm := hypoexponentialMeasure_moments (n := n)
  rw [integral_id_hypoexponentialMeasure hp, variance_id_hypoexponentialMeasure hp] at hm
  rw [cgf_id_hypoexponentialMeasure hp fun k ↦ ht1.trans_le (hk k), ← hm.1,
    ← Finset.sum_neg_distrib]
  have h1 : 0 < 1 - t := sub_pos.2 ht1
  calc ∑ k : Fin n, -log (1 - t / (k + 1))
      ≤ ∑ k : Fin n, (t * ((k : ℝ) + 1)⁻¹ + (((k : ℝ) + 1) ^ 2)⁻¹ * (t ^ 2 / (2 * (1 - t)))) := by
        refine Finset.sum_le_sum fun k _ ↦ (neg_log_one_sub_le (div_nonneg ht (hp k).le)
          (div_le_self ht (hk k)) ht1).trans_eq ?_
        field_simp
    _ = t * ∑ k : Fin n, ((k : ℝ) + 1)⁻¹ +
          (∑ k : Fin n, (((k : ℝ) + 1) ^ 2)⁻¹) * (t ^ 2 / (2 * (1 - t))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by gcongr; exact hm.2

/-- The square root of the sum of exponential variables: its mean is at most the square root of the
mean. -/
private theorem memLp_sqrt_hypoexponentialMeasure {n : ℕ} (hn : 0 < n) :
    MemLp (fun x ↦ √x) 2 (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) ∧
      ∫ x, √x ∂hypoexponentialMeasure (fun k : Fin n ↦ (k : ℝ) + 1) ≤ √(harmonic n) := by
  have := Fin.pos_iff_nonempty.1 hn
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin n ↦ (by positivity : 0 < (k : ℝ) + 1)
  have hpos := ae_pos_hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1
  have hsq : (fun x ↦ √x ^ 2) =ᵐ[hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1] fun x ↦ x :=
    hpos.mono fun x hx ↦ sq_sqrt hx.le
  have hL : MemLp (fun x ↦ √x) 2 (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2
      (by simpa using (integrable_pow_hypoexponentialMeasure _ 1).congr (by simpa using hsq.symm))
  refine ⟨hL, le_sqrt_of_sq_le ?_⟩
  have h := variance_nonneg (fun x ↦ √x) (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1)
  rw [variance_eq_sub hL, sub_nonneg] at h
  refine h.trans_eq ?_
  simp only [Pi.pow_apply]
  rw [integral_congr_ae hsq, hypoexponentialMeasure_moments.1]

/-- **Counterexample.** The largest of two independent exponential variables has the law
`hypoexponentialMeasure` with the rates `1, 2`, and its quantiles are those of
`iIndepFun.integral_exp_mul_iSup_le_of_measureReal_gt_le` with `m = v = 0` and `c = 1`. Without the
factor `π ^ 2 / 6` the bound of the moment generating function is false for it at `t = 1 / 10`. -/
theorem exp_lt_mgf_id_hypoexponentialMeasure_two :
    exp (1 / 10 * harmonic 2 + (1 / 10) ^ 2 / (2 * (1 - 1 / 10))) <
      mgf id (hypoexponentialMeasure fun k : Fin 2 ↦ (k : ℝ) + 1) (1 / 10) := by
  have hk (k : Fin 2) : (1 : ℝ) ≤ k + 1 := by simp
  rw [mgf_id_hypoexponentialMeasure (fun k ↦ one_pos.trans_le (hk k))
    fun k ↦ lt_of_lt_of_le (by norm_num) (hk k)]
  have h1 : (1 / 10 * harmonic 2 + (1 / 10) ^ 2 / (2 * (1 - 1 / 10)) : ℝ) = 7 / 45 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h2 : exp (7 / 45) < 200 / 171 := by
    refine lt_of_pow_lt_pow_left₀ 45 (by norm_num) ?_
    have h3 : exp (7 / 45) ^ 45 = exp 1 ^ 7 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      norm_num
    rw [h3]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)).trans (by norm_num)
  rw [h1]
  refine h2.trans_eq ?_
  simp only [Fin.prod_univ_two]
  norm_num

section Quantile

variable {m v c : ℝ}

/-- The mean of `h E`, where `h t = m + √(2 v t) + c t`. -/
private theorem memLp_sqrt_add_mul_hypoexponentialMeasure {n : ℕ} (hn : 0 < n) (hv : 0 ≤ v) :
    MemLp (fun x ↦ m + √(2 * v * x) + c * x) 2
        (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) ∧
      ∫ x, (m + √(2 * v * x) + c * x) ∂hypoexponentialMeasure (fun k : Fin n ↦ (k : ℝ) + 1) ≤
        m + √(2 * v * harmonic n) + c * harmonic n := by
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin n ↦ (by positivity : 0 < (k : ℝ) + 1)
  obtain ⟨hs, hs1⟩ := memLp_sqrt_hypoexponentialMeasure hn
  have hi : MemLp (fun x ↦ x) 2 (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_pow_hypoexponentialMeasure _ 2)
  have h2v : 0 ≤ 2 * v := by positivity
  simp only [sqrt_mul h2v]
  have h1 := (memLp_const (p := 2) (μ := hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1)
    m).add (hs.const_mul √(2 * v))
  refine ⟨h1.add (hi.const_mul c), ?_⟩
  have h2 := integral_add (h1.integrable one_le_two) ((hi.const_mul c).integrable one_le_two)
  simp only [Pi.add_apply] at h2
  rw [h2, integral_add (integrable_const _) ((hs.const_mul _).integrable one_le_two)]
  rw [integral_const_mul, integral_const_mul, hypoexponentialMeasure_moments.1]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- The variance of `h E`, where `h t = m + √(2 v t) + c t`. -/
private theorem variance_sqrt_add_mul_hypoexponentialMeasure_le {n : ℕ} (hn : 0 < n) (hv : 0 ≤ v) :
    Var[fun x ↦ m + √(2 * v * x) + c * x; hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1] ≤
      (4 * (v / harmonic n) + 2 * c ^ 2) * (π ^ 2 / 6) := by
  have := Fin.pos_iff_nonempty.1 hn
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin n ↦ (by positivity : 0 < (k : ℝ) + 1)
  obtain ⟨hmean, hvar⟩ := hypoexponentialMeasure_moments (n := n)
  have hL := (memLp_sqrt_add_mul_hypoexponentialMeasure (m := m) (c := c) hn hv).1
  have hH : (0 : ℝ) < harmonic n := by
    exact_mod_cast _root_.harmonic_pos hn.ne'
  set H : ℝ := (harmonic n : ℝ)
  have hi : MemLp (fun x ↦ x - H) 2 (hypoexponentialMeasure fun k : Fin n ↦ (k : ℝ) + 1) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_pow_hypoexponentialMeasure _ 2)).sub (memLp_const H)
  rw [← variance_sub_const hL.aestronglyMeasurable (m + √(2 * v * H) + c * H)]
  refine (variance_le_expectation_sq (by fun_prop)).trans ?_
  have hv' : ∫ x, (x - H) ^ 2 ∂hypoexponentialMeasure (fun k : Fin n ↦ (k : ℝ) + 1) ≤
      π ^ 2 / 6 := by
    rw [variance_eq_integral aemeasurable_id] at hvar
    simpa only [id_eq, hmean] using hvar
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv' (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_ae ((hL.sub (memLp_const _)).integrable_sq) (hi.integrable_sq.const_mul _)
    ((ae_pos_hypoexponentialMeasure _).mono fun x hx ↦ ?_)
  have h1 : (√x - √H) ^ 2 ≤ (x - H) ^ 2 / H := by
    have h := sq_sqrt_sub_le hH (sqrt_nonneg x)
    rwa [sq_sqrt hx.le, sub_sq_comm, sub_sq_comm H] at h
  have h4 : √(2 * v) ^ 2 = 2 * v := sq_sqrt (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * v)
  have h6 := sq_nonneg (√(2 * v) * (√x - √H) - c * (x - H))
  simp only [Pi.pow_apply, sqrt_mul (by positivity : 0 ≤ 2 * v)]
  calc (m + √(2 * v) * √x + c * x - (m + √(2 * v) * √H + c * H)) ^ 2
      ≤ 2 * (√(2 * v) ^ 2 * (√x - √H) ^ 2) + 2 * c ^ 2 * (x - H) ^ 2 := by linarith
    _ ≤ 4 * v * ((x - H) ^ 2 / H) + 2 * c ^ 2 * (x - H) ^ 2 := by rw [h4]; linarith
    _ = _ := by ring

/-- Transfer of integrals of monotone functions along the comparison of the laws. -/
private theorem iIndepFun.integral_comp_iSup_le [Nonempty ι] (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {h : ℝ → ℝ} (hh : Measurable h)
    (htail : ∀ i t, 0 ≤ t → P.real {ω | h t < X i ω} ≤ exp (-t)) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hi : Integrable (fun x ↦ φ (h x))
      (hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1)) :
    ((∀ x, 0 ≤ φ x) → Integrable (fun ω ↦ φ (⨆ i, X i ω)) P) ∧
      (Integrable (fun ω ↦ φ (⨆ i, X i ω)) P → ∫ ω, φ (⨆ i, X i ω) ∂P ≤
        ∫ x, φ (h x) ∂hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1) := by
  have := hX.isProbabilityMeasure
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (by positivity : 0 < (k : ℝ) + 1)
  have hM : AEMeasurable (fun ω ↦ ⨆ i, X i ω) P := .iSup hXm
  have := (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (hh.aemeasurable
    (μ := hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1))).2 inferInstance
  have hc := hX.cdf_map_hypoexponentialMeasure_le hXm hh htail
  have hφm {ρ : Measure ℝ} : AEStronglyMeasurable φ ρ := hφ.measurable.aestronglyMeasurable
  have hi' := (integrable_map_measure hφm hh.aemeasurable).2 hi
  refine ⟨fun h0 ↦ (integrable_map_measure hφm hM).1 (integrable_of_cdf_le hc hφ h0 hi'),
    fun hiM ↦ ?_⟩
  have h1 := integral_le_integral_of_cdf_le hc hφ ((integrable_map_measure hφm hM).2 hiM) hi'
  rwa [integral_map hM hφm, integral_map hh.aemeasurable hφm] at h1

variable [Nonempty ι] (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P) (hv : 0 ≤ v)
  (htail : ∀ i t, 0 ≤ t → P.real {ω | m + √(2 * v * t) + c * t < X i ω} ≤ exp (-t))

include hX hXm hv htail

/-- **The mean of a maximum of independent sub-gamma variables** (Boucheron, Lugosi and Massart,
Exercise 12.13, first claim): it is at most `m + √(2 v H) + c H`, where `H` is the harmonic number
of the number of variables. Only the upper tails of the variables are used. -/
theorem iIndepFun.integral_iSup_le_of_measureReal_gt_le
    (hi : Integrable (fun ω ↦ ⨆ i, X i ω) P) :
    ∫ ω, ⨆ i, X i ω ∂P ≤ m + √(2 * v * harmonic (Fintype.card ι)) +
      c * harmonic (Fintype.card ι) := by
  obtain ⟨hL, hle⟩ := memLp_sqrt_add_mul_hypoexponentialMeasure (m := m) (c := c)
    (Fintype.card_pos (α := ι)) hv
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (by positivity : 0 < (k : ℝ) + 1)
  exact ((hX.integral_comp_iSup_le hXm (by fun_prop) htail monotone_id
    (hL.integrable one_le_two)).2 hi).trans hle

/-- **The second moment of a maximum of independent sub-gamma variables** (Boucheron, Lugosi and
Massart, Exercise 12.13, second claim, corrected): up to a term that does not grow with the number
of variables, it is at most the square of the bound for the mean. The book bounds the second moment
of the maximum itself. This is false, because nothing bounds the variables from below; the positive
part has to be taken. -/
theorem iIndepFun.integral_sq_posPart_iSup_le_of_measureReal_gt_le (hm : 0 ≤ m) (hc : 0 ≤ c) :
    Integrable (fun ω ↦ max (⨆ i, X i ω) 0 ^ 2) P ∧ ∫ ω, max (⨆ i, X i ω) 0 ^ 2 ∂P ≤
      (m + √(2 * v * harmonic (Fintype.card ι)) + c * harmonic (Fintype.card ι)) ^ 2 +
        2 * π ^ 2 / 3 * (v / harmonic (Fintype.card ι)) + c ^ 2 * π ^ 2 / 3 := by
  have hn := Fintype.card_pos (α := ι)
  have := Fin.pos_iff_nonempty.1 hn
  have := isProbabilityMeasure_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (by positivity : 0 < (k : ℝ) + 1)
  obtain ⟨hL, hle⟩ := memLp_sqrt_add_mul_hypoexponentialMeasure (m := m) (c := c) hn hv
  have hpos := (ae_pos_hypoexponentialMeasure
    fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1).mono fun x hx ↦
      (by positivity : 0 ≤ m + √(2 * v * x) + c * x)
  have heq := hpos.mono fun x hx ↦
    (congrArg (· ^ 2) (max_eq_left hx) : max (m + √(2 * v * x) + c * x) 0 ^ 2 = _)
  have hmono : Monotone fun x : ℝ ↦ max x 0 ^ 2 := fun x y hxy ↦
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hxy) 2
  have h := hX.integral_comp_iSup_le hXm (by fun_prop) htail hmono
    (hL.integrable_sq.congr (heq.mono fun x hx ↦ hx.symm))
  have h1 := h.1 fun x ↦ sq_nonneg _
  refine ⟨h1, (h.2 h1).trans ?_⟩
  have hvar := variance_sqrt_add_mul_hypoexponentialMeasure_le (m := m) (c := c) hn hv
  rw [variance_eq_sub hL] at hvar
  rw [integral_congr_ae heq]
  have h2 := pow_le_pow_left₀ (integral_nonneg_of_ae hpos) hle 2
  simp only [Pi.pow_apply] at hvar
  linarith

/-- **The moment generating function of a maximum of independent sub-gamma variables** (Boucheron,
Lugosi and Massart, Exercise 12.13, third claim, corrected). With `H` the harmonic number of the
number of variables and `s = c + √(v / (2 H))`, the logarithm is at most
`t (m + √(2 v H) + c H) + (π ^ 2 / 6) (t s) ^ 2 / (2 (1 - t s))`. The factor `π ^ 2 / 6`, which
bounds the variance of the largest exponential variable, is missing in the book; it cannot be left
out by `exp_lt_mgf_id_hypoexponentialMeasure_two`. -/
theorem iIndepFun.integral_exp_mul_iSup_le_of_measureReal_gt_le (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t)
    (hts : t * (c + √(v / (2 * harmonic (Fintype.card ι)))) < 1) :
    Integrable (fun ω ↦ exp (t * ⨆ i, X i ω)) P ∧ ∫ ω, exp (t * ⨆ i, X i ω) ∂P ≤
      exp (t * (m + √(2 * v * harmonic (Fintype.card ι)) + c * harmonic (Fintype.card ι)) +
        π ^ 2 / 6 * ((t * (c + √(v / (2 * harmonic (Fintype.card ι))))) ^ 2 /
          (2 * (1 - t * (c + √(v / (2 * harmonic (Fintype.card ι)))))))) := by
  have hn := Fintype.card_pos (α := ι)
  have := Fin.pos_iff_nonempty.1 hn
  have hk (k : Fin (Fintype.card ι)) : (1 : ℝ) ≤ k + 1 := by simp
  have hk0 (k : Fin (Fintype.card ι)) : 0 < (k : ℝ) + 1 := by positivity
  have := isProbabilityMeasure_hypoexponentialMeasure hk0
  have hH : (0 : ℝ) < harmonic (Fintype.card ι) := by
    exact_mod_cast _root_.harmonic_pos hn.ne'
  have hcgf := cgf_hypoexponentialMeasure_le (n := Fintype.card ι) (by positivity) hts
  set H : ℝ := (harmonic (Fintype.card ι) : ℝ)
  set s := c + √(v / (2 * H)) with hs
  have hi : Integrable (fun x ↦ exp (t * s * x))
      (hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1) := by
    have h : t * s ∈ integrableExpSet id
        (hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1) := by
      rw [integrableExpSet_id_hypoexponentialMeasure hk0]
      exact fun k ↦ hts.trans_le (hk k)
    exact h
  have hpt : ∀ᵐ x ∂hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1,
      exp (t * (m + √(2 * v * x) + c * x)) ≤
        exp (t * (m + √(2 * v * H) / 2)) * exp (t * s * x) := by
    refine (ae_pos_hypoexponentialMeasure _).mono fun x hx ↦ ?_
    have h := sqrt_two_mul_mul_le hv hH hx.le
    rw [← exp_add, exp_le_exp, mul_assoc t s, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [hs]
    linarith
  have hdom : Integrable (fun x ↦ exp (t * (m + √(2 * v * x) + c * x)))
      (hypoexponentialMeasure fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1) :=
    (hi.const_mul (exp (t * (m + √(2 * v * H) / 2)))).mono' (by fun_prop)
    (hpt.mono fun x hx ↦ by rwa [norm_of_nonneg (exp_pos _).le])
  have h := hX.integral_comp_iSup_le hXm (by fun_prop) htail
    (φ := fun x ↦ exp (t * x)) (fun x y hxy ↦ exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy ht)) hdom
  have h1 := h.1 fun x ↦ (exp_pos _).le
  refine ⟨h1, (h.2 h1).trans ((integral_mono_ae hdom (hi.const_mul _) hpt).trans ?_)⟩
  rw [integral_const_mul]
  have h2 : ∫ x, exp (t * s * x)
      ∂hypoexponentialMeasure (fun k : Fin (Fintype.card ι) ↦ (k : ℝ) + 1) =
        exp (cgf id _ (t * s)) := (exp_cgf hi).symm
  rw [h2, ← exp_add, exp_le_exp]
  have h3 : t * s * H = t * (c * H + √(2 * v * H) / 2) := by
    rw [hs, ← sqrt_div_two_mul_mul_self hH]
    ring
  linarith

end Quantile

end ProbabilityTheory
