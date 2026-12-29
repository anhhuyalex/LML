/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.NoisyLogMean
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The capacity of the Ising perceptron is below the first moment threshold

Let `C` be a measurable set of real numbers with the Gaussian measure `γ(C)`. The mean number of
configurations `σ` in `{-1, 1}^N` with all `M` fields in `C` is `2^N γ(C)^M`, so there is no
solution if `M / N` is larger than the first moment threshold `log 2 / (- log γ(C))`. For the
half-line `[0, ∞)` this number is `1`. This file proves that the threshold is not sharp if the
Gaussian barycenter `∫ x in C, x ∂γ` is not `0`: there is no solution at some density below it.

The proof evaluates the replica-symmetric value for the activation `f = 0` on `C` and `f = -β`
elsewhere at a small field parameter `r`. With the overlap `q = 𝔼 tanh² (z √r)`, the entropy
increases by at most `r q / 2`, and the pattern term decreases by at least
`α q (𝔼 z exp f(z)) ^ 2 / 2`. So a small `r > 0` gives a smaller value than `r = 0`, which is the
first moment. No numerical bound and no expansion in `q` are needed. Talagrand proves the case
`C = [0, ∞)` from the replica-symmetric formula at a small density, which is not used here.

The set `C = [-κ, κ]` has the barycenter `0`, so the theorem does not apply to it.

## Main results

* `SpinGlasses.perceptronRSFunctional_le_of_nonpos`: the bound of the replica-symmetric value.
* `SpinGlasses.exists_lt_perceptronRSFunctional_neg`: a density below the threshold at which the
  replica-symmetric value is negative.
* `SpinGlasses.exists_lt_forall_measureReal_exists_patternField_mem_le`: no solution at this density
  for Gaussian patterns.
* `SpinGlasses.exists_lt_forall_measureReal_exists_patternField_mem_le_of_moments`: the same for
  patterns with independent entries of mean `0`, variance `1` and a finite third moment.
* `SpinGlasses.exists_lt_one_forall_measureReal_exists_patternField_nonneg_le`: the half-space.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. II, Corollary 9.6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C : Set ℝ} {α r s : ℝ}

/-- **A bound of the replica-symmetric value** for an activation `f ≤ 0`. At `r = s = 0` it is the
first moment bound `log 2 + α log 𝔼 exp f`. The correction is of the first order in the overlap `s`
in the pattern term, and it is only `r s / 2` in the entropy. -/
theorem perceptronRSFunctional_le_of_nonpos (hf : Measurable f) (hf0 : ∀ x, f x ≤ 0)
    (hi : Integrable f (gaussianReal 0 1)) (hα : 0 ≤ α) (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1) :
    perceptronRSFunctional f α r s ≤ Real.log 2 + r * s / 2 +
      α * (Real.log (∫ x, Real.exp (f x) ∂gaussianReal 0 1) -
        s * (∫ x, x * Real.exp (f x) ∂gaussianReal 0 1) ^ 2 / 2) := by
  have h1 := integral_log_integral_comp_add_le (a := √s) (b := √(1 - s)) (K := 1)
    (by rw [Real.sq_sqrt hs.1, Real.sq_sqrt (sub_nonneg.2 hs.2)]; ring) hf.exp
    (fun x => Real.exp_pos _) (fun x => Real.exp_le_one_iff.2 (hf0 x))
    (by simpa only [Real.log_exp] using hi)
  rw [mul_pow, Real.sq_sqrt hs.1, one_pow, mul_one] at h1
  have hz : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have h2 : ∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 ≤ r / 2 := by
    calc ∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1
        ≤ ∫ z : ℝ, z ^ 2 * (r / 2) ∂gaussianReal 0 1 := by
          refine integral_mono ?_ (hz.integrable_sq.mul_const _) fun z => ?_
          · simpa [mul_comm] using integrable_log_cosh_affine_gaussianReal (√r) 0
          · calc Real.log (Real.cosh (z * √r)) ≤ (z * √r) ^ 2 / 2 :=
                (Real.log_le_iff_le_exp (Real.cosh_pos _)).2 (Real.cosh_le_exp_half_sq _)
              _ = z ^ 2 * (r / 2) := by rw [mul_pow, Real.sq_sqrt hr]; ring
      _ = r / 2 := by
          rw [integral_mul_const, integral_sq_gaussianReal_zero_one, one_mul]
  rw [perceptronRSFunctional_eq_log_two_add]
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  linarith

/-- The activation that is `0` on `C` and `-β` elsewhere has the exponential
`b + (1 - b) 1_C`, with `b = exp (-β)`. -/
theorem exp_indicator_compl_neg (C : Set ℝ) (β x : ℝ) :
    Real.exp (Cᶜ.indicator (fun _ => -β) x) =
      Real.exp (-β) + (1 - Real.exp (-β)) * C.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- The activation that is `0` on `C` and `-β` elsewhere is bounded by `|β|`. -/
theorem abs_indicator_compl_neg_le (C : Set ℝ) (β x : ℝ) :
    |Cᶜ.indicator (fun _ => -β) x| ≤ |β| := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- The mean of `exp f (g ξ)` for the activation `f` that is `0` on `C` and `-β` elsewhere, and a
random variable `g`. -/
theorem integral_exp_indicator_compl_neg_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hC : MeasurableSet C) (hg : Measurable g) (β : ℝ) :
    ∫ ξ, Real.exp (Cᶜ.indicator (fun _ => -β) (g ξ)) ∂P =
      Real.exp (-β) + (1 - Real.exp (-β)) * P.real {ξ | g ξ ∈ C} := by
  have hm : MeasurableSet {ξ | g ξ ∈ C} := hC.preimage hg
  have h (ξ : Ω) : C.indicator (fun _ => (1 : ℝ)) (g ξ) =
      {ξ | g ξ ∈ C}.indicator (fun _ => 1) ξ := rfl
  simp only [exp_indicator_compl_neg, h]
  rw [integral_add (integrable_const _) (((integrable_const _).indicator hm).const_mul _),
    integral_const_mul, integral_indicator_const _ hm]
  simp

/-- The Gaussian mean of the exponential of the activation, and its first Hermite coefficient. -/
theorem integral_exp_indicator_compl_neg (hC : MeasurableSet C) (β : ℝ) :
    ∫ x, Real.exp (Cᶜ.indicator (fun _ => -β) x) ∂gaussianReal 0 1 =
        Real.exp (-β) + (1 - Real.exp (-β)) * (gaussianReal 0 1).real C ∧
      ∫ x, x * Real.exp (Cᶜ.indicator (fun _ => -β) x) ∂gaussianReal 0 1 =
        (1 - Real.exp (-β)) * ∫ x in C, x ∂gaussianReal 0 1 := by
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  constructor
  · exact integral_exp_indicator_compl_neg_comp hC measurable_id β
  · have e (x : ℝ) : x * Real.exp (Cᶜ.indicator (fun _ => -β) x) =
        x * Real.exp (-β) + (1 - Real.exp (-β)) * C.indicator (fun x => x) x := by
      rw [exp_indicator_compl_neg]
      by_cases hx : x ∈ C
      · simp only [indicator_of_mem hx]
        ring
      · simp [hx]
    simp only [e]
    rw [integral_add (hid.mul_const _) ((hid.indicator hC).const_mul _), integral_mul_const,
      integral_const_mul, integral_indicator hC]
    simp

/-- A set whose Gaussian barycenter is not `0` is neither null nor of full measure. -/
theorem measureReal_gaussianReal_mem_Ioo_of_setIntegral_ne_zero (hC : MeasurableSet C)
    (h : ∫ x in C, x ∂gaussianReal 0 1 ≠ 0) : (gaussianReal 0 1).real C ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg.lt_of_ne' fun h0 => h ?_, measureReal_le_one.lt_of_ne fun h1 => h ?_⟩
  · rw [Measure.restrict_eq_zero.2 ((measureReal_eq_zero_iff).1 h0), integral_zero_measure]
  · have h2 : ∀ᵐ x ∂gaussianReal 0 1, x ∈ C := (mem_ae_iff_prob_eq_one hC).2 (by
      rw [← ofReal_measureReal, h1, ENNReal.ofReal_one])
    rw [Measure.restrict_eq_self_of_ae_mem h2]
    simp

/-- **A density below the first moment threshold at which the replica-symmetric value is
negative.** -/
theorem exists_lt_perceptronRSFunctional_neg (hC : MeasurableSet C)
    (h : ∫ x in C, x ∂gaussianReal 0 1 ≠ 0) :
    ∃ α β r : ℝ, 0 ≤ α ∧ α < Real.log 2 / -Real.log ((gaussianReal 0 1).real C) ∧ 0 ≤ β ∧ 0 ≤ r ∧
      perceptronRSFunctional (Cᶜ.indicator fun _ => -β) α r
        (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) < 0 := by
  obtain ⟨hp0, hp1⟩ := measureReal_gaussianReal_mem_Ioo_of_setIntegral_ne_zero hC h
  set p := (gaussianReal 0 1).real C
  set m := ∫ x in C, x ∂gaussianReal 0 1
  have hlog : 0 < -Real.log p := neg_pos.2 (Real.log_neg hp0 hp1)
  set α₁ := Real.log 2 / -Real.log p with hα₁
  have hα₁0 : 0 < α₁ := div_pos (Real.log_pos one_lt_two) hlog
  -- the field parameter
  set r := α₁ * m ^ 2 / 2 with hr
  have hr0 : 0 < r := by positivity
  set q := ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 with hq
  have hq1 : q ∈ Icc (0 : ℝ) 1 := integral_tanh_sq_sqrt_mem_Icc r
  have hq0 : 0 < q := (integral_tanh_sq_sqrt_mem_Ioo hr0).1
  -- the bound of the replica-symmetric value as a function of `α` and `b = exp (-β)`
  let F : ℝ × ℝ → ℝ := fun x => Real.log 2 + r * q / 2 +
    x.1 * (Real.log (x.2 + (1 - x.2) * p) - q * ((1 - x.2) * m) ^ 2 / 2)
  have hF : ContinuousAt F (α₁, 0) := by
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.mul (by fun_prop)
      (ContinuousAt.sub (ContinuousAt.log (by fun_prop) ?_) (by fun_prop)))
    simpa using hp0.ne'
  have hF0 : F (α₁, 0) < 0 := by
    have e : α₁ * Real.log p = -Real.log 2 := by
      rw [hα₁, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ (neg_pos.1 hlog).ne]
    have : F (α₁, 0) = -(α₁ * m ^ 2 * q / 4) := by
      simp only [F, hr, zero_add, sub_zero, one_mul]
      linear_combination e
    rw [this, neg_lt_zero]
    positivity
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hF.eventually_lt_const hF0)
  obtain ⟨α, ⟨hαu, hα0⟩, hα⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Iio α₁)
    ((eventually_mem_set.2 hu).and (lt_mem_nhds hα₁0))).and self_mem_nhdsWithin).exists
  obtain ⟨b, ⟨hbv, hb1⟩, hb0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
    ((eventually_mem_set.2 hv).and (gt_mem_nhds one_pos))).and self_mem_nhdsWithin).exists
  refine ⟨α, -Real.log b, r, hα0.le, hα, neg_nonneg.2 (Real.log_nonpos (le_of_lt hb0) hb1.le),
    hr0.le, ?_⟩
  have hb : Real.log b ≤ 0 := Real.log_nonpos (le_of_lt hb0) hb1.le
  refine (perceptronRSFunctional_le_of_nonpos (measurable_const.indicator hC.compl)
    (fun x => indicator_nonpos (fun _ _ => by simpa using hb) x)
    ((integrable_const _).indicator hC.compl) hα0.le hr0.le hq1).trans_lt ?_
  obtain ⟨h1, h2⟩ := integral_exp_indicator_compl_neg hC (-Real.log b)
  rw [h1, h2, neg_neg, Real.exp_log hb0]
  exact huv (mk_mem_prod hαu hbv)

/-- An activation that is constant on `C` and on its complement is continuous at almost every point,
if the boundary of `C` is a null set for the Gaussian law. -/
theorem ae_continuousAt_indicator_compl (hC : gaussianReal 0 1 (frontier C) = 0) (c : ℝ) :
    ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (Cᶜ.indicator fun _ => c) x :=
  (measure_eq_zero_iff_ae_notMem.1 hC).mono fun _ hx =>
    continuousOn_const.continuousAt_indicator (by rwa [frontier_compl])

/-- **The capacity is below the first moment threshold.** Let `C` be a measurable set whose Gaussian
barycenter `∫ x in C, x ∂γ` is not `0`. There is a density `α < log 2 / (- log γ(C))` such that the
probability that `M ≥ α N` Gaussian patterns have a solution is exponentially small in `N`,
uniformly in `M`. -/
theorem exists_lt_forall_measureReal_exists_patternField_mem_le (hC : MeasurableSet C)
    (h : ∫ x in C, x ∂gaussianReal 0 1 ≠ 0) :
    ∃ α, 0 ≤ α ∧ α < Real.log 2 / -Real.log ((gaussianReal 0 1).real C) ∧
      ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨α, β, r, hα, hα1, -, hr, hneg⟩ := exists_lt_perceptronRSFunctional_neg hC h
  exact ⟨α, hα, hα1, exists_forall_measureReal_exists_patternField_mem_le
    (measurable_const.indicator hC.compl) (abs_indicator_compl_neg_le C β)
    (fun y hy => by simp [hy]) hα hr rfl hneg⟩

/-- **The capacity is below the first moment threshold, for general patterns,** for example with
random signs. The density `α` depends only on `C`, not on the laws `μ N a i` of the entries, which
have mean `0`, variance `1` and bounded third absolute moments. The boundary of `C` is a null set
for the Gaussian law. -/
theorem exists_lt_forall_measureReal_exists_patternField_mem_le_of_moments (hC : MeasurableSet C)
    (hC' : gaussianReal 0 1 (frontier C) = 0) (h : ∫ x in C, x ∂gaussianReal 0 1 ≠ 0) :
    ∃ α, 0 ≤ α ∧ α < Real.log 2 / -Real.log ((gaussianReal 0 1).real C) ∧
      ∀ {m : ℝ} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)],
        (∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i)) → (∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m) →
        (∀ N a i, ∫ x, x ∂μ N a i = 0) → (∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1) →
        ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
          (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
            {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤
              A * Real.exp (-(N / A)) := by
  obtain ⟨α, β, r, hα, hα1, -, hr, hneg⟩ := exists_lt_perceptronRSFunctional_neg hC h
  exact ⟨α, hα, hα1, fun h3 hm h1 h2 =>
    exists_forall_measureReal_exists_patternField_mem_le_of_moments h3 hm h1 h2
      (measurable_const.indicator hC.compl) (abs_indicator_compl_neg_le C β)
      (ae_continuousAt_indicator_compl hC' _) (fun y hy => by simp [hy]) hα hr rfl hneg⟩

/-- **The half-spaces with any threshold.** The barycenter of `[τ, ∞)` is the Gaussian density at
`τ`, so the capacity is below the first moment threshold. -/
theorem exists_lt_forall_measureReal_exists_le_patternField_le (τ : ℝ) :
    ∃ α, 0 ≤ α ∧ α < Real.log 2 / -Real.log ((gaussianReal 0 1).real (Ici τ)) ∧
      ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, τ ≤ patternField[N, σ, x b]} ≤ A * Real.exp (-(N / A)) :=
  exists_lt_forall_measureReal_exists_patternField_mem_le measurableSet_Ici
    (by rw [setIntegral_Ici_id_gaussianReal]; exact (gaussianPDFReal_pos _ _ _ one_ne_zero).ne')

/-- **The half-spaces with the threshold `0`** (Talagrand, Vol. II, Corollary 9.6.2). There is a
density `α < 1` such that `M ≥ α N` random half-spaces have no point of the cube `{-1, 1}^N` in
common, outside an event whose probability is exponentially small in `N`. -/
theorem exists_lt_one_forall_measureReal_exists_patternField_nonneg_le :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, 0 ≤ patternField[N, σ, x b]} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨α, hα, hα1, h⟩ := exists_lt_forall_measureReal_exists_le_patternField_le 0
  refine ⟨α, hα, hα1.trans_eq ?_, h⟩
  rw [Measure.real, TauCeti.Probability.gaussianReal_zero_Ici_zero one_ne_zero]
  simp [Real.log_inv, (Real.log_pos one_lt_two).ne']

/-! ### The printed formula (9.108) -/

/-- **The field term of the formula (9.108) must contain `r`.** The book prints `𝔼 log ch(z √q)`
where the replica-symmetric value has `𝔼 log ch(z √r)`. At every solution of the replica-symmetric
equations with `r > 0` the first number is strictly smaller, so the two formulas differ. -/
theorem integral_log_cosh_sqrt_overlap_lt (hr : 0 < r) :
    ∫ z, Real.log (Real.cosh (z * √(∫ y, Real.tanh (y * √r) ^ 2 ∂gaussianReal 0 1)))
        ∂gaussianReal 0 1 < ∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 := by
  have hi (c : ℝ) : Integrable (fun z => Real.log (Real.cosh (z * c))) (gaussianReal 0 1) := by
    simpa [mul_comm] using integrable_log_cosh_affine_gaussianReal c 0
  have h0 : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact Measure.ae_ne _ 0
  have hz : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have hq : ∫ y, Real.tanh (y * √r) ^ 2 ∂gaussianReal 0 1 < r := by
    calc _ < ∫ y : ℝ, y ^ 2 * r ∂gaussianReal 0 1 := by
          refine integral_lt_integral_of_ae_lt ?_ (hz.integrable_sq.mul_const _)
            (h0.mono fun y hy => ?_)
          · simpa [mul_comm] using integrable_tanh_sq_affine (√r) 0
          · refine (sq_lt_sq.2 (Real.abs_tanh_lt_abs
              (mul_ne_zero hy (Real.sqrt_pos.2 hr).ne'))).trans_eq ?_
            rw [mul_pow, Real.sq_sqrt hr.le]
      _ = r := by rw [integral_mul_const, integral_sq_gaussianReal_zero_one, one_mul]
  refine integral_lt_integral_of_ae_lt (hi _) (hi _) (h0.mono fun z hz0 =>
    Real.log_lt_log (Real.cosh_pos _) (Real.cosh_lt_cosh.2 ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt
    (integral_nonneg fun _ => sq_nonneg _) hq) (abs_pos.2 hz0)

end SpinGlasses
