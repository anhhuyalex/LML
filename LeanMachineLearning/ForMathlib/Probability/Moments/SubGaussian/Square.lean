/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ExpSq
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The centered square of a sub-Gaussian variable is sub-exponential

Talagrand, Appendix A.9. If `X` has a sub-Gaussian mgf with parameter `c` under a probability
measure `μ`, then `X ^ 2 - 𝔼 X ^ 2` has a sub-exponential mgf with variance parameter
`800 c ^ 2` and scale parameter `8 c`.

* `Real.exp_le_one_add_add_sq_div_two_mul_exp_abs`: `exp u ≤ 1 + u + u ^ 2 / 2 * exp |u|`.
* `ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_sq_div_le`: the linearization of
  `exp (X ^ 2 / (4 c))` through a standard Gaussian gives `𝔼 exp (X ^ 2 / (4 c)) ≤ √2`.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral`: the main statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The pointwise estimates behind the sub-exponential bound for `x ^ 2 - m`, valid when
`0 ≤ m ≤ c` and `8 c |t| ≤ 1`. -/
private theorem exp_mul_sq_sub_le_and_le {x m c t : ℝ} (hc : 0 < c) (hm0 : 0 ≤ m) (hmc : m ≤ c)
    (ht : 8 * c * |t| ≤ 1) :
    Real.exp (t * (x ^ 2 - m)) ≤
      1 + t * (x ^ 2 - m) + 148 * t ^ 2 * c ^ 2 * Real.exp (x ^ 2 / (4 * c)) ∧
    Real.exp (t * (x ^ 2 - m)) ≤ 2 * Real.exp (x ^ 2 / (4 * c)) := by
  set u : ℝ := x ^ 2 / (8 * c) with hu
  have hu0 : 0 ≤ u := by positivity
  have hx2 : x ^ 2 = 8 * c * u := by rw [hu]; field_simp
  have hexp2 : Real.exp (x ^ 2 / (4 * c)) = Real.exp u * Real.exp u := by
    rw [← Real.exp_add]; congr 1; rw [hu]; field_simp; ring
  have hY : |x ^ 2 - m| ≤ x ^ 2 + m := abs_le.2 ⟨by nlinarith [sq_nonneg x], by linarith⟩
  have habs0 : 0 ≤ |t| := abs_nonneg t
  have hct : |t| * (8 * c) ≤ 1 := by linarith
  have htY : |t * (x ^ 2 - m)| ≤ u + 1 / 8 := by
    rw [abs_mul]
    calc |t| * |x ^ 2 - m| ≤ |t| * (x ^ 2 + m) := mul_le_mul_of_nonneg_left hY habs0
      _ = |t| * (8 * c) * u + |t| * m := by rw [hx2]; ring
      _ ≤ 1 * u + |t| * c := by
          gcongr
      _ ≤ u + 1 / 8 := by nlinarith
  have he8 : Real.exp (1 / 8) ≤ 8 / 7 := by
    have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h2 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 8)]
  have hu2 : u ^ 2 ≤ 2 * Real.exp u := by
    nlinarith [Real.quadratic_le_exp_of_nonneg hu0]
  have hone : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hexpa : Real.exp |t * (x ^ 2 - m)| ≤ Real.exp u * (8 / 7) :=
    (Real.exp_le_exp.2 htY).trans (by rw [Real.exp_add]; gcongr)
  have hY2 : (x ^ 2 - m) ^ 2 ≤ 258 * c ^ 2 * Real.exp u := by
    have h1 : (x ^ 2 - m) ^ 2 ≤ 2 * (x ^ 2) ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (x ^ 2 + m)]
    have h2 : (x ^ 2) ^ 2 = 64 * c ^ 2 * u ^ 2 := by rw [hx2]; ring
    have h3 : m ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)]
  constructor
  · have hb := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (t * (x ^ 2 - m))
    refine hb.trans ?_
    have hrem : (t * (x ^ 2 - m)) ^ 2 / 2 * Real.exp |t * (x ^ 2 - m)| ≤
        148 * t ^ 2 * c ^ 2 * Real.exp (x ^ 2 / (4 * c)) := by
      rw [hexp2, mul_pow]
      calc t ^ 2 * (x ^ 2 - m) ^ 2 / 2 * Real.exp |t * (x ^ 2 - m)|
          ≤ t ^ 2 * (258 * c ^ 2 * Real.exp u) / 2 * (Real.exp u * (8 / 7)) := by
            gcongr
        _ ≤ 148 * t ^ 2 * c ^ 2 * (Real.exp u * Real.exp u) := by
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg c))
              (mul_nonneg (Real.exp_pos u).le (Real.exp_pos u).le)]
    linarith
  · refine (Real.exp_le_exp.2 (le_abs_self _)).trans ?_
    refine hexpa.trans ?_
    rw [hexp2]
    nlinarith [Real.exp_pos u]

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The Gaussian linearization `exp (x ^ 2 / (4 c)) = 𝔼_g exp (a x g)` with `a ^ 2 = 1 / (2 c)`. -/
private theorem lintegral_exp_mul_gaussianReal_eq {a : ℝ} (x : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (a * x * g)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (a ^ 2 * x ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal (a * x))
    (Filter.Eventually.of_forall fun g => (Real.exp_pos _).le)]
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (a * x)
  simp only [mgf, id] at this
  rw [this]
  congr 2
  push_cast
  ring

/-- A sub-Gaussian variable with variance proxy `c` has square-exponential moment at most
`(√(1 - 2 * c * s))⁻¹` for `s ≥ 0` and `2 * c * s < 1`. The Gaussian linearization is
adapted from TauCeti's `HasSubgaussianMGF.integral_exp_mul_sq_le` in
`TauCeti/Probability/Moments/SubGaussian/ExponentialMoments.lean`. -/
theorem HasSubgaussianMGF.lintegral_exp_mul_sq_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {s : ℝ} (hs₀ : 0 ≤ s) (hs : 2 * (c : ℝ) * s < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal ((√(1 - 2 * (c : ℝ) * s))⁻¹) := by
  have : IsFiniteMeasure μ := by simpa [integrable_const_iff] using h.integrable_exp_mul 0
  have hs' : (c : ℝ) * s < 1 / 2 := by linarith
  let a : ℝ := √(2 * s)
  have ha2 : a ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  have hpt (x : ℝ) : ENNReal.ofReal (Real.exp (s * x ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (a * x * g)) ∂gaussianReal 0 1 := by
    rw [lintegral_exp_mul_gaussianReal_eq, ha2]
    congr 2
    ring
  have hmeas : AEMeasurable (Function.uncurry fun (ω : Ω) (g : ℝ) =>
      ENNReal.ofReal (Real.exp (a * X ω * g))) (μ.prod (gaussianReal 0 1)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable ?_)
    exact ((h.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).const_mul a).mul measurable_snd.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * X ω ^ 2)) ∂μ
      = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (a * X ω * g)) ∂gaussianReal 0 1 ∂μ :=
        lintegral_congr fun ω => hpt (X ω)
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω * g)) ∂μ ∂gaussianReal 0 1 :=
        lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (((c : ℝ) * s) * g ^ 2)) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun g => ?_
        have hi : ∀ ω, a * X ω * g = (a * g) * X ω := fun ω => by ring
        simp_rw [hi]
        rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul (a * g))
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ((h.mgf_le (a * g)).trans (Real.exp_le_exp.2 ?_))
        rw [mul_pow, ha2]
        exact le_of_eq (by ring)
    _ = ENNReal.ofReal ((√(1 - 2 * (c : ℝ) * s))⁻¹) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_sq_gaussianReal hs')
          (Filter.Eventually.of_forall fun g => (Real.exp_pos _).le),
          integral_exp_mul_sq_gaussianReal hs']
        ring_nf

/-- The Bochner-integral form of the square-exponential bound, with integrability included.
Adapted from TauCeti's `HasSubgaussianMGF.integrable_exp_mul_sq` and
`HasSubgaussianMGF.integral_exp_mul_sq_le` using LML's Gaussian integral. -/
theorem HasSubgaussianMGF.integrable_exp_mul_sq_and_integral_le
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs : 2 * (c : ℝ) * s < 1) :
    Integrable (fun ω => Real.exp (s * X ω ^ 2)) μ ∧
      ∫ ω, Real.exp (s * X ω ^ 2) ∂μ ≤ (√(1 - 2 * (c : ℝ) * s))⁻¹ := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (s * X ω ^ 2)) μ :=
    (Real.measurable_exp.comp_aemeasurable
      ((h.aemeasurable.pow_const 2).const_mul s)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp (s * X ω ^ 2) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hl := h.lintegral_exp_mul_sq_le hs₀ hs
  have hint : Integrable (fun ω => Real.exp (s * X ω ^ 2)) μ :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hl

/-- `exp (X ^ 2 / (4 c))` is integrable with integral at most `√2`.
This specializes the estimate adapted from TauCeti in `integrable_exp_mul_sq_and_integral_le`. -/
theorem HasSubgaussianMGF.integrable_exp_sq_div_and_integral_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≠ 0) :
    Integrable (fun ω => Real.exp (X ω ^ 2 / (4 * c))) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / (4 * c)) ∂μ ≤ √2 := by
  have hc' : (0 : ℝ) < c := by positivity
  have hhalf : 2 * (c : ℝ) * (1 / (4 * c)) = 1 / 2 := by
    field_simp
    ring
  have hbound := h.integrable_exp_mul_sq_and_integral_le (s := 1 / (4 * c))
    (by positivity) (by rw [hhalf]; norm_num)
  simpa only [hhalf, one_div_mul_eq_div, show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num,
    Real.sqrt_inv, inv_inv] using hbound

/-- At `s = 1 / (4 * c)`, the square-exponential bound adapted from TauCeti is `√2`. -/
theorem HasSubgaussianMGF.lintegral_exp_sq_div_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / (4 * c))) ∂μ ≤ ENNReal.ofReal (√2) := by
  obtain ⟨hi, hle⟩ := h.integrable_exp_sq_div_and_integral_le hc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **The centered square of a sub-Gaussian variable is sub-exponential.** If `X` has a
sub-Gaussian mgf with parameter `c` under a probability measure `μ`, then `X ^ 2 - 𝔼 X ^ 2` has a
sub-exponential mgf with parameters `(800 c ^ 2, 8 c)`. -/
theorem HasSubgaussianMGF.hasSubexponentialMGF_sq_sub_integral [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    HasSubexponentialMGF (fun ω => X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) (800 * (c : ℝ) ^ 2) (8 * c) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hX0 : X =ᵐ[μ] 0 :=
      ae_eq_zero_of_hasSubgaussianMGF_zero (by simpa using h)
    have hsq : ∫ ω', X ω' ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => 0) (hX0.mono fun ω hω => by simp [hω])]
      simp
    have h0 : HasSubexponentialMGF (fun ω => X ω ^ 2 - ∫ ω', X ω' ^ 2 ∂μ) 0 0 μ := by
      refine (HasSubexponentialMGF.zero (b := 0) (μ := μ)).congr ?_
      filter_upwards [hX0] with ω hω
      simp [hω, hsq]
    exact h0.mono (by simp) (by simp)
  have hc0 : (0 : ℝ) < c := by positivity
  obtain ⟨hEi, hEv⟩ := h.integrable_exp_sq_div_and_integral_le hc
  have hsqi : Integrable (fun ω => X ω ^ 2) μ := by simpa using (h.memLp 2).integrable_sq
  set m : ℝ := ∫ ω', X ω' ^ 2 ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun ω => sq_nonneg _
  have hmc : m ≤ c := h.integral_sq_le
  have hYi : Integrable (fun ω => X ω ^ 2 - m) μ := hsqi.sub (integrable_const m)
  have hY0 : ∫ ω, (X ω ^ 2 - m) ∂μ = 0 := by
    rw [integral_sub hsqi (integrable_const m), integral_const]; simp [hm]
  have hmeasY : AEStronglyMeasurable (fun ω => X ω ^ 2 - m) μ := hYi.aestronglyMeasurable
  have hexpmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω => Real.exp (t * (X ω ^ 2 - m))) μ :=
    fun t => Real.continuous_exp.comp_aestronglyMeasurable (hmeasY.const_mul t)
  have hint : ∀ t : ℝ, 8 * (c : ℝ) * |t| ≤ 1 →
      Integrable (fun ω => Real.exp (t * (X ω ^ 2 - m))) μ := fun t ht => by
    refine Integrable.mono' (hEi.const_mul 2) (hexpmeas t) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (exp_mul_sq_sub_le_and_le hc0 hm0 hmc ht).2
  refine ⟨fun t ht => hint t ht, fun t ht => ?_⟩
  have hbound : Integrable (fun ω => 1 + t * (X ω ^ 2 - m) +
      148 * t ^ 2 * c ^ 2 * Real.exp (X ω ^ 2 / (4 * c))) μ :=
    ((integrable_const (1 : ℝ)).add (hYi.const_mul t)).add (hEi.const_mul _)
  calc mgf (fun ω => X ω ^ 2 - m) μ t
      = ∫ ω, Real.exp (t * (X ω ^ 2 - m)) ∂μ := rfl
    _ ≤ ∫ ω, (1 + t * (X ω ^ 2 - m) +
        148 * t ^ 2 * c ^ 2 * Real.exp (X ω ^ 2 / (4 * c))) ∂μ :=
        integral_mono (hint t ht) hbound fun ω => (exp_mul_sq_sub_le_and_le hc0 hm0 hmc ht).1
    _ = 1 + 148 * t ^ 2 * c ^ 2 * ∫ ω, Real.exp (X ω ^ 2 / (4 * c)) ∂μ := by
        have h1 : Integrable (fun ω => 1 + t * (X ω ^ 2 - m)) μ :=
          (integrable_const (1 : ℝ)).add (hYi.const_mul t)
        have h2 : Integrable (fun ω => 148 * t ^ 2 * c ^ 2 * Real.exp (X ω ^ 2 / (4 * c))) μ :=
          hEi.const_mul _
        rw [integral_add h1 h2, integral_add (integrable_const (1 : ℝ)) (hYi.const_mul t),
          integral_const_mul, integral_const_mul, hY0]
        simp
    _ ≤ 1 + 148 * t ^ 2 * c ^ 2 * (3 / 2) := by
        gcongr
        exact hEv.trans (by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    _ ≤ Real.exp (800 * c ^ 2 * t ^ 2 / 2) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (c : ℝ))]

/-- **Bernstein tail for sums of centered squares.** Let `Z i`, `i ∈ J`, be independent
sub-Gaussian variables with common parameter `c`. Then for every real `s`
`ℙ(s ≤ |∑ i ∈ J, (Z i ^ 2 - 𝔼 Z i ^ 2)|) ≤ 2 exp (-min (s ^ 2 / (1600 c ^ 2 |J|)) (s / (16 c)))`
(for `s < 0` the right-hand side is at least `2`).
No identical distribution is needed. -/
theorem HasSubgaussianMGF.measureReal_abs_sum_sq_sub_integral_ge_le [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} {c : ℝ≥0} (h_indep : iIndepFun Z μ)
    (h : ∀ i, HasSubgaussianMGF (Z i) c μ) (J : Finset ι) (s : ℝ) :
    μ.real {ω | s ≤ |∑ i ∈ J, (Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ)|} ≤
      2 * Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
        (s / (2 * (8 * (c : ℝ))))) := by
  rcases lt_or_ge s 0 with hs0 | hs
  · -- for `s < 0` the right-hand side is at least `2`
    have h2 : 1 ≤ Real.exp (-min (s ^ 2 / (2 * (J.card * (800 * (c : ℝ) ^ 2))))
        (s / (2 * (8 * (c : ℝ))))) := by
      refine Real.one_le_exp (neg_nonneg.2 ((min_le_right _ _).trans ?_))
      exact div_nonpos_of_nonpos_of_nonneg hs0.le (by positivity)
    calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ _ := by linarith
  have hind : iIndepFun (fun i ω => Z i ω ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ) μ :=
    h_indep.comp (fun i x => x ^ 2 - ∫ ω', Z i ω' ^ 2 ∂μ) fun i =>
      (measurable_id.pow_const 2).sub_const _
  have hsum := HasSubexponentialMGF.sum_of_iIndepFun (b := 8 * (c : ℝ)) hind (V := fun _ => 800 *
    (c : ℝ) ^ 2) J fun i _ => (h i).hasSubexponentialMGF_sq_sub_integral
  have := hsum.measure_abs_ge_le hs
  simpa only [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul] using this

end ProbabilityTheory
