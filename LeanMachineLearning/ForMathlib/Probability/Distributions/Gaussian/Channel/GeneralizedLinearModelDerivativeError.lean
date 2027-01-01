/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelRemainder
public import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelReplica
import LeanMachineLearning.ForMathlib.Probability.Moments.ProductScore
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelScore

/-!
# The error of the derivative of the free entropy of a generalized linear model

Along the adaptive interpolation the derivative of the free entropy is `n * r * q / 2` up to an
error, where `q` and `r` are the derivatives of the variance of the known noise and of the strength
of the side channel. The error has two parts. The first part is small if the overlap of two samples
of the posterior law is close to `q`. The second part is of the order of the square root of the
number of observations, if the variance of the log-partition function is of the order `n`. So both
are small compared to `n`.

## Main results

* `ProbabilityTheory.integral_integral_glmPartition_eq_one`: the mean of the partition function.
* `ProbabilityTheory.integral_sq_sum_sq_add_mul_glmProductLikelihood_le`: the second moment of the
  weight in the bound of the overlap term.
* `ProbabilityTheory.abs_integral_integral_glmEntropyDeriv_sub_le`: the bound of the error.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Propositions 3 and 5.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

local notation "γ" => Measure.pi fun _ : (κ × ι) ⊕ κ ⊕ ι => gaussianReal 0 1

variable [SigmaFinite ν] {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

/-- The mean of the partition function with respect to the reference law of the observations is
one. -/
theorem integral_integral_glmPartition_eq_one (hfm : Measurable (Function.uncurry f))
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (hM : Integrable M ν)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) (φ c d σ : ℝ) :
    ∫ y, ∫ g, glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g) ∂γ
      ∂Measure.pi (fun _ : κ => ν) = 1 := by
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hm hf
  have h2 (u : (κ → ℝ) × ℝ) :
      ∫ y, glmProductLikelihood f y u ∂Measure.pi (fun _ : κ => ν) = exp u.2 := by
    simp only [glmProductLikelihood_def, integral_mul_const]
    rw [integral_fintype_prod_eq_prod (fun k y => f y (u.1 k))]
    simp [h1]
  have key (a : ℝ) : ∫ y, a * ∫ g, glmPartition μ (glmProductLikelihood f y)
      (glmParam φ c d σ g) ∂γ ∂Measure.pi (fun _ : κ => ν) ≤ a :=
    integral_mul_integral_glmPartition_le (Ψ := fun _ => a) (measurable_glmProductLikelihood hfm)
      (fun y u => (mul_nonneg (Finset.prod_nonneg fun k _ => (hm (y k)).le)
        (exp_pos _).le).trans (hh y u).1)
      (fun y u => (hh y u).2) measurable_const ((Integrable.fintype_prod fun _ => hM).const_mul a)
      (fun u => by rw [integral_const_mul, h2]) φ c d σ
  have h3 := key 1
  have h4 := key (-1)
  simp only [integral_const_mul, one_mul] at h3 h4
  linarith

omit [SigmaFinite ν] in
private theorem integrable_sq_mul_sq {C M : Y → ℝ} {g : Y → ℝ} (hCm : Measurable C)
    (hgm : Measurable g) (hg : ∀ y, 0 ≤ g y) (hgM : ∀ y, g y ≤ M y)
    (hi4 : Integrable (fun y => C y ^ 4 * M y) ν) :
    Integrable (fun y => (C y ^ 2) ^ 2 * g y) ν ∧
      ∫ y, (C y ^ 2) ^ 2 * g y ∂ν ≤ ∫ y, C y ^ 4 * M y ∂ν := by
  have hb (y : Y) : (C y ^ 2) ^ 2 * g y ≤ C y ^ 4 * M y := by
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (hgM y) ((even_two_mul 2).pow_nonneg _)
  have h2 : Integrable (fun y => (C y ^ 2) ^ 2 * g y) ν :=
    hi4.mono' (((hCm.pow_const 2).pow_const 2).mul hgm).aestronglyMeasurable (.of_forall fun y =>
      (norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg y))).trans_le (hb y))
  exact ⟨h2, integral_mono h2 hi4 hb⟩

/-- **The second moment of the weight in the overlap term.** The sum `∑ k, C (y k) ^ 2` plus a
constant `a` has, for all inputs, a second moment of at most
`2 * (|κ| ^ 2 * ∫ C ^ 4 * M + a ^ 2)`. -/
theorem integral_sq_sum_sq_add_mul_glmProductLikelihood_le (hCm : Measurable C)
    (hfm : Measurable (Function.uncurry f)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi4 : Integrable (fun y => C y ^ 4 * M y) ν) (a : ℝ) (u : (κ → ℝ) × ℝ) :
    ∫ y, (∑ k, C (y k) ^ 2 + a) ^ 2 * glmProductLikelihood f y u ∂Measure.pi (fun _ => ν) ≤
      2 * ((Fintype.card κ) ^ 2 * ∫ y, C y ^ 4 * M y ∂ν + a ^ 2) * exp u.2 := by
  have h2 (k : κ) := integrable_sq_mul_sq hCm (hfm.of_uncurry_right (y := u.1 k))
    (fun y => (hm y).le.trans (hf y _).1) (fun y => (hf y _).2) hi4
  have h3 := (integrable_and_integral_sq_sum_add_mul_prod_le (ν := fun _ : κ => ν)
    (f := fun k y => f y (u.1 k)) (w := fun _ y => C y ^ 2) (fun k y => (hm y).le.trans (hf y _).1)
    (fun k => .of_integral_ne_zero (by simp [h1])) (fun _ => hCm.pow_const 2) (fun k => (h2 k).1)
    a).2 fun k => h1 _
  simp only [glmProductLikelihood_def, ← mul_assoc, integral_mul_const]
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (exp_pos _).le
  have h4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => (h2 k).2
  rw [Finset.card_univ, nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  linarith

omit [SigmaFinite ν] in
/-- The bound of an integral of the form `-T₁ / 2 + G + T₃ / 2` from bounds of the squares of the
integrals of `T₁` and `T₃`. -/
private theorem abs_integral_integral_sub_le_of_eq {X : Type*} [MeasurableSpace X] {P : Measure Y}
    {Q : Measure X} [SFinite P] [SFinite Q] {F T₃ : Y → X → ℝ} {T₁ G : Y × X → ℝ} {c K₁ K₃ : ℝ}
    (hF : ∀ y x, F y x = -T₁ (y, x) / 2 + G (y, x) + T₃ y x / 2)
    (iF : Integrable (fun z : Y × X => F z.1 z.2) (P.prod Q)) (i₁ : Integrable T₁ (P.prod Q))
    (iG : Integrable G (P.prod Q)) (hG : ∫ z, G z ∂P.prod Q = c)
    (h₁ : (∫ z, T₁ z ∂P.prod Q) ^ 2 ≤ K₁)
    (h₃ : (∫ y, ∫ x, T₃ y x ∂Q ∂P) ^ 2 ≤ K₃) :
    |∫ y, ∫ x, F y x ∂Q ∂P - c| ≤ √K₁ / 2 + √K₃ / 2 := by
  have i₃ : Integrable (fun z : Y × X => T₃ z.1 z.2) (P.prod Q) :=
    ((iF.fun_add (i₁.div_const 2)).sub iG |>.const_mul 2).congr (.of_forall fun z => by
      simp only [Pi.sub_apply, hF]
      ring)
  rw [← integral_prod _ i₃] at h₃
  have e : ∫ y, ∫ x, F y x ∂Q ∂P =
      -(∫ z, T₁ z ∂P.prod Q) / 2 + c + (∫ z : Y × X, T₃ z.1 z.2 ∂P.prod Q) / 2 := by
    rw [← integral_prod _ iF, ← hG, ← integral_neg]
    simp only [← integral_div]
    rw [← integral_add (i₁.fun_neg.div_const 2) iG,
      ← integral_add ((i₁.fun_neg.div_const 2).fun_add iG) (i₃.div_const 2)]
    simp only [hF]
  have a₁ := abs_le_sqrt h₁
  have a₃ := abs_le_sqrt h₃
  rw [e, abs_le]
  rw [abs_le] at a₁ a₃
  constructor <;> linarith

/-- **The error of the derivative of the free entropy.** In the adaptive interpolation let `q` and
`r` be the derivatives of the variance of the known noise and of the strength of the side channel.
The derivative of the free entropy differs from `n * r * q / 2` by two terms. The first one contains
the second moment of the overlap minus `q`, and the second one the variance of the log-partition
function. -/
theorem abs_integral_integral_glmEntropyDeriv_sub_le [DecidableEq κ] [Nonempty ι]
    (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfm : Measurable (Function.uncurry f)) (hCm : Measurable C)
    (hMm : Measurable M) (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi : Integrable (fun y => (1 + C y) ^ 2 * (M y * (1 + |log (m y)| + |log (M y)|))) ν)
    (hi4 : Integrable (fun y => C y ^ 4 * M y) ν) (φ c d σ q r : ℝ)
    (hL : MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
        (glmJointLaw ν f μ φ c d σ)) :
    |∫ y, ∫ g, glmEntropyDeriv μ (glmProductLikelihood f y) (-(2 * (Fintype.card ι : ℝ))⁻¹)
        (q / 2) (r / 2) ((∫ x, x ^ 2 ∂μ - q) / 2) (glmParam φ c d σ g) ∂γ
          ∂Measure.pi (fun _ : κ => ν) - Fintype.card ι * r * q / 2| ≤
      √((∫ p, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p.2.1.1 i * p.2.2.1 i - q) ^ 2 *
          twoSampleDensity 𝒫 (fun (z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ)) ξ =>
            glmProductLikelihood f z.1 (glmStatistic ξ.1 ξ.2 (glmParam φ c d σ z.2))) p
              ∂((Measure.pi fun _ => ν).prod γ).prod (Measure.prod 𝒫 𝒫)) *
        (2 * ((Fintype.card κ) ^ 2 * ∫ y, C y ^ 4 * M y ∂ν + (Fintype.card ι * |r|) ^ 2))) / 2 +
      √((Fintype.card κ * ∫ y, (1 + C y) ^ 2 * M y ∂ν) *
        ((Fintype.card ι : ℝ)⁻¹ * Var[fun x => x ^ 2; μ]) *
        Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
          log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
          glmJointLaw ν f μ φ c d σ]) / 2 := by
  have hM0 (y : Y) : 0 < M y := (hm y).trans_le ((hf y 0).1.trans (hf y 0).2)
  have hC (y : Y) := (H y).nonneg
  have hh := glmProductLikelihood_mem_Icc (κ := κ) hm hf
  have hhm := measurable_glmProductLikelihood (κ := κ) hfm
  have hm' (y : κ → Y) : 0 < ∏ k, m (y k) := Finset.prod_pos fun k _ => hm _
  have H' (y : κ → Y) : HasLogBoundedDerivs (glmProductLikelihood f y)
      ((5 * ∏ k, (1 + 4 * C (y k)) - 1) / 2) := hasLogBoundedDerivs_prod_mul_exp fun k => H (y k)
  have hJ : Integrable (fun y => (1 + C y) ^ 2 * M y) ν :=
    hi.mono' (((hCm.const_add 1).pow_const 2).mul hMm).aestronglyMeasurable (.of_forall fun y => by
      rw [norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM0 y).le)]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hM0 y).le ?_) (sq_nonneg _)
      linarith [abs_nonneg (log (m y)), abs_nonneg (log (M y))])
  have hM : Integrable M ν := hJ.mono' hMm.aestronglyMeasurable (.of_forall fun y => by
    rw [norm_of_nonneg (hM0 y).le]
    exact le_mul_of_one_le_left (hM0 y).le (one_le_pow₀ (by linarith [hC y])))
  -- the overlap term
  obtain ⟨i1, b1⟩ := sq_integral_overlap_sub_mul_le (κ := κ) (ι := ι) (q := q) (r := r)
    (c := fun y : κ → Y => ∑ k, C (y k) ^ 2)
    (K := 2 * ((Fintype.card κ) ^ 2 * ∫ y, C y ^ 4 * M y ∂ν + (Fintype.card ι * |r|) ^ 2)) hB hhm
    (fun y => (H' y).contDiff.differentiable two_ne_zero) hm' hh (by fun_prop)
    (fun y => Finset.sum_nonneg fun k _ => sq_nonneg _)
    (abs_sum_fderiv_glmProductLikelihood_mul_le H) (.fintype_prod fun _ => hM)
    (integrable_and_integral_sq_sum_add_mul_prod_le (w := fun _ y => C y ^ 2)
      (fun _ y => (hM0 y).le) (fun _ => hM) (fun _ => hCm.pow_const 2)
      (fun _ => (integrable_sq_mul_sq hCm hMm (fun y => (hM0 y).le) (fun y => le_rfl) hi4).1) _).1
    (integral_sq_sum_sq_add_mul_glmProductLikelihood_le hCm hfm hm hf h1 hi4 _) φ c d σ
  -- the remainder
  have b3 := sq_integral_log_glmPartition_add_one_mul_le hB hfm H (fun y s => (hf y s).2) h1 hJ
    φ c d σ hL
  have i2 := integrable_mul_glmPartition_glmParam (κ := κ) (ι := ι) (Ψ := fun _ : κ → Y =>
    Fintype.card ι * r * q / 2) hB hhm (fun y => (H' y).contDiff.continuous) hm' hh measurable_const
      ((Integrable.fintype_prod fun _ => hM).const_mul _) φ c d σ
  have i0 := integrable_glmEntropyDeriv_glmParam (ι := ι) hB hhm H' hm' hh
    (glm_product_bound_le hC hm hM0)
    ((Integrable.fintype_prod fun _ => hi.const_mul 16).const_mul 25)
    (-(2 * (Fintype.card ι : ℝ))⁻¹) (q / 2) (r / 2) ((∫ x, x ^ 2 ∂μ - q) / 2) φ c d σ
  have e2 : ∫ z : (κ → Y) × ((κ × ι) ⊕ κ ⊕ ι → ℝ), Fintype.card ι * r * q / 2 *
      glmPartition μ (glmProductLikelihood f z.1) (glmParam φ c d σ z.2)
        ∂(Measure.pi fun _ => ν).prod γ = Fintype.card ι * r * q / 2 := by
    rw [integral_prod _ i2]
    simp only [integral_const_mul, integral_integral_glmPartition_eq_one hfm hm hf hM h1, mul_one]
  exact abs_integral_integral_sub_le_of_eq (fun y g => by
    rw [glmEntropyDeriv_interpolation_eq hB (H' y) (hm' y).le
      (Finset.prod_nonneg fun k _ => (hM0 (y k)).le) (hh y)]
    ring) i0 i1 i2 e2 b1 b3

end ProbabilityTheory
