/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelFreeEntropyVariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RegularOutputChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelLipschitz

/-!
# Bounds for generalized linear models that are uniform in the size

Let the output channel be regular and the prior bounded, and consider generalized linear models
with at most `A * n` observations, where `n` is the number of coordinates of the signal. The
variance of the log-partition function is at most a constant times `n`, and the free entropy per
coordinate is Lipschitz in the variances of the noises and in the strength of the side channel. The
constants do not depend on the size of the model.

## Main definitions

* `ProbabilityTheory.glmSideFreeEntropy`: the free entropy of a generalized linear model with
  Gaussian noise in the input of the channel and a Gaussian side channel.

## Main results

* `ProbabilityTheory.IsRegularOutputChannel.exists_forall_variance_log_glmPartition_le`: the
  variance of the log-partition function.
* `ProbabilityTheory.IsRegularOutputChannel.exists_forall_abs_glmSideFreeEntropy_sub_le`: the
  Lipschitz bound.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 4.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ → ℝ} {C m M : Y → ℝ}
  {μ : Measure ℝ} {A B : ℝ}

/-- The free entropy of a generalized linear model with Gaussian noise and a side channel. The
entries of the design have the standard deviation `φ`. The input of the channel contains a known
noise of standard deviation `c` and a hidden noise of standard deviation `σ`. The side channel
shows the signal times `d` with standard Gaussian noise. -/
noncomputable def glmSideFreeEntropy (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : ℝ :=
  ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
    glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g) *
      log (glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g))
      ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν

theorem glmSideFreeEntropy_def (κ ι : Type*) [Fintype κ] [Fintype ι] (μ : Measure ℝ)
    (ν : Measure Y) (f : Y → ℝ → ℝ) (φ c d σ : ℝ) : glmSideFreeEntropy κ ι μ ν f φ c d σ =
      ∫ y : κ → Y, ∫ g : (κ × ι) ⊕ κ ⊕ ι → ℝ,
        glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g) *
          log (glmPartition μ (glmProductLikelihood f y) (glmParam φ c d σ g))
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂Measure.pi fun _ => ν := (rfl)

namespace IsRegularOutputChannel

variable [SigmaFinite ν] [IsProbabilityMeasure μ] (hf : IsRegularOutputChannel ν f C m M)
include hf

/-- **The variance of the log-partition function is of the order of the size.** The constant `V`
depends on the channel, on the prior, on the bound `A` of the number of observations per coordinate
of the signal, and on the bound `D` of the strength of the side channel. -/
theorem exists_forall_variance_log_glmPartition_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {D : ℝ}
    (hD : 0 ≤ D) : ∃ V, 0 ≤ V ∧ ∀ (κ ι : Type*) [Fintype κ] [Fintype ι],
      (Fintype.card κ : ℝ) ≤ A * Fintype.card ι →
      ∀ φ c d σ : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 → d ^ 2 ≤ D →
        MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
          log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
          (glmJointLaw ν f μ φ c d σ) ∧
        Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
          log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
          glmJointLaw ν f μ φ c d σ] ≤ V * Fintype.card ι := by
  have hB0 : 0 ≤ B := hB.exists.elim fun x hx => (abs_nonneg x).trans hx
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, M y * (|log (m y)| + |log (M y)|) ^ 2 ∂ν := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun y =>
    mul_nonneg (hf.upper_pos y).le (sq_nonneg _)
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg fun y => by
    have h1 := hf.upper_pos y
    have h2 := hf.derivBound_nonneg y
    positivity
  have hv := variance_nonneg id μ
  refine ⟨A * I + (D * B ^ 2 + (D * B + A * (B * J)) ^ 2 * Var[id; μ]), by positivity,
    fun κ ι _ _ hκ φ c d σ hφ hd => ?_⟩
  have h := memLp_and_variance_log_glmPartition_le (κ := κ) (ι := ι) hB hf.measurable_density
    hf.measurable_lower hf.measurable_upper hf.hasLogBoundedDerivs hf.lower_pos hf.mem_Icc
    hf.integral_eq_one hf.integrable_mul_sq_log hf.integrable_mul_log hf.integrable_derivBound_mul
    φ c d σ
  rw [← hI, ← hJ] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 : (Fintype.card κ : ℝ) * φ ^ 2 ≤ A :=
    (mul_le_mul_of_nonneg_right hκ (sq_nonneg φ)).trans (by
      rw [mul_assoc]; exact mul_le_of_le_one_right hA hφ)
  have h2 : |d| * B * |d| + Fintype.card κ * (φ ^ 2 * B * J) ≤ D * B + A * (B * J) := by
    have h3 : |d| * B * |d| = d ^ 2 * B := by rw [← sq_abs d]; ring
    have h4 : Fintype.card κ * (φ ^ 2 * B * J) = Fintype.card κ * φ ^ 2 * (B * J) := by ring
    rw [h3, h4]
    exact add_le_add (mul_le_mul_of_nonneg_right hd hB0)
      (mul_le_mul_of_nonneg_right h1 (mul_nonneg hB0 hJ0))
  have h5 : (|d| * B) ^ 2 ≤ D * B ^ 2 := by
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg B)
  calc _ ≤ A * Fintype.card ι * I + Fintype.card ι *
        (D * B ^ 2 + (D * B + A * (B * J)) ^ 2 * Var[id; μ]) :=
        add_le_add (mul_le_mul_of_nonneg_right hκ hI0) (mul_le_mul_of_nonneg_left
          (add_le_add h5 (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) h2 2) hv)) (Nat.cast_nonneg _))
    _ = _ := by ring

/-- **The free entropy per coordinate is Lipschitz in the variances, uniformly in the size.** The
numbers `a` and `e` are the variances of the known and of the hidden noise, and `b` is the strength
of the side channel. -/
theorem exists_forall_abs_glmSideFreeEntropy_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hA : 0 ≤ A) {D : ℝ}
    (hD : 0 ≤ D) : ∃ L, 0 ≤ L ∧ ∀ (κ ι : Type*) [Fintype κ] [Fintype ι],
      (Fintype.card κ : ℝ) ≤ A * Fintype.card ι → ∀ φ : ℝ, Fintype.card ι * φ ^ 2 ≤ 1 →
      ∀ a a' b b' e e' : ℝ, 0 ≤ a → 0 ≤ a' → b ∈ Icc 0 D → b' ∈ Icc 0 D → 0 ≤ e → 0 ≤ e' →
        |glmSideFreeEntropy κ ι μ ν f φ √a' √b' √e' - glmSideFreeEntropy κ ι μ ν f φ √a √b √e| ≤
          Fintype.card ι * (L * (|a' - a| + |b' - b| + |(a' + e') - (a + e)|)) := by
  obtain ⟨V, hV0, hV⟩ := hf.exists_forall_variance_log_glmPartition_le hB hA hD
  have hM (y : Y) := (hf.upper_pos y).le
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ y, C y ^ 2 * M y ∂ν := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ y, (1 + C y) ^ 2 * M y ∂ν := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hM y)
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hM y)
  refine ⟨A * I + B ^ 2 + √(A * J * V), by positivity,
    fun κ ι _ _ hκ φ hφ a a' b b' e e' ha ha' hb hb' he he' => ?_⟩
  have h := abs_integral_integral_mul_log_glm_sub_le (κ := κ) (ι := ι) hB hf.measurable_density
    hf.measurable_derivBound hf.measurable_upper hf.hasLogBoundedDerivs hf.lower_pos hf.mem_Icc
    hf.integral_eq_one hf.integrable_sq_mul (fun c d σ hd => hV κ ι hκ φ c d σ hφ hd)
    ha ha' hb hb' he he'
  rw [← hI, ← hJ] at h
  rw [glmSideFreeEntropy_def, glmSideFreeEntropy_def]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : √(Fintype.card κ * J * (V * Fintype.card ι)) ≤ Fintype.card ι * √(A * J * V) := by
    rw [← sqrt_sq hn, ← sqrt_mul (sq_nonneg _), sqrt_sq hn]
    refine sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hJ0)
      (by positivity)).trans_eq (by ring))
  have h2 : Fintype.card κ * I ≤ Fintype.card ι * (A * I) :=
    (mul_le_mul_of_nonneg_right hκ hI0).trans_eq (by ring)
  refine h.trans ((half_le_self (by positivity)).trans ?_)
  calc _ ≤ |a' - a| * (Fintype.card ι * (A * I)) + |b' - b| * (Fintype.card ι * B ^ 2) +
        |(a' + e') - (a + e)| * (Fintype.card ι * √(A * J * V)) := by gcongr
    _ = Fintype.card ι * (|a' - a| * (A * I) + |b' - b| * B ^ 2 +
        |(a' + e') - (a + e)| * √(A * J * V)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hn
      have e1 : 0 ≤ A * I := by positivity
      have e2 := sq_nonneg B
      have e3 := sqrt_nonneg (A * J * V)
      rw [mul_add, mul_add]
      refine add_le_add (add_le_add ?_ ?_) ?_ <;> rw [mul_comm] <;>
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end IsRegularOutputChannel

end ProbabilityTheory
