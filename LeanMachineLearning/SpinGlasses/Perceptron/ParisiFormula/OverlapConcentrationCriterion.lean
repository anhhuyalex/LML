/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.OverlapConcentrationLowDensity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricEquation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryNecessity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import LeanMachineLearning.ForMathlib.Analysis.DensityOneConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.DensityOneGoodSets
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FamilyRestoredCovariance
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.LimitingOverlapMinimizer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# Concentration of the overlap and the criterion for replica symmetry

Consider the perturbed Ising perceptron with a smooth activation of compact support. This file
relates the concentration of the overlap of two replicas at a constant `c` to the constant path `c`
in the variational formula, and to the criterion for replica symmetry with one variable.

If the overlap concentrates at `c`, then `c < 1`, and the constant path `c` is a minimizer. The
minimizer need not be unique, and the activation need not be convex. It is enough that the overlap
concentrates along sizes that do not have density zero, at parameters of the perturbation whose
probability does not tend to zero. The criterion and both replica-symmetric equations follow.

For the opposite direction the minimizer must be unique. If all minimizers agree almost everywhere,
then the overlap concentrates at `c` if and only if the constant path `c` is a minimizer. At a small
density of patterns, the criterion is also sufficient, and it is equivalent to the second
replica-symmetric equation.

The theorems on convex activations cannot be combined with these statements. A convex function with
compact support is zero, by `ConvexOn.eq_zero_of_hasCompactSupport`.

## Main results

* `SpinGlasses.perceptronParisiValue_eq_const_of_tendsto_integral_sq_overlap_sub`: concentration at
  `c` implies that the constant path `c` is a minimizer.
* `SpinGlasses.exists_field_of_tendsto_integral_sq_overlap_sub`: it implies the two
  replica-symmetric equations and the criterion.
* `SpinGlasses.exists_sizes_forall_tendsto_integral_sq_overlap_sub_iff`: the equivalence if the
  minimizer is unique.
* `SpinGlasses.exists_forall_tfae_tendsto_integral_sq_overlap_sub`: the equivalence with the
  criterion at a small density of patterns.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α c : ℝ} {M : ℕ → ℕ} {s x : ℕ → ℝ}

/-- **If the overlap concentrates at `c`, the constant path `c` is a minimizer.** Let `f` be three
times continuously differentiable with compact support, and consider the perturbed Ising perceptron
as in `exists_sizes_forall_limiting_overlap_isMinimizer`. Let `A` be a set of sizes that does not
have density zero, and let `S n` be sets of parameters whose probability is at least `ε > 0` for
large `n ∈ A`. Suppose that the mean of `(R₁₂ - c)²` for two replicas tends to `0` along `A`, for
all parameters `y n ∈ S n`. Then `c ∈ [0, 1)`, and the constant path `c` attains the infimum in the
variational formula. The minimizer need not be unique. -/
theorem perceptronParisiValue_eq_const_of_tendsto_integral_sq_overlap_sub
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {A : Set ℕ}
    (hA : ¬ Tendsto (fun N : ℕ => ((A ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0))
    {S : ℕ → Set (ℕ → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ᶠ n in atTop ⊓ 𝓟 A, ε ≤ uniformParameters[ℕ].real (S n))
    (h : ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 A, y n ∈ S n) →
      Tendsto (fun n => ∫ R, (R 0 1 - c) ^ 2 ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n])
        (atTop ⊓ 𝓟 A) (𝓝 0)) :
    c ∈ Ico 0 1 ∧ (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hm := hf.continuous.measurable
  obtain ⟨J, hJ, S', hS', hS1', h'⟩ := exists_sizes_forall_limiting_overlap_isMinimizer hx hxα
    hMx hf hfc hs hst hs4 hs2
  have : (atTop ⊓ 𝓟 (A ∩ J) : Filter ℕ).NeBot := frequently_mem_iff_neBot.1
    (Nat.frequently_atTop_iff_infinite.2 (infinite_inter_of_compl_density_zero hA hJ))
  -- parameters that are good for both statements
  obtain ⟨y, hy⟩ := exists_eventually_mem_and_mem hε hS hS' hS1' J
  -- a limit of the overlap laws, and its quantile path
  have hpm (n : ℕ) := (isProbabilityMeasure_familyOverlapLaw_and_ae_mem (f := fun _ : Unit => f)
    (fun _ => hm) n (fun _ : Fin (M n) => ()) (s n) (y n)).1
  obtain ⟨Γ, hΓ⟩ := exists_tendsto_ultrafilter_overlapArray
    (U := Ultrafilter.of (atTop ⊓ 𝓟 (A ∩ J) : Filter ℕ)) (Λ := fun n => ⟨_, hpm n⟩) fun n => rfl
  have hU := Ultrafilter.of_le (atTop ⊓ 𝓟 (A ∩ J) : Filter ℕ)
  obtain ⟨hgg, hmin⟩ := h' y (eventually_inf_principal.2 (hy.mono fun n h => h.2))
    (hU.trans (inf_le_inf_left _ (principal_mono.2 inter_subset_right))) hΓ fun n => rfl
  obtain ⟨p, hp⟩ := exists_isQuantilePath hgg
  have hpc : ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u = c := by
    refine ae_eq_of_integral_sq_sub_nonpos hp.isMonotonePath (hp.integral_sq_sub_eq c ▸ ?_)
    exact (tendsto_nhds_unique (tendsto_integral_sq_overlap_sub hm hΓ (fun n => rfl) c)
      ((h y (eventually_inf_principal.2 (hy.mono fun n h => h.1))).mono_left
        (hU.trans (inf_le_inf_left _ (principal_mono.2 inter_subset_left))))).le
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨hc, h1, h2⟩ := hp.isMonotonePath.mem_Icc_and_eq_const_of_ae_eq hm
    (isBigO_one_add_abs_of_forall_abs_le hB) hpc
  have hv := hmin p hp
  rw [h1, h2] at hv
  refine ⟨⟨hc.1, hc.2.lt_of_ne ?_⟩, hv.symm⟩
  rintro rfl
  rw [isingEntropy_const_one, EReal.coe_add_top] at hv
  exact EReal.coe_ne_top _ hv.symm

/-- **If the overlap concentrates at `c`, then the replica-symmetric equations and the criterion
hold.** In the situation of `perceptronParisiValue_eq_const_of_tendsto_integral_sq_overlap_sub`,
there is `r ≥ 0` with `c = 𝔼 tanh² (√r Z)` and `r = α g(c)`, and for each `v ∈ [0, 1)` there is
`t ≥ 0` with `α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`. The number `r` is determined by `c`,
by `strictMonoOn_integral_tanh_sq_sqrt`. -/
theorem exists_field_of_tendsto_integral_sq_overlap_sub
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {A : Set ℕ}
    (hA : ¬ Tendsto (fun N : ℕ => ((A ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0))
    {S : ℕ → Set (ℕ → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ᶠ n in atTop ⊓ 𝓟 A, ε ≤ uniformParameters[ℕ].real (S n))
    (h : ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 A, y n ∈ S n) →
      Tendsto (fun n => ∫ R, (R 0 1 - c) ^ 2 ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n])
        (atTop ⊓ 𝓟 A) (𝓝 0)) :
    ∃ r, 0 ≤ r ∧ c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      r = α * oneJumpSecondMoment f 1 c c ∧
      ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
        (∫ s in r..t, fieldSecondMoment r s) ≤ t * v := by
  have hα := ge_of_tendsto' hxα fun n => sub_nonneg.2 (hx n.le_succ)
  obtain ⟨hc, hP⟩ := perceptronParisiValue_eq_const_of_tendsto_integral_sq_overlap_sub hx hxα hMx
    hf hfc hs hst hs4 hs2 hA hε hS h
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq hc
  have hr0 : 0 ≤ r := hc.1.trans hcr
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hC := forall_exists_le_of_perceptronParisiValue_eq_const hf.continuous.measurable
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hB) hα hr0 hr.symm hP
  exact ⟨r, hr0, hr.symm, eq_mul_oneJumpSecondMoment_of_forall_exists_le hf.continuous.measurable
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hB) hr0 (.inr hα) hr.symm hC, hC⟩

/-- **The overlap concentrates at `c` if and only if the constant path `c` is a minimizer,** if the
minimizer is unique. Let `f` be three times continuously differentiable with compact support, and
consider the perturbed Ising perceptron as in `exists_sizes_forall_limiting_overlap_isMinimizer`.
Suppose that all minimizers in the variational formula agree almost everywhere. Then the constant
path `c ∈ [0, 1)` is a minimizer if and only if the mean of `(R₁₂ - c)²` tends to `0` along sizes of
density one, at parameters of the perturbation in sets whose probability tends to `1`. -/
theorem exists_sizes_forall_tendsto_integral_sq_overlap_sub_iff
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0))
    (huniq : ∀ p p', IsMonotonePath 1 p → IsMonotonePath 1 p' →
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α →
      ((α * monotonePathRecursion f 1 p' : ℝ) : EReal) + isingEntropy p' =
        perceptronParisiValue f α → p =ᵐ[volume.restrict (Ioo 0 1)] p') :
    (∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          Tendsto (fun n => ∫ R, (R 0 1 - c) ^ 2
            ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0)) ↔
    c ∈ Ico 0 1 ∧ (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  refine ⟨fun ⟨J, hJ, S, _, hS1, h⟩ => ?_, fun ⟨hc, hP⟩ => ?_⟩
  · exact perceptronParisiValue_eq_const_of_tendsto_integral_sq_overlap_sub hx hxα hMx hf hfc hs
      hst hs4 hs2 (not_tendsto_ncard_of_compl_density_zero hJ) one_half_pos
      ((hS1.eventually_const_le one_half_lt_one).filter_mono inf_le_left) h
  · obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
    have hp := isStepPath_const hc.1
    have hp1 : κ[c] 1 ≤ 1 := by simpa using hc.2.le
    refine exists_sizes_forall_tendsto_integral_sq_overlap_sub hx hxα hMx hf hfc hs hst hs4 hs2
      ⟨hc.1, hc.2.le⟩ fun p hpm hpP => ?_
    filter_upwards [huniq p _ hpm (hp.isMonotonePath hp1) hpP
      (by rw [monotonePathRecursion_stepPath hf.continuous.measurable
        (isBigO_one_add_abs_of_forall_abs_le hB) hp hp1, hP]),
      ae_restrict_mem measurableSet_Ioo] with u hu hu'
    rw [hu, stepPath_const c hu'.1.le]

/-- **At a small density, replica symmetry, the criterion and the concentration of the overlap are
equivalent.** There is `K ≥ 0` that depends only on `D` such that the following holds for all three
times continuously differentiable `f` with compact support and derivatives of the orders `0` to `3`
of absolute value at most `D`, and for all `α ≥ 0` with `α K ≤ 1`. Let `c = 𝔼 tanh² (√r Z)` with
`r ≥ 0`, and consider the perturbed Ising perceptron as in
`exists_sizes_forall_limiting_overlap_isMinimizer`. The following statements are equivalent.

1. The second replica-symmetric equation `r = α g(c)`.
2. The criterion for replica symmetry with one variable.
3. The constant path `c` is a minimizer in the variational formula.
4. The overlap of two replicas of the perturbed model concentrates at `c`, along sizes of density
  one and at parameters in sets whose probability tends to `1`.

Exactly one pair `(c, r)` satisfies them, by
`exists_unique_rs_fixed_point_and_perceptronParisiValue_eq`. The function `f` is not convex, except
for `f = 0`. -/
theorem exists_forall_tfae_tendsto_integral_sq_overlap_sub (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : ℝ → ℝ} {α c r R : ℝ} {M : ℕ → ℕ} {s x : ℕ → ℝ}, ContDiff ℝ 3 f →
      HasCompactSupport f → (∀ j ≤ 3, ∀ x, |iteratedDeriv j f x| ≤ D) → 0 ≤ α → α * K ≤ 1 →
      Monotone x → Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α) →
      (∀ n, |(M n : ℝ) - x n| ≤ R) → (∀ n, 0 ≤ s n) → Tendsto s atTop atTop →
      Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0) →
      Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0) →
      0 ≤ r → c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 →
      List.TFAE [
        r = α * oneJumpSecondMoment f 1 c c,
        ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
          (∫ s in r..t, fieldSecondMoment r s) ≤ t * v,
        (perceptronParisiValue f α : EReal) =
          ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
            isingEntropy (stepPath 1 (fun p => p) κ[c]),
        ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
          ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
            Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
            ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
              Tendsto (fun n => ∫ R, (R 0 1 - c) ^ 2
                ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0)] := by
  obtain ⟨K, hK, h⟩ := exists_unique_rs_fixed_point_and_perceptronParisiValue_eq D
  refine ⟨K + 500 * Real.exp (10 * D), by positivity, fun {f α c r R M s x} hf hfc hD hα hαK hx hxα
    hMx hs hst hs4 hs2 hr hc => ?_⟩
  have hK1 : α * K ≤ 1 := (mul_le_mul_of_nonneg_left (by simp [Real.exp_nonneg]) hα).trans hαK
  have hK2 : 500 * Real.exp (10 * D) * α ≤ 1 := by linarith [mul_nonneg hα hK]
  have hm := hf.continuous.measurable
  have hB (y : ℝ) : |f y| ≤ D := by simpa using hD 0 (by norm_num) y
  have hdiff : ∀ j < 3, Differentiable ℝ (iteratedDeriv j f) := fun j hj =>
    hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have hg := oneJumpSecondMoment_self_eq_perceptronRhat (hf.differentiable (by norm_num))
    (fun y => by simpa using hD 1 (by norm_num) y) c
  tfae_have 1 → 3 := fun h1 => ((h hdiff hD hα hK1).2 c r hc (hg ▸ h1)).2
  tfae_have 3 → 2 := forall_exists_le_of_perceptronParisiValue_eq_const hm
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hB) hα hr hc
  tfae_have 2 → 1 := eq_mul_oneJumpSecondMoment_of_forall_exists_le hm
    (abs_sub_le_mul_one_add_abs_sub_of_forall_abs_le hB) hr (.inr hα) hc
  tfae_have 4 ↔ 3 := by
    obtain ⟨c₀, -, -, hc₀⟩ := exists_const_forall_add_integral_sq_sub_le_of_abs_le hm hB hα hK2
    have hc₀' (p : ℝ → ℝ) (hp : IsMonotonePath 1 p) (hpP) : ∀ᵐ u ∂volume.restrict (Ioo 0 1),
        p u = c₀ := hp.ae_eq_const_of_add_mul_integral_sq_sub_le (f := f) (α := α) (κ := 1000⁻¹)
      (by norm_num) (by simpa only [div_eq_inv_mul] using hc₀ p hp) hpP
    refine (exists_sizes_forall_tendsto_integral_sq_overlap_sub_iff hx hxα hMx hf hfc hs hst hs4
      hs2 fun p p' hp hp' h1 h2 => ?_).trans (and_iff_right
        ⟨hc ▸ (integral_tanh_sq_sqrt_mem_Icc r).1, hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)⟩)
    filter_upwards [hc₀' p hp h1, hc₀' p' hp' h2] with u hu hu'
    rw [hu, hu']
  tfae_finish

end SpinGlasses
