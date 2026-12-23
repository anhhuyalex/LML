/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SignalChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.PiStdGaussian
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionCavity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TiltedBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm

/-!
# Free-entropy derivative of a separable Gaussian channel (Guerra interpolation, Nishimori form)

A *separable* Gaussian channel observes `Y_k = a_k u_k(ξ) + z_k`, `z_k` i.i.d. `N(0, 1)`, for a
signal `ξ ∼ ν` and bounded measurable features `u_k`; the strengths `a_k` form the parameter.
Along any differentiable path `r ↦ a(r)` the free entropy `𝔼 log ∫ e^{energy} dν` has the
derivative `∑ₖ aₖ(r) aₖ'(r) 𝔼 ⟨u_k⟩²`, where `⟨·⟩` is the posterior.  This is the computation
behind the Guerra interpolation for the spike-Wigner model (Section 8.4 of Krzakala--Zdeborová):
Gaussian integration by parts (`hasDerivAt_integral_log_partition_cavity_path`) gives the
derivative at a fixed signal, and the Nishimori identity (`integral_tilted_gaussianSignal_pair_eq`)
replaces `𝔼 u_k(ξ) ⟨u_k⟩` by `𝔼 ⟨u_k⟩²`.

## Main definitions

* `ProbabilityTheory.separablePosterior`,
  `ProbabilityTheory.separableLogZ`, `ProbabilityTheory.separableMean`,
  `ProbabilityTheory.separableFreeEntropy`

## Main results

* `ProbabilityTheory.hasDerivAt_integral_separableLogZ` (derivative at a fixed signal)
* `ProbabilityTheory.hasDerivAt_separableFreeEntropy` (derivative after the Nishimori identity)

## References

* Krzakala, Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped BigOperators

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K]

omit [Fintype K] in
theorem measurable_separableSignal {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) (a : K → ℝ) :
    Measurable ((fun x k => a k * u k x)) :=
  Measurable.of_eval fun k => (hu k).const_mul (a k)

omit [MeasurableSpace α] in
/-- The log-likelihood energy of a separable Gaussian channel splits into a Gaussian part
`a_k z_k u_k(x)` and a deterministic part `a_k² (u_k(ξ) u_k(x) - u_k(x)² / 2)`. -/
theorem separableSignal_energy_eq (a : K → ℝ) (u : K → α → ℝ) (ξ x : α) (z : K → ℝ) :
    (∑ j, (((a j * u j ξ) + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2)) =
      0 + ∑ l : K ⊕ K, Sum.elim (fun k => a k * z k) (fun k => a k ^ 2) l *
        Sum.elim u ((fun k x => u k ξ * u k x - u k x ^ 2 / 2)) l x := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {ν : Measure α} [IsFiniteMeasure ν] [NeZero ν]

/-- The posterior of the separable Gaussian channel `Y = (a k * u k x)_k + z` at the observation
`Y = (a k * u k ξ)_k + z`, i.e. `ν.tilted` by the log-likelihood energy. -/
noncomputable def separablePosterior (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α)
    (z : K → ℝ) : Measure α :=
  ν.tilted ((fun y x₁ => ∑ j, (y j * (a j * u j x₁) - (a j * u j x₁) ^ 2 / 2)) fun k => (a k * u k
      ξ) + z k)

theorem separablePosterior_def (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ) :
    separablePosterior ν a u ξ z =
      ν.tilted ((fun y x₁ => ∑ j, (y j * (a j * u j x₁) - (a j * u j x₁) ^ 2 / 2))
        fun k => (a k * u k ξ) + z k) :=
  (rfl)

/-- The log-partition function of the separable Gaussian channel at the observation
`Y = (a k * u k ξ)_k + z`. -/
noncomputable def separableLogZ (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α)
    (z : K → ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (∑ j, (((a j * u j ξ) + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2)) ∂ν)

theorem separableLogZ_def (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ) :
    separableLogZ ν a u ξ z = Real.log (∫ x, Real.exp (∑ j, (((a j * u j ξ) + z j) * (a j * u j x)
        - (a j * u j x) ^ 2 / 2)) ∂ν) :=
  (rfl)

/-- The posterior mean of the feature `u k` in the separable Gaussian channel. -/
noncomputable def separableMean (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α)
    (z : K → ℝ) (k : K) : ℝ :=
  ∫ x, u k x ∂separablePosterior ν a u ξ z

theorem separableMean_def (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ)
    (k : K) :
    separableMean ν a u ξ z k = ∫ x, u k x ∂separablePosterior ν a u ξ z := (rfl)

/-- The free entropy `𝔼_{ξ ∼ ν, z} log ∫ e^{energy} dν` of the separable Gaussian channel with
strengths `a`. -/
noncomputable def separableFreeEntropy (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) : ℝ :=
  ∫ ξ, ∫ z, separableLogZ ν a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) ∂ν

theorem separableFreeEntropy_def (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) :
    separableFreeEntropy ν a u =
      ∫ ξ, ∫ z, separableLogZ ν a u ξ z ∂Measure.pi (fun _ : K => gaussianReal 0 1) ∂ν :=
  (rfl)

theorem integral_eval_pi_gaussianReal (k : K) :
    ∫ ω : K → ℝ, ω k ∂(Measure.pi fun _ : K => gaussianReal 0 1) = 0 := by
  rw [integral_comp_eval (μ := fun _ : K => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (by fun_prop)]
  simp


theorem measurable_separable_energy {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (ξ : α) :
    Measurable fun p : (K → ℝ) × α =>
      (∑ j, (((a j * u j ξ) + p.1 j) * (a j * u j p.2) - (a j * u j p.2) ^ 2 / 2)) := by
  have hm : Measurable fun p : (K → ℝ) × α =>
      ((fun k => (a k * u k ξ) + p.1 k : K → ℝ), p.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_pi_iff.2 fun k => measurable_const.add ((measurable_pi_apply k).comp
      measurable_fst)
  exact (measurable_gaussianSignalEnergy (measurable_separableSignal hu a)).comp hm

theorem isProbabilityMeasure_separablePosterior {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (ξ : α) (z : K → ℝ) :
    IsProbabilityMeasure (separablePosterior ν a u ξ z) :=
  isProbabilityMeasure_tilted_gaussianSignalEnergy (measurable_separableSignal hu a) _

theorem integrable_separablePosterior {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (ξ : α) (z : K → ℝ) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hfb : ∀ x, |f x| ≤ M) : Integrable f (separablePosterior ν a u ξ z) := by
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a ξ z
  exact integrable_of_measurable_bound hf hfb

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The posterior mean of a bounded measurable observable is measurable in the noise. -/
theorem measurable_integral_separablePosterior {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (ξ : α) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun z => ∫ x, f x ∂separablePosterior ν a u ξ z := by
  have hE : Measurable fun p : (K → ℝ) × α => (∑ j, (((a j * u j ξ) + p.1 j) * (a j * u j p.2) -
      (a j * u j p.2) ^ 2 / 2)) := measurable_separable_energy hu a ξ
  exact measurable_integral_tilted hE hf

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The posterior mean of a bounded measurable observable is integrable in the noise. -/
theorem integrable_integral_separablePosterior {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (ξ : α) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hfb : ∀ x, |f x| ≤ M) :
    Integrable (fun z => ∫ x, f x ∂separablePosterior ν a u ξ z)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  let (z : K → ℝ) : IsZeroOrProbabilityMeasure (separablePosterior ν a u ξ z) := by
    rw [separablePosterior_def]
    infer_instance
  exact integrable_integral_of_bound
    (measurable_integral_separablePosterior (ν := ν) hu a ξ hf).aestronglyMeasurable M
    (ae_of_all _ fun _ => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfb x)

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The square of the posterior mean of a bounded measurable observable is integrable. -/
theorem integrable_integral_separablePosterior_sq {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) (a : K → ℝ) (ξ : α) {f : α → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    Integrable (fun z => (∫ x, f x ∂separablePosterior ν a u ξ z) ^ 2)
      (Measure.pi fun _ : K => gaussianReal 0 1) :=
  integrable_of_measurable_bound
    ((measurable_integral_separablePosterior (ν := ν) hu a ξ hf).pow_const 2) (M := M ^ 2)
    fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_tilted_le_of_forall_abs_le hM hfb) 2

omit [MeasurableSpace α] [Fintype K] in
theorem abs_separableDet_le {u : K → α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    (ξ : α) (k : K) (x : α) : |(u k ξ * u k x - u k x ^ 2 / 2)| ≤ B * B + B ^ 2 / 2 := by
  have h1 : |u k ξ * u k x| ≤ B * B := by
    rw [abs_mul]; exact mul_le_mul (hub _ _) (hub _ _) (abs_nonneg _) hB
  have h2 : |u k x ^ 2 / 2| ≤ B ^ 2 / 2 := by
    rw [abs_div, abs_pow, abs_two]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hub _ _) 2) (by norm_num)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The posterior mean of the deterministic feature. -/
theorem integral_separableDet {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (ξ : α) (z : K → ℝ) (k : K) :
    ∫ x, (u k ξ * u k x - u k x ^ 2 / 2) ∂separablePosterior ν a u ξ z =
      u k ξ * separableMean ν a u ξ z k -
        (∫ x, u k x * u k x ∂separablePosterior ν a u ξ z) / 2 := by
  have i1 := integrable_separablePosterior (ν := ν) hu a ξ z (hu k) (hub k)
  have i2 := integrable_separablePosterior (ν := ν) hu a ξ z (f := fun x => u k x * u k x)
    ((hu k).mul (hu k)) (M := B * B) fun x => by
      rw [abs_mul]; exact mul_le_mul (hub k x) (hub k x) (abs_nonneg _) hB
  have hsq : (fun x => (u k ξ * u k x - u k x ^ 2 / 2)) = fun x => u k ξ * u k x - (u k x * u k x)
      / 2 := by
    funext x; ring
  rw [hsq, integral_sub (i1.const_mul _) (i2.div_const 2), integral_const_mul, integral_div,
    separableMean_def]

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The Gibbs ratio of the cavity-path lemma is the posterior mean. -/
theorem gibbsRatio_separable_eq (a : K → ℝ) (u : K → α → ℝ) (ξ : α) (z : K → ℝ) (Y : α → ℝ) :
    (∫ x, Y x * Real.exp ((0 : ℝ) + ∑ l : K ⊕ K, Sum.elim (fun k => a k * z k)
      (fun k => a k ^ 2) l * Sum.elim u ((fun k x => u k ξ * u k x - u k x ^ 2 / 2)) l x) ∂ν) /
      (∫ x, Real.exp ((0 : ℝ) + ∑ l : K ⊕ K, Sum.elim (fun k => a k * z k)
        (fun k => a k ^ 2) l * Sum.elim u ((fun k x => u k ξ * u k x - u k x ^ 2 / 2)) l x) ∂ν) =
      ∫ x, Y x ∂separablePosterior ν a u ξ z := by
  rw [separablePosterior_def, integral_tilted_eq_div]
  simp only [separableSignal_energy_eq]

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- Combination of the Gaussian and the deterministic contributions to the derivative. -/
theorem separable_integral_combine {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (ξ : α) (k : K) (c c' : ℝ) :
    c' * c * ∫ z, (∫ x, u k x * u k x ∂separablePosterior ν a u ξ z -
        separableMean ν a u ξ z k ^ 2) ∂Measure.pi (fun _ : K => gaussianReal 0 1) +
    2 * c * c' * ∫ z, (u k ξ * separableMean ν a u ξ z k -
        (∫ x, u k x * u k x ∂separablePosterior ν a u ξ z) / 2)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1) =
    c * c' * ∫ z, (2 * u k ξ * separableMean ν a u ξ z k - separableMean ν a u ξ z k ^ 2)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1) := by
  have hΦ := integrable_integral_separablePosterior (ν := ν) hu a ξ (hu k) (hub k)
  have hΦ2 := integrable_integral_separablePosterior_sq (ν := ν) hu a ξ (hu k) hB (hub k)
  have hΨ := integrable_integral_separablePosterior (ν := ν) hu a ξ (f := fun x => u k x * u k x)
    ((hu k).mul (hu k)) (M := B * B) fun x => by
      rw [abs_mul]; exact mul_le_mul (hub k x) (hub k x) (abs_nonneg _) hB
  simp only [separableMean_def] at hΦ ⊢
  rw [integral_sub hΨ hΦ2, integral_sub (hΦ.const_mul _) (hΨ.div_const 2),
    integral_sub (hΦ.const_mul (2 * u k ξ)) hΦ2, integral_const_mul, integral_const_mul,
    integral_div]
  ring

/-- Bounds on `a'` and `2 a a'` from `|a| ≤ A` and `|a'| ≤ C`, with one common constant. -/
private theorem abs_two_mul_mul_le_of_abs_le {a a' A C : ℝ} (hA : |a| ≤ A) (hC : |a'| ≤ C) :
    |a'| ≤ |C| + 2 * |A| * |C| ∧ |2 * a * a'| ≤ |C| + 2 * |A| * |C| := by
  refine ⟨(hC.trans (le_abs_self C)).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  have h := abs_mul_le_mul_of_abs_le (hA.trans (le_abs_self A)) (hC.trans (le_abs_self C))
  rw [mul_assoc, abs_mul, abs_two]
  linarith only [mul_le_mul_of_nonneg_left h zero_le_two, abs_nonneg C]

/-- **Derivative of the expected log-partition function of a separable Gaussian channel along a
path of signal strengths, at a fixed hidden signal `ξ`.**  The channel is
`Y_k = a_k(r) u_k(ξ) + z_k`, `z_k` i.i.d. `N(0, 1)`, with prior `ν` and bounded measurable
features `u_k`. -/
theorem hasDerivAt_integral_separableLogZ {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (ξ : α) {a a' : K → ℝ → ℝ}
    (ha : ∀ k r, HasDerivAt (a k) (a' k r) r) {A C : ℝ} (hA : ∀ k r, |a k r| ≤ A)
    (hC : ∀ k r, |a' k r| ≤ C) (t : ℝ) :
    HasDerivAt (fun r => ∫ z, separableLogZ ν (fun k => a k r) u ξ z
        ∂Measure.pi fun _ : K => gaussianReal 0 1)
      (∑ k, a k t * a' k t * ∫ z,
        (2 * u k ξ * separableMean ν (fun k => a k t) u ξ z k -
          separableMean ν (fun k => a k t) u ξ z k ^ 2)
        ∂Measure.pi fun _ : K => gaussianReal 0 1) t := by
  classical
  set Pz : Measure (K → ℝ) := Measure.pi fun _ : K => gaussianReal 0 1 with hPz
  have hsq : 0 ≤ B ^ 2 := sq_nonneg B
  have hDet : ∀ k x, |(u k ξ * u k x - u k x ^ 2 / 2)| ≤ B + 2 * B ^ 2 := fun k x =>
    (abs_separableDet_le hB hub ξ k x).trans (by have := (sq B).symm; linarith)
  set R : (α → ℝ) → (K ⊕ K → ℝ) → ℝ := fun Y z =>
    (∫ x, Y x * Real.exp ((fun _ => (0 : ℝ)) x + ∑ k, z k * Sum.elim u ((fun k x => u k ξ * u k x
        - u k x ^ 2 / 2)) k x)
      ∂ν) / ∫ x, Real.exp ((fun _ => (0 : ℝ)) x +
        ∑ k, z k * Sum.elim u ((fun k x => u k ξ * u k x - u k x ^ 2 / 2)) k x) ∂ν with hRdef
  have hmain := hasDerivAt_integral_log_partition_cavity_path (μ := ν) (P := Pz)
    (D := fun _ => (0 : ℝ)) (X := u) (Xs := (fun k x => u k ξ * u k x - u k x ^ 2 / 2)) (Eb := 0)
        (B := B + 2 * B ^ 2) R
    (fun _ _ => rfl) measurable_const hu (fun k => (measurable_const.mul (hu k)).sub
      (((hu k).pow_const 2).div_const 2)) (by positivity) (fun _ => by simp)
    (fun k x => (hub k x).trans (by linarith)) hDet (Z := fun k ω => ω k)
    IsGaussian.hasGaussianLaw_id (fun k => integral_eval_pi_gaussianReal k) (s := a) (s' := a')
    (c := fun k r => a k r ^ 2) (c' := fun k r => 2 * a k r * a' k r) (t := t) (δ := 1)
    (C := |C| + 2 * |A| * |C|) one_pos (fun k r _ => ha k r)
    (fun k r _ => ((ha k r).pow 2).congr_deriv (by simp))
    (fun k r _ => (abs_two_mul_mul_le_of_abs_le (hA k r) (hC k r)).1)
    (fun k r _ => (abs_two_mul_mul_le_of_abs_le (hA k r) (hC k r)).2)
  simp only [separableLogZ_def, separableSignal_energy_eq]
  refine hmain.congr_deriv ?_
  have hRz : ∀ (Y : α → ℝ) ω, R Y (Sum.elim (fun k => a k t * ω k) fun j => a j t ^ 2) =
      ∫ x, Y x ∂separablePosterior ν (fun k => a k t) u ξ ω := fun Y ω =>
    gibbsRatio_separable_eq (fun k => a k t) u ξ ω Y
  have hcov : ∀ k l, ∫ ω : K → ℝ, ω k * ω l ∂Pz = if k = l then 1 else 0 :=
    integral_eval_mul_eval_pi_gaussianReal
  have hmul : ∀ k ω, separableMean ν (fun k => a k t) u ξ ω k *
      separableMean ν (fun k => a k t) u ξ ω k =
      separableMean ν (fun k => a k t) u ξ ω k ^ 2 := fun k ω => (sq _).symm
  simp only [hcov, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hRz, integral_separableDet hu hB hub]
  simp only [← separableMean_def, hmul k]
  exact separable_integral_combine hu hB hub (fun k => a k t) ξ k (a k t) (a' k t)

theorem measurable_separable_energy_joint {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) :
    Measurable fun q : (α × (K → ℝ)) × α =>
      (∑ j, (((a j * u j q.1.1) + q.1.2 j) * (a j * u j q.2) - (a j * u j q.2) ^ 2 / 2)) := by
  have hm : Measurable fun q : (α × (K → ℝ)) × α =>
      ((fun k => (a k * u k q.1.1) + q.1.2 k : K → ℝ), q.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_pi_iff.2 fun k =>
      (((measurable_pi_apply k).comp (measurable_separableSignal hu a)).comp
      (measurable_fst.comp measurable_fst)).add ((measurable_pi_apply k).comp
      (measurable_snd.comp measurable_fst))
  exact (measurable_gaussianSignalEnergy (measurable_separableSignal hu a)).comp hm

omit [NeZero ν] in
theorem measurable_separableLogZ {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) (a : K → ℝ) :
    Measurable fun p : α × (K → ℝ) => separableLogZ ν a u p.1 p.2 := by
  have h : Measurable fun q : (α × (K → ℝ)) × α => Real.exp (∑ j, (((a j * u j q.1.1) + q.1.2 j) *
      (a j * u j q.2) - (a j * u j q.2) ^ 2 / 2)) :=
    Real.measurable_exp.comp (measurable_separable_energy_joint hu a)
  exact Real.measurable_log.comp (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The posterior average of an observable depending on the signal and the noise is jointly
measurable in them. -/
theorem measurable_integral_separablePosterior_joint {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) (a : K → ℝ) {G : α × (K → ℝ) → α → ℝ}
    (hG : Measurable (Function.uncurry G)) :
    Measurable fun p : α × (K → ℝ) => ∫ x, G p x ∂separablePosterior ν a u p.1 p.2 := by
  simp_rw [separablePosterior_def]
  exact measurable_integral_tilted_dep (measurable_separable_energy_joint hu a) hG

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The posterior mean of `u k` is jointly measurable in the signal and the noise. -/
theorem measurable_separableMean {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (k : K) : Measurable fun p : α × (K → ℝ) => separableMean ν a u p.1 p.2 k :=
  measurable_integral_tilted (e := fun (p : α × (K → ℝ)) x => (∑ j, (((a j * u j p.1) + p.2 j) *
      (a j * u j x) - (a j * u j x) ^ 2 / 2)))
    (measurable_separable_energy_joint hu a) (hu k)

omit [IsFiniteMeasure ν] [NeZero ν] in
/-- The posterior mean of a bounded feature is bounded by the same constant. -/
theorem abs_separableMean_le {u : K → α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B)
    (a : K → ℝ) (ξ : α) (z : K → ℝ) (k : K) : |separableMean ν a u ξ z k| ≤ B :=
  abs_integral_tilted_le_of_forall_abs_le hB (hub k)

omit [MeasurableSpace α] in
/-- The energy of a separable Gaussian channel with bounded features and strengths is bounded by an
affine function of `∑ k, |z k|`, uniformly in the signal point `x` and the hidden signal `ξ`. -/
theorem abs_separableEnergy_le {u : K → α → ℝ} {B A : ℝ} (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ)
    (ha : ∀ k, |a k| ≤ A) (ξ : α) (z : K → ℝ) (x : α) :
    |(∑ j, (((a j * u j ξ) + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2))| ≤
      ∑ k, ((A * B + |z k|) * (A * B) + (A * B) ^ 2 / 2) := by
  have hg : ∀ k x, |(a k * u k x)| ≤ A * B := fun k x => by
    rw [abs_mul]
    exact mul_le_mul (ha k) (hub k x) (abs_nonneg _) ((abs_nonneg _).trans (ha k))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 : |(a k * u k ξ) + z k| ≤ A * B + |z k| :=
    (abs_add_le _ _).trans (add_le_add (hg k ξ) le_rfl)
  have h2 : |((a k * u k ξ) + z k) * (a k * u k x)| ≤
      (A * B + |z k|) * (A * B) := by
    rw [abs_mul]
    exact mul_le_mul h1 (hg k x) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h3 : |(a k * u k x) ^ 2 / 2| ≤ (A * B) ^ 2 / 2 := by
    rw [abs_div, abs_pow, abs_two]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg k x) 2) (by norm_num)
  exact (abs_sub _ _).trans (add_le_add h2 h3)

/-- The logarithm of the partition function of a separable Gaussian channel with bounded features
is bounded by the log-mass term plus an affine function of `∑ k, |z k|`. -/
theorem abs_separableLogZ_le {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B A : ℝ}
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (ha : ∀ k, |a k| ≤ A) (ξ : α) (z : K → ℝ) :
    |separableLogZ ν a u ξ z| ≤
      |Real.log (ν.real Set.univ)| + ∑ k, ((A * B + |z k|) * (A * B) + (A * B) ^ 2 / 2) := by
  have hm : Measurable ((fun x₁ => ∑ j, (((a j * u j ξ) + z j) * (a j * u j x₁) - (a j * u j x₁) ^
      2 / 2))) :=
    (measurable_gaussianSignalEnergy (measurable_separableSignal hu a)).comp
      (measurable_const.prodMk measurable_id)
  have hb := abs_separableEnergy_le hub a ha ξ z
  rw [separableLogZ_def]
  set L := Real.log (∫ x, Real.exp (∑ j, (((a j * u j ξ) + z j) * (a j * u j x) - (a j * u j x) ^
      2 / 2)) ∂ν)
  have hlog : |L - Real.log (ν.real Set.univ)| ≤ _ :=
    abs_log_integral_exp_sub_log_measureReal_le hm.aemeasurable (ae_of_all ν hb)
  calc
    |L| = |Real.log (ν.real Set.univ) + (L - Real.log (ν.real Set.univ))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hlog _)


omit [IsFiniteMeasure ν] [NeZero ν] in
theorem measurable_integral_separable_term {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) (k : K) :
    Measurable fun ξ => ∫ z, (2 * u k ξ * separableMean ν a u ξ z k -
        separableMean ν a u ξ z k ^ 2) ∂Measure.pi (fun _ : K => gaussianReal 0 1) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right'
    (f := fun p : α × (K → ℝ) => 2 * u k p.1 * separableMean ν a u p.1 p.2 k -
      separableMean ν a u p.1 p.2 k ^ 2)
    ((((hu k).comp measurable_fst).const_mul 2).mul (measurable_separableMean hu a k) |>.sub
      ((measurable_separableMean hu a k).pow_const 2)).stronglyMeasurable)

omit [IsFiniteMeasure ν] [NeZero ν] in
theorem abs_integral_separable_term_le {u : K → α → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (k : K) (ξ : α) :
    |∫ z, (2 * u k ξ * separableMean ν a u ξ z k - separableMean ν a u ξ z k ^ 2)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1)| ≤ 3 * B ^ 2 := by
  refine abs_integral_le_of_forall_abs_le _ fun z => ?_
  have hm := abs_separableMean_le (ν := ν) hB hub a ξ z k
  have h3 : |2 * u k ξ * separableMean ν a u ξ z k| ≤ 2 * B ^ 2 := by
    rw [abs_mul, abs_mul, abs_two, sq]
    have := mul_le_mul (hub k ξ) hm (abs_nonneg _) hB
    linarith
  have h4 : |separableMean ν a u ξ z k ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  linarith [abs_sub (2 * u k ξ * separableMean ν a u ξ z k) (separableMean ν a u ξ z k ^ 2)]

/-- The affine-in-`|z k|` bound on the log-partition function is integrable in the noise. -/
theorem integrable_separableLogZ_bound (A B : ℝ) :
    Integrable (fun z : K → ℝ => ∑ k, ((A * B + |z k|) * (A * B) + (A * B) ^ 2 / 2))
      (Measure.pi fun _ : K => gaussianReal 0 1) :=
  integrable_finsetSum _ fun k _ =>
    ((((integrable_const (A * B)).add (integrable_abs_eval_pi_gaussianReal 0 1 k)).mul_const
      (A * B)).add (integrable_const _))

/-- The log-partition function of a separable Gaussian channel with bounded features is integrable
in the noise, at every fixed hidden signal. -/
theorem integrable_separableLogZ {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B A : ℝ}
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (ha : ∀ k, |a k| ≤ A) (ξ : α) :
    Integrable (fun z => separableLogZ ν a u ξ z) (Measure.pi fun _ : K => gaussianReal 0 1) :=
  ((integrable_const |Real.log (ν.real Set.univ)|).add
    (integrable_separableLogZ_bound (K := K) A B)).mono'
    ((measurable_separableLogZ (ν := ν) hu a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using abs_separableLogZ_le hu hub a ha ξ z)

/-- The log-partition function is square-integrable in a signal of any finite law and the
noise. -/
theorem memLp_separableLogZ (ρ : Measure α) [IsFiniteMeasure ρ] {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) {B : ℝ} (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) :
    MemLp (fun p : α × (K → ℝ) => separableLogZ ν a u p.1 p.2) 2
      (ρ.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
  set A := ∑ k, |a k|
  have ha (k : K) : |a k| ≤ A :=
    Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_univ k)
  have hz (k : K) : MemLp (fun z : K → ℝ => |z k|) 2
      (Measure.pi fun _ : K => gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : K => gaussianReal 0 1) k)).norm
  have hbound : MemLp (fun z : K → ℝ => |Real.log (ν.real Set.univ)| +
      ∑ k, ((A * B + |z k|) * (A * B) + (A * B) ^ 2 / 2)) 2
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
    refine (memLp_const _).add (memLp_finsetSum _ fun k _ => .add ?_ (memLp_const _))
    refine (((memLp_const (A * B)).add (hz k)).const_mul (A * B)).ae_eq
      (ae_of_all _ fun z => ?_)
    rw [Pi.add_apply, mul_comm]
  refine (hbound.comp_snd ρ).of_le (measurable_separableLogZ hu a).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_separableLogZ_le hu hub a ha p.1 p.2).trans (le_abs_self _)

/-- The expected log-partition function over the noise is bounded by a constant independent of
the hidden signal `ξ`. -/
private theorem abs_integral_separableLogZ_le [IsProbabilityMeasure ν] {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k))
    {B : ℝ} (hub : ∀ k x, |u k x| ≤ B) {A : ℝ} (a : K → ℝ) (hA : ∀ k, |a k| ≤ A) (ξ : α) :
    |∫ z, separableLogZ ν a u ξ z ∂Measure.pi fun _ : K => gaussianReal 0 1| ≤
      ∫ z, ∑ k, ((A * B + |z k|) * (A * B) + (A * B) ^ 2 / 2)
        ∂Measure.pi fun _ : K => gaussianReal 0 1 := by
  have hMz := integrable_separableLogZ_bound (K := K) A B
  have := norm_integral_le_of_norm_le (μ := Measure.pi fun _ : K => gaussianReal 0 1)
    (f := fun z => separableLogZ ν a u ξ z) hMz (ae_of_all _ fun z => by
      simpa [Real.norm_eq_abs, probReal_univ] using abs_separableLogZ_le (ν := ν) hu hub a hA ξ z)
  simpa only [Real.norm_eq_abs] using this

omit [NeZero ν] in
/-- The noise-averaged log-partition function is measurable in the hidden signal. -/
theorem measurable_integral_separableLogZ {u : K → α → ℝ} (hu : ∀ k, Measurable (u k))
    (a : K → ℝ) :
    Measurable fun ξ => ∫ z, separableLogZ ν a u ξ z ∂Measure.pi fun _ : K => gaussianReal 0 1 :=
  (measurable_separableLogZ (ν := ν) hu a).stronglyMeasurable.integral_prod_right'.measurable

/-- The noise-averaged log-partition function of a separable Gaussian channel with bounded
features is integrable in the hidden signal against any finite measure. -/
theorem integrable_integral_separableLogZ [IsProbabilityMeasure ν] {ρ : Measure α}
    [IsFiniteMeasure ρ] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ k x, |u k x| ≤ B) {A : ℝ} (a : K → ℝ) (hA : ∀ k, |a k| ≤ A) :
    Integrable (fun ξ => ∫ z, separableLogZ ν a u ξ z ∂Measure.pi fun _ : K => gaussianReal 0 1)
      ρ :=
  integrable_of_measurable_bound (measurable_integral_separableLogZ (ν := ν) hu a)
    (abs_integral_separableLogZ_le (ν := ν) hu hub a hA)

/-- **Derivative of the free entropy of a separable Gaussian channel** along a path of signal
strengths `a k r`, for bounded measurable features `u k`:
`d/dr 𝔼 log Z = ∑ k, a k * a' k * 𝔼 (2 u k(ξ) ⟨u k⟩ - ⟨u k⟩²)`. -/
theorem hasDerivAt_integral_integral_separableLogZ [IsProbabilityMeasure ν] {u : K → α → ℝ}
    (hu : ∀ k, Measurable (u k)) {B : ℝ} (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) {a a' : K → ℝ → ℝ}
    (ha : ∀ k r, HasDerivAt (a k) (a' k r) r) {A C : ℝ} (hA : ∀ k r, |a k r| ≤ A)
    (hC : ∀ k r, |a' k r| ≤ C) (t : ℝ) :
    HasDerivAt (fun r => ∫ ξ, ∫ z, separableLogZ ν (fun k => a k r) u ξ z
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) ∂ν)
      (∫ ξ, ∑ k, a k t * a' k t * ∫ z,
        (2 * u k ξ * separableMean ν (fun k => a k t) u ξ z k -
          separableMean ν (fun k => a k t) u ξ z k ^ 2)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) ∂ν) t := by
  set Pz : Measure (K → ℝ) := Measure.pi fun _ : K => gaussianReal 0 1 with hPz
  set F : ℝ → α → ℝ := fun r ξ => ∫ z, separableLogZ ν (fun k => a k r) u ξ z ∂Pz with hF
  set F' : ℝ → α → ℝ := fun r ξ => ∑ k, a k r * a' k r * ∫ z,
    (2 * u k ξ * separableMean ν (fun k => a k r) u ξ z k -
      separableMean ν (fun k => a k r) u ξ z k ^ 2) ∂Pz with hF'
  have hFm : ∀ r, Measurable (F r) := fun r =>
    (measurable_separableLogZ (ν := ν) hu (fun k => a k r)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hFb := fun r ξ => abs_integral_separableLogZ_le (ν := ν) hu hub (fun k => a k r)
    (fun k => hA k r) ξ
  have hFi : Integrable (F t) ν := integrable_of_measurable_bound (hFm t) (hFb t)
  have hF'm : AEStronglyMeasurable (F' t) ν :=
    (Finset.measurable_sum _ fun k _ =>
      (measurable_integral_separable_term (ν := ν) hu (fun k => a k t) k).const_mul _
      ).aestronglyMeasurable
  have hbd : ∀ r ξ, ‖F' r ξ‖ ≤ ∑ _k : K, |A| * |C| * (3 * B ^ 2) := fun r ξ => by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    have h1 : |a k r * a' k r| ≤ |A| * |C| := by
      rw [abs_mul]
      exact mul_le_mul ((hA k r).trans (le_abs_self A)) ((hC k r).trans (le_abs_self C))
        (abs_nonneg _) (abs_nonneg _)
    exact mul_le_mul h1 (abs_integral_separable_term_le hB hub (fun k => a k r) k ξ)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F) (F' := F')
    (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun r => (hFm r).aestronglyMeasurable) hFi hF'm
    (ae_of_all _ fun ξ r _ => hbd r ξ) (integrable_const _)
    (ae_of_all _ fun ξ r _ => hasDerivAt_integral_separableLogZ hu hB hub ξ ha hA hC r)
  exact this.2


omit [NeZero ν] in
/-- **Nishimori identity for a separable Gaussian channel:**
`𝔼[u k(ξ) ⟨u k⟩] = 𝔼[⟨u k⟩²]`, hence
`𝔼 ∫ (2 u k(ξ) ⟨u k⟩ - ⟨u k⟩²) = 𝔼 ⟨u k⟩²`. -/
theorem integral_integral_separable_term_eq [IsProbabilityMeasure ν] [StandardBorelSpace α]
    [Nonempty α] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (k : K) :
    ∫ ξ, ∫ z, (2 * u k ξ * separableMean ν a u ξ z k - separableMean ν a u ξ z k ^ 2)
        ∂Measure.pi (fun _ : K => gaussianReal 0 1) ∂ν =
      ∫ p : α × (K → ℝ), separableMean ν a u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  set Pz : Measure (K → ℝ) := Measure.pi fun _ : K => gaussianReal 0 1 with hPz
  set Φ : α × (K → ℝ) → ℝ := fun p => separableMean ν a u p.1 p.2 k with hΦ
  have hΦm : Measurable Φ := measurable_separableMean hu a k
  have hΦb : ∀ p, |Φ p| ≤ B := fun p => abs_separableMean_le hB hub a p.1 p.2 k
  have hi1 : Integrable (fun p : α × (K → ℝ) => u k p.1 * Φ p) (ν.prod Pz) :=
    integrable_of_measurable_bound (((hu k).comp measurable_fst).mul hΦm) (M := B * B)
      fun p => by
        rw [abs_mul]
        exact mul_le_mul (hub k p.1) (hΦb p) (abs_nonneg _) hB
  have hi2 : Integrable (fun p : α × (K → ℝ) => Φ p ^ 2) (ν.prod Pz) :=
    integrable_of_measurable_bound (hΦm.pow_const 2) (M := B ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΦb p) 2
  have hN := integral_tilted_gaussianSignal_pair_eq (ν := ν)
    (g := (fun x k => a k * u k x)) (measurable_separableSignal hu a)
    (f := fun x₁ x₂ => u k x₁ * u k x₂)
    (((hu k).comp measurable_fst).mul ((hu k).comp measurable_snd)) (B := B * B)
    (fun x₁ x₂ => by
      rw [abs_mul]; exact mul_le_mul (hub k x₁) (hub k x₂) (abs_nonneg _) hB)
  simp only [integral_const_mul, integral_mul_const] at hN
  have hint : Integrable (fun p : α × (K → ℝ) =>
      2 * u k p.1 * Φ p - Φ p ^ 2) (ν.prod Pz) := by
    exact ((hi1.const_mul 2).sub hi2).congr (Filter.Eventually.of_forall fun p => by
      simp only [Pi.sub_apply]; ring)
  rw [show (∫ ξ, ∫ z, (2 * u k ξ * separableMean ν a u ξ z k - separableMean ν a u ξ z k ^ 2)
      ∂Pz ∂ν) = ∫ p : α × (K → ℝ), (2 * u k p.1 * Φ p - Φ p ^ 2) ∂ν.prod Pz from
    (integral_prod (fun p : α × (K → ℝ) => 2 * u k p.1 * Φ p - Φ p ^ 2) hint).symm]
  simp only [mul_assoc] at hint ⊢
  rw [integral_sub (hi1.const_mul 2) hi2, integral_const_mul]
  have hN' : ∫ p : α × (K → ℝ), u k p.1 * Φ p ∂ν.prod Pz =
      ∫ p : α × (K → ℝ), Φ p ^ 2 ∂ν.prod Pz := by
    simpa [hΦ, separableMean_def, separablePosterior_def, sq] using hN
  rw [hN']
  ring


/-- **Derivative of the free entropy of a separable Gaussian channel along a path of signal
strengths, after the Nishimori identity** (Guerra interpolation derivative for Gaussian channels):
`d/dr 𝔼 log Z(r) = ∑ k, a k(r) * a' k(r) * 𝔼 ⟨u k⟩²`. -/
theorem hasDerivAt_separableFreeEntropy [IsProbabilityMeasure ν] [StandardBorelSpace α]
    [Nonempty α] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B)
    {a a' : K → ℝ → ℝ} (ha : ∀ k r, HasDerivAt (a k) (a' k r) r) {A C : ℝ}
    (hA : ∀ k r, |a k r| ≤ A) (hC : ∀ k r, |a' k r| ≤ C) (t : ℝ) :
    HasDerivAt (fun r => separableFreeEntropy ν (fun k => a k r) u)
      (∑ k, a k t * a' k t * ∫ p : α × (K → ℝ), separableMean ν (fun k => a k t) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) t := by
  refine (hasDerivAt_integral_integral_separableLogZ hu hB hub ha hA hC t).congr_deriv ?_
  have hi : ∀ k, Integrable (fun ξ => ∫ z, (2 * u k ξ * separableMean ν (fun k => a k t) u ξ z k -
      separableMean ν (fun k => a k t) u ξ z k ^ 2)
      ∂Measure.pi (fun _ : K => gaussianReal 0 1)) ν :=
    fun k => integrable_of_measurable_bound (measurable_integral_separable_term hu _ k)
      (M := 3 * B ^ 2) fun ξ => abs_integral_separable_term_le hB hub _ k ξ
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_integral_separable_term_eq hu hB hub]

end ProbabilityTheory
