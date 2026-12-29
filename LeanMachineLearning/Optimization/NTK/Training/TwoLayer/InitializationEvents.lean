/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.KernelDrift
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
public import LeanMachineLearning.Optimization.NTK.Initialization.FullNTK
public import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.Packing
import LeanMachineLearning.Optimization.NTK.Foundations.Concentration
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.InfiniteWidth
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.KernelStability
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.Concentration
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.JointInit
import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.KernelFreeze

/-!
# Training limits of the two-layer network: initialization events

Framework for the infinite-width training limits of the two-layer network with trainable input
weights `W` and readout weights `a`. This file contains `SmoothActivation`, the deterministic
feasibility of the bootstrap constants, and the good events at initialization for the finite-horizon
and the global positive-gap theorems (Phases 6.3, 8, 9).

## Main results and proof outline

* `InitializationEvents` : `SmoothActivation`, bootstrap constants, good events (Phases 6.3, 8, 9).
- `SmoothActivation` : bundled activation hypotheses (differentiable, bounded derivative,
  Lipschitz derivative; no bound on the value of `φ`) shared by the paper-facing theorems below.
- `exists_finite_horizon_kernel_freeze_event` : the no-gap counterpart on `[0, T]` with failure
  probability `≤ 2δ + ε`; positive semidefiniteness alone bounds the residual and the
  displacement radius `C = T M R / m` grows linearly in `T`.
- `exists_measurableSet_global_lazy_training_event`, `global_positive_gap_lazy_training_limit` :
  Under a positive limiting gap, uniform Rayleigh gap `λ_∞ / 4`, kernel drift
  `O(√(log n / n))`, exponential residual and loss decay and `mseLoss → 0`, with probability
  `≥ 1 - η`.
- `exists_kernel_freeze_event_of_positive_gap` : Under a positive limiting gap,
  a deterministic sequence `K n → 0` such that, with probability `≥ 1 - 2δ - 2ε` for all large `n`,
  every gradient flow keeps the empirical NTK within `K n` of its initial value for all `t ≥ 0`;
  all bootstrap constants are chosen explicitly.

See `LeanMachineLearning.Optimization.NTK.Training.TwoLayer` for the overview of the whole
development.
-/

namespace NTK

open ConvexOpt MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.Frobenius

attribute [local instance]
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

@[expose] public section

/-! ### Training Limits of Trainable Two-Layer Networks

This section establishes the framework and target specifications for the infinite-width
training limits of the full two-layer neural network with trainable input weights `W` and
trainable readout weights `a`.

Following the roadmap in `docs/NTK_full_formalization_plan.md`:
- `FiniteHorizonLimit`: states the finite-horizon lazy training theorem on `[0, T]` for any
  fixed `T ≥ 0`, establishing kernel stationarity and weak convergence of predictions without
  requiring a strictly positive limiting spectral gap.
- `GlobalPositiveGapLimit`: states the global lazy training theorem under a positive limiting
  spectral gap `λ_min(K_∞) > 0`, establishing uniform-in-time kernel control and exponential
  residual / loss decay with high probability.
-/


section InitializationEvents

/-! #### Deterministic feasibility of the bootstrap constants

The Jacobian-Lipschitz scale `L_J` evaluated at a *fixed* displacement radius `r` is
`sqrt (∑ α, (a α * (√(2 log (2n / δ)) + r) ^ 2 + b α)) / √n`, which vanishes as the width `n → ∞`.
This is what makes the bootstrap feasibility inequalities hold eventually in `n`. -/

/-- `(√(2 log (2 n / δ)) + r)² ≤ 4 log (2 n / δ) + 2 r²` as soon as `n ≥ δ / 2`, which makes the
logarithm nonnegative. -/
private lemma sq_sqrt_two_log_add_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) {n : ℕ} (hn : δ / 2 ≤ n) :
    (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 ≤ 4 * Real.log (2 * n / δ) + 2 * r ^ 2 := by
  have h1 : 1 ≤ 2 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hsq := Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg h1))
  nlinarith [sq_nonneg (Real.sqrt (2 * Real.log (2 * n / δ)) - r)]

open Filter Topology in
private theorem tendsto_sq_sqrt_two_log_add_div_nat {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Tendsto (fun n : ℕ => (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 / n) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => 2 * (n : ℝ) / δ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 / δ)).congr
      fun n => by ring
  have hlog : Tendsto (fun n : ℕ => Real.log (2 * n / δ) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
    have h2 := h.const_mul (2 / δ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp, pow_one, add_zero, one_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hbound : Tendsto (fun n : ℕ => 4 * (Real.log (2 * n / δ) / n) + 2 * r ^ 2 * (1 / (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 := hlog.const_mul 4
    have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hbound
  filter_upwards [eventually_ge_atTop (max 1 ⌈δ / 2⌉₊)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_left _ _).trans hn
  have hδn : δ / 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  calc (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 / n
      ≤ (4 * Real.log (2 * n / δ) + 2 * r ^ 2) / n := by
        gcongr
        exact sq_sqrt_two_log_add_le hδ r hδn
    _ = 4 * (Real.log (2 * n / δ) / n) + 2 * r ^ 2 * (1 / (n : ℝ)) := by field_simp

open Filter Topology in
private theorem tendsto_sqrt_sum_sq_sqrt_two_log_add_div_sqrt_nat {ι : Type*} [Fintype ι]
    (a b : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (∑ i, (a i * (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 + b i))
      / Real.sqrt n) atTop (𝓝 0) := by
  have hu := tendsto_sq_sqrt_two_log_add_div_nat hδ r
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum : Tendsto (fun n : ℕ => ∑ i, (a i * ((Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 / n)
      + b i * (1 / (n : ℝ)))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      ((hu.const_mul (a i)).add (hinv.const_mul (b i)))
    simpa using this
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [← Real.sqrt_div' _ hn0.le, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- Regularity consequences of the global derivative bounds on the activation: `C₁, C₂ ≥ 0`, the
first-derivative Lipschitz bound `|φ u - φ v| ≤ C₁ |u - v|`, and measurability of `deriv φ`. -/
lemma activation_regularity_of_bounds (φ : ℝ → ℝ) (C₁ C₂ : ℝ)
    (hC₁_bdd : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|) (hφ : Differentiable ℝ φ) :
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ u v, |φ u - φ v| ≤ C₁ * |u - v|) ∧ Measurable (deriv φ) := by
  refine ⟨(abs_nonneg _).trans (hC₁_bdd 0), by simpa using (abs_nonneg _).trans (hderiv_lip 1 0),
    fun u v => ?_, (LipschitzWith.of_dist_le' (K := C₂) fun x y => by
      simpa [Real.dist_eq] using hderiv_lip x y).continuous.measurable⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hφ x) (fun x _ => by simpa [Real.norm_eq_abs] using hC₁_bdd x) convex_univ
    (Set.mem_univ v) (Set.mem_univ u)

/-- A bounded measurable function of a Gaussian-row preactivation is in `L²`. -/
private lemma memLp_two_gaussianRow_comp_of_bounded {d : ℕ} (g : ℝ → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (x : Fin d → ℝ) :
    MemLp (fun w => g (w ⬝ᵥ x)) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
  MemLp.of_bound (hg.comp (measurable_dotProduct_left x)).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hB _)

/-- A product of two bounded measurable functions of Gaussian-row preactivations is in `L²`. -/
private lemma memLp_two_gaussianRow_mul_comp_of_bounded {d : ℕ} (g : ℝ → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) (x x' : Fin d → ℝ) :
    MemLp (fun w => g (w ⬝ᵥ x) * g (w ⬝ᵥ x')) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
  MemLp.of_bound ((hg.comp (measurable_dotProduct_left x)).mul
    (hg.comp (measurable_dotProduct_left x'))).aestronglyMeasurable (B * B)
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB 0)))

open Filter Topology in
/-- The Jacobian-Lipschitz scale at a *fixed* displacement radius `r` vanishes as the width
`n → ∞`. This makes the bootstrap feasibility inequalities hold eventually in `n`. -/
lemma tendsto_jacobianLipschitzScale {d m : ℕ} (X : Fin m → Fin d → ℝ) (C₁ C₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (∑ α : Fin m,
        (2 * (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 * C₂ ^ 2 *
          (∑ j : Fin d, X α j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2))) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  refine (tendsto_sqrt_sum_sq_sqrt_two_log_add_div_sqrt_nat
    (fun α => 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2)
    (fun α => 3 * C₁ ^ 2 * ∑ j : Fin d, X α j ^ 2) hδ r).congr fun n => ?_
  congr 3
  ext α
  ring

open Filter Topology in
/-- The Jacobian-Lipschitz scale at a fixed radius is `O(√(log n / n))`: this is the rate at
which the bootstrap kernel drift vanishes. -/
private lemma jacobianLipschitzScale_le_sqrt_log_div {d m : ℕ} (X : Fin m → Fin d → ℝ)
    (C₁ C₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, Real.sqrt (∑ α : Fin m,
        (2 * (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 * C₂ ^ 2 *
          (∑ j : Fin d, X α j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2))) / Real.sqrt (n : ℝ) ≤
      A * Real.sqrt (Real.log n / n) := by
  set K1 : ℝ := 4 + 4 * |Real.log (2 / δ)| + 2 * r ^ 2 with hK1
  set B : ℝ := ∑ α : Fin m, (2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 * K1 +
    3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2)) with hB
  have hK1_nonneg : 0 ≤ K1 := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog, eventually_ge_atTop ⌈δ / 2⌉₊, eventually_gt_atTop 0] with n hn hnδ hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδn : δ / 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnδ)
  have hkey : (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 ≤ K1 * Real.log n := by
    have hLsplit : Real.log (2 * n / δ) = Real.log (2 / δ) + Real.log n := by
      rw [show 2 * (n : ℝ) / δ = 2 / δ * n by ring, Real.log_mul (by positivity) hn0'.ne']
    have h2 := sq_sqrt_two_log_add_le hδ r hδn
    have h3 : Real.log (2 / δ) ≤ |Real.log (2 / δ)| * Real.log n :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn)
    nlinarith [sq_nonneg r]
  have hS : ∑ α : Fin m, (2 * (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 * C₂ ^ 2 *
        (∑ j : Fin d, X α j ^ 2) ^ 2 + 3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2)) ≤
      B * Real.log n := by
    rw [hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ => ?_
    calc _ ≤ 2 * (K1 * Real.log n) * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
          3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2) * Real.log n := by
          have h := le_mul_of_one_le_right
            (by positivity : 0 ≤ 3 * C₁ ^ 2 * ∑ j : Fin d, X α j ^ 2) hn
          gcongr
      _ = _ := by ring
  calc Real.sqrt (∑ α : Fin m, (2 * (Real.sqrt (2 * Real.log (2 * n / δ)) + r) ^ 2 * C₂ ^ 2 *
        (∑ j : Fin d, X α j ^ 2) ^ 2 + 3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2))) /
        Real.sqrt (n : ℝ) ≤ Real.sqrt (B * Real.log n) / Real.sqrt (n : ℝ) := by
        gcongr
    _ = Real.sqrt B * Real.sqrt (Real.log n / n) := by
        rw [Real.sqrt_mul hB_nonneg, Real.sqrt_div' _ hn0'.le, mul_div_assoc]

/-- **Smooth activation.** The bundled activation hypotheses shared by the paper-facing theorems:
`φ` is differentiable with bounded derivative (`C₁`) and `C₂`-Lipschitz derivative. No bound on the
value of `φ` is assumed: a bounded derivative already gives linear growth
`|φ z| ≤ |φ 0| + C₁ |z|` (`activation_growth`), which is all that Gaussian initialization needs.
Every consequence used by the proofs (`C₁, C₂ ≥ 0`, Lipschitzness of `φ`, measurability of
`deriv φ`, `L²` integrability against Gaussians) is derived from these three facts. Lower-level
deterministic lemmas keep taking the unbundled hypotheses they use; the forward gradient-flow
construction (`exists_forwardGradientFlow`) needs nothing beyond this structure. -/
structure SmoothActivation (φ : ℝ → ℝ) (C₁ C₂ : ℝ) : Prop where
  differentiable : Differentiable ℝ φ
  deriv_bdd : ∀ z, |deriv φ z| ≤ C₁
  deriv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|

/-- A bounded derivative gives linear growth of the activation. -/
lemma activation_growth {φ : ℝ → ℝ} {C₁ C₂ : ℝ} (hact : SmoothActivation φ C₁ C₂) :
    ∀ z, |φ z| ≤ |φ 0| + C₁ * |z| := fun z => by
  obtain ⟨-, -, hφlip, -⟩ := activation_regularity_of_bounds φ C₁ C₂ hact.deriv_bdd
    hact.deriv_lip hact.differentiable
  have := hφlip z 0
  rw [sub_zero] at this
  calc |φ z| = |φ z - φ 0 + φ 0| := by ring_nf
    _ ≤ |φ z - φ 0| + |φ 0| := abs_add_le _ _
    _ ≤ |φ 0| + C₁ * |z| := by linarith

/-- Gaussian second moments of the activation and of its derivative along rows, derived from the
bounded derivative alone: `φ` has linear growth and `deriv φ` is bounded. -/
lemma activation_memLp_two {φ : ℝ → ℝ} {C₁ C₂ : ℝ} (hact : SmoothActivation φ C₁ C₂)
    {d : ℕ} :
    (∀ x : Fin d → ℝ, MemLp (fun w => φ (w ⬝ᵥ x)) 2 (Measure.pi fun _ : Fin d =>
        gaussianReal 0 1)) ∧
    (∀ x x' : Fin d → ℝ,
      MemLp (fun w => φ (w ⬝ᵥ x) * φ (w ⬝ᵥ x')) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1)) ∧
    (∀ x : Fin d → ℝ, MemLp (fun w => deriv φ (w ⬝ᵥ x)) 2 (Measure.pi fun _ : Fin d => gaussianReal
        0 1)) ∧
    (∀ x x' : Fin d → ℝ,
      MemLp (fun w => deriv φ (w ⬝ᵥ x) * deriv φ (w ⬝ᵥ x')) 2 (Measure.pi fun _ : Fin d =>
          gaussianReal 0 1)) := by
  obtain ⟨hC₁0, -, -, -⟩ := activation_regularity_of_bounds φ C₁ C₂ hact.deriv_bdd
    hact.deriv_lip hact.differentiable
  have hmeas : Measurable φ := hact.differentiable.continuous.measurable
  have hA : 0 ≤ |φ 0| := abs_nonneg _
  have h1 : ∀ x : Fin d → ℝ, MemLp (fun w => φ (w ⬝ᵥ x)) 2 (Measure.pi fun _ : Fin d => gaussianReal
      0 1) := fun x => by
    simpa using memLp_gaussianRow_comp_of_linear_growth φ hmeas hA hC₁0
      (activation_growth hact) x 2
  exact ⟨h1, fun x x' => memLp_two_gaussianRow_mul_comp_of_linear_growth φ hmeas hA hC₁0
      (activation_growth hact) x x',
    fun x => memLp_two_gaussianRow_comp_of_bounded (deriv φ) (measurable_deriv φ) hact.deriv_bdd x,
    fun x x' => memLp_two_gaussianRow_mul_comp_of_bounded (deriv φ) (measurable_deriv φ)
      hact.deriv_bdd x x'⟩

/-- A smooth activation and its derivative are locally Lipschitz. -/
lemma activation_locallyLipschitz {φ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂) :
    LocallyLipschitz φ ∧ LocallyLipschitz (deriv φ) := by
  obtain ⟨hφ, hC₁, hderiv_lip⟩ := hact
  obtain ⟨-, -, hφlip, -⟩ := activation_regularity_of_bounds φ _ _ hC₁ hderiv_lip hφ
  exact ⟨(LipschitzWith.of_dist_le' (K := C₁) fun x y => by
      simpa [Real.dist_eq] using hφlip x y).locallyLipschitz,
    (LipschitzWith.of_dist_le' (K := C₂) fun x y => by
      simpa [Real.dist_eq] using hderiv_lip x y).locallyLipschitz⟩

/-- The complement of a set of probability at most `c` has probability at least `1 - c`. -/
private lemma one_sub_le_measureReal_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α} {c : ℝ} (hc : 0 ≤ c) (h : μ S ≤ ENNReal.ofReal c) :
    μ.real Sᶜ ≥ 1 - c :=
  one_sub_le_measureReal_of_measureReal_compl_le μ
    (by rw [compl_compl]; exact ENNReal.toReal_le_of_le_ofReal hc h)

/-- **Initial good event for a smooth activation.** For every `δ ∈ (0, 1]` and `ε > 0` there are
constants `M₀` and `R`, independent of the width, such that for every width `n ≥ 1` there is a
measurable event of `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - (2 δ + ε)` on which, on the
scaled dataset, the initial output Jacobian has Frobenius norm at most `M₀`, the initial residual
has norm at most `R`, and every readout weight is at most `√(2 log (2 n / δ))`. The Jacobian bound
uses only the bounded derivative
(`outputJacobian_netFromParams_frobenius_norm_concentration_of_L2`), not a bound on `φ`. -/
private lemma exists_initial_good_events {φ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂) {d m : ℕ} (X : Fin m → Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ M₀ R : ℝ, 0 ≤ M₀ ∧ 0 ≤ R ∧ ∀ n : ℕ, 0 < n →
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - (2 * δ + ε) ∧
        ∀ p ∈ E,
          ‖outputJacobian (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤ M₀ ∧
          ‖trainingResidual (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ ≤ R ∧
          ∀ i, |p.2 i| ≤ Real.sqrt (2 * Real.log (2 * n / δ)) := by
  have hmeas : Measurable φ := hact.differentiable.continuous.measurable
  set Xs : Fin m → Fin d → ℝ := fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j
  have hL2 : ∀ α, MemLp (fun w => φ (w ⬝ᵥ Xs α)) 2
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    fun α => (activation_memLp_two hact).1 (Xs α)
  obtain ⟨R, hR0, hR⟩ := exists_initial_residual_radius φ X y hmeas hL2
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨Real.sqrt (2 * ((∑ α : Fin m, ∫ w, φ (w ⬝ᵥ Xs α) ^ 2 ∂(Measure.pi fun _ : Fin d =>
      gaussianReal 0 1)) + 1 + C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, Xs α j ^ 2) / δ), R,
    Real.sqrt_nonneg _, hR0, fun n hn => ?_⟩
  obtain ⟨E, hEm, hEμ, hE⟩ := exists_measurableSet_initial_jacobian_and_readout_bounds φ n d m hn
    Xs hact.differentiable hδ hδ1 _
    (outputJacobian_netFromParams_frobenius_norm_concentration_of_L2 φ n d m Xs C₁
      hact.deriv_bdd hact.differentiable hL2 hδ hδ1)
  have hres : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) =>
      trainingResidual (netFromParams φ n d) Xs y (packParams p.1 p.2)) := by
    simp_rw [trainingResidual_netFromParams_packParams]
    exact (evalVector_joint_measurable φ hmeas Xs).sub_const y
  have hTm := (measurableSet_lt (measurable_const (a := R)) hres.norm).compl
  refine ⟨_, hEm.inter hTm, ?_, fun p hp => ⟨(hE p hp.1).1, not_lt.1 hp.2, (hE p hp.1).2⟩⟩
  exact le_of_eq_of_le (sub_sub _ _ _).symm (measureReal_inter_ge_of_ge _ hTm hEμ
    (one_sub_le_measureReal_compl _ hε.le (hR n)))

open Filter Topology in
/-- **Good event for the Jacobian on a ball.** For every `δ ∈ (0, 1]` and `ε > 0` there are
constants `M` and `R` such that for every radius `r` there is a scale `ℓ n = O(√(log n / n))` with
the following property. For all large widths, there is a measurable event of
`𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - (2 δ + ε)` on which the initial residual has
norm at most `R`, every readout weight is at most `√(2 log (2 n / δ))`, and on the ball of radius
`r` around the initialization the output Jacobian is `M`-bounded and `ℓ n`-Lipschitz relative to
the center. -/
private lemma exists_ball_good_events {φ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂) {d m : ℕ} (X : Fin m → Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ M R : ℝ, 0 < M ∧ 0 ≤ R ∧ ∀ r : ℝ, 0 ≤ r → ∃ ℓ : ℕ → ℝ, (∀ n, 0 ≤ ℓ n) ∧
      Tendsto ℓ atTop (𝓝 0) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ℓ n ≤ A * Real.sqrt (Real.log n / n)) ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - (2 * δ + ε) ∧
        ∀ p ∈ E,
          ‖trainingResidual (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ ≤ R ∧
          (∀ i, |p.2 i| ≤ Real.sqrt (2 * Real.log (2 * n / δ))) ∧
          (∀ θ : EuclideanSpace ℝ (Fin (n * d + n)), ‖θ - packParams p.1 p.2‖ ≤ r →
            ‖outputJacobian (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) θ‖ ≤ M) ∧
          ∀ θ : EuclideanSpace ℝ (Fin (n * d + n)), ‖θ - packParams p.1 p.2‖ ≤ r →
            ‖outputJacobian (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) θ -
              outputJacobian (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
                (packParams p.1 p.2)‖ ≤ ℓ n * ‖θ - packParams p.1 p.2‖ := by
  obtain ⟨-, -, hφ_lip, -⟩ :=
    activation_regularity_of_bounds φ C₁ C₂ hact.deriv_bdd hact.deriv_lip hact.differentiable
  obtain ⟨M₀, R, hM₀, hR, hgood⟩ := exists_initial_good_events hact X y hδ hδ1 hε
  refine ⟨M₀ + 1, R, by positivity, hR, fun r hr => ?_⟩
  have hℓ := tendsto_jacobianLipschitzScale (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) C₁ C₂ hδ r
  refine ⟨_, fun n => by positivity, hℓ, jacobianLipschitzScale_le_sqrt_log_div _ C₁ C₂ hδ r, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (hℓ.mul_const r).eventually (gt_mem_nhds (by rw [zero_mul]; exact one_pos))] with n hn hsm
  obtain ⟨E, hEm, hEμ, hEp⟩ := hgood n hn
  refine ⟨E, hEm, hEμ, fun p hpE => ?_⟩
  obtain ⟨hp1, hres, hp2⟩ := hEp p hpE
  exact ⟨hres, hp2, jacobian_ball_bounds_of_initial_bounds φ n d m hn _ C₁ C₂ hact.deriv_bdd hφ_lip
    hact.deriv_lip hact.differentiable M₀ p hp1 hp2 r _ (M₀ + 1) (by positivity) (by linarith)
    le_rfl⟩

open Filter Topology in
/-- **The initial spectral gap holds with high probability.** If `K_∞ ≥ lam • 1` with `lam > 0`,
then for every `ε > 0` and all large widths there is a measurable event of
`𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - ε` on which the initial empirical NTK has
Rayleigh quotient at least `lam / 2`. -/
private lemma eventually_exists_initial_gap_event {φ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂) {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (X : Fin m → Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hK_gap : (limitingFullNTKMatrix φ X - lam • 1).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - ε ∧
      ∀ p ∈ E, ∀ v : EuclideanSpace ℝ (Fin m), (lam / 2) * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d)
          (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ v.ofLp) := by
  obtain ⟨-, hL2mul, -, hdL2mul⟩ := activation_memLp_two hact (d := d)
  filter_upwards [(tendsto_initMeasure_empiricalNTKMatrix_ge_eps hm hd φ hact.differentiable
    X (fun _ _ => hL2mul _ _) (fun _ _ => hdL2mul _ _) (half_pos hlam)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hU
  exact ⟨_, (measurableSet_empiricalNTKMatrix_dist_ge (n := n) φ hact.differentiable _
    (limitingFullNTKMatrix φ X) (lam / 2)).compl,
    one_sub_le_measureReal_compl _ hε.le hU.le,
    fun p hp => initial_empiricalNTKMatrix_rayleigh_lower_bound_of_frobenius_le φ X n p lam hK_gap
      (not_le.1 hp).le⟩

open Filter Topology in
/-- The three drift rates `2 M ℓ C` (kernel), `ℓ C` (Jacobian) and `ℓ C² / 2` (linearization) of the
bootstrap vanish together with the Jacobian-Lipschitz scale `ℓ`. -/
private lemma tendsto_bootstrap_rates {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop (𝓝 0)) (M C : ℝ) :
    Tendsto (fun n => 2 * M * ℓ n * C) atTop (𝓝 0) ∧ Tendsto (fun n => ℓ n * C) atTop (𝓝 0) ∧
      Tendsto (fun n => ℓ n * C ^ 2 / 2) atTop (𝓝 0) :=
  ⟨by simpa using (hℓ.const_mul (2 * M)).mul_const C, by simpa using hℓ.mul_const C,
    by simpa using (hℓ.mul_const (C ^ 2)).div_const 2⟩

/-- **Jacobian drift and linearization error from a displacement bound.** If the output Jacobian is
`ℓ`-Lipschitz relative to `θ₀` on the ball of radius `r` and `‖θ - θ₀‖ ≤ C ≤ r`, then the Jacobian
moves by at most `ℓ C` and the training outputs differ from their linearization at `θ₀` by at most
`ℓ C² / 2`. -/
private lemma jacobian_drift_and_linearization_error_le {ι : Type*} {m P : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι)
    (hf : ∀ (β : Fin m) (θ : EuclideanSpace ℝ (Fin P)), DifferentiableAt ℝ (f (X β)) θ)
    {θ₀ θ : EuclideanSpace ℝ (Fin P)} {ℓ r C : ℝ} (hℓ : 0 ≤ ℓ)
    (hJ_lip : ∀ θ : EuclideanSpace ℝ (Fin P), ‖θ - θ₀‖ ≤ r →
      ‖outputJacobian f X θ - outputJacobian f X θ₀‖ ≤ ℓ * ‖θ - θ₀‖)
    (hθ : ‖θ - θ₀‖ ≤ C) (hCr : C ≤ r) :
    ‖outputJacobian f X θ - outputJacobian f X θ₀‖ ≤ ℓ * C ∧
      ‖WithLp.toLp 2 (fun α => f (X α) θ) - WithLp.toLp 2 (fun α => f (X α) θ₀) -
        WithLp.toLp 2 (outputJacobian f X θ₀ *ᵥ (θ - θ₀).ofLp)‖ ≤ ℓ * C ^ 2 / 2 := by
  refine ⟨(hJ_lip θ (hθ.trans hCr)).trans (by gcongr),
    (norm_trainingOutputs_sub_linearization_le f X θ₀ r ℓ (fun z _ β => hf β z) hJ_lip
      (hθ.trans hCr)).trans ?_⟩
  calc ℓ / 2 * ‖θ - θ₀‖ ^ 2 ≤ ℓ / 2 * C ^ 2 := by gcongr
    _ = ℓ * C ^ 2 / 2 := by ring

open Filter Topology in
/-- **Deterministic part of positive-gap lazy training.** Suppose that at `θ₀` the residual has norm
at most `R` and the empirical NTK has Rayleigh quotient at least `lam / 2`, and that on the ball of
radius `r` around `θ₀` the output Jacobian is `M`-bounded and `ℓ`-Lipschitz relative to `θ₀`. If
`M R / (lam / 4) ≤ C < r` and `ℓ r ≤ lam / (8 M)`, every gradient flow from `θ₀` keeps a spectral
gap `lam / 4`, decays exponentially, and stays within `C` of `θ₀`; the kernel, the Jacobian and the
linearization error move by at most `2 M ℓ C`, `ℓ C` and `ℓ C² / 2`. -/
private lemma lazy_training_certificate_of_ball_hypotheses {ι : Type*} {m P : ℕ} (hm : 0 < m)
    (f : ι → EuclideanSpace ℝ (Fin P) → ℝ) (X : Fin m → ι) (y : EuclideanSpace ℝ (Fin m))
    (hf : ∀ (β : Fin m) (θ : EuclideanSpace ℝ (Fin P)), DifferentiableAt ℝ (f (X β)) θ)
    {θ₀ : EuclideanSpace ℝ (Fin P)} {M ℓ lam r C R : ℝ} (hM : 0 < M) (hℓ : 0 ≤ ℓ)
    (hlam : 0 < lam) (hr : 0 ≤ r) (hCr : C < r) (hgap : ℓ * r ≤ lam / (8 * M))
    (hC : M * R / (lam / 2 / 2) ≤ C) (hres : ‖trainingResidual f X y θ₀‖ ≤ R)
    (h_rr₀ : ∀ v : EuclideanSpace ℝ (Fin m),
      lam / 2 * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (empiricalNTKMatrix f X θ₀ *ᵥ v.ofLp))
    (hJ_bdd : ∀ θ : EuclideanSpace ℝ (Fin P), ‖θ - θ₀‖ ≤ r → ‖outputJacobian f X θ‖ ≤ M)
    (hJ_lip : ∀ θ : EuclideanSpace ℝ (Fin P), ‖θ - θ₀‖ ≤ r →
      ‖outputJacobian f X θ - outputJacobian f X θ₀‖ ≤ ℓ * ‖θ - θ₀‖)
    {θ_traj : ℝ → EuclideanSpace ℝ (Fin P)}
    (hflow : ForwardGFTrajectory (mseLoss f X y) θ₀ θ_traj) :
    ((∀ t : ℝ, 0 ≤ t →
      (∀ v : EuclideanSpace ℝ (Fin m), (lam / 4) * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (empiricalNTKMatrix f X (θ_traj t) *ᵥ v.ofLp)) ∧
      ‖empiricalNTKMatrix f X (θ_traj t) - empiricalNTKMatrix f X θ₀‖ ≤ 2 * M * ℓ * C ∧
      ‖trainingResidual f X y (θ_traj t)‖ ≤
        ‖trainingResidual f X y θ₀‖ * Real.exp (-(lam / (4 * (m : ℝ))) * t) ∧
      mseLoss f X y (θ_traj t) ≤ mseLoss f X y θ₀ * Real.exp (-(lam / (2 * (m : ℝ))) * t)) ∧
      Tendsto (fun t : ℝ => mseLoss f X y (θ_traj t)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 0 ≤ t → ‖θ_traj t - θ₀‖ ≤ C ∧ ‖outputJacobian f X (θ_traj t)‖ ≤ M ∧
      ‖trainingResidual f X y (θ_traj t)‖ ≤ R * Real.exp (-(lam / (4 * (m : ℝ))) * t) ∧
      ‖outputJacobian f X (θ_traj t) - outputJacobian f X θ₀‖ ≤ ℓ * C ∧
      ‖WithLp.toLp 2 (fun α => f (X α) (θ_traj t)) - WithLp.toLp 2 (fun α => f (X α) θ₀) -
        WithLp.toLp 2 (outputJacobian f X θ₀ *ᵥ (θ_traj t - θ₀).ofLp)‖ ≤ ℓ * C ^ 2 / 2 := by
  have hgap' : 2 * M * ℓ * r ≤ lam / 2 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hgap
    linarith
  have hg := lazy_training_global_bounds_of_ball_hypotheses f X y hflow (fun t β => hf β _) M ℓ
    (lam / 2) r C hM.le hℓ (Nat.cast_pos.2 hm) (half_pos hlam) hr hCr hgap'
    (le_trans (by gcongr) hC) h_rr₀ hJ_bdd hJ_lip
  have h4 : lam / 2 / 2 = lam / 4 := by ring
  have he : lam / 2 / 2 / (m : ℝ) = lam / (4 * m) := by ring
  have he' : 2 * (lam / 2 / 2) / (m : ℝ) = lam / (2 * m) := by ring
  rw [he, he', h4] at hg
  refine ⟨⟨fun t ht => (hg t ht).2, tendsto_zero_of_le_mul_exp_neg (by positivity)
    (fun t _ => by simp only [mseLoss_def]; positivity) fun t ht => (hg t ht).2.2.2.2⟩,
    fun t ht => ?_⟩
  obtain ⟨hdisp, -, -, hres_d, -⟩ := hg t ht
  exact ⟨hdisp, hJ_bdd _ (hdisp.trans hCr.le), hres_d.trans (by gcongr),
    jacobian_drift_and_linearization_error_le f X hf hℓ hJ_lip hdisp hCr.le⟩

/-- **Global lazy-training event with an extra good event and a bootstrap certificate.** This is the
proof of `exists_measurableSet_global_lazy_training_event` with two additions: the good event may be
intersected with any measurable family `Extra n` of probability at least `1 - κ`, and the bootstrap
constants `C` (displacement radius), `M` (Jacobian bound) and `R` (initial residual bound) are
exposed together with the corresponding bounds along every gradient flow. They feed the sharper
average-moment drift estimate `kernel_drift_le_of_neuron_moments`. -/
theorem exists_measurableSet_global_lazy_training_event_with_extra
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (Extra : ∀ n : ℕ, Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)))
    (hExtra_meas : ∀ n, 0 < n → MeasurableSet (Extra n)) {κ : ℝ}
    (hExtra : ∀ n, 0 < n → ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real (Extra n) ≥ 1 -
            κ) :
    ∃ (freezeRate jacRate taylorRate : ℕ → ℝ) (N : ℕ) (C M R : ℝ),
      Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      Filter.Tendsto jacRate Filter.atTop (nhds 0) ∧
      Filter.Tendsto taylorRate Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n ≥ N, freezeRate n ≤ K₀ * Real.sqrt (Real.log n / n)) ∧
      0 ≤ C ∧ 0 ≤ M ∧ 0 ≤ R ∧ ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - 2 * δ - 2 * ε - κ ∧ ∀ p ∈ E,
                p ∈ Extra n ∧
          ‖outputJacobian (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤ M ∧
          (∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ((∀ t : ℝ, 0 ≤ t →
              (∀ v : EuclideanSpace ℝ (Fin m), (lambda_inf / 4) * ‖v‖ ^ 2 ≤
                v.ofLp ⬝ᵥ ((empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)) *ᵥ v.ofLp)) ∧
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n ∧
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)‖ ≤
                ‖trainingResidual (netFromParams φ n d)
                    (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ *
                  Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
              mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                  (θ_traj t) ≤
                mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                    (packParams p.1 p.2) *
                  Real.exp (-(lambda_inf / (2 * (m : ℝ))) * t)) ∧
            Filter.Tendsto (fun t : ℝ => mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)) Filter.atTop (nhds 0)) ∧
            ∀ t : ℝ, 0 ≤ t → ‖θ_traj t - packParams p.1 p.2‖ ≤ C ∧
              ‖outputJacobian (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)‖ ≤ M ∧
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)‖ ≤
                R * Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
              ‖outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                jacRate n ∧
              ‖WithLp.toLp 2 (fun α => netFromParams φ n d
                  (fun j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)) -
                WithLp.toLp 2 (fun α => netFromParams φ n d
                  (fun j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)) -
                WithLp.toLp 2 (outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ
                    (θ_traj t - packParams p.1 p.2).ofLp)‖ ≤ taylorRate n) ∧
          ∀ i : Fin n, |p.2 i| ≤ Real.sqrt (2 * Real.log (2 * n / δ)) := by
  have hφ := hact.differentiable
  obtain ⟨M, R, hM, hR, hgood⟩ := exists_ball_good_events hact X y hδ hδ1 hε
  set C : ℝ := M * R / (lambda_inf / 2 / 2)
  have hC : 0 ≤ C := by positivity
  obtain ⟨ℓ, hℓ0, hℓ, ⟨A, hA, hAev⟩, hev⟩ := hgood (C + 1) (by positivity)
  obtain ⟨hrate, hjac, htay⟩ := tendsto_bootstrap_rates hℓ M C
  have hsmall : ∀ᶠ n in Filter.atTop, ℓ n * (C + 1) < lambda_inf / (8 * M) :=
    (hℓ.mul_const (C + 1)).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop 0).and
    (hsmall.and ((eventually_exists_initial_gap_event hact hm hd X hlambda_inf hK_gap hε).and
      (hev.and hAev))))
  refine ⟨_, _, _, N, C, M, R, hrate, hjac, htay, ⟨2 * M * A * C, by positivity, fun n hn => ?_⟩,
    hC, hM.le, hR, fun n hn => ?_⟩
  · calc 2 * M * ℓ n * C ≤ 2 * M * (A * Real.sqrt (Real.log n / n)) * C := by
          gcongr; exact (hN n hn).2.2.2.2
      _ = 2 * M * A * C * Real.sqrt (Real.log n / n) := by ring
  obtain ⟨hn0, hsm, ⟨U, hUm, hUμ, hUp⟩, ⟨E, hEm, hEμ, hEp⟩, -⟩ := hN n hn
  refine ⟨_, (hEm.inter hUm).inter (hExtra_meas n hn0), le_of_eq_of_le (by ring)
    (measureReal_inter_ge_of_ge _ (hExtra_meas n hn0) (δ₁ := 2 * δ + ε + ε)
      (le_of_eq_of_le (by ring) (measureReal_inter_ge_of_ge _ hUm hEμ hUμ)) (hExtra n hn0)), ?_⟩
  rintro p ⟨⟨hpE, hpU⟩, hpX⟩
  obtain ⟨hres, hp2, hJ_bdd, hJ_lip⟩ := hEp p hpE
  exact ⟨hpX, hJ_bdd _ (by simpa using by positivity), fun θ_traj hflow =>
    lazy_training_certificate_of_ball_hypotheses hm _ _ y (fun β θ =>
      (hasFDerivAt_netFromParams φ n d _ θ fun _ => hφ.differentiableAt).differentiableAt)
    hM (hℓ0 n) hlambda_inf (by positivity) (lt_add_one C) hsm.le le_rfl hres (hUp p hpU) hJ_bdd
    hJ_lip hflow, hp2⟩

/-- **Measurable good event for global positive-gap lazy training, with all bootstrap constants
discharged.** Assume a
`SmoothActivation` (differentiable, bounded derivative, Lipschitz derivative; no bound on the
value of `φ`), and that the limiting kernel satisfies `K_∞ ≥ lambda_inf • 1` with
`lambda_inf > 0`. For every `δ ∈ (0, 1]` and `ε > 0` there are a deterministic sequence
`freezeRate n → 0` and a width `N` such that for every `n ≥ N`,
there is a *measurable* event `E` of `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - 2 * δ - 2
* ε`
such that from every initialization in `E`, every gradient flow started at `θ₀ = packParams W a`
satisfies, for all `t ≥ 0`:

* the empirical NTK has Rayleigh quotient at least `lambda_inf / 4`, i.e. a uniform spectral gap
  (the initial half-gap `lambda_inf / 2` is halved once more inside the bootstrap ball);
* the kernel drift is at most `freezeRate n`;
* the residual norm and the MSE loss decay exponentially, at rates `lambda_inf / (4 m)` and
  `lambda_inf / (2 m)`;

and the training loss tends to `0` as `t → ∞`.

No hypothesis is shaped like the conclusion: the four failure probabilities (Jacobian norm,
maximum readout weight, initial spectral gap, initial residual size) are allocated explicitly, the
residual radius comes from output tightness (`exists_initial_residual_radius`), and the
feasibility inequalities of the deterministic bootstrap hold eventually in `n` because the
Jacobian-Lipschitz scale at a fixed radius vanishes with the width. As for the other event
theorems, this is an a priori estimate for any `ForwardGFTrajectory`. -/
theorem exists_measurableSet_global_lazy_training_event
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n ≥ N, freezeRate n ≤ K₀ * Real.sqrt (Real.log n / n)) ∧
      ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - 2 * δ - 2 * ε ∧ ∀ p ∈ E,
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            (∀ t : ℝ, 0 ≤ t →
              (∀ v : EuclideanSpace ℝ (Fin m), (lambda_inf / 4) * ‖v‖ ^ 2 ≤
                v.ofLp ⬝ᵥ ((empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)) *ᵥ v.ofLp)) ∧
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n ∧
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)‖ ≤
                ‖trainingResidual (netFromParams φ n d)
                    (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ *
                  Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
              mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                  (θ_traj t) ≤
                mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                    (packParams p.1 p.2) *
                  Real.exp (-(lambda_inf / (2 * (m : ℝ))) * t)) ∧
            Filter.Tendsto (fun t : ℝ => mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)) Filter.atTop (nhds 0) := by
  obtain ⟨freezeRate, _, _, N, C, M, R, hrate, -, -, hK₀, -, -, -, h⟩ :=
    exists_measurableSet_global_lazy_training_event_with_extra hm hd φ hact X y lambda_inf
      hlambda_inf hK_gap hδ hδ1 hε (fun _ => Set.univ) (fun _ _ => MeasurableSet.univ) (κ := 0)
      (fun n _ => by simp)
  refine ⟨freezeRate, N, hrate, hK₀, fun n hn => ?_⟩
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  exact ⟨E, hEm, by linarith, fun p hp θ_traj hflow => ((hEp p hp).2.2.1 θ_traj hflow).1⟩

/-- **Global lazy training with kernel drift `O(n⁻¹ᐟ²)`.** Under the hypotheses of
`exists_measurableSet_global_lazy_training_event`, with the same conclusions, the drift rate obeys
`freezeRate n ≤ K₀ / √n` (no logarithm) on a measurable event of probability at least
`1 - 3 δ - 2 ε`. The extra `δ` pays for the Markov bound on the empirical neuron moment
(`exists_neuronMoment_event`); the deterministic estimate is
`kernel_drift_le_of_neuron_moments`. The logarithmic theorem is kept because its event does not need
the fourth-moment observable. -/
theorem exists_measurableSet_global_lazy_training_event_inv_sqrt_width
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n ≥ N, freezeRate n ≤ K₀ / Real.sqrt (n : ℝ)) ∧
      ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - 3 * δ - 2 * ε ∧ ∀ p ∈ E,
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            (∀ t : ℝ, 0 ≤ t →
              (∀ v : EuclideanSpace ℝ (Fin m), (lambda_inf / 4) * ‖v‖ ^ 2 ≤
                v.ofLp ⬝ᵥ ((empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)) *ᵥ v.ofLp)) ∧
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n ∧
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)‖ ≤
                ‖trainingResidual (netFromParams φ n d)
                    (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ *
                  Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
              mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                  (θ_traj t) ≤
                mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                    (packParams p.1 p.2) *
                  Real.exp (-(lambda_inf / (2 * (m : ℝ))) * t)) ∧
            Filter.Tendsto (fun t : ℝ => mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ_traj t)) Filter.atTop (nhds 0) := by
  have hφ := hact.differentiable
  obtain ⟨-, -, hφ_lip, -⟩ :=
    activation_regularity_of_bounds φ C₁ C₂ hact.deriv_bdd hact.deriv_lip hφ
  obtain ⟨hL2, -, -, -⟩ := activation_memLp_two hact (d := d)
  set Xs : Fin m → Fin d → ℝ := fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j with hXs
  obtain ⟨τ, hτ, hτev⟩ := exists_neuronMoment_event hφ.continuous.measurable C₁ C₂ Xs
    (fun α => hL2 (Xs α)) hδ
  obtain ⟨freezeRate, _, _, N, C, M, R, hrate, -, -, -, hC, hM, hR, h⟩ :=
    exists_measurableSet_global_lazy_training_event_with_extra hm hd φ hact X y lambda_inf
      hlambda_inf hK_gap hδ hδ1 hε
      (fun n => {p | (n : ℝ)⁻¹ * ∑ i : Fin n, neuronMoment φ C₁ C₂ Xs (p.1 i) (p.2 i) ≤ τ})
      (fun n hn => (hτev n hn).1) (κ := δ) (fun n hn => (hτev n hn).2)
  have hν : 0 < lambda_inf / (4 * (m : ℝ)) := by positivity
  set K : ℝ := 2 * M * (R / ((m : ℝ) * (lambda_inf / (4 * (m : ℝ)))) *
    Real.sqrt (2 * (1 + C ^ 2) * τ)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨fun n => min (freezeRate n) (K / Real.sqrt (n : ℝ)), max N 1, ?_, ⟨K, hK0,
    fun n _ => min_le_right _ _⟩, fun n hn => ?_⟩
  · simpa using hrate.min (tendsto_const_div_sqrt_natCast_add K 0)
  obtain ⟨E, hEm, hE, hEp⟩ := h n ((le_max_left _ _).trans hn)
  have hn0 : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  refine ⟨E, hEm, by linarith, fun p hp θ_traj hflow => ?_⟩
  obtain ⟨hpX, hJ0, hall, -⟩ := hEp p hp
  obtain ⟨⟨horig, htend⟩, hcert⟩ := hall θ_traj hflow
  refine ⟨fun t ht => ?_, htend⟩
  obtain ⟨hray, hdrift, hres, hloss⟩ := horig t ht
  refine ⟨hray, le_min hdrift ?_, hres, hloss⟩
  have hmom : (n : ℝ)⁻¹ * ∑ i : Fin n, neuronMoment φ C₁ C₂ Xs
      (fun j => packParams p.1 p.2 (paramIndexEquiv n d (Sum.inl (i, j))))
      (packParams p.1 p.2 (paramIndexEquiv n d (Sum.inr i))) ≤ τ := by
    simpa [packParams_apply_idxW, packParams_apply_idxA] using hpX
  have hsharp := kernel_drift_le_of_neuron_moments φ hφ hφ_lip
    hact.deriv_bdd hact.deriv_lip hm Xs y hflow hν (fun t ht => (hcert t ht).1)
    (fun t ht => (hcert t ht).2.2.1) (fun t ht => (hcert t ht).2.1) hJ0 hmom ht
  refine hsharp.trans (le_of_eq ?_)
  rw [hK]; ring

/-- **Kernel freeze on `[0, ∞)` from a positive limiting gap.** The kernel-drift component of
`exists_measurableSet_global_lazy_training_event`: with probability at least
`1 - 2 * δ - 2 * ε` every gradient flow keeps the empirical NTK within `freezeRate n → 0` of its
initial value for all `t ≥ 0`. -/
theorem exists_kernel_freeze_event_of_positive_gap
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1)).real
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t : ℝ, 0 ≤ t →
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤ freezeRate n} ≥
        1 - 2 * δ - 2 * ε := by
  obtain ⟨freezeRate, N, hrate, -, h⟩ := exists_measurableSet_global_lazy_training_event hm hd φ
    hact X y lambda_inf hlambda_inf hK_gap hδ hδ1 hε
  refine ⟨freezeRate, N, hrate, fun n hn => ?_⟩
  obtain ⟨E, -, hE, hEp⟩ := h n hn
  exact hE.trans (measureReal_mono fun p hp θ_traj hflow t ht =>
    ((hEp p hp θ_traj hflow).1 t ht).2.1)

/-- **Global positive-gap lazy training limit (paper-facing form).** Let `θ n p` be trajectories
that solve the gradient-flow ODE for `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-almost every initialization, and
assume the
limiting kernel satisfies `K_∞ ≥ lambda_inf • 1`, `lambda_inf > 0`. For every confidence
`η ∈ (0, 1]` there are a drift rate `freezeRate n → 0`, with
`freezeRate n ≤ K₀ √(log n / n)` (the logarithm comes from the maximum readout weight), and a width
`N` such that for `n ≥ N` there is a *measurable* initialization event `E` of probability at least
`1 - η` on which, for almost every initialization, and all `t ≥ 0`: the empirical NTK has Rayleigh
quotient at least `lambda_inf / 4`, it stays within `freezeRate n` of `K_n(0)`, and the residual
norm and MSE loss decay exponentially; moreover the loss tends to `0` as `t → ∞`.

The exact limiting trajectory and the fixed-time weak limits are the separate theorems
`tendstoInDistribution_trainingResidual_matrix_exp` and
`tendstoInDistribution_trainingOutputs_matrix_exp`. -/
theorem global_positive_gap_lazy_training_limit
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n ≥ N, freezeRate n ≤ K₀ * Real.sqrt (Real.log n / n)) ∧
      ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - η ∧ ∀ᵐ p ∂((Measure.pi fun _ : Fin n =>
                Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n =>
                gaussianReal 0 1)), p ∈ E →
          (∀ t : ℝ, 0 ≤ t →
            (∀ v : EuclideanSpace ℝ (Fin m), (lambda_inf / 4) * ‖v‖ ^ 2 ≤
              v.ofLp ⬝ᵥ ((empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ n p t)) *ᵥ v.ofLp)) ∧
            ‖empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ n p t) -
              empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
              freezeRate n ∧
            ‖trainingResidual (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t)‖ ≤
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ *
                Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
            mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                (θ n p t) ≤
              mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                  (packParams p.1 p.2) *
                Real.exp (-(lambda_inf / (2 * (m : ℝ))) * t)) ∧
          Filter.Tendsto (fun t : ℝ => mseLoss (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t)) Filter.atTop (nhds 0) := by
  obtain ⟨freezeRate, N, hrate, hK₀, h⟩ := exists_measurableSet_global_lazy_training_event hm hd
    φ hact X y lambda_inf hlambda_inf hK_gap (δ := η / 4) (ε := η / 4) (by positivity)
    (by linarith) (by positivity)
  refine ⟨freezeRate, N, hrate, hK₀, fun n hn => ?_⟩
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  exact ⟨E, hEm, le_of_eq_of_le (by ring) hE, (hθ_flow n).mono fun p hflow hpE =>
    hEp p hpE (θ n p) hflow⟩

/-- **Global positive-gap lazy training limit with drift `O(n⁻¹ᐟ²)`.** The statement of
`global_positive_gap_lazy_training_limit` with the drift rate improved from `O(√(log n / n))` to
`freezeRate n ≤ K₀ / √n`, at the same confidence `1 - η`. The improvement replaces the maximum
readout weight by an average of a per-neuron moment
(`exists_measurableSet_global_lazy_training_event_inv_sqrt_width`). -/
theorem global_positive_gap_lazy_training_limit_inv_sqrt_width
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    (θ : ∀ n : ℕ, (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin (n * d + n)))
    (hθ_flow : ∀ n, ∀ᵐ p ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
      ForwardGFTrajectory (mseLoss (netFromParams φ n d)
        (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) (θ n p))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n ≥ N, freezeRate n ≤ K₀ / Real.sqrt (n : ℝ)) ∧
      ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - η ∧ ∀ᵐ p ∂((Measure.pi fun _ : Fin n =>
                Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n =>
                gaussianReal 0 1)), p ∈ E →
          (∀ t : ℝ, 0 ≤ t →
            (∀ v : EuclideanSpace ℝ (Fin m), (lambda_inf / 4) * ‖v‖ ^ 2 ≤
              v.ofLp ⬝ᵥ ((empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ n p t)) *ᵥ v.ofLp)) ∧
            ‖empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ n p t) -
              empiricalNTKMatrix (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
              freezeRate n ∧
            ‖trainingResidual (netFromParams φ n d)
                (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t)‖ ≤
              ‖trainingResidual (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ *
                Real.exp (-(lambda_inf / (4 * (m : ℝ))) * t) ∧
            mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                (θ n p t) ≤
              mseLoss (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y
                  (packParams p.1 p.2) *
                Real.exp (-(lambda_inf / (2 * (m : ℝ))) * t)) ∧
          Filter.Tendsto (fun t : ℝ => mseLoss (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (θ n p t)) Filter.atTop (nhds 0) := by
  obtain ⟨freezeRate, N, hrate, hK₀, h⟩ :=
    exists_measurableSet_global_lazy_training_event_inv_sqrt_width hm hd φ hact X y lambda_inf
    hlambda_inf hK_gap (δ := η / 5) (ε := η / 5) (by positivity)
    (by linarith) (by positivity)
  refine ⟨freezeRate, N, hrate, hK₀, fun n hn => ?_⟩
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  exact ⟨E, hEm, le_of_eq_of_le (by ring) hE, (hθ_flow n).mono fun p hflow hpE =>
    hEp p hpE (θ n p) hflow⟩

/-- **Single-confidence form of `exists_kernel_freeze_event_of_positive_gap`.** For every
confidence level `η ∈ (0, 1]` there are a deterministic drift rate `freezeRate n → 0` and a width
`N` such that for `n ≥ N`, with `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - η`, every
gradient flow
from `packParams W a` keeps the empirical NTK within `freezeRate n` of its initial value for all
`t ≥ 0`. This is the main theorem with `δ = ε = η / 4`.

This is an a priori estimate for any `ForwardGFTrajectory`; it does not assert that gradient flows
exist. -/
theorem exists_kernel_freeze_event_of_positive_gap_of_confidence
    {d m : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1)).real
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t : ℝ, 0 ≤ t →
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n} ≥ 1 - η := by
  obtain ⟨freezeRate, N, hrate, h⟩ := exists_kernel_freeze_event_of_positive_gap hm hd φ hact X y
    lambda_inf hlambda_inf hK_gap (δ := η / 4) (ε := η / 4)
    (by positivity) (by linarith) (by positivity)
  exact ⟨freezeRate, N, hrate, fun n hn => le_of_eq_of_le (by ring) (h n hn)⟩

/-- **Measurable good event for finite-horizon lazy training (no spectral gap).** Assume a
`SmoothActivation` (no bound on the value of `φ`). For every horizon
`T ≥ 0`, `δ ∈ (0, 1]` and `ε > 0` there are a radius `R ≥ 0`, a deterministic sequence
`freezeRate n → 0` and a width `N` such that for `n ≥ N` there is a *measurable* event `E` of
`𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - 2 * δ - ε` on which the initial residual has
norm at
most `R` and every gradient flow from `packParams W a`, for all `t ∈ [0, T]`,
keeps the empirical NTK within `freezeRate n` of its initial value, keeps the output Jacobian within
`jacRate n` of its initial value (*Jacobian* freezing, which is strictly stronger than kernel
freezing since `K = J Jᵀ`), and stays within `taylorRate n` of its initialization linearization
`f(θ₀) + J(θ₀) (θ(t) - θ₀)`. All three rates tend to `0`; they come from the single displacement
bound `‖θ(t) - θ₀‖ ≤ C` and the Jacobian Lipschitz scale `ℓ n` (`jacRate n = ℓ n C`,
`taylorRate n = ℓ n C² / 2` by `norm_trainingOutputs_sub_linearization_le`).

Unlike the positive-gap event, no lower bound on the spectrum of the limiting kernel is assumed:
positive semidefiniteness bounds the residual by its initial size
(`finite_horizon_kernel_freeze_bound`), the initial residual is controlled by
`exists_initial_residual_radius`, and the displacement radius `r = C + 1` with `C = T * M * R / m`
depends on `T`. Exposing a measurable event (rather than only its measure) lets later arguments
intersect it with other events and take complements. This is an a priori estimate for any
`GFTrajectory`; it does not assert that gradient flows exist. -/
theorem exists_measurableSet_finite_horizon_lazy_training_event
    {d m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (T : ℝ) (hT : 0 ≤ T)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (R C M : ℝ) (freezeRate jacRate taylorRate : ℕ → ℝ) (N : ℕ), 0 ≤ R ∧
      Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧
      Filter.Tendsto jacRate Filter.atTop (nhds 0) ∧
      Filter.Tendsto taylorRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - 2 * δ - ε ∧
        ∀ p ∈ E,
          ‖trainingResidual (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ ≤ R ∧
          (∀ i : Fin n, |p.2 i| ≤ Real.sqrt (2 * Real.log (2 * n / δ))) ∧
          ‖outputJacobian (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤ M ∧
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n ∧
              ‖outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                jacRate n ∧
              ‖WithLp.toLp 2 (fun α => netFromParams φ n d
                  (fun j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t)) -
                WithLp.toLp 2 (fun α => netFromParams φ n d
                  (fun j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)) -
                WithLp.toLp 2 (outputJacobian (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ
                    (θ_traj t - packParams p.1 p.2).ofLp)‖ ≤ taylorRate n ∧
              ‖θ_traj t - packParams p.1 p.2‖ ≤ C := by
  have hφ := hact.differentiable
  -- Deterministic bootstrap constants; the displacement target `C` grows linearly with `T`.
  obtain ⟨M, R, hM, hR, hgood⟩ := exists_ball_good_events hact X y hδ hδ1 hε
  set C : ℝ := T * M * R / m
  have hC : 0 ≤ C := by positivity
  obtain ⟨ℓ, hℓ0, hℓ, -, hev⟩ := hgood (C + 1) (by positivity)
  obtain ⟨hrate, hjac, htay⟩ := tendsto_bootstrap_rates hℓ M C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨R, C, M, _, _, _, N, hR, hrate, hjac, htay, fun n hn => ?_⟩
  obtain ⟨E, hEm, hEμ, hEp⟩ := hN n hn
  refine ⟨E, hEm, le_of_eq_of_le (by ring) hEμ, fun p hpE => ?_⟩
  obtain ⟨hres, hp2, hJ_bdd, hJ_lip⟩ := hEp p hpE
  refine ⟨hres, hp2, hJ_bdd _ (by simpa using by positivity), fun θ_traj hflow t ht => ?_⟩
  have hdiff : ∀ (β : Fin m) θ, DifferentiableAt ℝ
      (netFromParams φ n d (fun j => (Real.sqrt (d : ℝ))⁻¹ * X β j)) θ := fun β θ =>
    (hasFDerivAt_netFromParams φ n d _ θ fun _ => hφ.differentiableAt).differentiableAt
  have hC_ge : T * M * ‖trainingResidual (netFromParams φ n d)
      (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ / m ≤ T * M * R / m := by
    gcongr
  have hdisp := finite_horizon_displacement_bound _ _ y hflow (fun t β => hdiff β _) T M (C + 1) C
    hT hM.le (Nat.cast_pos.2 hm) (by positivity) (lt_add_one C) hC_ge hJ_bdd t ht
  obtain ⟨hJ, hlin⟩ := jacobian_drift_and_linearization_error_le _ _ hdiff (hℓ0 n) hJ_lip hdisp
    (lt_add_one C).le
  exact ⟨finite_horizon_kernel_freeze_bound _ _ y hflow (fun t β => hdiff β _) T M (ℓ n) (C + 1) C
    hT hM.le (hℓ0 n) (Nat.cast_pos.2 hm) (by positivity) (lt_add_one C) hC_ge hJ_bdd hJ_lip t ht,
    hJ, hlin, hdisp⟩

/-- **Measurable good event for the finite-horizon kernel freeze (no spectral gap).** The kernel
component of `exists_measurableSet_finite_horizon_lazy_training_event`: with probability at least
`1 - 2 * δ - ε` the initial residual has norm at most `R` and every gradient flow keeps the
empirical NTK within `freezeRate n → 0` of its initial value on `[0, T]`. -/
theorem exists_measurableSet_finite_horizon_kernel_freeze
    {d m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (T : ℝ) (hT : 0 ≤ T)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (R : ℝ) (freezeRate : ℕ → ℝ) (N : ℕ), 0 ≤ R ∧
      Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ∃ E : Set ((Fin n → Fin d → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
            fun _ : Fin n => gaussianReal 0 1)).real E ≥ 1 - 2 * δ - ε ∧
        ∀ p ∈ E,
          ‖trainingResidual (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y (packParams p.1 p.2)‖ ≤ R ∧
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n := by
  obtain ⟨R, _, _, freezeRate, _, _, N, hR, hrate, -, -, h⟩ :=
    exists_measurableSet_finite_horizon_lazy_training_event hm φ hact X y T hT hδ hδ1 hε
  refine ⟨R, freezeRate, N, hR, hrate, fun n hn => ?_⟩
  obtain ⟨E, hEm, hE, hEp⟩ := h n hn
  exact ⟨E, hEm, hE, fun p hp => ⟨(hEp p hp).1, fun θ_traj hflow t ht =>
    ((hEp p hp).2.2.2 θ_traj hflow t ht).1⟩⟩

/-- **Finite-horizon kernel freeze with no spectral gap.** Consequence of
`exists_measurableSet_finite_horizon_kernel_freeze`: for every horizon `T ≥ 0`, `δ ∈ (0, 1]` and
`ε > 0` there are a deterministic sequence `freezeRate n → 0` and a width `N` such that for `n ≥ N`,
with `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`-probability at least `1 - 2 * δ - ε`, every gradient flow started at
`packParams W a` keeps the empirical NTK within `freezeRate n` of its initial value on `[0, T]`.
No lower bound on the spectrum of the limiting kernel is assumed, in contrast to
`exists_kernel_freeze_event_of_positive_gap`. -/
theorem exists_finite_horizon_kernel_freeze_event
    {d m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (T : ℝ) (hT : 0 ≤ T)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1)).real
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n} ≥ 1 - 2 * δ - ε := by
  obtain ⟨R, freezeRate, N, -, hrate, h⟩ :=
    exists_measurableSet_finite_horizon_kernel_freeze hm φ hact X y T hT hδ hδ1 hε
  refine ⟨freezeRate, N, hrate, fun n hn => ?_⟩
  obtain ⟨E, -, hE, hEp⟩ := h n hn
  exact hE.trans (measureReal_mono fun p hp => (hEp p hp).2)

/-- **Single-confidence form of `exists_finite_horizon_kernel_freeze_event`** (`δ = ε = η / 3`):
probability at least `1 - η` for `η ∈ (0, 1]`. -/
theorem exists_finite_horizon_kernel_freeze_event_of_confidence
    {d m : ℕ} (hm : 0 < m) (φ : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hact : SmoothActivation φ C₁ C₂)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m)) (T : ℝ) (hT : 0 ≤ T)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (freezeRate : ℕ → ℝ) (N : ℕ), Filter.Tendsto freezeRate Filter.atTop (nhds 0) ∧ ∀ n ≥ N,
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1)).real
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) |
          ∀ θ_traj : ℝ → EuclideanSpace ℝ (Fin (n * d + n)),
            ForwardGFTrajectory (mseLoss (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) y) (packParams p.1 p.2) θ_traj →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              ‖empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (θ_traj t) -
                empiricalNTKMatrix (netFromParams φ n d)
                  (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2)‖ ≤
                freezeRate n} ≥ 1 - η := by
  obtain ⟨freezeRate, N, hrate, h⟩ := exists_finite_horizon_kernel_freeze_event hm φ hact X y T hT
    (δ := η / 3) (ε := η / 3) (by positivity)
    (by linarith) (by positivity)
  exact ⟨freezeRate, N, hrate, fun n hn => le_of_eq_of_le (by ring) (h n hn)⟩

end InitializationEvents

end

end NTK
