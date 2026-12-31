/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.FreeEnergyPathODE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumExpansion
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricFreeEnergy
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumMoments
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A priori Grönwall bounds on the interpolating free energy fluctuations

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of Theorem
2.5.3, Eq. (2.110) and the decoupled endpoint bound at `s = 0`.

Combining the centered-moment ODE `hasDerivAt_interpolating_centered_moment_pow` (Eq. (2.108))
with the Hölder remainder bounds (2.109) and Young's inequality yields the differential
inequality `ψ'(s) ≤ K(k)((N + 1)^{-k/2} + ψ(s))` for even `k`, where `ψ(s) = 𝔼[V(s)^k]`. Forward
Grönwall comparison (`le_exp_mul_add_of_exists_hasDerivAt_Ioo`) and the moment expansion
`abs_integral_interpolating_zero_pow_sub_le` at the decoupled endpoint `s = 0` give
`𝔼[V(s)^{2p}] ≤ C (N + 1)^{-p}`, and Cauchy-Schwarz extends the estimate to
`𝔼[|V(s)|^k] ≤ C (N + 1)^{-k/2}` for all `k : ℕ`, uniformly in `s ∈ [0, 1]`.

## Main declarations

* `SpinGlasses.abs_integral_interpolating_zero_pow_sub_le`: the moments of `A(0) - RS(0)` are the
  Gaussian ones up to an error of order `(√(N + 1))⁻¹ ^ (m + 1)`.
* `SpinGlasses.integral_interpolating_centered_abs_pow_le`: a priori bound
  `𝔼[|A(s) - RS(s)|^k] ≤ C (√(N + 1))⁻¹ ^ k` uniformly in `s ∈ [0, 1]`, with `K` depending on `D`
  and `C` depending on `D, k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

open scoped InterpolatingNotation

/-- The standard Gaussian law on `ℝ`. -/
local notation "γ" => gaussianReal 0 1

namespace InterpolatingNotation

/-- The variance `Var_z(log cosh(z √r)) + α Var_z(log 𝔼_ξ exp u(√q z + √(1 - q) ξ))` of the limit of
`√(N + 1) (A(0) - RS(0))` at the decoupled endpoint `s = 0`. -/
scoped notation "v₀[" u ", " α ", " q ", " r "]" =>
  ((∫ z : ℝ, Real.log (Real.cosh (z * √r)) ^ 2 ∂gaussianReal 0 1) -
      (∫ z : ℝ, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1) ^ 2) +
    α * ((∫ z : ℝ, ψ[u, q](z) ^ 2 ∂gaussianReal 0 1) - (∫ z : ℝ, ψ[u, q](z) ∂gaussianReal 0 1) ^ 2)

end InterpolatingNotation

/-- Absorb the sublinear moment powers in the differential inequality (2.110). -/
private lemma div_mul_rpow_sub_div_le
    {C L ψ : ℝ} {j n : ℕ} (hC : 0 ≤ C) (hn : 0 < n) (hj : j ≤ 2) (hjn : j ≤ n)
    (hL : 1 ≤ L) (hψ : 0 ≤ ψ) :
    C / L * ψ ^ (((n - j : ℕ) : ℝ) / n) ≤ C * ((√L)⁻¹ ^ n + ψ) := by
  have hx : 0 ≤ (√L)⁻¹ := by positivity
  have hx1 : (√L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hL)
  have hx2 : (√L)⁻¹ ^ 2 = L⁻¹ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
  rw [div_eq_mul_inv, mul_assoc, ← hx2]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx hx1 hj)
    (Real.rpow_nonneg hψ _)).trans (Real.pow_mul_rpow_sub_div_le_add hx hψ hn hjn)) hC

/-- Continuity of `s ↦ 𝔼[(A(s) - RS(s))^m]` on `[0, 1]`. -/
lemma continuousOn_interpolating_centered_moment_pow
    {N M : ℕ} {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q r : ℝ) (m : ℕ) :
    ContinuousOn (fun s => ∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ m
      ∂interpDisorderLaw N M) (Icc (0 : ℝ) 1) := by
  have hRS : Continuous fun s : ℝ => RS[N, M, u, q, r](s) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hRS.continuousOn
  have hlog {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := measurable_and_abs_log_interpPartition_le
    (N := N) (M := M) hu.measurable hB q r hs.1
  have hdom := (memLp_interp_log_partition_and_deriv (N := N) (M := M) hu.measurable hB (D₁ := 0)
    q r C 1 le_rfl ((m : ℕ) : ℝ≥0)).2.1
  refine continuousOn_of_dominated (fun s hs =>
      (((hlog hs).1.const_mul _).sub_const _ |>.pow_const m).aestronglyMeasurable)
    (fun s hs => ae_of_all _ fun ω => ?_) (MemLp.integrable_pow (m := m) hdom)
    (ae_of_all _ fun ω => ((continuousOn_const.mul (continuousOn_log_integral_exp_interpEnergy N M
      (by fun_prop) (abs_sum_comp_apply_le hB) q r ω)).sub hRS.continuousOn).pow m)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_
    ((hC s hs).trans (le_abs_self C)))) m
  rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (N : ℝ) + 1))]
  exact mul_le_mul_of_nonneg_left ((hlog hs).2 ω) (by positivity)

/-! ### The decoupled endpoint `s = 0` -/

/-- The centered spin-field summand has Gaussian moments bounded by the powers of its linear
envelope. The uncentered summand is in `L²` for computing its variance. -/
lemma centered_log_cosh_gaussianReal_moments {D r : ℝ} (hr : √r ≤ |D|) :
    MemLp (fun z => Real.log (Real.cosh (z * √r))) 2 γ ∧
      ∫ z, (Real.log (Real.cosh (z * √r)) - ∫ y, Real.log (Real.cosh (y * √r)) ∂γ) ∂γ = 0 ∧
      (∀ j : ℕ, Integrable (fun z => (Real.log (Real.cosh (z * √r)) -
        ∫ y, Real.log (Real.cosh (y * √r)) ∂γ) ^ j) γ) ∧
      ∀ j : ℕ, |∫ z, (Real.log (Real.cosh (z * √r)) -
        ∫ y, Real.log (Real.cosh (y * √r)) ∂γ) ^ j ∂γ| ≤ ∫ z, (|D| * (|z| + 1)) ^ j ∂γ := by
  have hF : AEStronglyMeasurable (fun z => Real.log (Real.cosh (z * √r))) γ :=
    ((Real.continuous_cosh.comp (by fun_prop)).log
      fun _ => (Real.cosh_pos _).ne').aestronglyMeasurable
  have hle (z : ℝ) : |Real.log (Real.cosh (z * √r))| ≤ |D| * |z| := by
    rw [abs_of_nonneg (Real.log_cosh_nonneg _)]
    refine (Real.log_cosh_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg z)
  have hG (j : ℕ) : MemLp (fun z : ℝ => |D| * |z|) j γ :=
    (IsGaussian.memLp_id γ j (by simp)).norm.const_mul |D|
  obtain ⟨h0, hi, hm⟩ := integral_sub_integral_pow_of_abs_le hF hG hle (c := |D|) (by
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (abs_nonneg D) integral_abs_gaussianReal_le_one)
  exact ⟨(hG 2).mono' hF (ae_of_all _ hle), h0, hi,
    fun j => (hm j).trans_eq (by simp only [mul_add, mul_one])⟩

/-- The centered constraint summand is bounded by twice the bound on the potential. -/
lemma centered_log_integral_exp_cavityPath_moments
    {u : ℝ → ℝ} {D : ℝ} (hu : Measurable u) (hB : ∀ x, |u x| ≤ |D|) (q : ℝ) :
    MemLp (fun z => ψ[u, q](z)) 2 γ ∧
      ∫ z, (ψ[u, q](z) - ∫ y, ψ[u, q](y) ∂γ) ∂γ = 0 ∧
      (∀ j : ℕ, Integrable (fun z => (ψ[u, q](z) - ∫ y, ψ[u, q](y) ∂γ) ^ j) γ) ∧
      ∀ j : ℕ, |∫ z, (ψ[u, q](z) - ∫ y, ψ[u, q](y) ∂γ) ^ j ∂γ| ≤ (2 * |D|) ^ j := by
  have hF : AEStronglyMeasurable (fun z => ψ[u, q](z)) γ :=
    (Real.measurable_log.comp (measurable_integral_exp_cavityPath hu q)).aestronglyMeasurable
  have hle (z : ℝ) : |ψ[u, q](z)| ≤ |D| := abs_log_integral_exp_cavityPath_le hu hB q z
  obtain ⟨h0, hi, hm⟩ := integral_sub_integral_pow_of_abs_le hF (fun j => memLp_const |D|) hle
    (c := |D|) (by simp)
  exact ⟨(memLp_const |D|).mono' hF (ae_of_all _ hle), h0, hi,
    fun j => (hm j).trans_eq (by simp [two_mul])⟩

/-- The variance as the mean of the centered square. -/
private lemma integral_sub_integral_sq {F : ℝ → ℝ} (hF : MemLp F 2 γ) :
    ∫ z, (F z - ∫ y, F y ∂γ) ^ 2 ∂γ = (∫ z, F z ^ 2 ∂γ) - (∫ z, F z ∂γ) ^ 2 := by
  rw [← variance_eq_integral hF.aemeasurable, variance_eq_sub hF]
  rfl

/-- The variance at the decoupled endpoint is bounded in terms of `D`. -/
private lemma abs_interpolating_zero_variance_le {u : ℝ → ℝ} {D α r : ℝ} (hu : Measurable u)
    (hB : ∀ x, |u x| ≤ |D|) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : √r ≤ |D|) (q : ℝ) :
    |v₀[u, α, q, r]| ≤ (∫ z : ℝ, (|D| * (|z| + 1)) ^ 2 ∂γ) + (2 * |D|) ^ 2 := by
  obtain ⟨hX, -, -, hX2⟩ := centered_log_cosh_gaussianReal_moments hr
  obtain ⟨hY, -, -, hY2⟩ := centered_log_integral_exp_cavityPath_moments hu hB q
  rw [← integral_sub_integral_sq hX, ← integral_sub_integral_sq hY]
  refine (abs_add_le _ _).trans (add_le_add (hX2 2) ?_)
  rw [abs_mul, abs_of_nonneg hα0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hα1).trans (hY2 2)

/-- The external field `z'` and the shared Gaussians `z` of the disorder `((g, z), z')` are
independent standard Gaussian vectors. -/
private lemma measurePreserving_interpDisorder_fields (N M : ℕ) :
    MeasurePreserving (fun ω : InterpDisorder N M => (ω.2, ω.1.2)) (interpDisorderLaw N M)
      ((Measure.pi fun _ : Fin (N + 1) => γ).prod (Measure.pi fun _ : Fin M => γ)) :=
  Measure.measurePreserving_swap.comp (measurePreserving_snd.prod (MeasurePreserving.id _))

/-- **Quantitative moment expansion at the decoupled endpoint `s = 0`:**
`|𝔼[(A(0) - RS(0))^m] - (√(N + 1))⁻¹^m a(m) b₀^{m/2}| ≤ C (√(N + 1))⁻¹^{m+1}`,
uniformly over `N, M, u, q, r` satisfying `|u| ≤ |D|`, `M ≤ N + 1`, and `r ≤ |D|²`, where
`b₀ = Var_z(log cosh(z √r)) + α Var_z(log 𝔼_ξ exp u(θ))`. (Corrects the misprint `N^{k/2}` in the
book to `(N + 1)^{-k/2}`.) -/
theorem abs_integral_interpolating_zero_pow_sub_le (D : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ}, Measurable u → (∀ x, |u x| ≤ |D|) →
        (M : ℝ) ≤ (N : ℝ) + 1 → ∀ {q r : ℝ}, r ≤ |D| ^ 2 →
        |∫ ω, (A[N, M, u, q, r](0, ω) - RS[N, M, u, q, r](0)) ^ m ∂interpDisorderLaw N M -
            (√((N : ℝ) + 1))⁻¹ ^ m * (∫ x : ℝ, x ^ m ∂γ) *
              v₀[u, (M : ℝ) / ((N : ℝ) + 1), q, r] ^ (m / 2)| ≤
          C * (√((N : ℝ) + 1))⁻¹ ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_add_pow_avg_two_pi_sub_le_of_le_mul
    (fun j => ∫ z : ℝ, (|D| * (|z| + 1)) ^ j ∂γ) (fun j => (2 * |D|) ^ j)
    (fun _ => integral_nonneg fun _ => by positivity) (fun _ => by positivity)
    (a := fun n => ∫ x : ℝ, x ^ n ∂γ) (by simp) (by simp [integral_id_gaussianReal])
    (fun n => integral_pow_add_two_gaussianReal n) 1 m
  refine ⟨C, hC0, fun N M u hu hB hMN q r hr => ?_⟩
  obtain ⟨hX, hX0, hXi, hXm⟩ := centered_log_cosh_gaussianReal_moments
    ((Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq (abs_nonneg D)))
  obtain ⟨hY, hY0, hYi, hYm⟩ := centered_log_integral_exp_cavityPath_moments hu hB q
  have h := hC γ γ (fun j _ => hXi j) hX0 (fun j _ => hXm j) (fun j _ => hYi j) hY0
    (fun j _ => hYm j) (N + 1) M (Nat.succ_pos N) (by push_cast; rwa [one_mul])
  rw [integral_sub_integral_sq hX, integral_sub_integral_sq hY,
    ← (measurePreserving_interpDisorder_fields N M).integral_comp_of_aestronglyMeasurable] at h
  · push_cast at h
    simp_rw [sub_rs_interpolating_zero_eq hu (fun x => le_of_abs_le (hB x)) q r]
    exact h
  · have h1 : Measurable fun z : ℝ => Real.log (Real.cosh (z * √r)) :=
      ((Real.continuous_cosh.comp (by fun_prop)).log fun _ => (Real.cosh_pos _).ne').measurable
    have h2 : Measurable fun z => ψ[u, q](z) :=
      Real.measurable_log.comp (measurable_integral_exp_cavityPath hu q)
    exact ((((Finset.measurable_sum _ fun i _ => (h1.sub_const _).comp
      ((measurable_pi_apply i).comp measurable_fst)).const_mul _).add
      ((Finset.measurable_sum _ fun j _ => (h2.sub_const _).comp
        ((measurable_pi_apply j).comp measurable_snd)).const_mul _)).pow_const m
        ).aestronglyMeasurable

/-- Decoupled endpoint `s = 0` bound for even moments `2 * p`, from the moment expansion
`abs_integral_interpolating_zero_pow_sub_le`: `𝔼[(A_0 - RS_0)^{2p}] ≤ C (√(N + 1))⁻¹ ^ (2p)`. -/
private lemma integral_interpolating_zero_even_pow_le (D : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ}, Measurable u → (∀ x, |u x| ≤ |D|) →
        (M : ℝ) ≤ (N : ℝ) + 1 → ∀ {q r : ℝ}, r ≤ |D| ^ 2 →
        ∫ ω, (A[N, M, u, q, r](0, ω) - RS[N, M, u, q, r](0)) ^ (2 * p) ∂interpDisorderLaw N M ≤
          C * (√((N : ℝ) + 1))⁻¹ ^ (2 * p) := by
  obtain ⟨C, hC0, hC⟩ := abs_integral_interpolating_zero_pow_sub_le D (2 * p)
  let b : ℝ := (∫ z : ℝ, (|D| * (|z| + 1)) ^ 2 ∂γ) + (2 * |D|) ^ 2
  have hb0 : 0 ≤ b := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have ha0 : 0 ≤ ∫ x : ℝ, x ^ (2 * p) ∂γ :=
    integral_nonneg fun _ => (even_two_mul p).pow_nonneg _
  refine ⟨(∫ x : ℝ, x ^ (2 * p) ∂γ) * b ^ p + C, by positivity, ?_⟩
  intro N M u hu hB hMN q r hr
  have hL : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hv := abs_interpolating_zero_variance_le (α := (M : ℝ) / ((N : ℝ) + 1)) hu hB
    (by positivity) ((div_le_one (by positivity)).2 hMN)
    ((Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq (abs_nonneg D))) q
  have hvp : v₀[u, (M : ℝ) / ((N : ℝ) + 1), q, r] ^ (2 * p / 2) ≤ b ^ p := by
    rw [Nat.mul_div_cancel_left p two_pos]
    exact (le_abs_self _).trans ((abs_pow _ p).trans_le (pow_le_pow_left₀ (abs_nonneg _) hv p))
  have h1 := sub_le_iff_le_add.1 ((le_abs_self _).trans (hC N M hu hB hMN (q := q) hr))
  have hε : (√((N : ℝ) + 1))⁻¹ ^ (2 * p + 1) ≤ (√((N : ℝ) + 1))⁻¹ ^ (2 * p) :=
    pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hL)) (Nat.le_succ _)
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hε hC0)
    (mul_le_mul_of_nonneg_left hvp (by positivity))).trans_eq ?_)
  ring

/-! ### The Grönwall argument for even moments -/

/-- Differential inequality Eq. (2.110) for the even moments of order `2 * (p + 1)`. -/
private theorem exists_hasDerivAt_interpolating_centered_even_moment_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∃ d, HasDerivAt (fun t => ∫ ω, (A[N, M, u, q, r](t, ω) - RS[N, M, u, q, r](t)) ^
            (2 * (p + 1)) ∂interpDisorderLaw N M) d s ∧
          d ≤ C * (∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (2 * (p + 1))
            ∂interpDisorderLaw N M) + C * (√((N : ℝ) + 1))⁻¹ ^ (2 * (p + 1)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := abs_interpolating_overlap_product_mul_pow_sub_one_le D
  obtain ⟨K₂, _, h₂⟩ := abs_interpolating_overlap_product_mul_pow_sub_two_le D
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, fun p => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ (2 * (p + 1))
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ (2 * (p + 1))
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hle {x : ℝ} (hx : x ≤ max K₁ K₂) := (mul_le_mul_of_nonneg_left hx hα0).trans hα
  obtain ⟨hq1, hr1⟩ := mem_Icc_of_rs_equations hu hα0
    (by simpa using hle (hK₁.trans (le_max_left _ _))) hq hr
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  refine ⟨_, hasDerivAt_interpolating_centered_moment_pow (N := N) (M := M) hu hq1 hr1.1 hs _, ?_⟩
  have b₁ := (le_abs_self _).trans (h₁ N M hs' hd hb (hle (le_max_left _ _)) hq hr)
  have b₂ := (le_abs_self _).trans (h₂ N M hs' hd hb (hle (le_max_right _ _)) hq hr)
  simp only [(even_two_mul (p + 1)).pow_abs] at b₁ b₂
  have hψ : 0 ≤ ∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (2 * (p + 1))
      ∂interpDisorderLaw N M := integral_nonneg fun _ => (even_two_mul _).pow_nonneg _
  have b₃ : 0 ≤ r * q / (2 * ((N : ℝ) + 1)) * ((2 * (p + 1) : ℕ) : ℝ) *
      (((2 * (p + 1) : ℕ) : ℝ) - 1) * ∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^
        (2 * (p + 1) - 2) ∂interpDisorderLaw N M := by
    have hk : (0 : ℝ) ≤ ((2 * (p + 1) : ℕ) : ℝ) - 1 := by
      push_cast
      linarith [p.cast_nonneg (α := ℝ)]
    have hrq := mul_nonneg hr1.1 hq1.1
    refine mul_nonneg (by positivity) (integral_nonneg fun _ => Even.pow_nonneg ⟨p, by omega⟩ _)
  have hL : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [N.cast_nonneg (α := ℝ)]
  have y₁ := div_mul_rpow_sub_div_le (j := 1) (n := 2 * (p + 1)) hC₁ (by omega) (by decide)
    (by omega) hL hψ
  have y₂ := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₂ (by positivity)
    (le_self_pow₀ hL two_ne_zero)) (Real.rpow_nonneg hψ _)).trans
    (div_mul_rpow_sub_div_le (j := 2) (n := 2 * (p + 1)) hC₂ (by omega) le_rfl (by omega) hL hψ)
  linarith only [b₁, b₂, b₃, y₁, y₂]

/-- Differential inequality Eq. (2.110) and forward Grönwall bound for even moments `k = 2 * p`. -/
private theorem integral_interpolating_centered_even_pow_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∫ ω, (A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)) ^ (2 * p) ∂interpDisorderLaw N M ≤
          C * (√((N : ℝ) + 1))⁻¹ ^ (2 * p) := by
  obtain ⟨K, hK, h_ode⟩ := exists_hasDerivAt_interpolating_centered_even_moment_le D
  refine ⟨K, hK, fun p => ?_⟩
  rcases p with _ | p
  · refine ⟨1, zero_le_one, ?_⟩
    intros
    simp
  obtain ⟨C₁, hC₁, h_ode⟩ := h_ode p
  obtain ⟨C₀, hC₀, h_zero⟩ := integral_interpolating_zero_even_pow_le D (p + 1)
  refine ⟨Real.exp (C₁ + 1) * (C₀ + C₁), by positivity, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have hα1 : (M : ℝ) / ((N : ℝ) + 1) ≤ 1 := (le_mul_of_one_le_right hα0 hK).trans hα
  obtain ⟨-, hr1⟩ := mem_Icc_of_rs_equations hu hα0 hα1 hq hr
  have hgron := le_exp_mul_add_of_exists_hasDerivAt_Ioo hC₁ (by positivity)
    (continuousOn_interpolating_centered_moment_pow (N := N) (M := M)
      hu.differentiable.continuous hu.abs_le q r (2 * (p + 1)))
    (fun _ _ => integral_nonneg fun _ => (even_two_mul _).pow_nonneg _)
    (fun t ht => h_ode N M ht hd hb hα hq hr) hs
  have h0 := h_zero N M hu.measurable (fun x => (hu.abs_le x).trans (le_abs_self D))
    ((div_le_one (by positivity)).1 hα1) (q := q) hr1.2
  refine hgron.trans ((mul_le_mul_of_nonneg_left (add_le_add h0 le_rfl)
    (Real.exp_pos _).le).trans_eq ?_)
  ring

/-- **Talagrand Section 2.5, a priori fluctuation bound via Grönwall:**
Given `D` there is a `K ≥ 1`, and for every order `k` a `C ≥ 0` (both chosen before
`N, M, s, u, q, r`), such that under (2.7), `α K ≤ 1`, `(q, r)` solving (2.68), and `s ∈ [0, 1]`,
`𝔼[|A(s) - RS(s)|^k] ≤ C * (√(N + 1))⁻¹ ^ k`. -/
theorem integral_interpolating_centered_abs_pow_le (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N M : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∫ ω, |A[N, M, u, q, r](s, ω) - RS[N, M, u, q, r](s)| ^ k ∂interpDisorderLaw N M ≤
          C * (√((N : ℝ) + 1))⁻¹ ^ k := by
  obtain ⟨K, hK, h_even⟩ := integral_interpolating_centered_even_pow_le D
  refine ⟨K, hK, fun k => ?_⟩
  obtain ⟨C, hC, h_even⟩ := h_even k
  refine ⟨√C, Real.sqrt_nonneg _, ?_⟩
  intro N M s hs u hd hb hα q r hq hr
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hsq (x : ℝ) : (|x| ^ k) ^ 2 = x ^ (2 * k) := by
    rw [← pow_mul, mul_comm k 2, (even_two_mul k).pow_abs]
  have hi := MemLp.integrable_pow (m := 2 * k) (memLp_interp_log_partition_and_deriv (N := N)
    (M := M) hu.measurable hu.abs_le (D₁ := D) q r (RS[N, M, u, q, r](s)) 1 hs.1
    ((2 * k : ℕ) : ℝ≥0)).2.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (sq_integral_le_integral_sq (by simpa only [hsq] using hi)).trans ?_
  simp only [hsq]
  refine (h_even N M hs hd hb hα hq hr).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm k 2]

end SpinGlasses
