/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePath
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined

/-!
# The derivative of a mean log-partition function in the variances, for confined energies

`ProbabilityTheory.hasDerivAt_integral_log_integral_exp_of_gaussianCoord` asks for an envelope and
for a bound of its Gibbs average. On a finite-dimensional space both follow from a quadratic
confinement: the energy is at most `C S(ω) ‖x‖ - κ ‖x‖²` and at least `-C S(ω)` on the unit ball,
where `S = 1 + ∑ j, |c j|` is the size of the disorder. The derivatives of the energy may grow
quadratically in the state.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_log_integral_exp_of_gaussianCoord_of_confining`: the
  derivative of the mean log-partition function of a confined energy.
* `ProbabilityTheory.exists_integral_one_add_norm_pow_tilted_le_mul_pow`: the Gibbs moments of a
  confined energy are bounded by powers of the size of the disorder.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

private theorem sq_le_one_add_sq_mul {C y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) :
    1 ≤ (1 + C) ^ 2 * (1 + y) ^ 2 ∧ C * (1 + y) ^ 2 ≤ (1 + C) ^ 2 * (1 + y) ^ 2 ∧
      C * (1 + y) ≤ (1 + C) ^ 2 * (1 + y) ^ 2 ∧
      (C * (1 + y)) ^ 2 ≤ (1 + C) ^ 2 * (1 + y) ^ 2 := by
  have h1 : 1 ≤ 1 + C := by linarith
  have h2 : 1 ≤ 1 + y := by linarith
  have h3 : C ≤ (1 + C) ^ 2 := by nlinarith only [hC]
  have h4 : 1 + y ≤ (1 + y) ^ 2 := le_self_pow₀ h2 two_ne_zero
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg _),
    mul_le_mul h3 h4 (by positivity) (sq_nonneg _), ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC (by linarith) 2) (sq_nonneg _)

/-- **Polynomial moments of a confined Gibbs measure, with one size parameter.** If the energy is at
most `C S ‖x‖ - κ ‖x‖²` and at least `-C S` on the unit ball, with `S ≥ 1`, then
`⟨(1 + ‖x‖) ^ m⟩ ≤ L S ^ m`, where `L` depends only on `μ`, `κ`, `C` and `m`. -/
theorem exists_integral_one_add_norm_pow_tilted_le_mul_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e : E → ℝ, Measurable e → ∀ S : ℝ, 1 ≤ S →
      (∀ x, e x ≤ C * S * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -(C * S) ≤ e x) →
      ∫ x, (1 + ‖x‖) ^ m ∂μ.tilted e ≤ L * S ^ m := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_integral_one_add_norm_pow_tilted_le μ hκ m
  refine ⟨K₀ * (1 + 2 * C) ^ m, by positivity, fun e he S hS h1 h2 => ?_⟩
  have h0 : 0 ≤ C * S := mul_nonneg hC (zero_le_one.trans hS)
  refine (hK _ he _ _ h0 h0 h1 h2).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hK₀

/-- **The derivative in the variances, for a confined energy.** Let `c j` be standard Gaussian
coordinates of the disorder and `S = 1 + ∑ j, |c j|`, with an integrable third power. The energy is
at most `C S ‖x‖ - κ ‖x‖²` with `κ > 0`, and at least `-C S` on the unit ball. Near `t` it has the
derivative `v + ∑ j, b' j * c j * a j` in the parameter, and at `t` the derivative `b j * a j` along
the lines of `c j`, where `a j` has the derivative `b j * a' j`. If `a j` grows at most linearly,
and `v` and `a' j` grow at most quadratically in the state, then the derivative of
`𝔼 log ∫ exp e dμ` is `𝔼 [⟨v⟩ + ∑ j, b' j * b j * (⟨a' j + a j ^ 2⟩ - ⟨a j⟩ ^ 2)]`. -/
theorem hasDerivAt_integral_log_integral_exp_of_gaussianCoord_of_confining {Ω E J : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : Measure Ω} [IsFiniteMeasure P] {κ : ℝ} (hκ : 0 < κ) {c : J → Ω → ℝ} {upd : J → Ω → ℝ → Ω}
    (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j)) (hcm : ∀ j, Measurable (c j))
    (hupd : ∀ j ω, upd j ω (c j ω) = ω) (hcu : ∀ i j ω τ, |c i (upd j ω τ)| ≤ |c i ω| + |τ|)
    (hmom : Integrable (fun ω => (1 + ∑ j, |c j ω|) ^ 3) P) {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) {e v : ℝ → Ω → E → ℝ} {a : ℝ → J → Ω → E → ℝ} {a' : J → Ω → E → ℝ}
    {b : J → ℝ} {b' : ℝ → J → ℝ} (he : ∀ r ∈ s, Measurable (uncurry (e r)))
    (hv : ∀ r ∈ s, Measurable (uncurry (v r))) (ha : ∀ r ∈ s, ∀ j, Measurable (uncurry (a r j)))
    (ha' : ∀ j, Measurable (uncurry (a' j)))
    (hd : ∀ ω x, ∀ r ∈ s,
      HasDerivAt (fun q => e q ω x) (v r ω x + ∑ j, b' r j * c j ω * a r j ω x) r)
    (hed : ∀ j ω x τ, HasDerivAt (fun q => e t (upd j ω q) x) (b j * a t j (upd j ω τ) x) τ)
    (had : ∀ j ω x τ, HasDerivAt (fun q => a t j (upd j ω q) x) (b j * a' j (upd j ω τ) x) τ)
    {B : ℝ} (hB : ∀ r ∈ s, ∀ j, |b' r j| ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (hvC : ∀ r ∈ s, ∀ ω x, |v r ω x| ≤ C * (1 + ‖x‖) ^ 2)
    (haC : ∀ r ∈ s, ∀ j ω x, |a r j ω x| ≤ C * (1 + ‖x‖))
    (ha'C : ∀ j ω x, |a' j ω x| ≤ C * (1 + ‖x‖) ^ 2)
    (hconf : ∀ r ∈ s, ∀ ω x, e r ω x ≤ C * (1 + ∑ j, |c j ω|) * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ r ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * (1 + ∑ j, |c j ω|)) ≤ e r ω x) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ x, Real.exp (e r ω x) ∂μ) ∂P)
      (∫ ω, ((∫ x, v t ω x ∂μ.tilted (e t ω)) +
        ∑ j, b' t j * b j * ((∫ x, (a' j ω x + a t j ω x ^ 2) ∂μ.tilted (e t ω)) -
          (∫ x, a t j ω x ∂μ.tilted (e t ω)) ^ 2)) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  set S : Ω → ℝ := fun ω => 1 + ∑ j, |c j ω| with hS
  have hSm : Measurable S := measurable_const.add (Finset.measurable_sum _ fun j _ => (hcm j).norm)
  have hcS (j ω) : |c j ω| ≤ S ω := (Finset.single_le_sum (f := fun j => |c j ω|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hS1 (ω) : 1 ≤ S ω := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hSi {n : ℕ} (hn : n ≤ 3) : Integrable (fun ω => S ω ^ n) P :=
    hmom.mono' (hSm.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (hS1 ω)) n)]
      exact pow_le_pow_right₀ (hS1 ω) hn)
  have hH (x : E) := sq_le_one_add_sq_mul hC (norm_nonneg x)
  -- the envelope times the weight is dominated, for a disorder of bounded size
  have hdom (T : ℝ) : ∃ k : E → ℝ, Integrable k μ ∧ ∀ r ∈ s, ∀ ω, S ω ≤ T → ∀ x,
      (1 + C) ^ 2 * (1 + ‖x‖) ^ 2 * Real.exp (e r ω x) ≤ k x := by
    refine ⟨_, (integrable_one_add_norm_pow_mul_exp (μ := μ) hκ (C * T) 2).const_mul ((1 + C) ^ 2),
      fun r hr ω hω x => ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      ((hconf r hr ω x).trans ?_)) (by positivity)) (by positivity)
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω hC)
      (norm_nonneg x)) _
  obtain ⟨L₀, hL₀, hK⟩ := exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC 2
  obtain ⟨L, hLe⟩ : ∃ L, L = (1 + C) ^ 2 * L₀ := ⟨_, rfl⟩
  have hL : 0 ≤ L := hLe ▸ by positivity
  have hKω (r) (hr : r ∈ s) (ω) :
      ∫ x, (1 + C) ^ 2 * (1 + ‖x‖) ^ 2 ∂μ.tilted (e r ω) ≤ L * S ω ^ 2 := by
    rw [integral_const_mul, hLe, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK (e r ω) (he r hr).of_uncurry_left (S ω) (hS1 ω)
      (hconf r hr ω) (hlow r hr ω)) (sq_nonneg _)
  refine hasDerivAt_integral_log_integral_exp_of_gaussianCoord hP hcm hupd hs he hv ha ha' hd hed
    had hB (H := fun x => (1 + C) ^ 2 * (1 + ‖x‖) ^ 2) (by fun_prop) (fun x => (hH x).1)
    (fun r hr ω x => (hvC r hr ω x).trans (hH x).2.1)
    (fun r hr j ω x => (haC r hr j ω x).trans (hH x).2.2.1) (fun j ω x => ?_)
    (fun j ω x => (ha'C j ω x).trans (hH x).2.1)
    (fun ω => (hdom (S ω)).imp fun k h => ⟨h.1, fun r hr => h.2 r hr ω le_rfl⟩) (fun j ω => ?_)
    hKω ((hSi (by norm_num)).const_mul L) (fun j => ?_) ?_
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (haC t ht j ω x) 2).trans (hH x).2.2.2
  · refine (hdom (1 + ∑ i, (|c i ω| + (|c j ω| + 1)))).imp fun k h => ⟨h.1, ?_⟩
    filter_upwards [(continuous_abs.tendsto (c j ω)).eventually_le_const (lt_add_one _)] with τ hτ
    exact h.2 t ht _ (add_le_add_right (Finset.sum_le_sum fun i _ =>
      (hcu i j ω τ).trans (add_le_add_right hτ _)) 1)
  · refine ((hSi le_rfl).const_mul L).mono' ((hcm j).norm.mul
      ((hSm.pow_const 2).const_mul L)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hcS j ω) (by positivity)).trans_eq (by ring)
  · refine integrable_log_integral_exp_of_confining μ hκ (B := fun ω => C * S ω)
      (c := fun ω => C * S ω) ?_ ?_ (he t ht) (hconf t ht) (hlow t ht)
    · simpa only [mul_pow] using (hSi (by norm_num : 2 ≤ 3)).const_mul (C ^ 2)
    · simpa only [pow_one] using (hSi (by norm_num : 1 ≤ 3)).const_mul C

end ProbabilityTheory
