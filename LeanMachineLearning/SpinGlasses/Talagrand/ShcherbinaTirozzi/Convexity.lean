/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Strong
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDrift
public import TauCeti.MeasureTheory.Integral.Kernel.Pairing
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation

/-!
# The Shcherbina--Tirozzi model: convexity and normalization (Talagrand Section 3.1)

The configuration space is `ℝ^N` and, for potentials `u k`, disorder `g : Fin M → Fin N → ℝ`
(constraint vectors) and `g₀ : Fin N → ℝ` (external field), the Hamiltonian is Eq. (3.1),
`-H σ = ∑_k u_k ((√N)⁻¹ ∑_i g k i σ_i) + h ∑_i g₀ i σ_i - κ ‖σ‖²`.
The Gibbs measure (3.5) is `volume.tilted (fun σ => -H σ)`.

## Main declarations

* `SpinGlasses.shcherbinaTirozziHamiltonian`: Eq. (3.1).
* `SpinGlasses.shcherbinaTirozziHamiltonian_midpoint_gap`: Eq.
    (3.4), from the concavity of the `u k`.
* `SpinGlasses.integrable_exp_neg_shcherbinaTirozziHamiltonian`: the partition function is finite.
* `SpinGlasses.integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le`: Lemma 3.1.5 for the model.
* `SpinGlasses.inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le`: Lemma 3.1.6, and
  `SpinGlasses.inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le_sum`: the version with one
  constant for each potential.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The Hamiltonian (3.1) of the Shcherbina--Tirozzi model on `ℝ^N`. -/
noncomputable def shcherbinaTirozziHamiltonian (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) (σ : ℝ^N) : ℝ :=
  κ * ‖σ‖ ^ 2 - ∑ k, u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) - h * ∑ i, g₀ i * σ i

/-- The opposite of the Hamiltonian is a perturbation `∑_k u (S_k)` of the quadratic confinement
`-κ ‖σ‖²` plus a linear term. -/
theorem neg_shcherbinaTirozziHamiltonian_eq (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) (σ : ℝ^N) :
    -shcherbinaTirozziHamiltonian κ h u g g₀ σ =
      (∑ k, u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)) - κ * ‖σ‖ ^ 2 +
        ⟪WithLp.toLp 2 (fun i => h * g₀ i), σ⟫ := by
  rw [EuclideanSpace.inner_toLp_const_mul_eq, shcherbinaTirozziHamiltonian]
  ring

/-- The Hamiltonian is jointly measurable in the disorder and the configuration. -/
theorem measurable_shcherbinaTirozziHamiltonian (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) :
    Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × ℝ^N =>
      shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 := by
  have hσ : ∀ i : Fin N, Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => p.2 i := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable).comp measurable_snd
  have hg : ∀ (k : Fin M) (i : Fin N), Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => p.1.1 k i := fun k i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_fst))
  have hg₀ : ∀ i : Fin N, Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => p.1.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hfield : ∀ k : Fin M, Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) ×
      ℝ^N => u k ((Real.sqrt N)⁻¹ * ∑ i, p.1.1 k i * p.2 i) := fun k =>
    (hu k).comp ((Finset.measurable_sum _ fun i _ => (hg k i).mul (hσ i)).const_mul _)
  have hsum := Finset.measurable_sum Finset.univ fun k _ => hfield k
  have hlin := (Finset.measurable_sum Finset.univ fun i _ => (hg₀ i).mul (hσ i)).const_mul h
  have hq : Measurable fun p : ((Fin M → Fin N → ℝ) × (Fin N → ℝ)) × ℝ^N =>
      κ * ‖p.2‖ ^ 2 := (measurable_snd.norm.pow_const 2).const_mul κ
  simp only [shcherbinaTirozziHamiltonian]
  exact (hq.sub hsum).sub hlin

/-- The Hamiltonian is measurable in the configuration. -/
theorem measurable_shcherbinaTirozziHamiltonian_apply (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k))
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    Measurable (shcherbinaTirozziHamiltonian κ h u g g₀) := by
  have hσ : ∀ i : Fin N, Measurable fun σ : ℝ^N => σ i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable
  have hfield : ∀ k : Fin M, Measurable fun σ : ℝ^N =>
      u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) := fun k =>
    (hu k).comp ((Finset.measurable_sum _ fun i _ => (hσ i).const_mul _).const_mul _)
  have hsum := Finset.measurable_sum Finset.univ fun k _ => hfield k
  have hlin := (Finset.measurable_sum Finset.univ fun i _ => (hσ i).const_mul (g₀ i)).const_mul h
  have hq : Measurable fun σ : ℝ^N => κ * ‖σ‖ ^ 2 :=
    (measurable_norm.pow_const 2).const_mul κ
  exact (hq.sub hsum).sub hlin

/-- **Eq. (3.4):** for concave `u`, the Hamiltonian is uniformly midpoint convex with constant
`κ`. -/
theorem shcherbinaTirozziHamiltonian_midpoint_gap (κ h : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ)
    (x y : ℝ^N) :
    κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤
      (shcherbinaTirozziHamiltonian κ h u g g₀ x + shcherbinaTirozziHamiltonian κ h u g g₀ y) / 2 -
        shcherbinaTirozziHamiltonian κ h u g g₀ ((1 / 2 : ℝ) • (x + y)) := by
  have hfield : ∀ a : Fin N → ℝ, ∀ c : ℝ,
      c * ∑ i, a i * ((1 / 2 : ℝ) • (x + y)) i =
        (1 / 2) * (c * ∑ i, a i * x i) + (1 / 2) * (c * ∑ i, a i * y i) := fun a c => by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change c * (a i * ((1 / 2) * (x i + y i))) = _
      ring
  have hconc : ∀ k : Fin M,
      (u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * x i) + u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * y i)) / 2 ≤
        u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * ((1 / 2 : ℝ) • (x + y)) i) := fun k => by
    rw [hfield]
    have := (hu k).2 (Set.mem_univ ((Real.sqrt N)⁻¹ * ∑ i, g k i * x i))
      (Set.mem_univ ((Real.sqrt N)⁻¹ * ∑ i, g k i * y i)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hconc k
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum
  have hlin := hfield g₀ 1
  simp only [one_mul] at hlin
  have hpar : ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 :=
    norm_half_smul_sub_sq_eq x y
  simp only [shcherbinaTirozziHamiltonian]
  rw [hlin, hpar]
  linarith

/-- For `u ≤ 0` and `κ > 0`, the Boltzmann weight is integrable: the partition function of (3.5)
is finite. -/
theorem integrable_exp_neg_shcherbinaTirozziHamiltonian {κ h : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    Integrable fun σ => Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) := by
  simp_rw [neg_shcherbinaTirozziHamiltonian_eq]
  refine integrable_exp_add_neg_mul_sq_norm_add_inner ?_
    (fun σ => Finset.sum_nonpos fun k _ => hu0 _ _) hκ _
  exact Finset.measurable_sum _ fun k _ => (hu k).comp
    ((Finset.measurable_sum _ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable).const_mul _).const_mul _)

/-- The Gibbs measure (3.5) is a probability measure. -/
theorem isProbabilityMeasure_shcherbinaTirozziGibbs {κ h : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    IsProbabilityMeasure
      (volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 g g₀)

/-- **Lemma 3.1.5 for the model:** under the Gibbs measure,
`⟨exp (κ ‖σ‖² / 2)⟩ ≤ Z⁻¹ (2 π / κ) ^ (N / 2) exp (h² ∑_i g_i² / (2 κ))`. -/
theorem integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    Integrable (fun σ : ℝ^N => Real.exp (κ / 2 * ‖σ‖ ^ 2))
        (volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ∧
      ∫ σ, Real.exp (κ / 2 * ‖σ‖ ^ 2)
          ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) ≤
        (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ))⁻¹ *
          ((2 * π / κ) ^ ((N : ℝ) / 2) * Real.exp (h ^ 2 * (∑ i, g₀ i ^ 2) / (2 * κ))) := by
  have hU : Measurable fun σ : ℝ^N =>
      ∑ k, u k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) :=
    Finset.measurable_sum _ fun k _ => (hu k).comp
      ((Finset.measurable_sum _ fun i _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable).const_mul _).const_mul _)
  have key := integral_exp_half_sq_norm_tilted_le hU
    (fun σ => Finset.sum_nonpos fun k _ => hu0 _ _) hκ
    (WithLp.toLp 2 (fun i => h * g₀ i) : ℝ^N)
  simp_rw [← neg_shcherbinaTirozziHamiltonian_eq, finrank_euclideanSpace_fin] at key
  have hnorm : ‖(WithLp.toLp 2 (fun i => h * g₀ i) : ℝ^N)‖ ^ 2 =
      h ^ 2 * ∑ i, g₀ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change (h * g₀ i) ^ 2 = _
      ring
  rwa [hnorm] at key

/-- Under the Gibbs measure the configuration is square integrable. -/
theorem memLp_id_shcherbinaTirozziGibbs {κ h : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    MemLp (fun σ : ℝ^N => σ) 2
      (volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ) := by
  have hconf : ∀ σ : ℝ^N, -shcherbinaTirozziHamiltonian κ h u g g₀ σ ≤
      0 + ‖WithLp.toLp 2 (fun i => h * g₀ i)‖ * ‖σ‖ - κ * ‖σ‖ ^ 2 := fun σ => by
    have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
      hu0 k ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)
    have h2 := real_inner_le_norm (WithLp.toLp 2 (fun i => h * g₀ i)) σ
    rw [neg_shcherbinaTirozziHamiltonian_eq]
    linarith
  exact_mod_cast memLp_of_poly_bound_of_confining hκ
    (measurable_shcherbinaTirozziHamiltonian_apply κ h hu g g₀).neg.aestronglyMeasurable
    hconf (f := fun σ => σ)
    aestronglyMeasurable_id (C := 1) (m := 1) (fun σ => by simp) 2

/-- The norm of a row of the disorder, with the scale of the Gaussian measure. -/
private theorem mul_norm_toLp_le_sqrt {κ c : ℝ} (hκ : 0 < κ) (hc0 : 0 ≤ c)
    (hcκ : c ≤ (Real.sqrt κ)⁻¹) (g : Fin N → ℝ) :
    c * ‖(WithLp.toLp 2 (fun i => (Real.sqrt N)⁻¹ * g i) : ℝ^N)‖ ≤
      Real.sqrt ((κ * N)⁻¹ * ∑ i, g i ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖(WithLp.toLp 2 (fun i => (Real.sqrt N)⁻¹ * g i) : ℝ^N)‖ ^ 2 =
      (N : ℝ)⁻¹ * ∑ i, g i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change ((Real.sqrt N)⁻¹ * g i) ^ 2 = _
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have h2 : c ^ 2 ≤ κ⁻¹ := (pow_le_pow_left₀ hc0 hcκ 2).trans_eq (by
    rw [inv_pow, Real.sq_sqrt hκ.le])
  rw [mul_pow, h1, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- **A lower bound for the partition function, with a constant for each potential:** if
`-b k (1 + |x|) ≤ u k x ≤ 0`, then
`1 / Z ≤ (κ / π) ^ (N / 2) exp (∑ k, b k (1 + √((κ N)⁻¹ ∑ i, g_{k,i}²)))`. -/
theorem inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le_sum {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) {b : Fin M → ℝ}
    (hb : ∀ k x, -b k * (1 + |x|) ≤ u k x) (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ))⁻¹ ≤
      (κ / π) ^ ((N : ℝ) / 2) *
        Real.exp (∑ k, b k * (1 + Real.sqrt ((κ * N)⁻¹ * ∑ i, g k i ^ 2))) := by
  have hb0 (k : Fin M) : 0 ≤ b k := by
    have h1 := (hb k 0).trans (hu0 k 0)
    simp only [abs_zero, add_zero, mul_one] at h1
    linarith
  set E := ℝ^N
  set c : ℝ := (Real.sqrt (2 * κ))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hcκ : c ≤ (Real.sqrt κ)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 hκ) (Real.sqrt_le_sqrt (by linarith))
  set v : Fin M → E := fun k => WithLp.toLp 2 (fun i => (Real.sqrt N)⁻¹ * g k i) with hv
  set a : E := WithLp.toLp 2 (fun i => h * g₀ i) with ha
  have hS : ∀ (k : Fin M) (σ : E), (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i = ⟪v k, σ⟫ :=
    fun k σ => (EuclideanSpace.inner_toLp_const_mul_eq _ _ _).symm
  set U : E → ℝ := fun σ => ∑ k, u k ⟪v k, σ⟫ with hU
  have hUm : Measurable U :=
    Finset.measurable_sum _ fun k _ => (hu k).comp (by fun_prop : Measurable fun σ : E => ⟪v k, σ⟫)
  have hU0 : ∀ σ, U σ ≤ 0 := fun σ => Finset.sum_nonpos fun k _ => hu0 _ _
  have hk' : ∀ k, Integrable (fun z => u k ⟪v k, c • z⟫) (stdGaussian E) ∧
      ‖∫ z, u k ⟪v k, c • z⟫ ∂stdGaussian E‖ ≤ b k + b k * c * ‖v k‖ := fun k =>
    integrable_and_norm_integral_stdGaussian_le_of_le_abs_inner
      ((hu k).comp (by fun_prop : Measurable fun z : E => ⟪v k, c • z⟫)).aestronglyMeasurable
      (mul_nonneg (hb0 k) hc0.le) fun z => by
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonpos (hu0 _ _), neg_le]
        refine le_trans (le_of_eq ?_) (hb _ _)
        rw [real_inner_smul_right, abs_mul, abs_of_pos hc0]
        ring
  have hui := fun k => (hk' k).1
  have hUi : Integrable (fun z : E => U (c • z)) (stdGaussian E) :=
    integrable_finsetSum _ fun k _ => hui k
  have hnorm (k) : c * ‖v k‖ ≤ Real.sqrt ((κ * N)⁻¹ * ∑ i, g k i ^ 2) :=
    mul_norm_toLp_le_sqrt hκ hc0.le hcκ (g k)
  have hlow : -(∫ z : E, U (c • z) ∂stdGaussian E) ≤
      ∑ k, b k * (1 + Real.sqrt ((κ * N)⁻¹ * ∑ i, g k i ^ 2)) := by
    rw [hU, integral_finsetSum _ fun k _ => hui k, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => (neg_le.1 (neg_le_of_abs_le (hk' k).2)).trans ?_
    rw [mul_add, mul_one, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnorm k) (hb0 k))
  have heq : ∀ σ : E, -shcherbinaTirozziHamiltonian κ h u g g₀ σ =
      U σ - κ * ‖σ‖ ^ 2 + ⟪a, σ⟫ := fun σ => by
    rw [neg_shcherbinaTirozziHamiltonian_eq, hU, ← ha]
    congr 2
    exact Finset.sum_congr rfl fun k _ => congrArg (u k) (hS k σ)
  simp_rw [heq]
  have hkey := inv_integral_exp_add_neg_mul_sq_norm_add_inner_le hUm hU0 hκ a hUi
  rw [finrank_euclideanSpace_fin] at hkey
  exact hkey.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlow)
    (Real.rpow_nonneg (by positivity) _))

/-- **Lemma 3.1.6:** if `-D (1 + |x|) ≤ u x ≤ 0`, then
`1 / Z ≤ (κ / π) ^ (N / 2) exp (D (M + √(M / (κ N) ∑_{k,i} g_{k,i}²)))`. -/
theorem inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le {κ h D : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hD : ∀ k x, -D * (1 + |x|) ≤ u k x)
    (g : Fin M → Fin N → ℝ) (g₀ : Fin N → ℝ) :
    (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ))⁻¹ ≤
      (κ / π) ^ ((N : ℝ) / 2) *
        Real.exp (D * (M + Real.sqrt (M / (κ * N) * ∑ k, ∑ i, g k i ^ 2))) := by
  refine (inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le_sum hκ hu hu0 hD g g₀).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by positivity) _))
  rcases isEmpty_or_nonempty (Fin M) with hM | ⟨⟨k₀⟩⟩
  · obtain rfl : M = 0 := Fin.isEmpty_iff.mp hM
    simp
  have hD0 : 0 ≤ D := by
    have h1 := (hD k₀ 0).trans (hu0 k₀ 0)
    simp only [abs_zero, add_zero, mul_one] at h1
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_)) hD0
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => Real.sqrt ((κ * N)⁻¹ * ∑ i, g k i ^ 2))
  simp only [Finset.card_univ, Fintype.card_fin, fun k => Real.sq_sqrt
    (show 0 ≤ (κ * N)⁻¹ * ∑ i, g k i ^ 2 by positivity), ← Finset.mul_sum] at h2
  exact h2.trans_eq (by ring)

end SpinGlasses
