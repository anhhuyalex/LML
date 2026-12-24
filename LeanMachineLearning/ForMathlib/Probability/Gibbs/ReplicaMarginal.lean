/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Reindexing and marginals of replica Gibbs averages

An `R`-replica Gibbs average is an integral against the product `Measure.pi` of copies of
`Measure.count.tilted f`. Relabelling the replicas leaves it unchanged, and a function of two
distinct replicas integrates to the two-replica average.

For any probability measure `μ` on a finite set and real coordinates `φ_i`, section `Coordinates`
computes the replica averages of coordinate differences in terms of the covariance
`C_ij = ⟨φ_iφ_j⟩ - ⟨φ_i⟩⟨φ_j⟩`: `integral_two_replicas_coord_cov` (two replicas, `2 C_ij`),
`integral_four_replicas_cov_sq` (`4 C_ij²`) and `integral_two_mul_replicas_cov_pow` /
`cov_pow_eq_two_inv_pow_mul_integral` (`2k` replicas, Talagrand Eq. (1.349)). The spin case is
`μ = count.tilted A` on `Fin M → ℤˣ` and `φ i x = x i`.
-/

@[expose] public section

open Finset

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Two-replica marginal.** A function of two distinct replicas of an `R`-replica Gibbs average
has the same average as under two independent replicas. -/
theorem integral_pi_count_tilted_pair {R : Type*} [Finite α] [Nonempty α] [Fintype R]
    {a b : R} (hab : a ≠ b)
    (f : α → ℝ) (H : α → α → ℝ) :
    ∫ τ : R → α, H (τ a) (τ b) ∂(Measure.pi fun _ : R => Measure.count.tilted f) =
      ∫ σ : Fin 2 → α, H (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) := by
  have hρ : Function.Injective (![a, b] : Fin 2 → R) := Matrix.injective_pair_iff_ne.2 hab
  simpa using integral_pi_comp_injective _ hρ (fun σ : Fin 2 → α => H (σ 0) (σ 1))
    (measurable_of_finite _).aestronglyMeasurable

section Coordinates

/-! ### Replica averages of coordinate differences

`μ` is a probability measure on a finite set `Ω` (in the book the Gibbs measure `count.tilted A`
on `Fin M → ℤˣ`) and `φ_i : Ω → ℝ` are real coordinates (the spins `σ_i`). -/

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → ℝ)

/-- Integrating out the replicas that an observable of two distinct replicas does not use. -/
theorem integral_pi_pair_eq_integral_integral {R : Type*} [Fintype R] {a a' : R} (haa' : a ≠ a')
    (H : Ω → Ω → ℝ) :
    ∫ τ : R → Ω, H (τ a) (τ a') ∂(Measure.pi fun _ : R => μ) = ∫ x, ∫ y, H x y ∂μ ∂μ := by
  have hρ : Function.Injective (![a, a'] : Fin 2 → R) := Matrix.injective_pair_iff_ne.2 haa'
  have h := integral_pi_comp_injective μ hρ (fun σ : Fin 2 → Ω => H (σ 0) (σ 1))
    (measurable_of_finite _).aestronglyMeasurable
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, integral_pi_fin_two]

/-- **Two replicas and a covariance:** `⟨(φ_i(σ¹) - φ_i(σ²))(φ_j(σ¹) - φ_j(σ²))⟩ = 2 C_ij`, where
`C_ij = ⟨φ_iφ_j⟩ - ⟨φ_i⟩⟨φ_j⟩`. -/
theorem integral_two_replicas_coord_cov (i j : ι) :
    ∫ τ : Fin 2 → Ω, (φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => μ) =
      2 * ((∫ x, φ i x * φ j x ∂μ) - (∫ x, φ i x ∂μ) * ∫ x, φ j x ∂μ) := by
  have e : ∀ τ : Fin 2 → Ω, (φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 1)) =
      φ i (τ 0) * φ j (τ 0) - φ i (τ 0) * φ j (τ 1) - φ i (τ 1) * φ j (τ 0) +
        φ i (τ 1) * φ j (τ 1) := fun τ => by ring
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_pi_pair_eq_integral_integral μ (show (0 : Fin 2) ≠ 1 by decide)
      (fun x _ => φ i x * φ j x),
    integral_pi_pair_eq_integral_integral μ (show (0 : Fin 2) ≠ 1 by decide)
      (fun x y => φ i x * φ j y),
    integral_pi_pair_eq_integral_integral μ (show (1 : Fin 2) ≠ 0 by decide)
      (fun x y => φ i x * φ j y),
    integral_pi_pair_eq_integral_integral μ (show (1 : Fin 2) ≠ 0 by decide)
      (fun x _ => φ i x * φ j x)]
  simp_rw [integral_const_mul, integral_mul_const]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **Four replicas and a covariance:** the average over four independent replicas of
`(φ_i(σ¹) - φ_i(σ²))(φ_j(σ¹) - φ_j(σ²))(φ_i(σ³) - φ_i(σ⁴))(φ_j(σ³) - φ_j(σ⁴))` is `4 C_ij²` (the
identity behind Corollary 1.8.6). -/
theorem integral_four_replicas_cov_sq (i j : ι) :
    ∫ τ : Fin 4 → Ω, ((φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 1))) *
        ((φ i (τ 2) - φ i (τ 3)) * (φ j (τ 2) - φ j (τ 3))) ∂(Measure.pi fun _ : Fin 4 => μ) =
      4 * ((∫ x, φ i x * φ j x ∂μ) - (∫ x, φ i x ∂μ) * ∫ x, φ j x ∂μ) ^ 2 := by
  have h4 := integral_pi_fin_add_mul μ 2 2
    (fun ρ : Fin 2 → Ω => (φ i (ρ 0) - φ i (ρ 1)) * (φ j (ρ 0) - φ j (ρ 1)))
    (fun ρ : Fin 2 → Ω => (φ i (ρ 0) - φ i (ρ 1)) * (φ j (ρ 0) - φ j (ρ 1)))
  rw [integral_two_replicas_coord_cov μ φ i j] at h4
  exact h4.trans (by ring)

/-- **2k replicas and a covariance power (Talagrand Eq. (1.349)):** the average over $2k$
independent replicas of
$\prod_{w < k} (\varphi_i(\sigma^{2w}) - \varphi_i(\sigma^{2w+1}))
(\varphi_j(\sigma^{2w}) - \varphi_j(\sigma^{2w+1}))$ is $(2 C_{ij})^k$. -/
theorem integral_two_mul_replicas_cov_pow (k : ℕ) (i j : ι) :
    ∫ ρ : Fin (2 * k) → Ω,
        (∏ w : Fin k,
          (φ i (ρ ⟨2 * w.val, by omega⟩) - φ i (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * w.val, by omega⟩) - φ j (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k) => μ) =
      (2 * ((∫ x, φ i x * φ j x ∂μ) - (∫ x, φ i x ∂μ) * ∫ x, φ j x ∂μ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let b : (Fin 2 → Ω) → ℝ := fun ρ => (φ i (ρ 0) - φ i (ρ 1)) * (φ j (ρ 0) - φ j (ρ 1))
    let F : (Fin (2 * k) → Ω) → ℝ := fun ρ =>
      ∏ w : Fin k,
        (φ i (ρ ⟨2 * w.val, by omega⟩) - φ i (ρ ⟨2 * w.val + 1, by omega⟩)) *
        (φ j (ρ ⟨2 * w.val, by omega⟩) - φ j (ρ ⟨2 * w.val + 1, by omega⟩))
    have h_nat0 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = Fin.natAdd (2 * k) 0 := by
      ext; simp [Fin.natAdd]
    have h_nat1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = Fin.natAdd (2 * k) 1 := by
      ext; simp [Fin.natAdd]
    have hprod (ρ : Fin (2 * k + 2) → Ω) :
        (∏ w : Fin (k + 1),
          (φ i (ρ ⟨2 * w.val, by omega⟩) - φ i (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * w.val, by omega⟩) - φ j (ρ ⟨2 * w.val + 1, by omega⟩))) =
        F (fun a => ρ (Fin.castAdd 2 a)) * b (fun c => ρ (Fin.natAdd (2 * k) c)) := by
      rw [Fin.prod_univ_castSucc]
      have hb : (φ i (ρ ⟨2 * (Fin.last k).val, by omega⟩) -
            φ i (ρ ⟨2 * (Fin.last k).val + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * (Fin.last k).val, by omega⟩) -
            φ j (ρ ⟨2 * (Fin.last k).val + 1, by omega⟩)) =
          b (fun c => ρ (Fin.natAdd (2 * k) c)) := by
        change (φ i (ρ ⟨2 * k, by omega⟩) - φ i (ρ ⟨2 * k + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * k, by omega⟩) - φ j (ρ ⟨2 * k + 1, by omega⟩)) =
          b (fun c => ρ (Fin.natAdd (2 * k) c))
        dsimp [b]
        simp_rw [h_nat0, h_nat1]
      rw [hb]
      rfl
    change (∫ ρ : Fin (2 * k + 2) → Ω,
        (∏ w : Fin (k + 1),
          (φ i (ρ ⟨2 * w.val, by omega⟩) - φ i (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * w.val, by omega⟩) - φ j (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k + 2) => μ)) = _
    simp_rw [hprod]
    rw [integral_pi_fin_add_mul μ (2 * k) 2 F b, ih]
    change _ * ∫ ρ : Fin 2 → Ω, (φ i (ρ 0) - φ i (ρ 1)) * (φ j (ρ 0) - φ j (ρ 1))
      ∂(Measure.pi fun _ : Fin 2 => μ) = _
    rw [integral_two_replicas_coord_cov μ φ i j]
    ring

/-- **Covariance power as a 2k-replica average (Talagrand Eq. (1.349)):**
$C_{ij}^k$ equals $2^{-k}$ times the average over $2k$ independent replicas of
$\prod_{w < k} (\varphi_i(\sigma^{2w}) - \varphi_i(\sigma^{2w+1}))
(\varphi_j(\sigma^{2w}) - \varphi_j(\sigma^{2w+1}))$. -/
theorem cov_pow_eq_two_inv_pow_mul_integral (k : ℕ) (i j : ι) :
    ((∫ x, φ i x * φ j x ∂μ) - (∫ x, φ i x ∂μ) * ∫ x, φ j x ∂μ) ^ k =
    (2 : ℝ)⁻¹ ^ k *
      ∫ ρ : Fin (2 * k) → Ω,
        (∏ w : Fin k,
          (φ i (ρ ⟨2 * w.val, by omega⟩) - φ i (ρ ⟨2 * w.val + 1, by omega⟩)) *
          (φ j (ρ ⟨2 * w.val, by omega⟩) - φ j (ρ ⟨2 * w.val + 1, by omega⟩)))
        ∂(Measure.pi fun _ : Fin (2 * k) => μ) := by
  rw [integral_two_mul_replicas_cov_pow μ φ k i j, mul_pow, ← mul_assoc, ← mul_pow]
  norm_num

end Coordinates

end MeasureTheory
