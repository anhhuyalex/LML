/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingCavityBound
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSiteSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry

/-!
# Overlap concentration along the `s`-interpolating Hamiltonian (Talagrand Section 2.4, Eq. (2.80))

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.76)--(2.80).

For `s ∈ [0, 1]`, the `s`-interpolating Hamiltonian on `N + 1` spins and `M` constraints is
$$-H_{M, N+1, s}(\sigma, \xi) =
  \sum_{k < M} u\!\left(\sqrt{s}\,S_k(\sigma) +
    \sqrt{1 - s}\,(\sqrt{q}\,z_k + \sqrt{1 - q}\,\xi_k)\right) +
  \sum_{i < N + 1} \sigma_i \sqrt{1 - s}\,z'_i \sqrt{r},$$
where $g_{k,i}, z_k, z'_i \sim \mathcal{N}(0, 1)$ are independent quenched standard Gaussians and
$\xi_k \sim \mathcal{N}(0, 1)$ are auxiliary standard Gaussians ("new spins") integrated per
replica.

The quenched replica average `ν_s` of a spin observable is `SpinGlasses.interpFieldAvg`.

This file proves the linearity and the symmetries of `ν_s`: the invariance under a permutation of
the sites (`interpFieldAvg_comp_perm`) and Eq. (2.70) for all `s`
(`integral_interpolating_overlap_mul_eq_last_site`). The concentration (2.80) of the overlap is in
`InterpolatingSmartPath.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

/-! ### The effective spin energy after integrating out the new spins -/

/-- The energy of a spin configuration under the `s`-interpolating Hamiltonian (2.76) once the
auxiliary Gaussians `ξ_k` are integrated out, replica by replica. -/
noncomputable def interpSpinEnergy {L M : ℕ} (u : ℝ → ℝ) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) (τ : Fin L → ℤˣ) : ℝ :=
  (∑ i : Fin L, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) +
    ∑ k : Fin M, Real.log (∫ ξ, Real.exp (u (Real.sqrt s *
      ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ))) ∂gaussianReal 0 1)

/-- The defining formula of `interpSpinEnergy`. -/
theorem interpSpinEnergy_def {L M : ℕ} (u : ℝ → ℝ) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) (τ : Fin L → ℤˣ) :
    interpSpinEnergy u s q r ω τ =
      (∑ i : Fin L, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) +
        ∑ k : Fin M, Real.log (∫ ξ, Real.exp (u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ)))
          ∂gaussianReal 0 1) :=
  (rfl)

/-- The effective spin energy is a measurable function of the disorder. -/
theorem measurable_interpSpinEnergy {L M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (τ : Fin L → ℤˣ) :
    Measurable fun ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ) =>
      interpSpinEnergy u s q r ω τ := by
  simp only [interpSpinEnergy_def]
  refine Measurable.add (by fun_prop)
    (Finset.measurable_sum _ fun k _ => Real.measurable_log.comp ?_)
  refine (StronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)
    (f := fun p : (((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) × ℝ =>
      Real.exp (u (Real.sqrt s *
        ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, p.1.1.1 k i * ((τ i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * p.1.1.2 k + Real.sqrt (1 - q) * p.2))))
    (Measurable.stronglyMeasurable ?_)).measurable
  exact Real.measurable_exp.comp (hu.comp (by fun_prop))

/-- **Integrating out the new spins**: a replica observable which only sees the spins has the same
Gibbs average under the joint measure as under the counting measure tilted by
`interpSpinEnergy`. -/
theorem integral_pi_tilted_interp_eq_spin {L M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ}
    (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) (Φ : (R → Fin L → ℤˣ) → ℝ) :
    ∫ σ : R → (Fin L → ℤˣ) × (Fin M → ℝ), Φ (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R =>
          ((Measure.count : Measure (Fin L → ℤˣ)).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            fun x : (Fin L → ℤˣ) × (Fin M → ℝ) =>
              (∑ k : Fin M, u (Real.sqrt s *
                  ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
                Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
              ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) =
      ∫ τ : R → Fin L → ℤˣ, Φ τ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (interpSpinEnergy u s q r ω)) := by
  simp_rw [add_comm (∑ k : Fin M, _)]
  exact integral_pi_tilted_count_prod_sum (fun _ : Fin M => gaussianReal 0 1)
    (fun τ : Fin L → ℤˣ =>
      ∑ i : Fin L, ((τ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r)
    (fun τ k ξ => u (Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ *
      ∑ i, ω.1.1 k i * ((τ i : ℤ) : ℝ)) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ)))
    (fun τ k => hu.comp (by fun_prop)) (fun _ => B) (fun _ _ _ => hB _) Φ

/-! ### The average `ν_s` of the interpolating Hamiltonian (2.76) -/

variable {L M : ℕ} {R : Type uR} [Fintype R]

/-- The energy (2.76) of the spins `x.1` and the constraint fields `x.2`, at the disorder
`ω = ((couplings, constraint fields), external fields)`. -/
noncomputable def interpSpinFieldEnergy (u : ℝ → ℝ) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ))
    (x : (Fin L → ℤˣ) × (Fin M → ℝ)) : ℝ :=
  (∑ j : Fin M, u (Real.sqrt s *
      ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
    Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
  ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r

/-- The defining formula of `interpSpinFieldEnergy`, for rewriting. -/
theorem interpSpinFieldEnergy_def (u : ℝ → ℝ) (s q r : ℝ)
    (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ))
    (x : (Fin L → ℤˣ) × (Fin M → ℝ)) :
    interpSpinFieldEnergy u s q r ω x =
      (∑ j : Fin M, u (Real.sqrt s *
          ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 j i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 j + Real.sqrt (1 - q) * x.2 j))) +
      ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r := (rfl)

/-- The quenched average `ν_s(F)` of a spin observable of the replicas `R`. -/
noncomputable def interpFieldAvg (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ)
    (F : (R → Fin L → ℤˣ) → ℝ) : ℝ :=
  ∫ ω, ∫ σ : R → (Fin L → ℤˣ) × (Fin M → ℝ), F (fun l => (σ l).1)
    ∂(Measure.pi fun _ : R => ((Measure.count : Measure (Fin L → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (interpSpinFieldEnergy u s q r ω))
    ∂(((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin L => gaussianReal 0 1))

/-- The defining formula of `interpFieldAvg`, for rewriting. -/
theorem interpFieldAvg_def (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ) (F : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r F =
      ∫ ω, ∫ σ : R → (Fin L → ℤˣ) × (Fin M → ℝ), F (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => ((Measure.count : Measure (Fin L → ℤˣ)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (interpSpinFieldEnergy u s q r ω))
        ∂(((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin L => gaussianReal 0 1)) := (rfl)

/-- `ν_s` is the average over the disorder of the Gibbs average over the spins alone, after the
auxiliary fields have been integrated out into `interpSpinEnergy`. -/
theorem interpFieldAvg_eq_spin {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (F : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r F =
      ∫ ω, ∫ τ, F τ ∂(Measure.pi fun _ : R => Measure.count.tilted (interpSpinEnergy u s q r ω))
        ∂(((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin L => gaussianReal 0 1)) := by
  rw [interpFieldAvg_def]
  exact integral_congr_ae (ae_of_all _ fun ω => integral_pi_tilted_interp_eq_spin hu hB s q r ω F)

private lemma integrable_spinAvg {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (F : (R → Fin L → ℤˣ) → ℝ) :
    Integrable
      (fun ω => ∫ τ, F τ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (interpSpinEnergy u s q r ω)))
      (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin L => gaussianReal 0 1)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
  exact integrable_integral_pi_count_tilted_of_bound _
    (fun τ => measurable_interpSpinEnergy hu s q r τ) (fun _ τ => F τ)
    (fun _ => measurable_const) C (fun _ τ => hC τ)

/-- The exponential series under `ν_s`: if the moments `ν_s(Y^k / k!)` of a nonnegative
observable are bounded by a sequence with partial sums at most `S`, then `ν_s(exp Y) ≤ S`. -/
theorem interpFieldAvg_exp_le {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) {Y : (R → Fin L → ℤˣ) → ℝ} (hY : ∀ τ, 0 ≤ Y τ) {m : ℕ → ℝ} {S : ℝ}
    (hm : ∀ n, ∑ k ∈ Finset.range n, m k ≤ S)
    (h : ∀ k : ℕ, interpFieldAvg u M s q r (fun τ => Y τ ^ k / (Nat.factorial k : ℝ)) ≤ m k) :
    interpFieldAvg u M s q r (fun τ => Real.exp (Y τ)) ≤ S := by
  have (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
      IsProbabilityMeasure (Measure.count.tilted (interpSpinEnergy u s q r ω)) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  simp only [interpFieldAvg_eq_spin hu hB] at h ⊢
  exact integral_integral_exp_le_of_forall_moment_le (integrable_spinAvg hu s q r) hY hm h

theorem interpFieldAvg_nonneg (u : ℝ → ℝ) (s q r : ℝ) {F : (R → Fin L → ℤˣ) → ℝ}
    (hF : ∀ τ, 0 ≤ F τ) : 0 ≤ interpFieldAvg u M s q r F := by
  rw [interpFieldAvg_def]
  exact integral_nonneg fun _ => integral_nonneg fun _ => hF _

/-- A bounded observable has a bounded average. -/
theorem interpFieldAvg_le_of_forall_abs_le {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) {F : (R → Fin L → ℤˣ) → ℝ} {c : ℝ} (hF : ∀ τ, |F τ| ≤ c) :
    interpFieldAvg u M s q r F ≤ c := by
  have (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)) :
      IsProbabilityMeasure (Measure.count.tilted (interpSpinEnergy u s q r ω)) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  rw [interpFieldAvg_eq_spin hu hB]
  exact (le_abs_self _).trans <| abs_integral_le_of_forall_abs_le _ fun _ =>
    abs_integral_le_of_forall_abs_le _ fun _ => hF _

theorem interpFieldAvg_const_mul (u : ℝ → ℝ) (s q r c : ℝ) (F : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r (fun τ => c * F τ) = c * interpFieldAvg u M s q r F := by
  simp only [interpFieldAvg_def, integral_const_mul]

theorem interpFieldAvg_finset_sum {ι : Type*} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) (S : Finset ι) (F : ι → (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r (fun τ => ∑ i ∈ S, F i τ) =
      ∑ i ∈ S, interpFieldAvg u M s q r (F i) := by
  simp only [interpFieldAvg_eq_spin hu hB]
  exact integral_integral_finset_sum _ _ S F (fun _ _ _ => Integrable.of_finite)
    fun i _ => integrable_spinAvg hu s q r (F i)

theorem interpFieldAvg_add {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (F G : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r (fun τ => F τ + G τ) =
      interpFieldAvg u M s q r F + interpFieldAvg u M s q r G := by
  simpa [Fin.sum_univ_two] using
    interpFieldAvg_finset_sum (M := M) hu hB s q r Finset.univ ![F, G]

/-- **Site permutation symmetry of the `s`-interpolating perceptron Gibbs average:** `ν_s` is
invariant under a permutation of the sites, applied to all the replicas. -/
theorem interpFieldAvg_comp_perm {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (π : Equiv.Perm (Fin L)) (F : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r (fun τ => F fun l i => τ l (π i)) =
      interpFieldAvg u M s q r F := by
  rcases L with _ | N
  · exact congrArg _ (funext fun τ => congrArg F (funext fun l => funext fun i => i.elim0))
  · exact integral_integral_pi_interp_tilted_comp_perm (R := R)
      (V := fun S : Fin M → ℝ => ∑ k, u (S k))
      (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k)) q r s π F

/-- Two-replica `ν_s` averages of site observables which a transposition of sites exchanges
agree. -/
theorem interpFieldAvg_site_swap {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (Θ : Fin L → (Fin L → ℤˣ) → (Fin L → ℤˣ) → ℝ) (i j : Fin L)
    (h : ∀ x y, Θ i (fun k => x (Equiv.swap i j k)) (fun k => y (Equiv.swap i j k)) = Θ j x y) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin L → ℤˣ => Θ i (τ 0) (τ 1)) =
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin L → ℤˣ => Θ j (τ 0) (τ 1)) := by
  rw [← interpFieldAvg_comp_perm hu s q r (Equiv.swap i j)]
  exact congrArg _ (funext fun τ => h (τ 0) (τ 1))

/-- **Eq. (2.70) for the `s`-interpolating Gibbs measure:**
`ν_s((R_{1,2} - q) φ(R_{1,2} - q)) = ν_s((ε₁ ε₂ - q) φ(R_{1,2} - q))` where `ε_l = σ_l(Fin.last N)`
is the last spin. -/
theorem integral_interpolating_overlap_mul_eq_last_site {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (φ : ℝ → ℝ) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q) *
          φ (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q)) =
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        (((τ 0 (Fin.last N) : ℤ) : ℝ) * ((τ 1 (Fin.last N) : ℤ) : ℝ) - q) *
          φ (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q)) := by
  let Θ (i : Fin (N + 1)) (x y : Fin (N + 1) → ℤˣ) : ℝ :=
    (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) *
      φ (((N : ℝ) + 1)⁻¹ * ∑ i, ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q)
  have hsite (i : Fin (N + 1)) := interpFieldAvg_site_swap (M := M) hu s q r Θ i (Fin.last N)
    fun x y => by
      simp only [Θ, Equiv.swap_apply_left, Equiv.sum_comp (Equiv.swap i (Fin.last N))
        fun j => ((x j : ℤ) : ℝ) * ((y j : ℤ) : ℝ)]
  have hsum := interpFieldAvg_finset_sum (M := M) hu hB s q r Finset.univ
    fun i (τ : Fin 2 → Fin (N + 1) → ℤˣ) => Θ i (τ 0) (τ 1)
  have h := functional_average_sub_mul_eq_coordinate (Fin.last N)
    (interpFieldAvg u M s q r) (fun i τ => (((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ))) q
    (fun τ => φ (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q))
    (interpFieldAvg_const_mul u s q r) hsum hsite
  simpa only [Fintype.card_fin, Nat.cast_succ] using h

end SpinGlasses
