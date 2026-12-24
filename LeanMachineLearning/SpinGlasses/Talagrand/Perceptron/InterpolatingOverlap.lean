/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingCavityBound
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSiteSymmetry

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

We prove site-permutation symmetry Eq. (2.70) for all `s`, decoupling at `t = 0` via two-block
Gaussian rotation (`integral_pi_gaussianReal_scale_eq_prod_linear_combo`), the `(s, t)` smart-path
derivative and endpoint domination, and conclude uniform overlap concentration Eq. (2.80):
$$\forall s \in [0, 1], \quad \nu_s((R_{1,2} - q)^2) \le \frac{L}{N + 1}$$
whenever $\alpha K(D) \le 1$.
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

/-! ### Site-permutation symmetry on `Fin L` for the `s`-interpolating Gibbs average -/

/-- **Site permutation symmetry of the `s`-interpolating perceptron Gibbs average.**
Relabelling spin sites by `pm : Equiv.Perm (Fin L)` leaves the disorder-averaged `R`-replica Gibbs
expectation of the `s`-interpolating Hamiltonian (2.76) invariant, for any `s, q, r ∈ ℝ`. -/
theorem interpolating_replica_site_perm {L M : ℕ} {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u)
    (s q r : ℝ) (pm : Equiv.Perm (Fin L)) (Θ : (R → Fin L → ℤˣ) → ℝ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin L => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_base := (Measure.count : Measure (Fin L → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E (ω : ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ))
        (x : (Fin L → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin L, ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    ∫ ω, ∫ σ : R → (Fin L → ℤˣ) × (Fin M → ℝ), Θ (fun l i => (σ l).1 (pm i))
        ∂(Measure.pi fun _ : R => μ_base.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ : R → (Fin L → ℤˣ) × (Fin M → ℝ), Θ (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => μ_base.tilted (E ω)) ∂P := by
  intro P_g P_z P_z' P μ_base E
  rcases L with _ | N
  · have h (σ : R → (Fin 0 → ℤˣ) × (Fin M → ℝ)) :
        (fun l i => (σ l).1 (pm i)) = fun l => (σ l).1 :=
      funext fun l => funext fun i => i.elim0
    simp only [h]
  · exact integral_integral_pi_interp_tilted_comp_perm (R := R)
      (V := fun S : Fin M → ℝ => ∑ k, u (S k))
      (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k)) q r s pm Θ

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
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite F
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

/-- `ν_s` is invariant under a permutation of the sites, applied to all the replicas. -/
theorem interpFieldAvg_comp_perm {u : ℝ → ℝ} (hu : Measurable u) (s q r : ℝ)
    (π : Equiv.Perm (Fin L)) (F : (R → Fin L → ℤˣ) → ℝ) :
    interpFieldAvg u M s q r (fun τ => F fun l i => τ l (π i)) =
      interpFieldAvg u M s q r F :=
  interpolating_replica_site_perm (L := L) (M := M) (R := R) hu s q r π F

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
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_base := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let Rf (x y : Fin (N + 1) → ℤˣ) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * ∑ i, ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)
    ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        (Rf (σ 0).1 (σ 1).1 - q) * φ (Rf (σ 0).1 (σ 1).1 - q)
        ∂(Measure.pi fun _ : Fin 2 => μ_base.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        ((((((σ 0).1 (Fin.last N) : ℤ) : ℝ) * (((σ 1).1 (Fin.last N) : ℤ) : ℝ) - q) *
          φ (Rf (σ 0).1 (σ 1).1 - q)))
        ∂(Measure.pi fun _ : Fin 2 => μ_base.tilted (E ω)) ∂P := by
  intro P_g P_z P_z' P μ_base E Rf
  let Θ (i : Fin (N + 1)) (x y : Fin (N + 1) → ℤˣ) : ℝ :=
    (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) * φ (Rf x y - q)
  have hRperm (pm : Equiv.Perm (Fin (N + 1))) (x y : Fin (N + 1) → ℤˣ) :
      Rf (fun i => x (pm i)) (fun i => y (pm i)) = Rf x y := by
    dsimp only [Rf]
    rw [Equiv.sum_comp pm fun i => ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)]
  have hsite (i : Fin (N + 1)) := interpFieldAvg_site_swap (M := M) hu s q r Θ i (Fin.last N)
    fun x y => by simp only [Θ, hRperm, Equiv.swap_apply_left]
  have hsum := interpFieldAvg_finset_sum (M := M) hu hB s q r Finset.univ
    fun i (τ : Fin 2 → Fin (N + 1) → ℤˣ) => Θ i (τ 0) (τ 1)
  have h := functional_average_sub_mul_eq_coordinate (Fin.last N)
    (interpFieldAvg u M s q r) (fun i τ => (((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ))) q
    (fun τ => φ (Rf (τ 0) (τ 1) - q)) (interpFieldAvg_const_mul u s q r) hsum hsite
  simp only [interpFieldAvg_def, Fintype.card_fin, Nat.cast_succ] at h
  exact h

end SpinGlasses
