/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteSpaceParametric
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FieldSiteSymmetry
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDecoupling
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GibbsAverages
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Overlap concentration under the perceptron Gibbs measure (Talagrand Section 2.4, Eq. (2.69))

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.69)--(2.73)
(second half of Theorem 2.4.1).

1. **Site permutation symmetry (`perceptron_replica_site_perm`,
   `integral_perceptron_overlap_mul_eq_last_site`):** relabelling spin sites by `Equiv.Perm` leaves
   the disorder law and counting Gibbs law invariant, yielding Eq. (2.70)
   `ν((R_{1,2} - q) φ(R_{1,2} - q)) = ν((ε₁ ε₂ - q) φ(R_{1,2} - q))`, in particular for `φ = id`,
   `ν((R_{1,2} - q)²) = ν(f)` where `f = (ε₁ ε₂ - q)(R_{1,2} - q)`.
2. **Decoupling at `t = 0` (`integral_smartPath_zero_last_spin_eq`, Eq. (2.72)):** when
   `q = 𝔼 tanh²(z √r)` with `r = (variance : ℝ)`, Lemma 2.2.2 (`SmartPathDecoupling.lean`) kills
   `ν₀((ε₁ ε₂ - q)(R_{1,2}⁻ - q))`, leaving `ν₀(f) = (1 - q²) / (N + 1)`.
3. **Smart-path derivative and transport (`integral_perceptron_overlap_sub_sq_le`):**
   Proposition 2.3.6 (`p₁ = p₂ = 2`, Cauchy-Schwarz), `|f| ≤ 2 |R_{1,2} - q|`, Lemma 2.3.7
   (`ν_t ≤ 2 ν`), and MVT along `t ∈ [0, 1]` yield `ν((R_{1,2} - q)²) ≤ L / (N + 1)` whenever
   `α K(D) ≤ 1`, for any solution `(q, r)` of (2.68) (matching Talagrand's remark after the proof of
   Theorem 2.4.1) and for every `N, M : ℕ` (including `M = 0` and `N = 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

/-- The law of the couplings of the perceptron with `M` constraints and `N` spins. -/
local notation "γ[" M ", " N "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- The Gibbs law of the perceptron with `N` spins and the couplings `g`. -/
local notation "G[" N ", " u ", " g "]" =>
  Measure.tilted (Measure.count : Measure (Fin N → ℤˣ)) fun τ =>
    ∑ k, u ((Real.sqrt (N : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))

/-- The overlap of two configurations of `N + 1` spins. -/
local notation "R[" N ", " x ", " y "]" =>
  ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)

/-- The overlap of two configurations of `N + 1` spins, with the last spin separated. -/
local notation "R₁₂[" N ", " x ", " y "]" =>
  ((∑ i : Fin N, (((Prod.fst x : Fin N → ℤˣ) i : ℤ) : ℝ) *
      (((Prod.fst y : Fin N → ℤˣ) i : ℤ) : ℝ)) +
    (((Prod.snd x : ℤˣ) : ℤ) : ℝ) * (((Prod.snd y : ℤˣ) : ℤ) : ℝ)) / (N + 1)

/-- The law of the disorder of the smart path with `M` constraints. -/
local notation "P[" N ", " M ", " v "]" => smartPathDisorder γ[M, N] v

/-- The Gibbs law of the smart path with `M` constraints, for the disorder `ω`. -/
local notation "μ[" N ", " M ", " u ", " t ", " ω "]" =>
  Measure.tilted (smartPathBase N M) (smartPathEnergy u t ω)

/-! ### Site-permutation symmetry on `Fin L` and Eq. (2.70) -/

/-- **Relabelling the sites of the perceptron disorder.** Permuting the site index of every row of
`g` by `pm` has the same effect on the energy as relabelling the spin configuration. -/
theorem perceptron_energy_comp_perm {L M : ℕ} (u : ℝ → ℝ) (pm : Equiv.Perm (Fin L))
    (g : Fin M → Fin L → ℝ) (τ : Fin L → ℤˣ) :
    ∑ k, u ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, g k (pm i) * ((τ i : ℤ) : ℝ)) =
      ∑ k, u ((Real.sqrt (L : ℕ))⁻¹ *
        ∑ i, g k i * (((Equiv.arrowCongr pm (Equiv.refl ℤˣ) τ) i : ℤ) : ℝ)) := by
  refine Finset.sum_congr rfl fun k _ => congrArg u (congrArg _ ?_)
  refine Eq.trans ?_ (Equiv.sum_comp pm fun j =>
    g k j * (((Equiv.arrowCongr pm (Equiv.refl ℤˣ) τ) j : ℤ) : ℝ))
  exact Finset.sum_congr rfl fun i _ => by simp [Equiv.arrowCongr_apply]

/-- **Site permutation symmetry of the perceptron Gibbs average.** Relabelling the spin sites of all
replicas by `pm : Equiv.Perm (Fin L)` leaves the disorder-averaged `R`-replica Gibbs expectation
invariant. No hypothesis on `u` or `Θ` is required. -/
theorem perceptron_replica_site_perm {L M : ℕ} {R : Type uR} [Fintype R]
    (u : ℝ → ℝ) (pm : Equiv.Perm (Fin L)) (Θ : (R → Fin L → ℤˣ) → ℝ) :
    ∫ g, ∫ σ : R → Fin L → ℤˣ, Θ (fun r i => σ r (pm i))
        ∂(Measure.pi fun _ : R => G[L, u, g]) ∂γ[M, L] =
      ∫ g, ∫ σ : R → Fin L → ℤˣ, Θ σ ∂(Measure.pi fun _ : R => G[L, u, g]) ∂γ[M, L] :=
  integral_integral_pi_count_tilted_field_comp_perm (s := (Real.sqrt (L : ℕ))⁻¹)
    (fun S : Fin M → ℝ => ∑ k, u (S k)) pm Θ

/-- **Site-swap invariance for a two-replica spin observable under the perceptron Gibbs
measure.** -/
theorem integral_perceptron_two_replica_site_swap {N M : ℕ}
    (u : ℝ → ℝ) (Θ : Fin (N + 1) → (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ)
    (i : Fin (N + 1))
    (hΘ : ∀ x y : Fin (N + 1) → ℤˣ,
      Θ (Fin.last N) (fun j => x (Equiv.swap i (Fin.last N) j))
        (fun j => y (Equiv.swap i (Fin.last N) j)) = Θ i x y) :
    ∫ g : Fin M → Fin (N + 1) → ℝ,
      ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Θ i (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ => ∑ k, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ j, g k j * ((τ j : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
      ∫ g : Fin M → Fin (N + 1) → ℝ,
        ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Θ (Fin.last N) (σ 0) (σ 1)
          ∂(Measure.pi fun _ : Fin 2 =>
            (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
              fun τ => ∑ k, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ j, g k j * ((τ j : ℤ) : ℝ)))
          ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  rw [← perceptron_replica_site_perm (L := N + 1) (M := M) (R := Fin 2) u
    (Equiv.swap i (Fin.last N)) (fun σ => Θ (Fin.last N) (σ 0) (σ 1))]
  exact integral_congr_ae (ae_of_all _ fun _ =>
    integral_congr_ae (ae_of_all _ fun σ => (hΘ (σ 0) (σ 1)).symm))

/-- **Talagrand Section 2.4, Eq. (2.70), for an arbitrary function `φ` of the overlap deviation.**
For `N + 1` spins and `M` constraints, site-permutation symmetry implies
`ν((R_{1,2} - q) φ(R_{1,2} - q)) = ν((ε₁ ε₂ - q) φ(R_{1,2} - q))` where `ε_r = σ_r(Fin.last N)` is
the last spin. Requires `u` measurable so the disorder average is integrable on each coordinate. -/
theorem integral_perceptron_overlap_mul_eq_last_site {N M : ℕ}
    {u : ℝ → ℝ} (hu : Measurable u) (q : ℝ) (φ : ℝ → ℝ) :
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - q) * φ (R[N, σ 0, σ 1] - q)
        ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M, N + 1] =
      ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((((σ 0 (Fin.last N) : ℤ) : ℝ) * ((σ 1 (Fin.last N) : ℤ) : ℝ) - q) *
          φ (R[N, σ 0, σ 1] - q))
        ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M, N + 1] := by
  have hperm (pm : Equiv.Perm (Fin (N + 1))) (x y : Fin (N + 1) → ℤˣ) :
      ∑ i, ((x (pm i) : ℤ) : ℝ) * ((y (pm i) : ℤ) : ℝ) = ∑ i, ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) :=
    Equiv.sum_comp pm fun i => ((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ)
  have h := functional_average_sub_mul_eq_coordinate (Fin.last N)
    (fun Φ => ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M, N + 1])
    (fun i σ => ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ)) q (fun σ => φ (R[N, σ 0, σ 1] - q))
    (fun c f => by simp_rw [integral_const_mul]) ?_ fun i => ?_
  · simpa only [Fintype.card_fin, Nat.cast_succ] using h
  · refine integral_integral_finset_sum _ _ Finset.univ (fun i (σ : Fin 2 → Fin (N + 1) → ℤˣ) =>
      (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) * φ (R[N, σ 0, σ 1] - q))
      (fun _ _ _ => .of_finite) fun i _ => ?_
    obtain ⟨C, hC⟩ := Finite.exists_le fun σ : Fin 2 → Fin (N + 1) → ℤˣ ↦
      |(((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) * φ (R[N, σ 0, σ 1] - q)|
    exact integrable_integral_pi_count_tilted_sum_potential hu
      (fun _ (σ : Fin 2 → Fin (N + 1) → ℤˣ) =>
        (((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) * φ (R[N, σ 0, σ 1] - q))
      (fun _ => measurable_const) (fun _ σ => hC σ)
  · exact integral_perceptron_two_replica_site_swap u
      (fun i x y => (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) * φ (R[N, x, y] - q)) i
      fun x y => by simp only [hperm, Equiv.swap_apply_right]

/-! ### The endpoints of the smart path -/

/-- **The law of the spins under the smart path.** The average of a function of the spins of `|R|`
replicas over the auxiliary coordinates, the Gibbs laws and the disorder is an integral for one
probability measure. -/
private lemma exists_spin_law {N M : ℕ} (R : Type uR) [Fintype R] {u : ℝ → ℝ} (hu : Measurable u)
    {D : ℝ} (hD : ∀ x, u x ≤ D) (t : ℝ) (v : ℝ≥0) :
    ∃ ν : Measure (R → PerceptronSpin N), IsProbabilityMeasure ν ∧
      ∀ F : (R → PerceptronSpin N) → ℝ, ∫ ω, ∫ σ : R → SmartPathState N M, F (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => μ[N, M, u, t, ω]) ∂P[N, M, v] = ∫ a, F a ∂ν := by
  have hP : IsProbabilityMeasure P[N, M, v] := by rw [smartPathDisorder_eq]; infer_instance
  have hμ (ω : SmartPathDisorder N M) : IsProbabilityMeasure μ[N, M, u, t, ω] :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu hD ω t
  refine exists_isProbabilityMeasure_integral_integral_comp_eq P[N, M, v]
    (fun ω => Measure.pi fun _ : R => μ[N, M, u, t, ω]) (by fun_prop) fun F => ?_
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
  exact integrable_integral_pi_perceptron_smart_path hu t
    ((measurable_spin_only F).comp measurable_snd) fun _ _ => hC _

/-- The overlap of two configurations with a separated last spin. -/
private lemma overlap_snoc {N : ℕ} (x y : PerceptronSpin N) :
    R[N, Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) x.1 x.2,
      Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) y.1 y.2] = R₁₂[N, x, y] := by
  rw [Fin.sum_univ_castSucc, inv_mul_eq_div]
  simp

/-- **Talagrand Section 2.4, Eq. (2.70), at the end `t = 1` of the smart path.** The average of
`(ε₁ ε₂ - q)(R_{1,2} - q)` is the second moment of `R_{1,2} - q` for the perceptron. -/
private lemma integral_smartPath_one_last_spin_eq {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (v : ℝ≥0) (q : ℝ) :
    ∫ ω, ∫ σ : Fin 2 → SmartPathState N M,
        ((((σ 0).1.2 : ℤ) : ℝ) * (((σ 1).1.2 : ℤ) : ℝ) - q) * (R₁₂[N, (σ 0).1, (σ 1).1] - q)
        ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, 1, ω]) ∂P[N, M, v] =
      ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M, N + 1] := by
  have h := integral_integral_pi_perceptron_smart_path_one_eq (N := N) (M := M) u v
    fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
      (((σ 0 (Fin.last N) : ℤ) : ℝ) * ((σ 1 (Fin.last N) : ℤ) : ℝ) - q) * (R[N, σ 0, σ 1] - q)
  simp only [overlap_snoc, Fin.snoc_last] at h
  simp only [h, sq]
  exact (integral_perceptron_overlap_mul_eq_last_site hu q id).symm

/-- **Talagrand Section 2.4, Eq. (2.72): `ν₀(f) = (1 - q²) / (N + 1)` at `t = 0`.**
When `q = 𝔼 tanh²(z √r)` with `r = (variance : ℝ)`, the `t = 0` smart-path average of
`f(σ₁, σ₂) = (ε₁ ε₂ - q)(R_{1,2} - q)` equals `(1 - q²) / (N + 1)`. -/
theorem integral_smartPath_zero_last_spin_eq {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    {D : ℝ} (hD : ∀ x, u x ≤ D) (variance : ℝ≥0) {q : ℝ}
    (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt (variance : ℝ)) ^ 2 ∂gaussianReal 0 1) :
    ∫ ω, ∫ σ : Fin 2 → SmartPathState N M,
        ((((σ 0).1.2 : ℤ) : ℝ) * (((σ 1).1.2 : ℤ) : ℝ) - q) * (R₁₂[N, (σ 0).1, (σ 1).1] - q)
        ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, 0, ω]) ∂P[N, M, variance] =
      (1 - q ^ 2) / (N + 1) := by
  obtain ⟨ν, hν, hνF⟩ := exists_spin_law (N := N) (M := M) (Fin 2) hu hD 0 variance
  have htanh : ∫ y : ℝ, Real.tanh y ^ 2 ∂gaussianReal 0 variance = q := by
    rw [gaussianReal_zero_eq_map_sqrt_mul, integral_map (f := fun y => Real.tanh y ^ 2)
      (by fun_prop) (Real.continuous_tanh.pow 2).aestronglyMeasurable, hq]
    simp only [mul_comm]
  -- the decoupling of the last spins, for functions of the old spins
  have hdec (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
      ∫ a, F (fun l => (a l).1) * ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) ∂ν =
        q * ∫ a, F (fun l => (a l).1) ∂ν := by
    have hprod (F : (Fin 2 → PerceptronSpin N) → ℝ) :
        ∫ ω, ∫ y, ∫ x : Fin 2 → SmartPathState N M, F (fun l => (x l).1)
          ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, 0, (ω, y)]) ∂gaussianReal 0 variance
          ∂(γ[M, N].prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) = ∫ a, F a ∂ν := by
      obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
      rw [← hνF F, smartPathDisorder_eq]
      exact (integral_prod _ (integrable_integral_pi_perceptron_smart_path hu 0
        (Φ := fun _ x => F fun l => (x l).1) ((measurable_spin_only F).comp measurable_snd)
        fun _ _ => hC _)).symm
    have h := (integral_perceptron_smart_path_decoupled_endpoint (N := N) (M := M) hu hD variance
      Finset.univ F).1
    simp only [Fin.prod_univ_two, Finset.card_univ, Fintype.card_fin, htanh] at h
    exact (hprod _).symm.trans (h.trans (congrArg (q * ·) (hprod fun a => F fun l => (a l).1)))
  rw [hνF fun a => (((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)]
  let S (a : Fin 2 → PerceptronSpin N) : ℝ := (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)
  let T (a : Fin 2 → PerceptronSpin N) : ℝ :=
    (∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) / (N + 1) - q
  have h₁ : ∫ a, (T a * S a - q * T a) ∂ν = 0 := by
    rw [integral_sub .of_finite .of_finite, integral_const_mul, sub_eq_zero]
    exact hdec fun ρ => (∑ i, ((ρ 0 i : ℤ) : ℝ) * ((ρ 1 i : ℤ) : ℝ)) / (N + 1) - q
  have h₂ : ∫ a, S a ∂ν = q := by simpa using hdec fun _ => 1
  have h₃ : ∫ a, (1 / ((N : ℝ) + 1) - q / (N + 1) * S a) ∂ν = (1 - q ^ 2) / (N + 1) := by
    rw [integral_sub .of_finite .of_finite, integral_const_mul, h₂, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have halg (a : Fin 2 → PerceptronSpin N) :
      (((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q) =
        (T a * S a - q * T a) + (1 / (N + 1) - q / (N + 1) * S a) := by
    have h : (((a 0).2 : ℤ) : ℝ) ^ 2 * (((a 1).2 : ℤ) : ℝ) ^ 2 = 1 := by
      rw [Int.cast_units_sq, Int.cast_units_sq, one_mul]
    simp only [S, T]
    linear_combination (1 / ((N : ℝ) + 1)) * h
  simp only [halg]
  rw [integral_add .of_finite .of_finite, h₁, h₃, zero_add]

/-! ### Overlap concentration Eq. (2.69) -/

/-- **Overlap concentration at `M = 0` constraints:** with `0` constraints (`α = 0`), the fixed
point of (2.68) is `r = 0, q = 0`, and under the uniform hypercube measure on `Fin (N + 1) → ℤˣ`,
`ν((R_{1,2} - 0)²) = 1 / (N + 1)`. -/
private lemma integral_perceptron_overlap_sq_zero_constraints (N : ℕ) {u : ℝ → ℝ}
    (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D) :
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - 0) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[0, N + 1] = 1 / ((N : ℝ) + 1) := by
  rw [← integral_smartPath_one_last_spin_eq hu 0 0]
  refine Eq.trans (integral_congr_ae ?_) ((integral_smartPath_zero_last_spin_eq (N := N) (M := 0)
    hu hD 0 (q := 0) (by simp)).trans (by simp))
  have hy : ∀ᵐ ω ∂P[N, 0, 0], ω.2 = 0 := by
    rw [smartPathDisorder_eq, gaussianReal_zero_var]
    exact Measure.quasiMeasurePreserving_snd.ae
      ((ae_dirac_iff (measurableSet_singleton 0)).2 rfl)
  refine hy.mono fun ω hω => ?_
  have hE : smartPathEnergy u 1 ω = smartPathEnergy u 0 ω := by
    funext x
    simp [smartPathEnergy_eq, hω]
  simp only [hE]

/-- **The derivative of `ν_t(f)` for `f = (ε₁ ε₂ - q)(R_{1,2} - q)`** (Proposition 2.3.6 with
`p₁ = p₂ = 2`, Lemma 2.3.7 and `|f| ≤ 2 |R_{1,2} - q|`): it is at most a constant times
`α (ν((R_{1,2} - q)²) + 1 / (N + 1))`. -/
private lemma exists_hasDerivAt_smartPath_last_spin_abs_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) → ((M : ℝ) + 1) / ((N : ℝ) + 1) * K ≤ 1 →
      ∀ {t q : ℝ}, t ∈ Ioo (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → ∃ d,
        HasDerivAt (fun t => ∫ ω, ∫ σ : Fin 2 → SmartPathState N (M + 1),
          ((((σ 0).1.2 : ℤ) : ℝ) * (((σ 1).1.2 : ℤ) : ℝ) - q) * (R₁₂[N, (σ 0).1, (σ 1).1] - q)
          ∂(Measure.pi fun _ : Fin 2 => μ[N, M + 1, u, t, ω])
          ∂P[N, M + 1, (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q).toNNReal]) d t ∧
        |d| ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) * K *
          (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - q) ^ 2
            ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M + 1, N + 1] +
              1 / ((N : ℝ) + 1)) := by
  obtain ⟨K₁, hK₁, h_der⟩ := exists_hasDerivAt_smartPath_abs_le_holder (Fin 2) D
  obtain ⟨K₂, hK₂, h_dom⟩ := integral_smartPath_fin_two_le_two_mul_perceptron D
  refine ⟨4 * K₁ + K₂, by positivity, fun N M u hd hb hα t q ht hq => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hα0 : 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  obtain ⟨d, hd', hbd⟩ := h_der N M ht hq hd hb (fun a => (((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) *
    (R₁₂[N, a 0, a 1] - q)) .two_two
  have hQ := h_dom N M ⟨ht.1.le, ht.2.le⟩ hq hd hb
    ((mul_le_mul_of_nonneg_left (by linarith) hα0).trans hα)
    (fun σ => (R[N, σ 0, σ 1] - q) ^ 2) fun _ => sq_nonneg _
  simp only [overlap_snoc] at hQ
  obtain ⟨ν, hν, hνF⟩ := exists_spin_law (N := N) (M := M + 1) (Fin 2) hu.measurable hu.le t
    (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q).toNNReal
  refine ⟨d, hd', hbd.trans ?_⟩
  have h₁ := hνF fun a => |(((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)| ^ (2 : ℝ)
  have h₂ := hνF fun a => |R₁₂[N, a 0, a 1] - q| ^ (2 : ℝ)
  have h₃ := hνF fun a => |(((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)|
  have h₄ := hνF fun a => (R₁₂[N, a 0, a 1] - q) ^ 2
  rw [h₄] at hQ
  rw [h₁, h₂, h₃]
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  have hf (a : Fin 2 → PerceptronSpin N) :
      |(((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)| ≤
        2 * |R₁₂[N, a 0, a 1] - q| := by
    refine (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_)
      (abs_nonneg _))
    rw [abs_mul, abs_unit_intCast, abs_unit_intCast, abs_of_nonneg hq.1]
    linarith [hq.2]
  have hA : ∫ a, ((((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)) ^ 2 ∂ν ≤
      4 * ∫ a, (R₁₂[N, a 0, a 1] - q) ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun a => ?_
    simpa only [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (hf a) 2
  have hB : ∫ a, |(((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)| ∂ν ≤ 4 :=
    (integral_mono .of_finite .of_finite fun a => (hf a).trans
      (show _ ≤ (4 : ℝ) by linarith [abs_perceptron_overlap_sub_le_two hq (a 0) (a 1)])).trans_eq
      (by simp)
  have hQ₀ : 0 ≤ ∫ a, (R₁₂[N, a 0, a 1] - q) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hsqrt : √(∫ a, ((((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) * (R₁₂[N, a 0, a 1] - q)) ^ 2 ∂ν) *
      √(∫ a, (R₁₂[N, a 0, a 1] - q) ^ 2 ∂ν) ≤ 2 * ∫ a, (R₁₂[N, a 0, a 1] - q) ^ 2 ∂ν := by
    rw [← Real.sqrt_mul' _ hQ₀, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right hA hQ₀]⟩
  have hν₀ := nonneg_of_mul_nonneg_right (hQ₀.trans hQ) two_pos
  have hN : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add
    (hsqrt.trans (mul_le_mul_of_nonneg_left hQ zero_le_two))
    (mul_le_mul_of_nonneg_left hB hN)) hK₁).trans ?_) hα0
  linear_combination mul_nonneg hK₂ (add_nonneg hν₀ hN)

/-- **Theorem 2.4.1 (overlap concentration part, Eq. (2.69)), for any solution `(q, r)` of (2.68).**
Given `D ∈ ℝ`, there exist constants `K(D) ≥ 0` and `L ≥ 0` (chosen before `N, M, u, q, r`) such
that whenever `u` satisfies (2.7), `α = M / (N + 1)` satisfies `α * K(D) ≤ 1`, and `(q, r)` solves
the replica-symmetric system (2.68) for load `α`, the two-replica overlap satisfies
`ν((R_{1,2} - q)²) ≤ L / (N + 1)` for every `N, M : ℕ` (including `M = 0` and `N = 0`).
As Talagrand emphasizes after the proof of Theorem 2.4.1, uniqueness of `(q, r)` is not used in this
proof. -/
theorem integral_perceptron_overlap_sub_sq_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) *
          perceptronRhat u q →
        ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
            (((N : ℝ) + 1)⁻¹ * ∑ i, ((σ 0 i : ℤ) : ℝ) * ((σ 1 i : ℤ) : ℝ) - q) ^ 2
            ∂(Measure.pi fun _ : Fin 2 =>
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
                fun τ : Fin (N + 1) → ℤˣ =>
                  ∑ k, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) ≤
          L / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, h_der⟩ := exists_hasDerivAt_smartPath_last_spin_abs_le D
  refine ⟨2 * K, 3, by positivity, by norm_num, fun N M u hd hb hα q r hq hr => ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  rcases M with _ | M
  · obtain rfl : r = 0 := by simp [hr]
    obtain rfl : q = 0 := by simp [hq]
    rw [integral_perceptron_overlap_sq_zero_constraints N hu.measurable hu.le]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  push_cast at hα hr
  have hα0 : 0 ≤ ((M : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := hq ▸ integral_tanh_sq_sqrt_mem_Icc r
  have hvar := Real.coe_toNNReal _ (mul_nonneg hα0 (perceptronRhat_nonneg u q))
  have hinc := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    (continuousOn_integral_integral_pi_perceptron_smart_path (M := M + 1) hu.continuous hu.abs_le
      (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q).toNNReal
      fun a : Fin 2 → PerceptronSpin N => (((a 0).2 : ℤ) * ((a 1).2 : ℤ) - q) *
        (R₁₂[N, a 0, a 1] - q))
    (fun t ht => h_der N M hd hb (by linarith [mul_nonneg hα0 hK]) ht hq_mem)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h₁ := integral_smartPath_one_last_spin_eq (N := N) (M := M + 1) hu.measurable
    (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q).toNNReal q
  have h₀ := integral_smartPath_zero_last_spin_eq (N := N) (M := M + 1) hu.measurable hu.le
    (((M : ℝ) + 1) / ((N : ℝ) + 1) * perceptronRhat u q).toNNReal (by rw [hvar, ← hr, ← hq])
  replace hinc := (congrArg₂ (fun a b => ‖a - b‖) h₁ h₀).symm.trans_le hinc
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hinc
  have hν₀ : 0 ≤ ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M + 1, N + 1] := by positivity
  have hq₀ : (1 - q ^ 2) / ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg q]) (by positivity)
  have hhalf := mul_le_mul_of_nonneg_right (show ((M : ℝ) + 1) / ((N : ℝ) + 1) * K ≤ 1 / 2 by
    linarith) (add_nonneg hν₀ (show 0 ≤ 1 / ((N : ℝ) + 1) by positivity))
  rw [show (3 : ℝ) / ((N : ℝ) + 1) = 3 * (1 / ((N : ℝ) + 1)) by ring]
  linarith [(le_abs_self _).trans hinc]

/-- Talagrand's Theorem 2.4.1. A single small-load bound gives a unique solution of
the replica-symmetric equations and the overlap second-moment estimate. -/
theorem exists_unique_rs_fixed_point_and_overlap_sub_sq_le (D : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        (∃! p : ℝ × ℝ, p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
          p.2 = (M : ℝ) / ((N : ℝ) + 1) * perceptronRhat u p.1) ∧
        ∀ p : ℝ × ℝ, p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
          p.2 = (M : ℝ) / ((N : ℝ) + 1) * perceptronRhat u p.1 →
          (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, (R[N, σ 0, σ 1] - p.1) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => G[N + 1, u, g]) ∂γ[M, N + 1]) ≤ L / ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁, hfixed⟩ := exists_unique_rs_fixed_point D
  obtain ⟨K₂, L, hK₂, hL, hoverlap⟩ := integral_perceptron_overlap_sub_sq_le D
  refine ⟨max K₁ K₂, L, hK₁.trans (le_max_left _ _), hL, ?_⟩
  intro N M u hd hb hα
  have hα₀ : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have h₁ := (mul_le_mul_of_nonneg_left (le_max_left K₁ K₂) hα₀).trans hα
  have h₂ := (mul_le_mul_of_nonneg_left (le_max_right K₁ K₂) hα₀).trans hα
  exact ⟨hfixed hd hb hα₀ h₁, fun p hp => hoverlap N M hd hb h₂ hp.1 hp.2⟩

end SpinGlasses
