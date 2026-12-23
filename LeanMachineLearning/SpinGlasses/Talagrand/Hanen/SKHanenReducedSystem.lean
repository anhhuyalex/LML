/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenFullOverlapBound
public import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

/-!
# The reduced cavity system in Hanen's moment proof

The old system has inverse temperature `β √((N+1)/(N+2))`. Its fixed point differs from
that of the full system by at most `L/(N+2)`, with `L = 1` in Talagrand's range. Scaling its
overlaps back to the full-system normalization produces the shift handled by Corollary 1.11.7, with
one uniform constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Real BigOperators Matrix
namespace SpinGlasses

/-- The cavity fixed-point shift holds for either sign of the inverse temperature. -/
theorem exists_fixedPoint_cavity_of_sq_lt (β h q : ℝ) (hβ4 : 4 * β ^ 2 < 1)
    (hq : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (N : ℕ) :
    ∃ qm ∈ Set.Icc (0 : ℝ) 1,
      (∫ z : ℝ, Real.tanh
        (β * Real.sqrt ((N : ℝ) / (N + 1)) * Real.sqrt qm * z + h) ^ 2
        ∂gaussianReal 0 1 = qm) ∧ |q - qm| ≤ 1 / ((N : ℝ) + 1) := by
  have hsign (c d : ℝ) :
      (∫ z : ℝ, Real.tanh (|β| * c * d * z + h) ^ 2 ∂gaussianReal 0 1) =
      ∫ z : ℝ, Real.tanh (β * c * d * z + h) ^ 2 ∂gaussianReal 0 1 := by
    have he := integral_gaussianReal_abs_mul 1
      (fun z => Real.tanh (z * c * d + h) ^ 2) β
    convert he using 1 <;> congr 1 <;> funext z <;> congr 1 <;> congr 1 <;> ring
  have hqabs : ∫ z : ℝ, Real.tanh (|β| * Real.sqrt q * z + h) ^ 2
      ∂gaussianReal 0 1 = q := by
    simpa only [mul_one] using (hsign 1 (Real.sqrt q)).trans (by simpa only [mul_one] using hq)
  obtain ⟨qm, hqm, hfix, hshift⟩ := exists_fixedPoint_cavity h q (abs_nonneg β)
    (by simpa only [sq_abs] using hβ4) hqabs (N := N)
  exact ⟨qm, hqm, (hsign _ _).symm.trans hfix, hshift⟩

/-- The reduced system: `N + 1` spins with inverse temperature `βm` have the energy of the old spins
in the `(N+2)`-spin system, when `βm / √(N+1) = β / √(N+2)`. -/
theorem sk_energy_eq_skCavityOldEnergy {N : ℕ} {β βm : ℝ}
    (hcoef : (√((N : ℝ) + 1))⁻¹ * βm = (√((N : ℝ) + 2))⁻¹ * β) (h : ℝ)
    (g : FinPairs (N + 1) → ℝ) :
    (fun a : Fin (N + 1) → ℤˣ => (Real.sqrt (N + 1))⁻¹ * βm *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ)) = skCavityOldEnergy (N + 1) β h g := by
  funext a
  rw [hcoef]
  simp only [skCavityOldEnergy, Nat.cast_succ, add_assoc, one_add_one_eq_two]

/-- The coupling of the reduced system: `β √((N+1)/(N+2)) / √(N+1) = β / √(N+2)`. -/
theorem inv_sqrt_mul_cavity_beta (N : ℕ) (β : ℝ) :
    (√((N : ℝ) + 1))⁻¹ * (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2))) = (√((N : ℝ) + 2))⁻¹ * β := by
  simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using
    sk_beta_minus_coefficient (N + 1) β (by omega)

/-- Talagrand Eq. (1.354): the reduced cavity system retains the spin-difference
product estimate, including the original full-system normalization of its overlaps. -/
theorem sk_hanen_reduced_overlap_bound {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (L : ℝ) (n s m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q qm : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      (β * √(((N : ℝ) + 1) / ((N : ℝ) + 2)), h, qm) ∈ Θ → |q - qm| ≤ L / ((N : ℝ) + 2) →
      ∀ pairMap : Fin s → Fin n × Fin n,
      (∀ u v : Fin s, u ≠ v →
        (pairMap u).1 ≠ (pairMap v).1 ∧ (pairMap u).1 ≠ (pairMap v).2 ∧
        (pairMap u).2 ≠ (pairMap v).1 ∧ (pairMap u).2 ≠ (pairMap v).2) →
      ∀ x y : Fin m → Fin n, (∀ j, x j ≠ y j) →
      |∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
          (∏ w : Fin s, ((σ (pairMap w).1 (Fin.last N) : ℝ) -
            (σ (pairMap w).2 (Fin.last N) : ℝ))) *
          ∏ j : Fin m, ((N + 2 : ℝ)⁻¹ *
            ((fun i : Fin (N + 1) => (σ (x j) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (σ (y j) i : ℝ)) - q)
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (skCavityOldEnergy (N + 1) β h g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      K / ((N : ℝ) + 2) ^ (((((s + 1) / 2 + m : ℕ) : ℝ)) / 2) := by
  obtain ⟨K, hK, hbound⟩ := sk_eta_full_overlap_shift_bound hΘ n s m (L + 1)
  refine ⟨2 ^ ((((s + 1) / 2 + m : ℕ) : ℝ) / 2) * K, by positivity, ?_⟩
  intro β h q qm hx N hxm hqm pairMap hdisj x y hxy
  have hu : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ht : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have henergy := sk_energy_eq_skCavityOldEnergy (inv_sqrt_mul_cavity_beta N β) h
  set θ : ℝ := ((N : ℝ) + 1) / ((N : ℝ) + 2) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one ht).2 (by linarith)
  -- the full-system normalization shifts the centering from `q` to `q / θ`
  have hshift : |qm - ((N : ℝ) + 2) / ((N : ℝ) + 1) * q| ≤ (L + 1) / ((N : ℝ) + 1) := by
    have hL : 0 ≤ L := by
      have := (abs_nonneg _).trans hqm
      rwa [le_div_iff₀ ht, zero_mul] at this
    have h1 : |qm - q| ≤ L / ((N : ℝ) + 1) := by
      rw [abs_sub_comm]
      exact hqm.trans (div_le_div_of_nonneg_left hL hu (by linarith))
    have h2 : |q / ((N : ℝ) + 1)| ≤ 1 / ((N : ℝ) + 1) := by
      rw [abs_div, abs_of_pos hu]
      exact div_le_div_of_nonneg_right (abs_fixedPoint_le_one (hΘ.fixedPoint hx)) hu.le
    rw [show qm - ((N : ℝ) + 2) / ((N : ℝ) + 1) * q = (qm - q) - q / ((N : ℝ) + 1) by
      field_simp; ring, add_div]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have key := hbound _ h qm _ hxm N pairMap hdisj x y hxy hshift
  simp_rw [henergy] at key
  have hd (z : ℝ) : (N + 2 : ℝ)⁻¹ * z - q =
      θ * ((N + 1 : ℝ)⁻¹ * z - ((N : ℝ) + 2) / ((N : ℝ) + 1) * q) := by
    rw [hθ]
    field_simp
  simp_rw [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_left_comm _ (θ ^ m), integral_const_mul]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hθ0 _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hθ0 hθ1)).trans (key.trans ?_)
  exact Real.div_rpow_le_rpow_mul_div_rpow hu ht two_pos.le
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity) hK.le

end SpinGlasses
