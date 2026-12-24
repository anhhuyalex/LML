/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityDecoupledMonomials
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityTaylor
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityReplicaPairs
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LeftEigenProjection
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ReplicaMatrix3x3

/-!
# Cavity covariance equations and the AT matrix (Talagrand, Lemma 1.8.2 & Eqs. 1.230–1.236)

This module formalizes:
1. **General Lemma 1.8.2 (Eq. 1.230)**: The cavity path derivative at `t = 0` of
   `(ε_x ε_y - q) f⁻` for an observable `f⁻` on `n` replicas and distinct `x ≠ y ≤ n`:
   `ν₀'((ε_x ε_y - q) f⁻) =
      ∑_{1 ≤ ℓ < ℓ' ≤ n} b(ℓ, ℓ'; x, y) ν₀(f⁻ (R⁻_{ℓ, ℓ'} - q)) -
      n ∑_{ℓ ≤ n} b(ℓ, n+1; x, y) ν₀(f⁻ (R⁻_{ℓ, n+1} - q)) +
      (n(n+1)/2) b(0) ν₀(f⁻ (R⁻_{n+1, n+2} - q))`
   where `b(c) = β² b_unscaled(c)` with `b_unscaled(2) = 1 - q²`, `b_unscaled(1) = q - q²`,
   and `b_unscaled(0) = q̂ - q²`.
2. **The signed sums of the coefficients `b`** (`sk_cavity_coincidence_sum`): the value of the
   right-hand side of Eq. (1.230) for an arbitrary symmetric kernel in place of
   `ν₀(f⁻ (R⁻_{ℓ, ℓ'} - q))`. The rows of the matrix (1.234), Lemmas 1.8.4 and 1.8.9 and the
   coefficients of Eq. (1.328) are special cases.
3. **The AT Matrix (Eq. 1.234) & Universal Eigenvectors (Eqs. 1.235–1.236)**:
   The `3 × 3` matrix has eigenvectors `(1, -2, 1)` and `(1, -4, 3)` with eigenvalues
   `λ₁ = β² (1 - 2q + q̂)` and `λ₂ = β² (1 - 4q + 3q̂)`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
open Matrix (atMatrix atEigenvectorOne atEigenvectorTwo atRowZero atRowOne atRowTwo
  atMatrix_transpose_mulVec_one atMatrix_transpose_mulVec_two
  atMatrix_mulVec_zero atMatrix_mulVec_one atMatrix_mulVec_two)

namespace SpinGlasses

/-- Coincidence count of a replica pair `j` with the pair `{x, y}` of old replicas. -/
def skCavityReplicaPairCoincidences {n : ℕ} (x y : Fin n) (j : SKCavityReplicaPair n) : ℕ :=
  skCavityCoincidences (some (some x)) (some (some y))
    (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2

/-- The defining formula of `skCavityReplicaPairCoincidences`, for rewriting. -/
theorem skCavityReplicaPairCoincidences_def {n : ℕ} (x y : Fin n) (j : SKCavityReplicaPair n) :
    skCavityReplicaPairCoincidences x y j =
      skCavityCoincidences (some (some x)) (some (some y))
      (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 := rfl

/-- **The signed three-family sum of Eq. (1.152) as a full double sum.** If the kernel `G` is
symmetric on the old replicas, the sum over the pairs `r < s` is half the double sum without its
diagonal. -/
theorem sk_cavity_replica_pair_sum_eq {n : ℕ} (G : Option (Option (Fin n)) →
      Option (Option (Fin n)) → ℝ)
    (hG : ∀ r s : Fin n, G (some (some r)) (some (some s)) = G (some (some s)) (some (some r))) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        G (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 =
      (∑ r, ∑ s, G (some (some r)) (some (some s)) - ∑ r, G (some (some r)) (some (some r))) / 2 -
        n * ∑ r, G (some (some r)) (some none) + n * (n + 1) / 2 * G (some none) none := by
  have h := sk_cavity_signed_pair_sum G (id : Option (Option (Fin n)) → _)
  rw [MeasureTheory.replicaPairCombination_fin] at h
  have h2 := sum_filter_lt_add_swap fun r s : Fin n => G (some (some r)) (some (some s))
  simp only [← hG, ← two_mul, ← Finset.mul_sum] at h2
  simp only [id] at h
  rw [← h]
  linear_combination h2 / 2

/-- **The signed sum of the coincidence coefficients against a symmetric kernel.** For replicas
`x ≠ y` among `n` and coefficients `b(c)`, where `c` is the number of coincidences with `{x, y}`,
the signed sum of `b(c) G` over the three families of Eq. (1.152) is
`(b(2) - 2 b(1) + b(0)) G(x, y) + (b(1) - b(0)) (R_x + R_y) + b(0) S`, where
`R_i = ∑_{l ≠ i} G(i, l) - n G(i, n+1)` and `S` is the signed sum of `G` alone: for a pair of
distinct replicas `b(c)` is a polynomial of degree two in the indicators of `x` and `y`. -/
theorem sk_cavity_coincidence_sum {n : ℕ} (b : ℕ → ℝ) {x y : Fin n} (hxy : x ≠ y)
    (G : Option (Option (Fin n)) → Option (Option (Fin n)) → ℝ)
    (hG : ∀ r s : Fin n, G (some (some r)) (some (some s)) = G (some (some s)) (some (some r))) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        (b (skCavityReplicaPairCoincidences x y j) *
          G (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2) =
      (b 2 - 2 * b 1 + b 0) * G (some (some x)) (some (some y)) + (b 1 - b 0) *
        ((∑ l, G (some (some x)) (some (some l)) - G (some (some x)) (some (some x)) -
            n * G (some (some x)) (some none)) +
          (∑ l, G (some (some y)) (some (some l)) - G (some (some y)) (some (some y)) -
            n * G (some (some y)) (some none))) +
        b 0 * ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
          G (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 := by
  let u (i : Fin n) (a c : Option (Option (Fin n))) : ℝ :=
    (if some (some i) = a then 1 else 0) + if some (some i) = c then 1 else 0
  let v (a c : Option (Option (Fin n))) : ℝ :=
    (if some (some x) = a then 1 else 0) * (if some (some y) = c then 1 else 0) +
      (if some (some x) = c then 1 else 0) * if some (some y) = a then 1 else 0
  have hb (j : SKCavityReplicaPair n) : b (skCavityReplicaPairCoincidences x y j) =
      (b 2 - 2 * b 1 + b 0) * v (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 +
        (b 1 - b 0) * u x (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 +
        (b 1 - b 0) * u y (skCavityReplicaPairMap j).1 (skCavityReplicaPairMap j).2 + b 0 := by
    have hj := skCavityReplicaPair_ne j
    have hxy' : some (some x) ≠ some (some y) := by simpa using hxy
    simp only [skCavityReplicaPairCoincidences_def, skCavityCoincidences_def, u, v]
    generalize (skCavityReplicaPairMap j).1 = a, (skCavityReplicaPairMap j).2 = c at hj ⊢
    generalize some (some x) = x', some (some y) = y' at hxy' ⊢
    by_cases h1 : x' = a <;> by_cases h2 : x' = c <;> by_cases h3 : y' = a <;>
      by_cases h4 : y' = c <;> simp_all <;> ring
  have hs (i : Fin n) : ∑ r, G (some (some r)) (some (some i)) =
      ∑ r, G (some (some i)) (some (some r)) := Finset.sum_congr rfl fun r _ => hG r i
  have hz (r : Fin n) : (if y = r then if x = r then G (some (some r)) (some (some r)) else 0
      else 0) = 0 := by
    split_ifs with h1 h2 <;> simp_all
  have hu (i : Fin n) := (sk_cavity_replica_pair_sum_eq (fun a c => u i a c * G a c)
    fun r s => by simp only [u, hG r s, add_comm]).trans (b := _)
    (c := ∑ l, G (some (some i)) (some (some l)) - G (some (some i)) (some (some i)) -
      n * G (some (some i)) (some none)) (by simp [u, add_mul, Finset.sum_add_distrib, hs]; ring)
  have hv := (sk_cavity_replica_pair_sum_eq (fun a c => v a c * G a c)
    fun r s => by simp only [v, hG r s, add_comm]).trans (b := _)
    (c := G (some (some x)) (some (some y)))
    (by simp [v, add_mul, Finset.sum_add_distrib, hG y x, hz])
  rw [← hu, ← hu, ← hv]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hb]; ring

/-- **Decoupled average of a combination of pair covariance monomials.**  The linear combination
`∑_m c_m (ε_{x m} ε_{y m} - q)` of pair covariances against `ε_a ε_b` and a function `F` of the
old coordinates averages, at the decoupled endpoint, to `∑_m c_m b(coinc_m)` times the average of
`F`, where `coinc_m` counts the coincidences of `{x m, y m}` with `{a, b}`. -/
theorem sk_cavity_decoupled_endpoint_pair_cov_combo (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] (c : ι → ℝ) {x y : ι → R}
    (hxy : ∀ m, x m ≠ y m) {a b : R} (hab : a ≠ b)
    (F : (R → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) *
            ((∑ m, c m * (((σ (x m) (Fin.last N) : ℤˣ) : ℝ) *
                ((σ (y m) (Fin.last N) : ℤˣ) : ℝ) - q)) *
              (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)))
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    (∑ m, c m * skCavityBUnscaled q qhat (skCavityCoincidences (x m) (y m) a b)) *
      ∫ g', ∫ ρ : R → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) x.1 x.2 a) := by
    dsimp [E, B]
    fun_prop
  let Gm : ι → (R → Fin (N + 1) → ℤˣ) → ℝ := fun m σ =>
    F (fun r i => σ r i.castSucc) *
      ((((σ (x m) (Fin.last N) : ℤˣ) : ℝ) * ((σ (y m) (Fin.last N) : ℤˣ) : ℝ) - q) *
        (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)))
  have hpt : ∀ σ : R → Fin (N + 1) → ℤˣ,
      F (fun r i => σ r i.castSucc) *
        ((∑ m, c m * (((σ (x m) (Fin.last N) : ℤˣ) : ℝ) *
            ((σ (y m) (Fin.last N) : ℤˣ) : ℝ) - q)) *
          (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))) =
        ∑ m ∈ Finset.univ, c m * Gm m σ := fun σ => by
    simp only [Gm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_nested_gibbs_finset_sum (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) (E (π / 2)) hEm
    Finset.univ c Gm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc]
  congr 1
  exact sk_cavity_decoupled_endpoint_pair_cov N β q h hfix qhat hqhat (hxy m) hab F

/-- **Talagrand, Lemma 1.8.2, Eq. (1.230), for a combination of pair covariances.**
At the decoupled endpoint `t = 0` (`s = π/2`), the cavity path derivative of
`(∑_m c_m (ε_{x m} ε_{y m} - q)) f⁻` on `n` replicas, with `x m ≠ y m`, is the weighted sum over
the three replica families of `(∑_m c_m b(coinc_m)) ν₀(f⁻ (R⁻_{a, b} - q))`, where `coinc_m` is
the number of coincidences of `{x m, y m}` with the family pair `{a, b}`.  Differences of pair
covariances (Lemma 1.8.9) and single pair covariances (Lemma 1.8.2) are special cases. -/
theorem sk_cavity_deriv_zero_pair_combo (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) {x y : ι → Fin n} (hxy : ∀ m, x m ≠ y m)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let so : Fin n → Option (Option (Fin n)) := fun r => some (some r)
    let f : (Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) → ℝ := fun τ =>
      F (fun r i => τ (so r) i.castSucc) *
        ∑ m, c m * ((((τ (so (x m)) (Fin.last N) : ℤˣ) : ℝ) *
          ((τ (so (y m)) (Fin.last N) : ℤˣ) : ℝ)) - q)
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f τ *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (so p.1)) (τ (so p.2))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (so r)) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
      ∑ j : SKCavityReplicaPair n,
        skCavityReplicaPairWeight n j *
          ((∑ m, c m * skCavityBCoef β q qhat
              (skCavityReplicaPairCoincidences (x m) (y m) j)) *
            ∫ g', ∫ ρ : Option (Option (Fin n)) → Fin N → ℤˣ,
              F (fun r => ρ (so r)) *
                ((N + 1 : ℝ)⁻¹ *
                  ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
                    fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
              ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
                (fun r : Fin N → ℤˣ =>
                  (Real.sqrt (N + 1))⁻¹ * β *
                    (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
                  h * ∑ i : Fin N, (r i : ℝ)))
              ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) := by
  intro B E so f K
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) x.1 x.2 a) := by
    dsimp [E, B]
    fun_prop
  -- the kernel `K(a, b)` is `β² ε_a ε_b` times the centred overlap of the old coordinates
  let G : SKCavityReplicaPair n → (Option (Option (Fin n)) → Fin N → ℤˣ) → ℝ := fun j ρ =>
    F (fun r => ρ (so r)) * ((N + 1 : ℝ)⁻¹ *
      ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
        fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
  have hpt (τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) :
      f τ * ((∑ p : Fin n × Fin n with p.1 < p.2, K (τ (so p.1)) (τ (so p.2))) -
          (n : ℝ) * ∑ r : Fin n, K (τ (so r)) (τ (some none)) +
          (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none)) =
        ∑ j, skCavityReplicaPairWeight n j * β ^ 2 * (G j (fun r i => τ r i.castSucc) *
          ((∑ m, c m * (((τ (so (x m)) (Fin.last N) : ℤˣ) : ℝ) *
              ((τ (so (y m)) (Fin.last N) : ℤˣ) : ℝ) - q)) *
            (((τ (skCavityReplicaPairMap j).1 (Fin.last N) : ℤˣ) : ℝ) *
              ((τ (skCavityReplicaPairMap j).2 (Fin.last N) : ℤˣ) : ℝ)))) := by
    rw [← MeasureTheory.replicaPairCombination_fin n K τ, sk_cavity_signed_pair_mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, K, G]
    ring
  simp only [hpt]
  rw [integral_nested_gibbs_finset_sum (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) (E (π / 2)) hEm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sk_cavity_decoupled_endpoint_pair_cov_combo N β q h hfix qhat hqhat c
    (x := fun m => so (x m)) (y := fun m => so (y m)) (fun m => by simpa [so] using hxy m)
    (skCavityReplicaPair_ne j) (G j)]
  simp only [skCavityBCoef_def, mul_left_comm (c _), ← Finset.mul_sum,
    skCavityReplicaPairCoincidences_def]
  ring

/-- **Talagrand, Lemma 1.8.2, Eq. (1.230): cavity derivative of a pair covariance.**
At the decoupled endpoint `t = 0` (`s = π/2`), the cavity path derivative of
`((ε_x ε_y - q) f⁻)` on `n` replicas for distinct `x ≠ y` is the weighted sum of
`b(c) ν₀(f⁻ (R⁻_{a, b} - q))` over the three replica families, where `c` is the
coincidence count. -/
theorem sk_cavity_deriv_zero_pair (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {x y : Fin n} (hxy : x ≠ y)
    (F : (Fin n → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let so : Fin n → Option (Option (Fin n)) := fun r => some (some r)
    let f : (Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) → ℝ := fun τ =>
      F (fun r i => τ (so r) i.castSucc) *
        ((((τ (so x) (Fin.last N) : ℤˣ) : ℝ) * ((τ (so y) (Fin.last N) : ℤˣ) : ℝ)) - q)
    let K : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityKernel% N β q)
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ τ : Option (Option (Fin n)) → Fin (N + 1) → ℤˣ,
          f τ *
            ((∑ p : Fin n × Fin n with p.1 < p.2,
                K (τ (so p.1)) (τ (so p.2))) -
              (n : ℝ) * ∑ r : Fin n, K (τ (so r)) (τ (some none)) +
              (n : ℝ) * ((n : ℝ) + 1) / 2 * K (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
          (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
      ∑ j : SKCavityReplicaPair n,
        skCavityReplicaPairWeight n j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
            ∫ g', ∫ ρ : Option (Option (Fin n)) → Fin N → ℤˣ,
              F (fun r => ρ (so r)) *
                ((N + 1 : ℝ)⁻¹ *
                  ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
                    fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
              ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
                (fun r : Fin N → ℤˣ =>
                  (Real.sqrt (N + 1))⁻¹ * β *
                    (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
                  h * ∑ i : Fin N, (r i : ℝ)))
              ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) := by
  intro B E so f K
  have h1 := sk_cavity_deriv_zero_pair_combo N n β q h hfix qhat hqhat (ι := Unit)
    (fun _ => 1) (x := fun _ => x) (y := fun _ => y) (fun _ => hxy) F
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h1
  exact h1

/-- The first eigenvalue `λ₁ = b(2) - 2 b(1) + b(0)` expressed in terms of `(β, q, q̂)`:
`λ₁ = β² (1 - 2 q + q̂)`. -/
theorem sk_at_eigenvalue_one_eq (β q qhat : ℝ) :
    skCavityBCoef β q qhat 2 - 2 * skCavityBCoef β q qhat 1 +
      skCavityBCoef β q qhat 0 =
    β ^ 2 * (1 - 2 * q + qhat) := by
  dsimp [skCavityBCoef, skCavityBUnscaled]
  ring

/-- The second eigenvalue `λ₂ = b(2) - 4 b(1) + 3 b(0)` expressed in terms of `(β, q, q̂)`:
`λ₂ = β² (1 - 4 q + 3 q̂)`. -/
theorem sk_at_eigenvalue_two_eq (β q qhat : ℝ) :
    skCavityBCoef β q qhat 2 - 4 * skCavityBCoef β q qhat 1 +
      3 * skCavityBCoef β q qhat 0 =
    β ^ 2 * (1 - 4 * q + 3 * qhat) := by
  dsimp [skCavityBCoef, skCavityBUnscaled]
  ring

/-- The inhomogeneous source vector of the AT cavity system (Eqs. 1.231–1.233):
`S = (1/M) * (1 - q², q - q², q̂ - q²)ᵀ`. -/
noncomputable def skAtSource (q qhat M : ℝ) : Fin 3 → ℝ :=
  ![ (1 - q ^ 2) / M, (q - q ^ 2) / M, (qhat - q ^ 2) / M ]

/-- The first eigenvector `(1, -2, 1)` projects the source vector to `(1 - 2q + q̂) / M`. -/
theorem sk_at_source_dot_eigenvector_one (q qhat M : ℝ) :
    atEigenvectorOne ℝ ⬝ᵥ skAtSource q qhat M =
      (1 - 2 * q + qhat) / M := by
  change ∑ i : Fin 3, atEigenvectorOne ℝ i * skAtSource q qhat M i = _
  rw [Fin.sum_univ_three]
  change 1 * ((1 - q ^ 2) / M) + (-2) * ((q - q ^ 2) / M) + 1 * ((qhat - q ^ 2) / M) = _
  ring

/-- The second eigenvector `(1, -4, 3)` projects the source vector to `(1 - 4q + 3q̂) / M`. -/
theorem sk_at_source_dot_eigenvector_two (q qhat M : ℝ) :
    atEigenvectorTwo ℝ ⬝ᵥ skAtSource q qhat M =
      (1 - 4 * q + 3 * qhat) / M := by
  change ∑ i : Fin 3, atEigenvectorTwo ℝ i * skAtSource q qhat M i = _
  rw [Fin.sum_univ_three]
  change 1 * ((1 - q ^ 2) / M) + (-4) * ((q - q ^ 2) / M) + 3 * ((qhat - q ^ 2) / M) = _
  ring

/-- **The Three Cavity Covariance Equations (Talagrand Eqs. 1.231–1.233).**
The component equations for `(U, V, W) = (v 0, v 1, v 2)`:
- `U = (1 - q²) / M + b(2) U - 4 b(1) V + 3 b(0) W + R 0`
- `V = (q - q²) / M + b(1) U + (b(2) - 2 b(1) - 3 b(0)) V + (6 b(0) - 3 b(1)) W + R 1`
- `W = (q̂ - q²) / M + b(0) U + (4 b(1) - 8 b(0)) V + (b(2) - 8 b(1) + 10 b(0)) W + R 2`
are equivalent to the matrix-vector equation `v = S + M *ᵥ v + R`. -/
theorem sk_at_covariance_equations_iff (b2 b1 b0 q qhat M : ℝ)
    (v R : Fin 3 → ℝ) :
    (v = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) ↔
      (v 0 = (1 - q ^ 2) / M + atRowZero b2 b1 b0 (v 0) (v 1) (v 2) + R 0 ∧
       v 1 = (q - q ^ 2) / M + atRowOne b2 b1 b0 (v 0) (v 1) (v 2) + R 1 ∧
       v 2 = (qhat - q ^ 2) / M + atRowTwo b2 b1 b0 (v 0) (v 1) (v 2) + R 2) := by
  constructor
  · intro h
    have h0 : v 0 = (skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) 0 := congr_fun h 0
    have h1 : v 1 = (skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) 1 := congr_fun h 1
    have h2 : v 2 = (skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) 2 := congr_fun h 2
    dsimp [skAtSource] at h0 h1 h2
    rw [atMatrix_mulVec_zero] at h0
    rw [atMatrix_mulVec_one] at h1
    rw [atMatrix_mulVec_two] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · have hzero := atMatrix_mulVec_zero b2 b1 b0 v
      dsimp [skAtSource]
      linear_combination h0 - hzero
    · have hone := atMatrix_mulVec_one b2 b1 b0 v
      dsimp [skAtSource]
      linear_combination h1 - hone
    · have htwo := atMatrix_mulVec_two b2 b1 b0 v
      dsimp [skAtSource]
      linear_combination h2 - htwo

/-- **Eigenvector decoupling for the first mode `U - 2V + W`:**
Taking the inner product of `v = S + M *ᵥ v + R` with the transposed eigenvector `v₁ = (1, -2, 1)`
yields an uncoupled scalar equation with eigenvalue `λ₁ = b(2) - 2 b(1) + b(0)`. -/
theorem sk_at_system_dot_eigenvector_one (b2 b1 b0 q qhat M : ℝ)
    (v R : Fin 3 → ℝ)
    (hsys : v = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) :
    (atEigenvectorOne ℝ ⬝ᵥ v) =
      (1 - 2 * q + qhat) / M +
        (b2 - 2 * b1 + b0) * (atEigenvectorOne ℝ ⬝ᵥ v) +
        (atEigenvectorOne ℝ ⬝ᵥ R) := by
  have h := Matrix.dotProduct_system_of_transpose_eigenvector _ (atEigenvectorOne ℝ) v _ R _
    (atMatrix_transpose_mulVec_one b2 b1 b0) hsys
  rw [sk_at_source_dot_eigenvector_one] at h
  exact h

/-- **Eigenvector decoupling for the second mode `U - 4V + 3W`:**
Taking the inner product of `v = S + M *ᵥ v + R` with the transposed eigenvector `v₂ = (1, -4, 3)`
yields an uncoupled scalar equation with eigenvalue `λ₂ = b(2) - 4 b(1) + 3 b(0)`. -/
theorem sk_at_system_dot_eigenvector_two (b2 b1 b0 q qhat M : ℝ)
    (v R : Fin 3 → ℝ)
    (hsys : v = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R) :
    (atEigenvectorTwo ℝ ⬝ᵥ v) =
      (1 - 4 * q + 3 * qhat) / M +
        (b2 - 4 * b1 + 3 * b0) * (atEigenvectorTwo ℝ ⬝ᵥ v) +
        (atEigenvectorTwo ℝ ⬝ᵥ R) := by
  have h := Matrix.dotProduct_system_of_transpose_eigenvector _ (atEigenvectorTwo ℝ) v _ R _
    (atMatrix_transpose_mulVec_two b2 b1 b0) hsys
  rw [sk_at_source_dot_eigenvector_two] at h
  exact h

/-- **Closed-form evaluation of the first decoupled mode `U - 2V + W`:**
When `λ₁ = b(2) - 2 b(1) + b(0) ≠ 1`, the decoupled combination satisfies:
`(U - 2V + W) - (1 - 2q + q̂) / (M * (1 - λ₁)) = (v₁ ⬝ᵥ R) / (1 - λ₁)`. -/
theorem sk_at_system_solve_one (b2 b1 b0 q qhat M : ℝ)
    (v R : Fin 3 → ℝ)
    (hsys : v = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R)
    (hlam1 : b2 - 2 * b1 + b0 ≠ 1) :
    (atEigenvectorOne ℝ ⬝ᵥ v) -
      (1 - 2 * q + qhat) / (M * (1 - (b2 - 2 * b1 + b0))) =
        (atEigenvectorOne ℝ ⬝ᵥ R) / (1 - (b2 - 2 * b1 + b0)) := by
  have hmode := sk_at_system_dot_eigenvector_one b2 b1 b0 q qhat M v R hsys
  have hsub : 1 - (b2 - 2 * b1 + b0) ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
  set Y := atEigenvectorOne ℝ ⬝ᵥ v
  set S₁ := (1 - 2 * q + qhat) / M
  set R₁ := atEigenvectorOne ℝ ⬝ᵥ R
  set lam1 := b2 - 2 * b1 + b0
  have heq : (1 - lam1) * Y = S₁ + R₁ := by linarith [hmode]
  have hY : Y = (S₁ + R₁) / (1 - lam1) := by
    rw [← heq, mul_div_cancel_left₀ Y hsub]
  rw [hY, add_div]
  dsimp [S₁]
  rw [div_div]
  ring

/-- **Closed-form evaluation of the second decoupled mode `U - 4V + 3W`:**
When `λ₂ = b(2) - 4 b(1) + 3 b(0) ≠ 1`, the decoupled combination satisfies:
`(U - 4V + 3W) - (1 - 4q + 3q̂) / (M * (1 - λ₂)) = (v₂ ⬝ᵥ R) / (1 - λ₂)`. -/
theorem sk_at_system_solve_two (b2 b1 b0 q qhat M : ℝ)
    (v R : Fin 3 → ℝ)
    (hsys : v = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ v + R)
    (hlam2 : b2 - 4 * b1 + 3 * b0 ≠ 1) :
    (atEigenvectorTwo ℝ ⬝ᵥ v) -
      (1 - 4 * q + 3 * qhat) / (M * (1 - (b2 - 4 * b1 + 3 * b0))) =
        (atEigenvectorTwo ℝ ⬝ᵥ R) / (1 - (b2 - 4 * b1 + 3 * b0)) := by
  have hmode := sk_at_system_dot_eigenvector_two b2 b1 b0 q qhat M v R hsys
  have hsub : 1 - (b2 - 4 * b1 + 3 * b0) ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam2)
  set Y := atEigenvectorTwo ℝ ⬝ᵥ v
  set S₂ := (1 - 4 * q + 3 * qhat) / M
  set R₂ := atEigenvectorTwo ℝ ⬝ᵥ R
  set lam2 := b2 - 4 * b1 + 3 * b0
  have heq : (1 - lam2) * Y = S₂ + R₂ := by linarith [hmode]
  have hY : Y = (S₂ + R₂) / (1 - lam2) := by
    rw [← heq, mul_div_cancel_left₀ Y hsub]
  rw [hY, add_div]
  dsimp [S₂]
  rw [div_div]
  ring

/-- The first eigenvalue `b(2) - 2 b(1) + b(0)` in the solution matches `β² (1 - 2q + q̂)`. -/
theorem sk_at_system_solve_one_beta (β q qhat M : ℝ)
    (v R : Fin 3 → ℝ)
    (hsys : v = skAtSource q qhat M +
      atMatrix (skCavityBCoef β q qhat 2) (skCavityBCoef β q qhat 1)
        (skCavityBCoef β q qhat 0) *ᵥ v + R)
    (hlam1 : β ^ 2 * (1 - 2 * q + qhat) ≠ 1) :
    4 * (atEigenvectorOne ℝ ⬝ᵥ v) -
      4 * (1 - 2 * q + qhat) / (M * (1 - β ^ 2 * (1 - 2 * q + qhat))) =
        4 * (atEigenvectorOne ℝ ⬝ᵥ R) / (1 - β ^ 2 * (1 - 2 * q + qhat)) := by
  have hlam1' : skCavityBCoef β q qhat 2 - 2 * skCavityBCoef β q qhat 1 +
      skCavityBCoef β q qhat 0 ≠ 1 := by
    rw [sk_at_eigenvalue_one_eq]
    exact hlam1
  have hsol := sk_at_system_solve_one (skCavityBCoef β q qhat 2)
    (skCavityBCoef β q qhat 1) (skCavityBCoef β q qhat 0) q qhat M v R hsys hlam1'
  rw [sk_at_eigenvalue_one_eq] at hsol
  linear_combination 4 * hsol

end SpinGlasses
