/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.GibbsOverlapCovariances

/-!
# One row of the cavity covariance system (Talagrand, Eqs. (1.231)-(1.233))

Site symmetry and the exact split `R_{ab} = R⁻_{ab} + ε_aε_b/M` for products of overlaps of
the `(N+1)`-spin system, and the cavity equation for the average of `F · (ε_x ε_y - q)`, where `F`
depends on the old spins. The Hölder exponents are arbitrary conjugate pairs: the pair `(2, 2)`
gives the second moments of Section 1.8, and the pairs `(3, 3/2)`, `(3/2, 3)` give the cubic
remainder of Section 1.9.

## Main results

* `SpinGlasses.sk_pair_taylor`, `SpinGlasses.sk_old_spin_compare`: the second-order cavity
  expansion, and the comparison of the averages at the two ends of the cavity interpolation.
* `SpinGlasses.abs_sk_weighted_row_sub_le`: one row of the system, for a weight `φ(R_{ab} - q)`.
* `SpinGlasses.abs_sk_weighted_system_sub_le`: the three rows for the weight `φ`.
* `SpinGlasses.sk_cov_system`: the system for the second moments of the overlap.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix
open Matrix (atMatrix atRowZero atRowOne atRowTwo)

namespace SpinGlasses

section SiteSymmetry

variable (N n : ℕ) (β h q : ℝ)
  (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
  (hν : skReplicaAverage% N β h ν n)

include hν in
/-- **Symmetry between sites (Talagrand, Eq. (1.309)), for an arbitrary one-site observable.**
If `H` is invariant under relabelling the sites, the site average of a one-site observable `ξ`
of the spins of the `n` replicas, multiplied by `H`, has the same average as the last site. -/
theorem sk_replica_avg_site_mean (ξ : (Fin n → ℤˣ) → ℝ) (H : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (hH : ∀ (pm : Equiv.Perm (Fin (N + 1))) σ, H (fun r i => σ r (pm i)) = H σ) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s)) * H σ) =
      ν (fun σ => ξ (fun r => σ r (Fin.last N)) * H σ) := by
  obtain ⟨-, hsmul, -, -⟩ := sk_replica_avg_calculus N n β h ν hν
  have hs : ∀ s : Fin (N + 1), ν (fun σ => ξ (fun r => σ r s) * H σ) =
      ν (fun σ => ξ (fun r => σ r (Fin.last N)) * H σ) := fun s => by
    have key := sk_replica_site_perm (R := Fin n) N β h (Equiv.swap s (Fin.last N))
      (fun σ : Fin n → Fin (N + 1) → ℤˣ => ξ (fun r => σ r (Fin.last N)) * H σ)
    simp only [hH, Equiv.swap_apply_right] at key
    rw [hν, hν]
    exact key
  have hsum := sk_replica_avg_finset_sum N n β h ν hν (Finset.univ : Finset (Fin (N + 1)))
    (fun _ => (1 : ℝ)) (fun s σ => ξ (fun r => σ r s) * H σ)
  simp only [one_mul] at hsum
  have h1 : (fun σ : Fin n → Fin (N + 1) → ℤˣ =>
      ((N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s)) * H σ) =
      fun σ => (N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s) * H σ := by
    funext σ
    rw [mul_assoc, Finset.sum_mul]
  rw [h1, sk_replica_avg_smul N n β h ν hν, hsum]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

include hν in
/-- **Site symmetry for a product of an overlap with a site-symmetric observable** (Eq. (1.240)
in its general form): if `Ψ` is invariant under permutations of the sites, then
`ν((R_{xy} - q) Ψ) = ν((ε_xε_y - q) Ψ)` where `ε` is the last spin. -/
theorem sk_overlap_mul_eq_last_site_of_perm (x y : Fin n)
    (Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (hΨ : ∀ (pm : Equiv.Perm (Fin (N + 1))) σ, Ψ (fun r i => σ r (pm i)) = Ψ σ) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ y i : ℝ)) - q) * Ψ σ) =
      ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) * Ψ σ) := by
  have key := sk_replica_avg_site_mean N n β h ν hν
    (fun c : Fin n → ℤˣ => ((c x : ℤˣ) : ℝ) * ((c y : ℤˣ) : ℝ) - q) Ψ hΨ
  have hpt : ∀ σ : Fin n → Fin (N + 1) → ℤˣ,
      (N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), (((σ x s : ℤˣ) : ℝ) * ((σ y s : ℤˣ) : ℝ) - q) =
        (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ y i : ℝ)) - q := fun σ => by
    have hM : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, dotProduct]
    push_cast
    field_simp
  simpa only [hpt] using key

end SiteSymmetry

/-- **The Taylor step for a pair covariance** (Eq. (1.216) with Lemma 1.8.2). Let `x ≠ y`, let `F`
be an observable of the old spins, let `f = F (ε_xε_y - q)`, and let `p, r` be conjugate exponents.
Then `ν(f)` differs from `∑_j w_j b(c_j) 𝔼⟨F (R⁻_j - q)⟩_{old}` by at most
`4 n² (n+2)² β⁴ exp (4 (n+4)² β²) ν(|f|^p)^{1/p} ν(|R_{1,2} - q|^{2r})^{1/r}`. -/
theorem sk_pair_taylor (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {x y : Fin n} (hxy : x ≠ y) (F : (Fin n → Fin N → ℤˣ) → ℝ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p r : ℝ} (hpr : p.HolderConjugate r) :
    |ν (fun σ => F (fun r i => σ r i.castSucc) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) -
      ∑ j : SKCavityReplicaPair n,
        skCavityReplicaPairWeight n j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
            ∫ g', ∫ ρ : Option (Option (Fin n)) → Fin N → ℤˣ,
              F (fun r => ρ (some (some r))) *
                ((N + 1 : ℝ)⁻¹ *
                  ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
                    fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
              ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
                (fun r : Fin N → ℤˣ =>
                  (Real.sqrt (N + 1))⁻¹ * β *
                    (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
                  h * ∑ i : Fin N, (r i : ℝ)))
              ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))| ≤
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
      (ν (fun σ => |F (fun r i => σ r i.castSucc) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)| ^ p) ^ (1 / p) *
        ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * r)) ^ (1 / r)) := by
  have hfixz : ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) = q := by
    rw [integral_tanh_pow_mul_z_sqrt_eq, hfix]
  have T := sk_cavity_nu_sub_nu_zero_sub_deriv_le N n β q h (fixedPoint_mem_Icc hfix)
    (fun σ => F (fun r i => σ r i.castSucc) *
      (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) hpr
  have L := sk_cavity_deriv_zero_pair N n β q h hfix qhat hqhat hxy F
  have Z := sk_cavity_decoupled_pair_zero N β q h hfixz hxy F
  simp only [] at T L Z
  rw [Z, L, ← hν, ← hν] at T
  rw [hν₂]
  simpa using T

/-- **From the `(N+1)`-spin average to the old-spin average** (Eq. (1.215)). Let `G` be an
observable of the first `N` spins of `m` replicas, and let `p, r` be conjugate exponents. Then
`|ν(G) - 𝔼⟨G⟩_{old}| ≤ 2 m² β² exp (4 (m+2)² β²) ν(|G|^p)^{1/p} ν(|R_{1,2} - q|^r)^{1/r}`. -/
theorem sk_old_spin_compare (N m : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (G : (Fin m → Fin N → ℤˣ) → ℝ)
    (ν : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν m)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p r : ℝ} (hpr : p.HolderConjugate r) :
    |ν (fun σ => G (fun r i => σ r i.castSucc)) -
      ∫ g', ∫ ρ : Fin m → Fin N → ℤˣ, G ρ
        ∂(Measure.pi fun _ : Fin m => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)| ≤
    2 * (m : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((m : ℝ) + 2) ^ 2 * β ^ 2) *
      (ν (fun σ => |G (fun r i => σ r i.castSucc)| ^ p) ^ (1 / p) *
        ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ r) ^ (1 / r)) := by
  have T := sk_cavity_nu_sub_nu_zero_le N m β q h hq (fun σ => G (fun r i => σ r i.castSucc)) hpr
  have h0 := sk_cavity_decoupled_endpoint_replicas N β q h (∅ : Finset (Fin m)) G
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, integral_const,
    probReal_univ, one_smul, one_mul] at h0
  simp only [] at T
  rw [h0, ← hν, ← hν] at T
  rwa [hν₂]

/-- **The last-spin term of a row:** for `x ≠ y`, `a ≠ b`,
`|ν((ε_xε_y - q) ε_aε_b) - b(c)| ≤ 4 n² β² exp (4 (n+2)² β²) ν(|R_{1,2} - q|)`, where `c` is the
number of coincidences of `{x, y}` and `{a, b}` and `b(c) = 𝔼 tanh^{4-2c} - q²` (the unscaled
coefficient of Lemma 1.8.2). -/
theorem sk_row_last_site (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n) (Dabs : ℝ)
    (hDabs : Dabs = ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
        (Real.sqrt (N + 1))⁻¹ * β *
          (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
        h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) :
    |ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
        (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))) -
      skCavityBUnscaled q qhat (skCavityCoincidences x y a b)| ≤
    4 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) * Dabs := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hbd : ∀ σ : Fin n → Fin (N + 1) → ℤˣ,
      |(((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
        (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))| ≤ 2 := fun σ => by
    have hx := Int.abs_units_cast_le_one (R := ℝ) (σ x (Fin.last N))
    have hy := Int.abs_units_cast_le_one (R := ℝ) (σ y (Fin.last N))
    have ha := Int.abs_units_cast_le_one (R := ℝ) (σ a (Fin.last N))
    have hb := Int.abs_units_cast_le_one (R := ℝ) (σ b (Fin.last N))
    have hq0 := hq.1
    have hq1 := hq.2
    rw [abs_mul]
    have h1 : |((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q| ≤ 2 := by
      have : |((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg ((σ x (Fin.last N) : ℤˣ) : ℝ)]
      calc _ ≤ |((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ)| + |q| :=
            abs_sub _ _
        _ ≤ 2 := by rw [abs_of_nonneg hq0]; linarith
    have h2 : |((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ((σ a (Fin.last N) : ℤˣ) : ℝ)]
    nlinarith [abs_nonneg (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))]
  have T := sk_cavity_nu_sub_nu_zero_le_of_abs_le N n β q h hq
    (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
        (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))) (M := 2) hbd
  have P := sk_cavity_decoupled_endpoint_pair_cov N β q h hfix qhat hqhat hxy hab
    (fun _ => (1 : ℝ))
  simp only [] at T P
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at P
  rw [P] at T
  rw [← hν, ← hDabs] at T
  refine T.trans (le_of_eq ?_)
  ring

/-- `|M⁻¹ (u v)| ≤ M⁻¹` for two signs (in fact an equality). -/
theorem abs_inv_mul_sign_le (M : ℝ) (hM : 0 < M) (u v : ℤˣ) :
    |M⁻¹ * (((u : ℤ) : ℝ) * ((v : ℤ) : ℝ))| ≤ M⁻¹ := by
  simp only [abs_mul, abs_unit_intCast, mul_one, abs_of_pos (inv_pos.2 hM), le_refl]

/-- The overlap without the last spin differs from the overlap by at most `1 / (N + 1)`. -/
theorem abs_cavity_overlap_sub_overlap_le (N : ℕ) (σ τ : Fin (N + 1) → ℤˣ) :
    |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (τ i.castSucc : ℝ)) -
      (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (τ i : ℝ))| ≤ (N + 1 : ℝ)⁻¹ := by
  rw [sk_overlap_succ_eq_cavity, sub_add_cancel_left, abs_neg, mul_assoc]
  exact abs_inv_mul_sign_le _ (by positivity) _ _

section Moments

variable (N : ℕ) (β h q : ℝ)

/-- Perturbing both factors of a product by at most `c` costs `c |X| + c |Y| + c²`. -/
theorem abs_mul_sub_sub_le (X Y d₁ d₂ c : ℝ) (h₁ : |d₁| ≤ c) (h₂ : |d₂| ≤ c) :
    |(X - d₁) * (Y - d₂) - X * Y| ≤ c * |X| + c * |Y| + c * c := by
  have e : (X - d₁) * (Y - d₂) - X * Y = -(d₁ * Y) - d₂ * X + d₁ * d₂ := by ring
  have hc : 0 ≤ c := (abs_nonneg _).trans h₁
  rw [e]
  calc |-(d₁ * Y) - d₂ * X + d₁ * d₂| ≤ |-(d₁ * Y) - d₂ * X| + |d₁ * d₂| := abs_add_le _ _
    _ ≤ (|d₁ * Y| + |d₂ * X|) + |d₁ * d₂| := by
        gcongr
        exact (abs_sub _ _).trans (by rw [abs_neg])
    _ ≤ c * |Y| + c * |X| + c * c := by
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ = _ := by ring

/-- **From `R⁻` to `R` in a product of two overlaps** (Eq. (1.219)-(1.223)): since
`R_{pq} = R⁻_{pq} + ε_pε_q/M`, replacing `R⁻` by `R` in `ν((R_{pq} - q)(R_{rs} - q))` costs at most
`2 ν(|R_{1,2} - q|)/M + 1/M²`. -/
theorem sk_row_conv (m : ℕ)
    (ν : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν m)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p₁ p₂ r₁ r₂ : Fin m} (hp : p₁ ≠ p₂) (hr : r₁ ≠ r₂) :
    |ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q)) -
      ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ p₁ i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ p₂ i : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ r₁ i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ r₂ i : ℝ)) - q))| ≤
    2 * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) / (N + 1) + 1 / (N + 1) ^ 2 := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N m β h ν hν
  have hM0 : (0 : ℝ) < N + 1 := by positivity
  set c : ℝ := (N + 1 : ℝ)⁻¹ with hc
  let X : (Fin m → Fin (N + 1) → ℤˣ) → ℝ := fun σ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ p₁ i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ p₂ i : ℝ)) - q
  let Y : (Fin m → Fin (N + 1) → ℤˣ) → ℝ := fun σ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ r₁ i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ r₂ i : ℝ)) - q
  have hpt : ∀ σ : Fin m → Fin (N + 1) → ℤˣ,
      |((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q) +
        (-1 : ℝ) * (X σ * Y σ)| ≤ c * |X σ| + c * |Y σ| + c * c := fun σ => by
    have e1 : ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) =
        X σ - (N + 1 : ℝ)⁻¹ *
          (((σ p₁ (Fin.last N) : ℤˣ) : ℝ) * ((σ p₂ (Fin.last N) : ℤˣ) : ℝ)) := by
      simp only [X]; rw [sk_overlap_succ_eq_cavity]; ring
    have e2 : ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q) =
        Y σ - (N + 1 : ℝ)⁻¹ *
          (((σ r₁ (Fin.last N) : ℤˣ) : ℝ) * ((σ r₂ (Fin.last N) : ℤˣ) : ℝ)) := by
      simp only [Y]; rw [sk_overlap_succ_eq_cavity]; ring
    rw [e1, e2, neg_one_mul, ← sub_eq_add_neg]
    exact abs_mul_sub_sub_le _ _ _ _ c (abs_inv_mul_sign_le _ hM0 _ _)
      (abs_inv_mul_sign_le _ hM0 _ _)
  let A : (Fin m → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q)
  have hdiff : ν A - ν (fun σ => X σ * Y σ) = ν (fun σ => A σ + (-1 : ℝ) * (X σ * Y σ)) := by
    rw [hadd, hsmul]; ring
  have hX : ν (fun σ => |X σ|) = ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) :=
    sk_nu_pair_marginal N β h m ν hν ν₂ hν₂ hp
      (fun a b => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (b i : ℝ)) - q|)
  have hY : ν (fun σ => |Y σ|) = ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ *
      ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) :=
    sk_nu_pair_marginal N β h m ν hν ν₂ hν₂ hr
      (fun a b => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (b i : ℝ)) - q|)
  have hlin : ν (fun σ => c * |X σ| + c * |Y σ| + c * c) =
      c * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) +
      c * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) + c * c := by
    rw [hadd (fun σ => c * |X σ| + c * |Y σ|) (fun _ => c * c), hadd (fun σ => c * |X σ|)
      (fun σ => c * |Y σ|), hsmul, hsmul, hconst, hX, hY]
  have hle : |ν (fun σ => A σ + (-1 : ℝ) * (X σ * Y σ))| ≤
      c * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) +
      c * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) + c * c := by
    rw [← hlin]
    exact (sk_nu_abs_le N β h m ν hν _).trans (hmono _ _ hpt)
  calc |ν A - ν (fun σ => X σ * Y σ)| = |ν (fun σ => A σ + (-1 : ℝ) * (X σ * Y σ))| := by
        rw [hdiff]
    _ ≤ _ := hle
    _ = _ := by
        rw [hc]
        field_simp
        ring

end Moments

section Row

/-- **One row of the cavity system for a weighted overlap.** Let `x ≠ y` and `a, b` be replicas
among `n`, let `e` be a numbering of the `n + 2` replicas of the cavity formula, and let
`φ : ℝ → ℝ`. Write `R⁻` for the overlaps without the last spin `ε`. Suppose that
* `S` approximates the effect of the last spin on the weight `φ(R_{ab})`, with error `ES`;
* the replacement of `R⁻` by `R` in `ν(φ(R⁻_{ab}) (R⁻_j - q))` costs at most `EC`;
* `Vf` and `Gb` bound the moments of order `p` and `p'` in the two Hölder inequalities.

Then `ν(φ(R_{ab}) (R_{xy} - q))` is `S + ∑_j w_j b(c_j) ν(φ(R_{ab}) (R_j - q))` up to an explicit
error. The case `φ(t) = t - q` is a row of the covariance system of the overlaps
(Eqs. (1.231)-(1.233)); the powers `φ(t) = (t - q)^k` give the higher moments. -/
theorem abs_sk_weighted_row_sub_le (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ → ℝ)
    {x y a b : Fin n} (hxy : x ≠ y) (e : Option (Option (Fin n)) ≃ Fin (n + 2))
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n)
    (νm : ((Fin (n + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hνm : skReplicaAverage% N β h νm (n + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p r p' r' : ℝ} (hpr : p.HolderConjugate r) (hpr' : p'.HolderConjugate r')
    {S ES EC Vf Gb : ℝ}
    (hS : |ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
          φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ b i : ℝ)))) -
        ν (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ b i.castSucc : ℝ))) *
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) - S| ≤ ES)
    (hV : ν (fun σ => |φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (σ b i.castSucc : ℝ))) *
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)| ^ p) ≤ Vf)
    (hG : ∀ j : SKCavityReplicaPair n, νm (fun σ =>
      |φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some b))) i.castSucc : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q)| ^ p') ≤ Gb)
    (hC : ∀ j : SKCavityReplicaPair n,
      |νm (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some b))) i.castSucc : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q)) -
        νm (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e (some (some a))) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e (some (some b))) i : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q))| ≤ EC) :
    |ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ y i : ℝ)) - q) *
        φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)))) - S -
      ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
          νm (fun τ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
                (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (some (some b))) i : ℝ))) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤
    ES + 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
        (Vf ^ (1 / p) * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * r)) ^ (1 / r)) +
      (∑ j : SKCavityReplicaPair n, |skCavityReplicaPairWeight n j|) * (β ^ 2 *
        (2 * ((n : ℝ) + 2) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
          (Gb ^ (1 / p') * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ r') ^ (1 / r')) + EC)) := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hdev (s : ℝ) : 0 ≤ ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ s) :=
    sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => by positivity
  have hp := hpr.pos
  have hp' := hpr'.pos
  let F : (Fin n → Fin N → ℤˣ) → ℝ := fun ρ => φ ((N + 1 : ℝ)⁻¹ *
    ((fun i : Fin N => (ρ a i : ℝ)) ⬝ᵥ fun i : Fin N => (ρ b i : ℝ)))
  -- symmetry between the sites
  have h1 := sk_overlap_mul_eq_last_site_of_perm N n β h q ν hν x y
    (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ b i : ℝ)))) fun pm σ => by
    simp only [dotProduct]
    rw [Equiv.sum_comp pm fun i => ((σ a i : ℤˣ) : ℝ) * ((σ b i : ℤˣ) : ℝ)]
  -- the Taylor step
  have h2 := (sk_pair_taylor N n β q h hfix qhat hqhat hxy F ν hν ν₂ hν₂ hpr).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (sk_avg_nonneg N β h n ν hν _ fun σ => by positivity) hV (by positivity))
      (Real.rpow_nonneg (hdev _) _)) (by positivity))
  -- from the old spins back to all spins
  have h3 (j : SKCavityReplicaPair n) :
      |(∫ g', ∫ ρ : Option (Option (Fin n)) → Fin N → ℤˣ, F (fun r => ρ (some (some r))) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
              fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q)
          ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted
            (fun r : Fin N → ℤˣ => (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
              h * ∑ i : Fin N, (r i : ℝ)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
        νm (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e (some (some a))) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e (some (some b))) i : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q))| ≤
      2 * ((n : ℝ) + 2) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
        (Gb ^ (1 / p') * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ r') ^ (1 / r')) + EC := by
    have h4 := sk_old_spin_compare N (n + 2) β q h hq
      (fun ρ' => F (fun r => ρ' (e (some (some r)))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ' (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
          fun i : Fin N => (ρ' (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)) νm hνm ν₂ hν₂ hpr'
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (sk_avg_nonneg N β h (n + 2) νm hνm _ fun σ => by positivity) (hG j)
        (by positivity)) (Real.rpow_nonneg (hdev _) _)) (by positivity))
    have h6 (g' : FinPairs N → ℝ) := integral_pi_comp_equiv (μ := Measure.count.tilted
        (fun r : Fin N → ℤˣ => (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
          h * ∑ i : Fin N, (r i : ℝ))) e (fun ρ : Option (Option (Fin n)) → Fin N → ℤˣ =>
        F (fun r => ρ (some (some r))) *
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (ρ (skCavityReplicaPairMap j).1 i : ℝ)) ⬝ᵥ
            fun i : Fin N => (ρ (skCavityReplicaPairMap j).2 i : ℝ)) - q))
    simp only [h6]
    rw [abs_sub_comm] at h5
    refine (abs_sub_le _ _ _).trans (add_le_add (h5.trans_eq ?_) (hC j))
    push_cast
    ring_nf
  have h7 (A A' : SKCavityReplicaPair n → ℝ) {E : ℝ} (hA : ∀ j, |A j - A' j| ≤ E) :
      |∑ j, skCavityReplicaPairWeight n j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) * A j) -
        ∑ j, skCavityReplicaPairWeight n j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) * A' j)| ≤
      (∑ j, |skCavityReplicaPairWeight n j|) * (β ^ 2 * E) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Weights.abs_weighted_sum_le _ _ fun j => abs_mul_le_mul_of_abs_le ?_ (hA j)
    rw [skCavityBCoef_def, abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact mul_le_of_le_one_right (sq_nonneg β) (abs_skCavityBUnscaled_le hq hqhat01 _)
  have h8 := h7 _ _ h3
  dsimp only [F] at h2 h8
  rw [h1]
  rw [abs_le] at hS h2 h8 ⊢
  constructor <;> linarith only [hS.1, hS.2, h2.1, h2.2, h8.1, h8.2]

/-- **One row of the cavity covariance system.** Let `x ≠ y` and `a ≠ b` be replicas among `n`, let
`e` be a numbering of the `n + 2` replicas of the cavity formula, and let `M = N + 1`. Then
`ν((R_{xy} - q)(R_{ab} - q))` differs from
`M⁻¹ b(c) + ∑_j w_j β² b(c_j) ν_{n+2}((R_{ab} - q)(R_{j} - q))` by at most the sum of
the Taylor error (Eq. (1.216)), the `ν₀ → ν` error (Eq. (1.215)) for the `∑_j`, the cost of
`R⁻ → R`, and the last-site error (Eq. (1.215) again). The first two errors come from Hölder's
inequality with arbitrary conjugate exponents `(p, r)` and `(p', r')`: all exponents are `2` in
Section 1.8, and they are `(3, 3/2)` and `(3/2, 3)` in Section 1.9. -/
theorem sk_row_equation (N n : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) (e : Option (Option (Fin n)) ≃ Fin (n + 2))
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν : skReplicaAverage% N β h ν n)
    (νm : ((Fin (n + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hνm : skReplicaAverage% N β h νm (n + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p r p' r' : ℝ} (hpr : p.HolderConjugate r) (hpr' : p'.HolderConjugate r') {Vf Gb Dabs : ℝ}
    (hVf : ν (fun σ => |((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ b i.castSucc : ℝ)) - q) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)| ^ p) ≤ Vf)
    (hGb : ∀ j : SKCavityReplicaPair n, νm (fun σ =>
      |((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some b))) i.castSucc : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q)| ^ p') ≤ Gb)
    (hDabs : ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) = Dabs) :
    |ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ y i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)) - q)) -
      (N + 1 : ℝ)⁻¹ * skCavityBUnscaled q qhat (skCavityCoincidences x y a b) -
      ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences x y j) *
          νm (fun τ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (some (some b))) i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤
    (N + 1 : ℝ)⁻¹ * (4 * (n : ℝ) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 2) ^ 2 * β ^ 2) * Dabs) +
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 * β ^ 4 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
        (Vf ^ (1 / p) * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ (2 * r)) ^ (1 / r)) +
      (∑ j : SKCavityReplicaPair n, |skCavityReplicaPairWeight n j|) * (β ^ 2 *
        (2 * ((n : ℝ) + 2) ^ 2 * β ^ 2 * Real.exp (4 * ((n : ℝ) + 4) ^ 2 * β ^ 2) *
          (Gb ^ (1 / p') * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ r') ^ (1 / r')) +
          (2 * Dabs / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) ^ 2))) := by
  refine abs_sk_weighted_row_sub_le N n β q h hfix qhat hqhat hqhat01 (fun t => t - q) hxy e ν hν νm
    hνm ν₂ hν₂ hpr hpr' ?_ hVf hGb fun j => ?_
  · -- the effect of the last spin
    obtain ⟨hadd, hsmul, -, -⟩ := sk_replica_avg_calculus N n β h ν hν
    have h1 := sk_row_last_site N n β q h hfix qhat hqhat hxy hab ν hν Dabs (by rw [← hDabs, hν₂])
    have h2 : ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)) - q)) =
        ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ b i.castSucc : ℝ)) - q) *
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) +
        (N + 1 : ℝ)⁻¹ * ν (fun σ =>
          (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
            (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))) := by
      rw [← hsmul, ← hadd]
      congr 1
      funext σ
      rw [sk_overlap_succ_eq_cavity]
      ring
    rw [h2, add_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    gcongr
  · rw [← hDabs]
    exact sk_row_conv N β h q (n + 2) νm hνm ν₂ hν₂ (e.injective.ne (by simpa using hab))
      (e.injective.ne (skCavityReplicaPair_ne j))

end Row

/-- **Classes of products of functions of two overlaps, indexed through an injection.** For an
injective numbering `e` of the replicas, pairs `p₁ ≠ p₂` and `r₁ ≠ r₂`, and functions `φ, ψ`, the
average `ν_m(φ(R_{e p₁, e p₂}) ψ(R_{e r₁, e r₂}))` is `ν₂(φ(R₀₁) ψ(R₀₁))` if the pairs coincide,
`ν₃(φ(R₀₁) ψ(R₀₂))` if they share exactly one replica, and `ν₄(φ(R₀₁) ψ(R₂₃))` if they are
disjoint. -/
theorem sk_nu_overlap_class (N : ℕ) (β h : ℝ) (φ ψ : ℝ → ℝ) {m : ℕ} {R : Type*} [DecidableEq R]
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₃ : skReplicaAverage% N β h ν₃ 3)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (νm : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hνm : skReplicaAverage% N β h νm m)
    (e : R → Fin m) (he : Function.Injective e) {p₁ p₂ r₁ r₂ : R} (hp : p₁ ≠ p₂) (hr : r₁ ≠ r₂) :
    νm (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e p₁) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e p₂) i : ℝ))) *
        ψ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ (e r₁) i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ (e r₂) i : ℝ)))) =
      if (p₁ = r₁ ∧ p₂ = r₂) ∨ (p₁ = r₂ ∧ p₂ = r₁) then
        ν₂ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
          ψ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ))))
      else if p₁ = r₁ ∨ p₁ = r₂ ∨ p₂ = r₁ ∨ p₂ = r₂ then
        ν₃ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
          ψ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 2 i : ℝ))))
      else
        ν₄ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
          ψ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 3 i : ℝ)))) := by
  let ov : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ := fun a b =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (a i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (b i : ℝ))
  have comm (a b : Fin (N + 1) → ℤˣ) : ov a b = ov b a := by simp only [ov, dotProduct_comm]
  have two (u v : R) (huv : u ≠ v) :
      νm (fun σ => φ (ov (σ (e u)) (σ (e v))) * ψ (ov (σ (e u)) (σ (e v)))) =
        ν₂ (fun σ => φ (ov (σ 0) (σ 1)) * ψ (ov (σ 0) (σ 1))) :=
    sk_nu_pair_marginal N β h m νm hνm ν₂ hν₂ (he.ne huv) fun a b => φ (ov a b) * ψ (ov a b)
  have one (s t t' : R) (h1 : s ≠ t) (h2 : s ≠ t') (h3 : t ≠ t') :
      νm (fun σ => φ (ov (σ (e s)) (σ (e t))) * ψ (ov (σ (e s)) (σ (e t')))) =
        ν₃ (fun σ => φ (ov (σ 0) (σ 1)) * ψ (ov (σ 0) (σ 2))) := by
    refine sk_nu_marginal_inj N β h ν₃ hν₃ νm hνm (ρ := ![e s, e t, e t']) ?_
      fun σ => φ (ov (σ 0) (σ 1)) * ψ (ov (σ 0) (σ 2))
    simp only [Matrix.vecCons, Fin.cons_injective_iff]
    simp [he.eq_iff, h1, h2, h3, Function.injective_of_subsingleton]
  have zero (u v u' v' : R) (h1 : u ≠ v) (h2 : u ≠ u') (h3 : u ≠ v') (h4 : v ≠ u') (h5 : v ≠ v')
      (h6 : u' ≠ v') :
      νm (fun σ => φ (ov (σ (e u)) (σ (e v))) * ψ (ov (σ (e u')) (σ (e v')))) =
        ν₄ (fun σ => φ (ov (σ 0) (σ 1)) * ψ (ov (σ 2) (σ 3))) := by
    refine sk_nu_marginal_inj N β h ν₄ hν₄ νm hνm (ρ := ![e u, e v, e u', e v']) ?_
      fun σ => φ (ov (σ 0) (σ 1)) * ψ (ov (σ 2) (σ 3))
    simp only [Matrix.vecCons, Fin.cons_injective_iff]
    simp [he.eq_iff, h1, h2, h3, h4, h5, h6,
      Function.injective_of_subsingleton]
  change νm (fun σ => φ (ov (σ (e p₁)) (σ (e p₂))) * ψ (ov (σ (e r₁)) (σ (e r₂)))) = _
  split_ifs with c1 c2
  · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact two p₁ p₂ hp
    · refine Eq.trans (congrArg νm (funext fun σ => ?_)) (two p₁ p₂ hp)
      rw [comm (σ (e p₂))]
  · rcases c2 with rfl | rfl | rfl | rfl
    · exact one p₁ p₂ r₂ hp hr fun h' => c1 (.inl ⟨rfl, h'⟩)
    · refine Eq.trans (congrArg νm (funext fun σ => ?_))
        (one p₁ p₂ r₁ hp hr.symm fun h' => c1 (.inr ⟨rfl, h'⟩))
      rw [comm (σ (e r₁))]
    · refine Eq.trans (congrArg νm (funext fun σ => ?_))
        (one p₂ p₁ r₂ hp.symm hr fun h' => c1 (.inr ⟨h', rfl⟩))
      rw [comm (σ (e p₁))]
    · refine Eq.trans (congrArg νm (funext fun σ => ?_))
        (one p₂ p₁ r₁ hp.symm hr.symm fun h' => c1 (.inl ⟨h', rfl⟩))
      rw [comm (σ (e p₁)), comm (σ (e r₁))]
  · simp only [not_or] at c2
    exact zero p₁ p₂ r₁ r₂ hp c2.1 c2.2.1 c2.2.2.1 c2.2.2.2 hr

section Bounds

/-- `(x y)² ≤ (x⁴ + y⁴)/2`. -/
theorem mul_sq_le_half_pow_four (x y : ℝ) : (x * y) ^ 2 ≤ (x ^ 4 + y ^ 4) / 2 := by
  nlinarith only [sq_nonneg (x ^ 2 - y ^ 2)]

variable (N : ℕ) (β h q : ℝ)

/-- **The `L²` size of `f = (R⁻_{ab} - q)(ε_xε_y - q)`:**
`ν(f²) ≤ 8 ν((R_{1,2} - q)²) + 8/M²`. -/
theorem sk_row_Vf_bound (n : ℕ)
    (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν n)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {x y a b : Fin n} (hab : a ≠ b) :
    ν (fun σ => (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ b i.castSucc : ℝ)) - q) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) ^ 2) ≤
      8 * ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) + 8 / (N + 1) ^ 2 := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N n β h ν hν
  have hmarg : ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)) - q) ^ 2) =
      ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) :=
    sk_nu_pair_marginal N β h n ν hν ν₂ hν₂ hab
      (fun u v => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (u i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (v i : ℝ)) - q) ^ 2)
  have hpt : ∀ σ : Fin n → Fin (N + 1) → ℤˣ,
      (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ b i.castSucc : ℝ)) - q) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)) ^ 2 ≤
      8 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)) - q) ^ 2 + 8 / (N + 1) ^ 2 := fun σ => by
    set X : ℝ := (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ b i : ℝ)) - q with hX
    set δ : ℝ := (N + 1 : ℝ)⁻¹ * (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))
      with hδ
    have e1 : (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ b i.castSucc : ℝ)) - q = X - δ := by
      rw [hX, hδ, sk_overlap_succ_eq_cavity]; ring
    have hδ1 : δ ^ 2 = 1 / (N + 1) ^ 2 := by
      simp only [hδ, mul_pow, Int.units_cast_sq, mul_one, inv_pow, one_div]
    have hs : (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) ^ 2 ≤ 4 := by
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) (Int.abs_units_cast_mul_sub_le_two _ _ hq) 2
    rw [e1, mul_pow]
    have := sub_pow_two_mul_le (k := 1) X δ
    norm_num at this
    have hp := mul_le_mul_of_nonneg_left hs (sq_nonneg (X - δ))
    have e8 : 8 / ((N : ℝ) + 1) ^ 2 = 8 * (1 / ((N : ℝ) + 1) ^ 2) := by ring
    linarith only [hp, this, hδ1, e8]
  have h1 := hmono _ _ hpt
  rw [hadd, hsmul, hconst, hmarg] at h1
  exact h1

/-- **The `L²` size of a product of two truncated overlaps:**
`ν(((R⁻_P - q)(R⁻_Q - q))²) ≤ 8 ν((R_{1,2} - q)⁴) + 8/M⁴`. -/
theorem sk_row_Gb_bound (m : ℕ)
    (ν : ((Fin m → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν m)
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    {p₁ p₂ r₁ r₂ : Fin m} (hp : p₁ ≠ p₂) (hr : r₁ ≠ r₂) :
    ν (fun σ => (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q)) ^ 2) ≤
      8 * ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 4) + 8 / (N + 1) ^ 4 := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N m β h ν hν
  have hmarg : ∀ {u v : Fin m}, u ≠ v →
      ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ u i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ v i : ℝ)) - q) ^ 4) =
      ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 4) := fun {u v} huv =>
    sk_nu_pair_marginal N β h m ν hν ν₂ hν₂ huv
      (fun u v => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (u i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (v i : ℝ)) - q) ^ 4)
  have hdelta : ∀ (σ : Fin m → Fin (N + 1) → ℤˣ) (u v : Fin m),
      ((N + 1 : ℝ)⁻¹ * (((σ u (Fin.last N) : ℤˣ) : ℝ) * ((σ v (Fin.last N) : ℤˣ) : ℝ))) ^ 4 =
        1 / (N + 1) ^ 4 := fun σ u v => by
    have h4 : ∀ w : ℤˣ, ((w : ℤ) : ℝ) ^ 4 = 1 := fun w => by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Int.units_cast_sq, one_pow]
    simp only [mul_pow, h4, mul_one, inv_pow, one_div]
  have hpt : ∀ σ : Fin m → Fin (N + 1) → ℤˣ,
      (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q)) ^ 2 ≤
      4 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ p₁ i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ p₂ i : ℝ)) - q) ^ 4 +
        4 * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ r₁ i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ r₂ i : ℝ)) - q) ^ 4 + 8 / (N + 1) ^ 4 := fun σ => by
    set X : ℝ := (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ p₁ i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ p₂ i : ℝ)) - q with hX
    set Y : ℝ := (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ r₁ i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ r₂ i : ℝ)) - q with hY
    set δ : ℝ := (N + 1 : ℝ)⁻¹ * (((σ p₁ (Fin.last N) : ℤˣ) : ℝ) * ((σ p₂ (Fin.last N) : ℤˣ) : ℝ))
      with hδ
    set δ' : ℝ := (N + 1 : ℝ)⁻¹ * (((σ r₁ (Fin.last N) : ℤˣ) : ℝ) * ((σ r₂ (Fin.last N) : ℤˣ) : ℝ))
      with hδ'
    have e1 : (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ p₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ p₂ i.castSucc : ℝ)) - q = X - δ := by
      rw [hX, hδ, sk_overlap_succ_eq_cavity]; ring
    have e2 : (N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ r₁ i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ r₂ i.castSucc : ℝ)) - q = Y - δ' := by
      rw [hY, hδ', sk_overlap_succ_eq_cavity]; ring
    rw [e1, e2]
    have h1 := mul_sq_le_half_pow_four (X - δ) (Y - δ')
    have h2 := sub_pow_two_mul_le (k := 2) X δ
    have h3 := sub_pow_two_mul_le (k := 2) Y δ'
    norm_num at h2 h3
    have h4 := hdelta σ p₁ p₂
    have h5 := hdelta σ r₁ r₂
    have e8 : 8 / ((N : ℝ) + 1) ^ 4 = 8 * (1 / ((N : ℝ) + 1) ^ 4) := by ring
    linarith only [h1, h2, h3, h4, h5, e8]
  have h1 := hmono _ _ hpt
  rw [hadd, hadd, hsmul, hsmul, hconst, hmarg hp, hmarg hr] at h1
  linarith only [h1]

end Bounds

section RowSums

/-- The three-family signed sum of a class-valued kernel, in the filter form. -/
theorem sk_row_sum_eq_filter_sum (n : ℕ) (b : ℕ → ℝ) (x y a c : Fin n) (U V W : ℝ) :
    ∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
      (b (skCavityReplicaPairCoincidences x y j) *
        (if (some (some a) = (skCavityReplicaPairMap j).1 ∧
              some (some c) = (skCavityReplicaPairMap j).2) ∨
            (some (some a) = (skCavityReplicaPairMap j).2 ∧
              some (some c) = (skCavityReplicaPairMap j).1) then U
          else if some (some a) = (skCavityReplicaPairMap j).1 ∨
              some (some a) = (skCavityReplicaPairMap j).2 ∨
              some (some c) = (skCavityReplicaPairMap j).1 ∨
              some (some c) = (skCavityReplicaPairMap j).2 then V else W)) =
    ∑ p : Fin n × Fin n with p.1 < p.2,
      (b (skCavityCoincidences (some (some x)) (some (some y)) (some (some p.1)) (some (some p.2)))
        *
        (if (some (some a) = some (some p.1) ∧ some (some c) = some (some p.2)) ∨
            (some (some a) = some (some p.2) ∧ some (some c) = some (some p.1)) then U
          else if some (some a) = some (some p.1) ∨ some (some a) = some (some p.2) ∨
              some (some c) = some (some p.1) ∨ some (some c) = some (some p.2) then V else W))
    - n * ∑ r : Fin n, (b (skCavityCoincidences (some (some x)) (some (some y)) (some (some r))
      (some none)) *
        (if (some (some a) = some (some r) ∧ some (some c) = some none) ∨
            (some (some a) = some none ∧ some (some c) = some (some r)) then U
          else if some (some a) = some (some r) ∨ some (some a) = some none ∨
              some (some c) = some (some r) ∨ some (some c) = some none then V else W))
    + n * (n + 1) / 2 * (b (skCavityCoincidences (some (some x)) (some (some y)) (some none) none) *
        (if (some (some a) = some none ∧ some (some c) = none) ∨
            (some (some a) = none ∧ some (some c) = some none) then U
          else if some (some a) = some none ∨ some (some a) = none ∨
              some (some c) = some none ∨ some (some c) = none then V else W)) := by
  have := sk_cavity_signed_pair_sum (n := n) (fun α β : Option (Option (Fin n)) =>
    b (skCavityCoincidences (some (some x)) (some (some y)) α β) *
      (if (some (some a) = α ∧ some (some c) = β) ∨ (some (some a) = β ∧ some (some c) = α) then U
        else if some (some a) = α ∨ some (some a) = β ∨ some (some c) = α ∨ some (some c) = β
          then V else W)) id
  rw [MeasureTheory.replicaPairCombination_fin] at this
  simp only [id] at this
  simp only [skCavityReplicaPairCoincidences_def]
  exact this.symm

/-- First row of the AT matrix: the signed three-family sum for the pair `(1,2)` against `(1,2)`. -/
theorem sk_row_sum_zero (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
      (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some (some p.1)) (some
        (some p.2))) *
        (if (some (some (0:Fin 4)) = some (some p.1) ∧ some (some (1:Fin 4)) = some (some p.2)) ∨
            (some (some (0:Fin 4)) = some (some p.2) ∧ some (some (1:Fin 4)) = some (some p.1))
              then U
          else if some (some (0:Fin 4)) = some (some p.1) ∨ some (some (0:Fin 4)) = some (some p.2)
            ∨
              some (some (1:Fin 4)) = some (some p.1) ∨ some (some (1:Fin 4)) = some (some p.2)
                then V else W))
    - (4:ℕ) * ∑ r : Fin 4, (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some
      (some r)) (some none)) *
        (if (some (some (0:Fin 4)) = some (some r) ∧ some (some (1:Fin 4)) = some none) ∨
            (some (some (0:Fin 4)) = some none ∧ some (some (1:Fin 4)) = some (some r)) then U
          else if some (some (0:Fin 4)) = some (some r) ∨ some (some (0:Fin 4)) = some none ∨
              some (some (1:Fin 4)) = some (some r) ∨ some (some (1:Fin 4)) = some none then V else
                W))
    + (4:ℕ) * ((4:ℕ) + 1) / 2 * (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1))
      (some none) none) *
        (if (some (some (0:Fin 4)) = some none ∧ some (some (1:Fin 4)) = none) ∨
            (some (some (0:Fin 4)) = none ∧ some (some (1:Fin 4)) = some none) then U
          else if some (some (0:Fin 4)) = some none ∨ some (some (0:Fin 4)) = none ∨
              some (some (1:Fin 4)) = some none ∨ some (some (1:Fin 4)) = none then V else W))
   = b 2 * U - 4 * b 1 * V + 3 * b 0 * W := by
  simp [Fin.sum_univ_four, Finset.sum_filter, Fintype.sum_prod_type, skCavityCoincidences]
  ring

/-- Second row of the AT matrix: pair `(1,2)` against `(1,3)`. -/
theorem sk_row_sum_one (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
      (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some (some p.1)) (some
        (some p.2))) *
        (if (some (some (0:Fin 4)) = some (some p.1) ∧ some (some (2:Fin 4)) = some (some p.2)) ∨
            (some (some (0:Fin 4)) = some (some p.2) ∧ some (some (2:Fin 4)) = some (some p.1))
              then U
          else if some (some (0:Fin 4)) = some (some p.1) ∨ some (some (0:Fin 4)) = some (some p.2)
            ∨
              some (some (2:Fin 4)) = some (some p.1) ∨ some (some (2:Fin 4)) = some (some p.2)
                then V else W))
    - (4:ℕ) * ∑ r : Fin 4, (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some
      (some r)) (some none)) *
        (if (some (some (0:Fin 4)) = some (some r) ∧ some (some (2:Fin 4)) = some none) ∨
            (some (some (0:Fin 4)) = some none ∧ some (some (2:Fin 4)) = some (some r)) then U
          else if some (some (0:Fin 4)) = some (some r) ∨ some (some (0:Fin 4)) = some none ∨
              some (some (2:Fin 4)) = some (some r) ∨ some (some (2:Fin 4)) = some none then V else
                W))
    + (4:ℕ) * ((4:ℕ) + 1) / 2 * (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1))
      (some none) none) *
        (if (some (some (0:Fin 4)) = some none ∧ some (some (2:Fin 4)) = none) ∨
            (some (some (0:Fin 4)) = none ∧ some (some (2:Fin 4)) = some none) then U
          else if some (some (0:Fin 4)) = some none ∨ some (some (0:Fin 4)) = none ∨
              some (some (2:Fin 4)) = some none ∨ some (some (2:Fin 4)) = none then V else W))
   = b 1 * U + (b 2 - 2 * b 1 - 3 * b 0) * V + (6 * b 0 - 3 * b 1) * W := by
  simp [Fin.sum_univ_four, Finset.sum_filter, Fintype.sum_prod_type, skCavityCoincidences]
  ring

/-- Third row of the AT matrix: pair `(1,2)` against `(3,4)`. -/
theorem sk_row_sum_two (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
      (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some (some p.1)) (some
        (some p.2))) *
        (if (some (some (2:Fin 4)) = some (some p.1) ∧ some (some (3:Fin 4)) = some (some p.2)) ∨
            (some (some (2:Fin 4)) = some (some p.2) ∧ some (some (3:Fin 4)) = some (some p.1))
              then U
          else if some (some (2:Fin 4)) = some (some p.1) ∨ some (some (2:Fin 4)) = some (some p.2)
            ∨
              some (some (3:Fin 4)) = some (some p.1) ∨ some (some (3:Fin 4)) = some (some p.2)
                then V else W))
    - (4:ℕ) * ∑ r : Fin 4, (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1)) (some
      (some r)) (some none)) *
        (if (some (some (2:Fin 4)) = some (some r) ∧ some (some (3:Fin 4)) = some none) ∨
            (some (some (2:Fin 4)) = some none ∧ some (some (3:Fin 4)) = some (some r)) then U
          else if some (some (2:Fin 4)) = some (some r) ∨ some (some (2:Fin 4)) = some none ∨
              some (some (3:Fin 4)) = some (some r) ∨ some (some (3:Fin 4)) = some none then V else
                W))
    + (4:ℕ) * ((4:ℕ) + 1) / 2 * (b (skCavityCoincidences (some (some (0:Fin 4))) (some (some 1))
      (some none) none) *
        (if (some (some (2:Fin 4)) = some none ∧ some (some (3:Fin 4)) = none) ∨
            (some (some (2:Fin 4)) = none ∧ some (some (3:Fin 4)) = some none) then U
          else if some (some (2:Fin 4)) = some none ∨ some (some (2:Fin 4)) = none ∨
              some (some (3:Fin 4)) = some none ∨ some (some (3:Fin 4)) = none then V else W))
   = b 0 * U + (4 * b 1 - 8 * b 0) * V + (b 2 - 8 * b 1 + 10 * b 0) * W := by
  simp [Fin.sum_univ_four, Finset.sum_filter, Fintype.sum_prod_type, skCavityCoincidences]
  ring

/-- The first row of the AT matrix as a sum over the replica families `j`. -/
theorem sk_row_sum_zero_j (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
      (b (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
        (if (some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).1 ∧ some (some (1 : Fin 4)) =
          (skCavityReplicaPairMap j).2) ∨ (some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).2 ∧
          some (some (1 : Fin 4)) = (skCavityReplicaPairMap j).1) then U
          else if some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).1 ∨ some (some (0 : Fin 4))
            = (skCavityReplicaPairMap j).2 ∨ some (some (1 : Fin 4)) = (skCavityReplicaPairMap j).1
            ∨ some (some (1 : Fin 4)) = (skCavityReplicaPairMap j).2 then V else W)) =
      b 2 * U - 4 * b 1 * V + 3 * b 0 * W := by
  rw [sk_row_sum_eq_filter_sum 4 b 0 1 0 1 U V W]
  exact sk_row_sum_zero b U V W

/-- The second row of the AT matrix as a sum over the replica families `j`. -/
theorem sk_row_sum_one_j (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
      (b (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
        (if (some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).1 ∧ some (some (2 : Fin 4)) =
          (skCavityReplicaPairMap j).2) ∨ (some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).2 ∧
          some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).1) then U
          else if some (some (0 : Fin 4)) = (skCavityReplicaPairMap j).1 ∨ some (some (0 : Fin 4))
            = (skCavityReplicaPairMap j).2 ∨ some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).1
            ∨ some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).2 then V else W)) =
      b 1 * U + (b 2 - 2 * b 1 - 3 * b 0) * V + (6 * b 0 - 3 * b 1) * W := by
  rw [sk_row_sum_eq_filter_sum 4 b 0 1 0 2 U V W]
  exact sk_row_sum_one b U V W

/-- The third row of the AT matrix as a sum over the replica families `j`. -/
theorem sk_row_sum_two_j (b : ℕ → ℝ) (U V W : ℝ) :
    ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
      (b (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
        (if (some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).1 ∧ some (some (3 : Fin 4)) =
          (skCavityReplicaPairMap j).2) ∨ (some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).2 ∧
          some (some (3 : Fin 4)) = (skCavityReplicaPairMap j).1) then U
          else if some (some (2 : Fin 4)) = (skCavityReplicaPairMap j).1 ∨ some (some (2 : Fin 4))
            = (skCavityReplicaPairMap j).2 ∨ some (some (3 : Fin 4)) = (skCavityReplicaPairMap j).1
            ∨ some (some (3 : Fin 4)) = (skCavityReplicaPairMap j).2 then V else W)) =
      b 0 * U + (4 * b 1 - 8 * b 0) * V + (b 2 - 8 * b 1 + 10 * b 0) * W := by
  rw [sk_row_sum_eq_filter_sum 4 b 0 1 2 3 U V W]
  exact sk_row_sum_two b U V W

end RowSums

/-- The vector equation `v = S + A v + R` holds for the remainder defined by the three scalar
equations. -/
theorem sk_at_vec_eq (U V W q qhat M b2 b1 b0 : ℝ) :
    ![U, V, W] = skAtSource q qhat M + atMatrix b2 b1 b0 *ᵥ ![U, V, W] +
      ![U - (1 - q ^ 2) / M - atRowZero b2 b1 b0 U V W,
        V - (q - q ^ 2) / M - atRowOne b2 b1 b0 U V W,
        W - (qhat - q ^ 2) / M - atRowTwo b2 b1 b0 U V W] := by
  rw [sk_at_covariance_equations_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact ⟨by ring, by ring, by ring⟩

section RowBound

/-- The weights of the replica pairs of the cavity formula for four replicas have total absolute
value `32`. -/
theorem sum_abs_skCavityReplicaPairWeight_four :
    ∑ j : SKCavityReplicaPair 4, |skCavityReplicaPairWeight 4 j| = 32 := by
  have hc : Fintype.card (FinPairs 4) = 6 := by
    rw [TauCeti.card_finStrictUpper]; decide
  simp [Fintype.sum_sum_type, skCavityReplicaPairWeight, hc]
  norm_num

/-- **One row with explicit error bounds in terms of the overlap moments.**  Let
`𝔼⟨(R_{1,2} - q)²⟩ ≤ K₁/M` and `𝔼⟨(R_{1,2} - q)⁴⟩ ≤ K₂/M²`.  For `x = 0`, `y = 1` and any
`a ≠ c` among `4` replicas, `ν((R₀₁ - q)(R_{ac} - q))` differs from `M⁻¹ b(c) +
∑_j w_j b(c_j) ν₆((R_{ac} - q)(R_j - q))` by at most `E`. -/
theorem sk_cov_row_bound (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₆ : skReplicaAverage% N β h ν₆ (4 + 2))
    (hD2 : ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) ≤ K₁ / ((N : ℝ) + 1))
    (hD4 : ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 4) ≤ K₂ / ((N : ℝ) + 1) ^ 2)
    {a c : Fin 4} (hac : a ≠ c) (E : ℝ)
    (hE : E = 2304 * β ^ 4 * Real.exp (256 * β ^ 2) *
        (Real.sqrt ((8 * K₁ + 8) / ((N : ℝ) + 1)) * Real.sqrt (K₂ / ((N : ℝ) + 1) ^ 2)) +
      32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) *
          (Real.sqrt ((8 * K₂ + 8) / ((N : ℝ) + 1) ^ 2) * Real.sqrt (K₁ / ((N : ℝ) + 1))) +
        (2 * ((K₁ + 1) / (2 * Real.sqrt ((N : ℝ) + 1))) / ((N : ℝ) + 1) +
          1 / ((N : ℝ) + 1) ^ 2)) +
      (N + 1 : ℝ)⁻¹ * (64 * β ^ 2 * Real.exp (144 * β ^ 2) *
        ((K₁ + 1) / (2 * Real.sqrt ((N : ℝ) + 1))))) :
    |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ c i : ℝ)) - q)) -
      (N + 1 : ℝ)⁻¹ * skCavityBUnscaled q qhat (skCavityCoincidences (0 : Fin 4) 1 a c) -
      ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
        (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
          ν₆ (fun τ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (some (some c))) i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤ E := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hM0 : (0 : ℝ) < N + 1 := by positivity
  have hM1 : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hD2' : (∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤ K₁ / ((N : ℝ) + 1) := by
    rw [← hν₂]; exact hD2
  have hDabs := sk_abs_dev_le N β h q K₁ hD2'
  rw [← hν₂] at hDabs
  have hVf := sk_row_Vf_bound N β h q 4 ν₄ hν₄ ν₂ hν₂ hq (x := 0) (y := 1) hac
  have hso : ∀ r r' : Fin 4, r ≠ r' → e (some (some r)) ≠ e (some (some r')) :=
    fun r r' hr he' => hr (Option.some.inj (Option.some.inj (e.injective he')))
  have hGb : ∀ j : SKCavityReplicaPair 4, ν₆ (fun σ =>
      (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (some (some a))) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (some (some c))) i.castSucc : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ (e (skCavityReplicaPairMap j).1) i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ (e (skCavityReplicaPairMap j).2) i.castSucc : ℝ)) - q)) ^ 2) ≤
      (8 * K₂ + 8) / ((N : ℝ) + 1) ^ 2 := fun j => by
    have := sk_row_Gb_bound N β h q (4 + 2) ν₆ hν₆ ν₂ hν₂ (hso a c hac)
      (fun he' => skCavityReplicaPair_ne j (e.injective he'))
    refine this.trans ?_
    have h8 : 8 / ((N : ℝ) + 1) ^ 4 ≤ 8 / ((N : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hM1 (by norm_num))
    have e8 : (8 * K₂ + 8) / ((N : ℝ) + 1) ^ 2 = 8 * (K₂ / ((N : ℝ) + 1) ^ 2) +
        8 / ((N : ℝ) + 1) ^ 2 := by ring
    rw [e8]
    nlinarith only [hD4, h8]
  have hVf' : ν₄ (fun σ => (((N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ a i.castSucc : ℝ)) ⬝ᵥ
          fun i : Fin N => (σ c i.castSucc : ℝ)) - q) *
        (((σ 0 (Fin.last N) : ℤˣ) : ℝ) * ((σ 1 (Fin.last N) : ℤˣ) : ℝ) - q)) ^ 2) ≤
      (8 * K₁ + 8) / ((N : ℝ) + 1) := by
    refine hVf.trans ?_
    have h8 : 8 / ((N : ℝ) + 1) ^ 2 ≤ 8 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) hM0 (by nlinarith only [hM1])
    have e8 : (8 * K₁ + 8) / ((N : ℝ) + 1) = 8 * (K₁ / ((N : ℝ) + 1)) + 8 / ((N : ℝ) + 1) := by
      ring
    rw [e8]
    nlinarith only [hD2, h8]
  have key := sk_row_equation N 4 β q h hfix qhat hqhat hqhat01 (x := 0) (y := 1) (a := a)
    (b := c) (by decide) hac e ν₄ hν₄ ν₆ hν₆ ν₂ hν₂ .two_two .two_two
    (Vf := (8 * K₁ + 8) / ((N : ℝ) + 1)) (Gb := (8 * K₂ + 8) / ((N : ℝ) + 1) ^ 2)
    (by simpa only [Real.rpow_two, sq_abs] using hVf')
    (fun j => by simpa only [Real.rpow_two, sq_abs] using hGb j) rfl
  have e4 (x : ℝ) : |x| ^ (2 * (2 : ℝ)) = x ^ 4 := by
    rw [show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs ⟨2, rfl⟩]
  simp only [Real.rpow_two, sq_abs, e4, ← Real.sqrt_eq_rpow, sum_abs_skCavityReplicaPairWeight_four,
    Nat.cast_ofNat] at key
  refine key.trans ?_
  rw [hE]
  have h1 := Real.sqrt_le_sqrt hD2
  have h2 := Real.sqrt_le_sqrt hD4
  norm_num
  rw [add_assoc, add_comm, ← mul_assoc 32]
  gcongr

/-- **The system for the averages of a weighted overlap, from a bound on each row.** Let
`φ : ℝ → ℝ`, and let `U = ν(φ(R₀₁) (R₀₁ - q))`, `V = ν(φ(R₀₁) (R₀₂ - q))` and
`W = ν(φ(R₀₁) (R₂₃ - q))` for `N + 1` spins. If each row of the cavity expansion holds with the
source `s` and the error `E`, then `(U, V, W) = s + A (U, V, W)` up to an error `E` in each
coordinate, where `A` is the de Almeida–Thouless matrix. For `φ(t) = t - q` this is the covariance
system (Talagrand, Eqs. (1.231)-(1.233)). -/
theorem abs_sk_weighted_system_sub_le (N : ℕ) (β q h qhat : ℝ) (φ : ℝ → ℝ) (s : ℕ → ℝ)
    (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₃ : skReplicaAverage% N β h ν₃ 3)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (hν₆ : skReplicaAverage% N β h ν₆ (4 + 2))
    {E U V W : ℝ}
    (hU : ν₂ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)) = U)
    (hV : ν₃ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)) = V)
    (hW : ν₄ (fun σ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q)) = W)
    (hrow : ∀ {a c : Fin 4}, a ≠ c →
      |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
          φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ c i : ℝ)))) - s (skCavityCoincidences (0 : Fin 4) 1 a c) -
        ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
          (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
            ν₆ (fun τ => φ ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
                  (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
                fun i : Fin (N + 1) => (τ (e (some (some c))) i : ℝ))) *
              ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
                  (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
                fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤ E) :
    |U - s 2 - atRowZero (skCavityBCoef β q qhat 2) (skCavityBCoef β q qhat 1)
        (skCavityBCoef β q qhat 0) U V W| ≤ E ∧
      |V - s 1 - atRowOne (skCavityBCoef β q qhat 2) (skCavityBCoef β q qhat 1)
        (skCavityBCoef β q qhat 0) U V W| ≤ E ∧
      |W - s 0 - atRowTwo (skCavityBCoef β q qhat 2) (skCavityBCoef β q qhat 1)
        (skCavityBCoef β q qhat 0) U V W| ≤ E := by
  have hL {a c : Fin 4} (hac : a ≠ c) := sk_nu_overlap_class N β h φ (fun t => t - q) ν₂ hν₂ ν₃ hν₃
    ν₄ hν₄ ν₄ hν₄ _ Function.injective_id hac (show (0 : Fin 4) ≠ 1 by decide)
  have hR {a c : Fin 4} (hac : a ≠ c) (j : SKCavityReplicaPair 4) :=
    sk_nu_overlap_class N β h φ (fun t => t - q) ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ ν₆ hν₆ _ e.injective
      (p₁ := some (some a)) (p₂ := some (some c)) (by simpa using hac) (skCavityReplicaPair_ne j)
  simp only [hU, hV, hW, id] at hL hR
  have hrow' {a c : Fin 4} (hac : a ≠ c) := hrow hac
  simp only [mul_comm (_ - q) (φ _)] at hrow'
  have r0 := hrow' (a := 0) (c := 1) (by decide)
  have r1 := hrow' (a := 0) (c := 2) (by decide)
  have r2 := hrow' (a := 2) (c := 3) (by decide)
  simp only [hR (show (0 : Fin 4) ≠ 1 by decide), hL (show (0 : Fin 4) ≠ 1 by decide),
    sk_row_sum_zero_j] at r0
  simp only [hR (show (0 : Fin 4) ≠ 2 by decide), hL (show (0 : Fin 4) ≠ 2 by decide),
    sk_row_sum_one_j] at r1
  simp only [hR (show (2 : Fin 4) ≠ 3 by decide), hL (show (2 : Fin 4) ≠ 3 by decide),
    sk_row_sum_two_j] at r2
  exact ⟨by simpa [skCavityCoincidences, atRowZero] using r0,
    by simpa [skCavityCoincidences, atRowOne] using r1,
    by simpa [skCavityCoincidences, atRowTwo] using r2⟩

/-- **The covariance system (Talagrand Eqs. (1.231)-(1.233)) with explicit errors.**  Let
`U = 𝔼⟨(R₁₂ - q)²⟩`, `V = 𝔼⟨(R₁₂ - q)(R₁₃ - q)⟩`, `W = 𝔼⟨(R₁₂ - q)(R₃₄ - q)⟩` for the
`(N+1)`-spin system. If `𝔼⟨(R₁₂ - q)²⟩ ≤ K₁/M` and `𝔼⟨(R₁₂ - q)⁴⟩ ≤ K₂/M²`, there is a
remainder `R` with `|R_i| ≤ E` such that `(U, V, W) = S + A (U, V, W) + R`, where `S` is the source
`skAtSource` and `A` the AT matrix `atMatrix`. -/
theorem sk_cov_system (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (hqhat01 : qhat ∈ Set.Icc (0 : ℝ) 1) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₃ : ((Fin 3 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₃ : skReplicaAverage% N β h ν₃ 3)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₆ : skReplicaAverage% N β h ν₆ (4 + 2))
    (hD2 : ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 2) ≤ K₁ / ((N : ℝ) + 1))
    (hD4 : ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ 4) ≤ K₂ / ((N : ℝ) + 1) ^ 2)
    (E : ℝ)
    (hE : E = 2304 * β ^ 4 * Real.exp (256 * β ^ 2) *
        (Real.sqrt ((8 * K₁ + 8) / ((N : ℝ) + 1)) * Real.sqrt (K₂ / ((N : ℝ) + 1) ^ 2)) +
      32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) *
          (Real.sqrt ((8 * K₂ + 8) / ((N : ℝ) + 1) ^ 2) * Real.sqrt (K₁ / ((N : ℝ) + 1))) +
        (2 * ((K₁ + 1) / (2 * Real.sqrt ((N : ℝ) + 1))) / ((N : ℝ) + 1) +
          1 / ((N : ℝ) + 1) ^ 2)) +
      (N + 1 : ℝ)⁻¹ * (64 * β ^ 2 * Real.exp (144 * β ^ 2) *
        ((K₁ + 1) / (2 * Real.sqrt ((N : ℝ) + 1))))) :
    ∃ R : Fin 3 → ℝ,
      (![ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)),
         ν₃ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)),
         ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q))] =
        skAtSource q qhat ((N : ℝ) + 1) +
          atMatrix (skCavityBCoef β q qhat 2) (skCavityBCoef β q qhat 1)
            (skCavityBCoef β q qhat 0) *ᵥ
          ![ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)),
            ν₃ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 2 i : ℝ)) - q)),
            ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) * ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 2
            i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 3 i : ℝ)) - q))] + R) ∧
      ∀ i, |R i| ≤ E := by
  obtain ⟨h0, h1, h2⟩ := abs_sk_weighted_system_sub_le N β q h qhat (fun t => t - q)
    (fun c => (N + 1 : ℝ)⁻¹ * skCavityBUnscaled q qhat c) e ν₂ hν₂ ν₃ hν₃ ν₄ hν₄ ν₆ hν₆ rfl rfl rfl
    fun {a c} hac => sk_cov_row_bound N β q h hfix qhat hqhat hqhat01 K₁ K₂ hK₁ hK₂ e ν₂ hν₂ ν₄ hν₄
      ν₆ hν₆ hD2 hD4 hac E hE
  refine ⟨_, sk_at_vec_eq _ _ _ q qhat _ _ _ _, fun i => ?_⟩
  fin_cases i
  · simpa [skCavityBUnscaled, inv_mul_eq_div] using h0
  · simpa [skCavityBUnscaled, inv_mul_eq_div] using h1
  · simpa [skCavityBUnscaled, inv_mul_eq_div] using h2

end RowBound

section Solve

/-- Algebra of the difference of two resolvent-type fractions. -/
theorem frac_sub_half (c₂ d D₁ D₂ M n : ℝ) (hM : M ≠ 0) (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hnum : c₂ * D₂ - d * D₁ = n) :
    (c₂ / (M * D₁) - d / (M * D₂)) / 2 = n / (2 * (M * D₁ * D₂)) := by
  rw [← hnum]
  field_simp


/-- The error bookkeeping of the covariance system: with `a = ρ₁/D₁`, `b' = (ρ₁/D₁ - ρ₂/D₂)/2`
and `w = (b₀ a + g b' + R₂)/D₂`, `D_i ≥ 3/4`, `|R_i| ≤ E`, `|b₀| ≤ 1/4`, `|g| ≤ 3/2`, one has
`|a| ≤ 16E/3`, `|b'| ≤ 8E` and `|w| ≤ 20E`. -/
theorem at_error_bound {a b' w D₁ D₂ b₀ g R₀ R₁ R₂ E : ℝ} (hD₁ : 3 / 4 ≤ D₁) (hD₂ : 3 / 4 ≤ D₂)
    (hR₀ : |R₀| ≤ E) (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E) (hb₀ : |b₀| ≤ 1 / 4) (hg : |g| ≤ 3 / 2)
    (ha : a = (R₀ - 2 * R₁ + R₂) / D₁)
    (hb : b' = ((R₀ - 2 * R₁ + R₂) / D₁ - (R₀ - 4 * R₁ + 3 * R₂) / D₂) / 2)
    (hw : w = (b₀ * a + g * b' + R₂) / D₂) :
    |a| ≤ 16 / 3 * E ∧ |b'| ≤ 8 * E ∧ |w| ≤ 20 * E := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hR₀
  have hρ1 := abs_div_le_mul_of_inv_le (A := 4 / 3) (by norm_num) ((inv_div _ _).trans_le hD₁)
    (Matrix.abs_atEigenvectorOne_dot_le hR₀ hR₁ hR₂)
  have hρ2 := abs_div_le_mul_of_inv_le (A := 4 / 3) (by norm_num) ((inv_div _ _).trans_le hD₂)
    (Matrix.abs_atEigenvectorTwo_dot_le hR₀ hR₁ hR₂)
  have hα' : |a| ≤ 16 / 3 * E := by
    rw [ha]; exact hρ1.trans (by linarith)
  have hB' : |b'| ≤ 8 * E := by
    rw [hb]
    have a1 := abs_le.1 hρ1
    have a2 := abs_le.1 hρ2
    rw [abs_le]; constructor <;> linarith
  have hnumW : |b₀ * a + g * b' + R₂| ≤ 43 / 3 * E := by
    have t1 : |b₀ * a| ≤ 1 / 4 * (16 / 3 * E) :=
      abs_mul_le_mul_of_abs_le hb₀ hα'
    have t2 : |g * b'| ≤ 3 / 2 * (8 * E) :=
      abs_mul_le_mul_of_abs_le hg hB'
    have a1 := abs_le.1 t1; have a2 := abs_le.1 t2; have a3 := abs_le.1 hR₂
    rw [abs_le]; constructor <;> linarith
  refine ⟨hα', hB', ?_⟩
  rw [hw]
  exact (abs_div_le_mul_of_inv_le (A := 4 / 3) (by norm_num) ((inv_div _ _).trans_le hD₂)
    hnumW).trans (by linarith)


/-- **Exact reconstruction of the covariance system (shared by the high-temperature and the
beyond-AT solvers).**  If `U, V, W` solve the three covariance equations with errors `R₀, R₁, R₂`
and `D₁ = 1 - β² c₂`, `D₂ = 1 - β² d` are nonzero, then with `A2 = c₂/(M D₁)`,
`B2 = (q - q̂)/(M D₁ D₂)` and `C2` as in `sk_at_scalar_solution`, the deviations of
`U - 2V + W`, `V - W` and `W` from `A2`, `B2`, `C2` are given exactly by the displayed fractions of
the errors.  No size assumption on `D₁`, `D₂` and no bound on the errors enter. -/
theorem sk_at_exact_errors {β q qhat M U V W R₀ R₁ R₂ c₂ d D₁ D₂ A2 B2 C2 : ℝ} (hM : M ≠ 0)
    (hc₂ : c₂ = 1 - 2 * q + qhat) (hd : d = 1 - 4 * q + 3 * qhat)
    (hD₁ : D₁ = 1 - β ^ 2 * c₂) (hD₂ : D₂ = 1 - β ^ 2 * d) (hD₁0 : D₁ ≠ 0) (hD₂0 : D₂ ≠ 0)
    (hA2 : A2 = c₂ / (M * D₁)) (hB2 : B2 = (q - qhat) / (M * D₁ * D₂))
    (hC2 : C2 = ((qhat - q ^ 2) / M + β ^ 2 * (qhat - q ^ 2) * A2 +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B2) / D₂)
    (h₀ : U = (1 - q ^ 2) / M + (β ^ 2 * (1 - q ^ 2) * U - 4 * (β ^ 2 * (q - q ^ 2)) * V +
      3 * (β ^ 2 * (qhat - q ^ 2)) * W) + R₀)
    (h₁ : V = (q - q ^ 2) / M + (β ^ 2 * (q - q ^ 2) * U +
      (β ^ 2 * (1 - q ^ 2) - 2 * (β ^ 2 * (q - q ^ 2)) - 3 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (6 * (β ^ 2 * (qhat - q ^ 2)) - 3 * (β ^ 2 * (q - q ^ 2))) * W) + R₁)
    (h₂ : W = (qhat - q ^ 2) / M + (β ^ 2 * (qhat - q ^ 2) * U +
      (4 * (β ^ 2 * (q - q ^ 2)) - 8 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (β ^ 2 * (1 - q ^ 2) - 8 * (β ^ 2 * (q - q ^ 2)) + 10 * (β ^ 2 * (qhat - q ^ 2))) * W) +
      R₂) :
    (U - 2 * V + W) - A2 = (R₀ - 2 * R₁ + R₂) / D₁ ∧
      (V - W) - B2 = ((R₀ - 2 * R₁ + R₂) / D₁ - (R₀ - 4 * R₁ + 3 * R₂) / D₂) / 2 ∧
      W - C2 = (β ^ 2 * (qhat - q ^ 2) * ((U - 2 * V + W) - A2) +
        2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * ((V - W) - B2) + R₂) / D₂ := by
  have div_sol : ∀ {D x y ρ : ℝ}, D ≠ 0 → D * x = y + ρ → x - y / D = ρ / D :=
    fun {D x y ρ} hD h' => by field_simp; linarith
  have e1 : D₁ * (U - 2 * V + W) = c₂ / M + (R₀ - 2 * R₁ + R₂) := by
    rw [hD₁, hc₂]
    linear_combination h₀ - 2 * h₁ + h₂
  have e2 : D₂ * (U - 4 * V + 3 * W) = d / M + (R₀ - 4 * R₁ + 3 * R₂) := by
    rw [hD₂, hd]
    linear_combination h₀ - 4 * h₁ + 3 * h₂
  have e3 : D₂ * W = (qhat - q ^ 2) / M + β ^ 2 * (qhat - q ^ 2) * (U - 2 * V + W) +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * (V - W) + R₂ := by
    rw [hD₂, hd]
    linear_combination h₂
  have hαA : (U - 2 * V + W) - A2 = (R₀ - 2 * R₁ + R₂) / D₁ := by
    have := div_sol hD₁0 e1
    rwa [div_div, ← hA2] at this
  have hγA : (U - 4 * V + 3 * W) - d / (M * D₂) = (R₀ - 4 * R₁ + 3 * R₂) / D₂ := by
    have := div_sol hD₂0 e2
    rwa [div_div] at this
  have hB2' : (A2 - d / (M * D₂)) / 2 = B2 := by
    have hnum : c₂ * D₂ - d * D₁ = 2 * (q - qhat) := by
      rw [hD₁, hD₂, hc₂, hd]; ring
    have := frac_sub_half c₂ d D₁ D₂ M (2 * (q - qhat)) hM hD₁0 hD₂0 hnum
    rw [hA2, this, hB2]
    field_simp
  have hBB : (V - W) - B2 = ((R₀ - 2 * R₁ + R₂) / D₁ - (R₀ - 4 * R₁ + 3 * R₂) / D₂) / 2 := by
    rw [← hB2']
    linarith only [hαA, hγA]
  refine ⟨hαA, hBB, ?_⟩
  have := div_sol (D := D₂) (x := W) (y := (qhat - q ^ 2) / M +
    β ^ 2 * (qhat - q ^ 2) * A2 + 2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B2)
    (ρ := β ^ 2 * (qhat - q ^ 2) * ((U - 2 * V + W) - A2) +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * ((V - W) - B2) + R₂) hD₂0
    (by linear_combination e3)
  rwa [← hC2] at this

/-- **Solving the covariance system (the algebra of Theorem 1.8.12).**  Let
`U = (1 - q²)/M + b(2) U - 4 b(1) V + 3 b(0) W + R₀`, ... be the three covariance equations with
`b(c) = β² (𝔼 tanh^{4-2c} - q²)`, `|R_i| ≤ E`, `4 β² < 1`, `0 ≤ q̂ ≤ q ≤ 1`.
Put `c₂ = 1 - 2q + q̂`,
`d = 1 - 4q + 3q̂`, `D₁ = 1 - β² c₂`, `D₂ = 1 - β² d`, and
`A² = c₂/(M D₁)`, `B² = (q - q̂)/(M D₁ D₂)`,
`C² = ((q̂ - q²)/M + β²(q̂ - q²) A² + 2β²(2q + q² - 3q̂) B²)/D₂`.  Then
`|U - (A² + 2B² + C²)|`, `|V - (B² + C²)|`, `|W - C²|` are all at most `44 E`. -/
theorem sk_at_scalar_solution (β q qhat M U V W R₀ R₁ R₂ E : ℝ) (hM : 0 < M)
    (hβ : 4 * β ^ 2 < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh0 : 0 ≤ qhat) (hqhq : qhat ≤ q)
    (hR₀ : |R₀| ≤ E) (hR₁ : |R₁| ≤ E) (hR₂ : |R₂| ≤ E)
    (h₀ : U = (1 - q ^ 2) / M + (β ^ 2 * (1 - q ^ 2) * U - 4 * (β ^ 2 * (q - q ^ 2)) * V +
      3 * (β ^ 2 * (qhat - q ^ 2)) * W) + R₀)
    (h₁ : V = (q - q ^ 2) / M + (β ^ 2 * (q - q ^ 2) * U +
      (β ^ 2 * (1 - q ^ 2) - 2 * (β ^ 2 * (q - q ^ 2)) - 3 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (6 * (β ^ 2 * (qhat - q ^ 2)) - 3 * (β ^ 2 * (q - q ^ 2))) * W) + R₁)
    (h₂ : W = (qhat - q ^ 2) / M + (β ^ 2 * (qhat - q ^ 2) * U +
      (4 * (β ^ 2 * (q - q ^ 2)) - 8 * (β ^ 2 * (qhat - q ^ 2))) * V +
      (β ^ 2 * (1 - q ^ 2) - 8 * (β ^ 2 * (q - q ^ 2)) + 10 * (β ^ 2 * (qhat - q ^ 2))) * W) +
      R₂) :
    let c₂ := 1 - 2 * q + qhat
    let d := 1 - 4 * q + 3 * qhat
    let D₁ := 1 - β ^ 2 * c₂
    let D₂ := 1 - β ^ 2 * d
    let A2 := c₂ / (M * D₁)
    let B2 := (q - qhat) / (M * D₁ * D₂)
    let C2 := ((qhat - q ^ 2) / M + β ^ 2 * (qhat - q ^ 2) * A2 +
      2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) * B2) / D₂
    |U - (A2 + 2 * B2 + C2)| ≤ 44 * E ∧ |V - (B2 + C2)| ≤ 44 * E ∧ |W - C2| ≤ 44 * E := by
  intro c₂ d D₁ D₂ A2 B2 C2
  have hE : 0 ≤ E := (abs_nonneg _).trans hR₀
  have hb2 : β ^ 2 ≤ 1 / 4 := by linarith
  have hb0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hD₁ : 3 / 4 ≤ D₁ := by
    change 3 / 4 ≤ 1 - β ^ 2 * (1 - 2 * q + qhat)
    nlinarith only [hb2, hb0, hq0, hq1, hqh0, hqhq]
  have hD₂ : 3 / 4 ≤ D₂ := by
    change 3 / 4 ≤ 1 - β ^ 2 * (1 - 4 * q + 3 * qhat)
    nlinarith only [hb2, hb0, hq0, hq1, hqh0, hqhq]
  have hD₁0 : 0 < D₁ := by linarith
  have hD₂0 : 0 < D₂ := by linarith
  obtain ⟨hαA, hBB, hWC⟩ := sk_at_exact_errors (β := β) (q := q) (qhat := qhat) (M := M)
    (hM.ne') rfl rfl rfl rfl hD₁0.ne' hD₂0.ne' rfl rfl rfl h₀ h₁ h₂
  set α : ℝ := U - 2 * V + W with hα
  set B : ℝ := V - W with hB
  set b0 : ℝ := β ^ 2 * (qhat - q ^ 2) with hb0def
  set g : ℝ := 2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qhat) with hg
  have hb0' : |b0| ≤ 1 / 4 := by
    rw [hb0def, abs_mul, abs_of_nonneg hb0]
    have : |qhat - q ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hq0, hq1, hqh0, hqhq]
    nlinarith only [this, hb2, hb0, abs_nonneg (qhat - q ^ 2)]
  have hg' : |g| ≤ 3 / 2 := by
    rw [hg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hb0]
    have : |2 * q + q ^ 2 - 3 * qhat| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith only [hq0, hq1, hqh0, hqhq]
    nlinarith only [this, hb2, hb0, abs_nonneg (2 * q + q ^ 2 - 3 * qhat)]
  obtain ⟨hα', hB', hW'⟩ := at_error_bound (a := α - A2) (b' := B - B2) (w := W - C2)
    hD₁ hD₂ hR₀ hR₁ hR₂ hb0' hg' hαA hBB hWC
  have hV : V - (B2 + C2) = (B - B2) + (W - C2) := by simp only [hB]; ring
  have hU : U - (A2 + 2 * B2 + C2) = (α - A2) + 2 * (B - B2) + (W - C2) := by
    simp only [hα, hB]; ring
  refine ⟨?_, ?_, hW'.trans (by linarith only [hE])⟩
  · rw [hU]
    have a1 := abs_le.1 hα'; have a2 := abs_le.1 hB'; have a3 := abs_le.1 hW'
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hE]
  · rw [hV]
    have a2 := abs_le.1 hB'; have a3 := abs_le.1 hW'
    rw [abs_le]; constructor <;> linarith only [a2.1, a2.2, a3.1, a3.2, hE]

end Solve

end SpinGlasses
