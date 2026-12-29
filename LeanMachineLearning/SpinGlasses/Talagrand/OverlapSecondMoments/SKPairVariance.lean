/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.SiteSymmetry

/-!
# The rectangular overlap and the truncated spin correlation (Talagrand, Section 1.8)

Proposition 1.8.5 gives `ν(rect²)` for `rect = (σ¹ - σ²)·(σ³ - σ⁴)/M` up to `O(M^{-3/2})`, and
Corollary 1.8.6 gives the variance of the truncated correlation of two spins.

Site symmetry decomposes `ν(rect²)` into the diagonal term `ν(a_N²)/M` and the off-diagonal term
`(M-1)/M · ν(a_1 a_2)`; the latter is `4 𝔼(⟨σ_1σ_2⟩ - ⟨σ_1⟩⟨σ_2⟩)²` because the replicas `(1,2)` and
`(3,4)` are independent.  Proposition 1.8.5 for `ν(rect²)` and Eq. (1.215) for `ν(a_N²)` then give
`𝔼(⟨σ_1σ_2⟩ - ⟨σ_1⟩⟨σ_2⟩)² = β² c₂² / (M (1 - β² c₂)) + O(M^{-3/2})`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Talagrand's Proposition 1.8.5 (Eq. (1.238))** for the `(N+1)`-spin system: on a
uniformly replica symmetric set `Θ` of parameters,
`ν(((σ¹ - σ²)·(σ³ - σ⁴)/(N+1))²) = 4 A² / (N+1) + O((N+1)^{-3/2})`, where `A²` is
`skPairLimitVariance`, that is, `c₂ / (1 - β² c₂)` for `c₂ = 1 - 2q + q̂ = 𝔼 ch⁻⁴ (β z √q + h)`.
The error is bounded by `K / (N+1)^{3/2}`
with `K` independent of `N` and of `(β, h, q) ∈ Θ`. This is the first statement of
`IsUniformlyReplicaSymmetric.exists_abs_sk_overlap_second_moments_sub_le`. -/
theorem sk_rect_second_moment {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N : ℕ,
      |(∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin 4 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2
          ∂(Measure.pi fun _ : Fin 4 => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        4 * skPairLimitVariance β q (∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4
          ∂(gaussianReal 0 1)) / ((N : ℝ) + 1)| ≤
      K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨K, hK, H⟩ := hΘ.exists_abs_sk_overlap_second_moments_sub_le
  exact ⟨K, hK, fun β h q hx N => (H β h q _ hx rfl N _ (fun _ => rfl) _ fun _ => rfl).1⟩

/-- **Diagonal and off-diagonal parts of `ν(rect²)`** (Corollary 1.8.6): with
`a_k = (σ¹_k - σ²_k)(σ³_k - σ⁴_k)`, `rect = M⁻¹ ∑_k a_k` and `M = N + 1`,
`ν(rect²) = ν(a_N²)/M + (M-1)/M · ν(a_i a_j)` for any two distinct sites `i ≠ j`. -/
theorem sk_rect_sq_eq_diag_add_offdiag (N : ℕ) (β h : ℝ)
    (ν : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν 4)
    {i j : Fin (N + 1)} (hij : i ≠ j)
    (a : Fin (N + 1) → (Fin 4 → Fin (N + 1) → ℤˣ) → ℝ)
    (ha : ∀ k σ, a k σ =
      (((σ 0 k : ℤˣ) : ℝ) - ((σ 1 k : ℤˣ) : ℝ)) * (((σ 2 k : ℤˣ) : ℝ) - ((σ 3 k : ℤˣ) : ℝ))) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2) =
      1 / ((N : ℝ) + 1) * ν (fun σ => a (Fin.last N) σ ^ 2) +
      (((N : ℝ) + 1 - 1) / ((N : ℝ) + 1)) * ν (fun σ => a i σ * a j σ) := by
  -- symmetry of the pair averages
  have hperm : ∀ (pm : Equiv.Perm (Fin (N + 1))) (k l : Fin (N + 1)),
      ν (fun σ => a (pm k) σ * a (pm l) σ) = ν (fun σ => a k σ * a l σ) := fun pm k l => by
    simpa only [hν, ha] using
      sk_replica_site_perm (R := Fin 4) N β h _ (fun _ _ => rfl) pm fun σ => a k σ * a l σ
  have hdiag : ∀ k, ν (fun σ => a k σ * a k σ) = ν (fun σ => a (Fin.last N) σ ^ 2) := fun k => by
    have := hperm (Equiv.swap k (Fin.last N)) k k
    simp only [Equiv.swap_apply_left, ← sq] at this ⊢
    exact this.symm
  have hpair : ∀ k l : Fin (N + 1), k ≠ l → ν (fun σ => a k σ * a l σ) =
      ν (fun σ => a i σ * a j σ) := fun k l hkl => by
    let π₁ : Equiv.Perm (Fin (N + 1)) := Equiv.swap i k
    have h1 : π₁ i = k := Equiv.swap_apply_left i k
    have h2 : π₁ j ≠ k := fun h => hij (π₁.injective (h.trans h1.symm)).symm
    let π₂ : Equiv.Perm (Fin (N + 1)) := Equiv.swap (π₁ j) l
    have h3 : π₂ k = k := Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) hkl
    have h4 : π₂ (π₁ j) = l := Equiv.swap_apply_left _ _
    have := hperm (π₁.trans π₂) i j
    simp only [Equiv.trans_apply, h1, h3, h4] at this
    exact this
  have hΞ : ∀ k l : Fin (N + 1), ν (fun σ => a k σ * a l σ) =
      ν (fun σ => a i σ * a j σ) + if k = l then
        (ν (fun σ => a (Fin.last N) σ ^ 2) - ν (fun σ => a i σ * a j σ)) else 0 := fun k l => by
    by_cases hkl : k = l
    · subst hkl
      simp [hdiag]
    · simp [hkl, hpair k l hkl]
  have hrect (σ : Fin 4 → Fin (N + 1) → ℤˣ) :
      ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ) - (σ 1 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 2 i : ℝ) - (σ 3 i : ℝ))) ^ 2 =
      ∑ p : Fin (N + 1) × Fin (N + 1), 1 / ((N : ℝ) + 1) ^ 2 * (a p.1 σ * a p.2 σ) := by
    simp only [dotProduct, ← ha, mul_pow, inv_pow, one_div]
    rw [← Finset.mul_sum, Fintype.sum_prod_type, sq (∑ k, a k σ), Finset.sum_mul_sum]
  have hsum := sk_replica_avg_finset_sum N 4 β h ν hν
    (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))
    (fun _ => 1 / ((N : ℝ) + 1) ^ 2) (fun p σ => a p.1 σ * a p.2 σ)
  simp only [hrect]
  rw [hsum, Fintype.sum_prod_type]
  generalize ν (fun σ => a i σ * a j σ) = Pij at hΞ ⊢
  generalize ν (fun σ => a (Fin.last N) σ ^ 2) = Paa at hΞ ⊢
  simp only [hΞ]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have hM : ((N : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
  push_cast
  field_simp
  ring

/-- The elementary estimate behind Corollary 1.8.6: solving
`X = Pa/M + (M-1)/M · 4V` for the variance `V`. -/
theorem abs_variance_sub_div_le_of_rect_approx {X Pa V M lam c2 E e A : ℝ} (hM : 2 ≤ M)
    (hlam0 : 0 ≤ lam) (hA : 0 < A) (hlam1 : A⁻¹ ≤ 1 - lam) (hc0 : 0 ≤ c2) (hc1 : c2 ≤ 1)
    (hX : |X - 4 * c2 / (M * (1 - lam))| ≤ E) (hPa : |Pa - 4 * c2| ≤ e)
    (hrel : X = Pa / M + (M - 1) / M * (4 * V)) :
    |V - lam * c2 / (M * (1 - lam))| ≤ 2 * A / M ^ 2 + E / 2 + e / (2 * M) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hD : 0 < 1 - lam := (inv_pos.2 hA).trans_le hlam1
  have hV : V - lam * c2 / (M * (1 - lam)) = lam * c2 / ((1 - lam) * (M * (M - 1))) +
      (M * (X - 4 * c2 / (M * (1 - lam))) - (Pa - 4 * c2)) / (4 * (M - 1)) := by
    rw [hrel]
    field_simp
    ring
  have hMM : M ^ 2 / 2 ≤ M * (M - 1) := by nlinarith only [hM]
  have t1 : |lam * c2 / ((1 - lam) * (M * (M - 1)))| ≤ 2 * A / M ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 1 / (A⁻¹ * (M ^ 2 / 2)) := by
          gcongr
          exact (mul_le_mul (by linarith only [hD]) hc1 hc0 zero_le_one).trans_eq (one_mul 1)
      _ = _ := by field_simp
  have t2 : |(M * (X - 4 * c2 / (M * (1 - lam))) - (Pa - 4 * c2)) / (4 * (M - 1))| ≤
      E / 2 + e / (2 * M) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (M - 1))]
    have hE := (abs_nonneg _).trans hX
    have he := (abs_nonneg _).trans hPa
    calc _ ≤ (M * E + e) / (2 * M) := by
          refine div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add ?_ hPa))
            (by positivity) (by linarith only [hM])
          rw [abs_mul, abs_of_pos hM0]
          gcongr
      _ = _ := by field_simp
  rw [hV, add_assoc]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- `ν(a_i a_j) = 4 𝔼(⟨σ_iσ_j⟩ - ⟨σ_i⟩⟨σ_j⟩)²`: the replicas `(1,2)` and `(3,4)` are independent. -/
theorem sk_nu_a_prod_eq_cov_sq (N : ℕ) (β h : ℝ)
    (ν : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν : skReplicaAverage% N β h ν 4)
    (i j : Fin (N + 1)) :
    ν (fun σ => ((((σ 0 i : ℤˣ) : ℝ) - ((σ 1 i : ℤˣ) : ℝ)) * (((σ 2 i : ℤˣ) : ℝ) -
        ((σ 3 i : ℤˣ) : ℝ))) * ((((σ 0 j : ℤˣ) : ℝ) - ((σ 1 j : ℤˣ) : ℝ)) *
          (((σ 2 j : ℤˣ) : ℝ) - ((σ 3 j : ℤˣ) : ℝ)))) =
      4 * ∫ g : FinPairs (N + 1) → ℝ,
        ((∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ) * ((x j : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) -
          (∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) *
            ∫ x : Fin (N + 1) → ℤˣ, ((x j : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) ^ 2
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  rw [hν, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  beta_reduce
  exact Eq.trans (integral_congr_ae (ae_of_all _ fun σ => by ring))
    (integral_four_replicas_cov_sq _ (a := fun x : Fin (N + 1) → ℤˣ => (x i : ℝ))
      (b := fun x => (x j : ℝ)) .of_discrete .of_discrete)

/-- **Talagrand's Corollary 1.8.6 (Eq. (1.244))** for the `(N+1)`-spin system, `i ≠ j` two sites:
`𝔼(⟨σ_iσ_j⟩ - ⟨σ_i⟩⟨σ_j⟩)² = β² c₂² / ((N+1)(1 - β² c₂)) + O((N+1)^{-3/2})` with
`c₂ = 1 - 2q + q̂`, uniformly on a uniformly replica symmetric set of parameters. -/
theorem sk_truncated_pair_variance {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ (N : ℕ) (i j : Fin (N + 1)), i ≠ j →
      |(∫ g : FinPairs (N + 1) → ℝ,
        ((∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ) * ((x j : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) -
          (∫ x : Fin (N + 1) → ℤˣ, ((x i : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) *
            ∫ x : Fin (N + 1) → ℤˣ, ((x j : ℤˣ) : ℝ)
            ∂(Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
              (Real.sqrt (N + 1))⁻¹ * β *
                (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
              h * ∑ i : Fin (N + 1), (a i : ℝ))) ^ 2
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        β ^ 2 * ((∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) -
            2 * q + 1) ^ 2 /
          (((N : ℝ) + 1) * (1 - β ^ 2 * ((∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4
            ∂(gaussianReal 0 1)) - 2 * q + 1)))| ≤ K / Real.sqrt ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨KX, hKX, hX⟩ := sk_rect_second_moment hΘ
  obtain ⟨K₁, hK₁, hM1⟩ := hΘ.exists_abs_moment_le 1
  obtain ⟨A, hA, hbd⟩ := hΘ.exists_bound
  have hA0 : 0 < A := one_pos.trans_le hA
  refine ⟨2 * A + KX / 2 + 256 * A * Real.exp (144 * A) * K₁, by positivity,
    fun β h q hx N i j hij => ?_⟩
  have hfix := hΘ.fixedPoint hx
  obtain ⟨hβ, hAT⟩ := hbd hx
  have hD1 := hM1 β h q hx N _ fun _ => rfl
  simp only [pow_one] at hD1
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hAT
  have hc₂ := tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix
  rw [integral_tanh_pow_mul_z_sqrt_eq] at hc₂
  have hXb := hX β h q hx N
  rw [skPairLimitVariance_def, ← mul_div_assoc, div_div, mul_comm (1 - _)] at hXb
  set c₂ : ℝ := (∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) -
    2 * q + 1 with hc₂def
  obtain ⟨ν, hν⟩ : ∃ ν : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β h ν 4 :=
    ⟨_, fun _ => rfl⟩
  have hrel := sk_rect_sq_eq_diag_add_offdiag N β h ν hν hij _ fun _ _ => rfl
  have hM2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have h1 : 1 < Fintype.card (Fin (N + 1)) := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  -- the diagonal term, by the comparison with the decoupled last site
  have hPa := (abs_sk_rect_last_site_sq_sub_le N β h q hfix ν hν).trans
    (mul_le_mul (b := 512 * A * Real.exp (144 * A)) (by gcongr) hD1
      (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) (by positivity))
  rw [sk_nu_a_prod_eq_cov_sq N β h ν hν i j, hν (fun σ => (_ * _) ^ 2),
    one_div_mul_eq_div] at hrel
  have key := abs_variance_sub_div_le_of_rect_approx hM2 (mul_nonneg (sq_nonneg β) hc₂.1) hA0 hAT
    hc₂.1 hc₂.2 hXb hPa hrel
  rw [show β ^ 2 * c₂ ^ 2 = β ^ 2 * c₂ * c₂ by ring]
  refine key.trans ?_
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith only [hM2])
  have hs2 : (N : ℝ) + 1 = Real.sqrt ((N : ℝ) + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  generalize Real.sqrt ((N : ℝ) + 1) = s at hs1 hs2 ⊢
  have hs0 : 0 < s := one_pos.trans_le hs1
  rw [hs2]
  have t1 : 2 * A / (s ^ 2) ^ 2 ≤ 2 * A / s ^ 3 := by
    rw [← pow_mul]
    gcongr
    norm_num
  refine (add_le_add_left (add_le_add_left t1 _) _).trans_eq ?_
  field_simp
  ring

end SpinGlasses
