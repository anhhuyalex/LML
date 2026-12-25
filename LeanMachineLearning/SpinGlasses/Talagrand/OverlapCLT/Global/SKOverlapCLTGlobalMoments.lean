/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal

/-!
# The mixed moments needed in the global stage of Theorem 1.10.1

After the exact integration of the replicas not touched by the leading overlap (see
`ForMathlib/MeasureTheory/Integral/Replica/ReplicaOverlaps.lean`), three kinds of moments of the
variables `T = N⁻¹ ∑ b² - q`, `T_x = N⁻¹ ∑ (σ^x - b) b`, `T_{x,y} = N⁻¹ ∑ (σ^x - b)(σ^y - b)`
remain. Writing `ν_j = 𝔼 T^j`, this file proves with Propositions 1.10.4 and 1.10.5

* `𝔼 T_x² T^j = B²/(N+1) ν_j + O(j+3)`,
* `𝔼 T_{xy}² T^j = A²/(N+1) ν_j + O(j+3)`,
* `𝔼 T_{xy} T_x T_y T^j = O(j+4)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- **`𝔼 T_x² T^j` (Proposition 1.10.5 for two equal singles and `j` globals).** -/
theorem sk_T_single_square_moment_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] (x : R) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tg : (FinPairs (N + 1) → ℝ) → ℝ := fun g =>
      ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q
    let A : (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ := fun g ρ =>
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - bmean g i) * bmean g i
    let qh : ℝ := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
    let α : ℝ := qh - 2 * q + 1
    |(∫ g, Tg g ^ j * ∫ ρ : R → Fin (N + 1) → ℤˣ, A g ρ ^ 2
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ((q - qh) * (1 + β ^ 2 * (α / (1 - β ^ 2 * α))) /
        (1 - β ^ 2 * (1 - 4 * q + 3 * qh)) / (N + 1 : ℝ)) *
      ∫ g, Tg g ^ j ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((j + 3 : ℕ) : ℝ) / 2) := by
  classical
  obtain ⟨C, hC0, hC⟩ := sk_T_single_gaussian_moment_uniform hΘ (R := R) (J := Fin 2 ⊕ Fin j)
    Sum.isLeft (fun _ => false) (fun _ => x) (fun _ => x) Finset.univ (fun _ _ => rfl)
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  obtain ⟨-, -, hX, -⟩ := sk_single_variance_coefficient_bounds (one_pos.trans_le hA₀)
    (hΘ.fixedPoint hx) rfl (hbd hx).2
  have h1 := hC β h q _ hx rfl N _ (fun _ _ => rfl) _ (fun _ => rfl) _ rfl
  simp only [Finset.prod_filter, Finset.card_filter, Fintype.prod_sum_type, Fintype.sum_sum_type,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Sum.isLeft_inl, Sum.isLeft_inr,
    Finset.prod_const, Finset.sum_const, ite_true, ite_false, Bool.false_eq_true, and_true,
    true_and, false_and, not_true_eq_false, not_false_eq_true, Bool.or_false, one_pow, one_mul,
    mul_zero, smul_eq_mul, mul_ite, mul_one, add_zero, sub_zero, integral_mul_const, integral_const,
    probReal_univ,
    prod_integral_sqrt_mul_pow_ite_gaussianReal x (div_nonneg hX (Nat.cast_add_one_pos N).le)] at h1
  rw [show j + 3 = 2 + j + 1 by ring]
  simp only [mul_comm (_ ^ j)]
  exact h1

/-- **`𝔼 T_{xy}² T^j` (Proposition 1.10.4 for one squared pair and `j` globals).** -/
theorem sk_T_pair_square_moment_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] {x y : R} (hxy : x ≠ y) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tg : (FinPairs (N + 1) → ℝ) → ℝ := fun g =>
      ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q
    let P : (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ := fun g ρ =>
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - bmean g i) * ((ρ y i : ℝ) - bmean g i)
    let α : ℝ := (∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1
    |(∫ g, Tg g ^ j * ∫ ρ : R → Fin (N + 1) → ℤˣ, P g ρ ^ 2
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      (α / (1 - β ^ 2 * α) / (N + 1 : ℝ)) *
      ∫ g, Tg g ^ j ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((j + 3 : ℕ) : ℝ) / 2) := by
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  wlog hlt : x < y generalizing x y
  · simpa only [mul_comm (((_ : ℤˣ) : ℝ) - _) (((_ : ℤˣ) : ℝ) - _)] using
      this hxy.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  obtain ⟨C, hC0, hC⟩ := sk_T_pair_gaussian_moment_uniform hΘ (R := R) (J := Fin 2 ⊕ Fin j)
    Sum.isLeft Sum.isLeft (fun _ => x) (fun _ => y) Finset.univ (fun _ _ _ _ => hlt)
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  have hX := div_nonneg (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint
    (hΘ.fixedPoint hx)).1 (hΘ.one_sub_sq_mul_pos hx).le
  have h1 := hC β h q hx N
  simp only [Finset.prod_filter, Finset.card_filter, Fintype.prod_sum_type, Fintype.sum_sum_type,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Sum.isLeft_inl, Sum.isLeft_inr,
    Finset.prod_const, Finset.sum_const, ite_true, ite_false, Bool.false_eq_true, true_and,
    false_and, not_true_eq_false, not_false_eq_true, one_pow, one_mul, mul_zero,
    smul_eq_mul, mul_ite, mul_one, add_zero, sub_zero, integral_mul_const, integral_const,
    probReal_univ, and_self, Bool.or_self,
    prod_integral_sqrt_mul_pow_ite_gaussianReal (x, y)
      (div_nonneg hX (Nat.cast_add_one_pos N).le)] at h1
  rw [show j + 3 = 2 + j + 1 by ring]
  simp only [mul_comm (_ ^ j)]
  exact h1

/-- **`𝔼 T_{xy} T_x T_y T^j = O(j+4)`:** a pair label that occurs once makes the Gaussian
reference of Proposition 1.10.4 vanish. -/
theorem sk_T_pair_two_singles_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type*} [Fintype R] {x y : R} (hxy : x ≠ y) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))
    let Tg : (FinPairs (N + 1) → ℝ) → ℝ := fun g =>
      ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q
    let A : R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ := fun z g ρ =>
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ z i : ℝ) - bmean g i) * bmean g i
    let P : (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ := fun g ρ =>
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - bmean g i) * ((ρ y i : ℝ) - bmean g i)
    |∫ g, Tg g ^ j * ∫ ρ : R → Fin (N + 1) → ℤˣ, P g ρ * A x g ρ * A y g ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((j + 4 : ℕ) : ℝ) / 2) := by
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  wlog hlt : x < y generalizing x y
  · obtain ⟨C, hC0, hC⟩ := this hxy.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
    refine ⟨C, hC0, fun β h q hx N => ?_⟩
    refine (congrArg abs (integral_congr_ae (ae_of_all _ fun g => congrArg (_ * ·)
      (integral_congr_ae (ae_of_all _ fun ρ => ?_))))).trans_le (hC β h q hx N)
    dsimp only
    rw [mul_right_comm]
    simp only [mul_comm ((ρ x _ : ℝ) - _) ((ρ y _ : ℝ) - _)]
  obtain ⟨C, hC0, hC⟩ := sk_T_pair_odd_class_moment_uniform hΘ (R := R) (J := Fin 3 ⊕ Fin j)
    Sum.isLeft (Sum.elim ![true, false, false] fun _ => false) (Sum.elim ![x, x, y] fun _ => x)
    (fun _ => y) Finset.univ (by rintro (i | i) - <;> [fin_cases i; skip] <;> simp [hlt]) (x, y)
    (by
      simp only [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_three, Sum.isLeft_inl,
        Sum.isLeft_inr, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      simp)
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  have h1 := hC β h q hx N
  simp only [Fintype.prod_sum_type, Fin.prod_univ_three, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Sum.isLeft_inl, Sum.isLeft_inr, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val, ite_true, ite_false, Bool.false_eq_true, Bool.or_false, Bool.or_true,
    Finset.prod_const, sub_zero, integral_mul_const] at h1
  rw [show j + 4 = 3 + j + 1 by ring]
  simp only [mul_comm (_ ^ j)]
  exact h1

end SpinGlasses
