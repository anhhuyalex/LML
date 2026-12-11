/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# The triple sum of a derivative kernel over exchangeable constraints

Abstract form of the estimates (5.20)-(5.22) of Talagrand, *Mean Field Models for Spin Glasses*,
Volume I, used for every system whose derivative kernel is a sum of triple terms.

## Main declarations

* `exists_perm_triple`: any two triples of distinct elements are related by a permutation.
* `integral_replicaPairAverage_tilted_comp_equiv`: invariance of the expected pair average under a
  measure-preserving relabelling of the environment and the states.
* `abs_sum_integral_replicaPairAverage_sub_le_of_perm`: if the triple terms are exchangeable under
  permutations of the constraints, the constraint sum of the derivative kernel is, up to the
  diagonal terms, `M (M-1) (M-2)` times a single triple term (5.20);
* `abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm`: the normalized form (5.22), the
  derivative term `c ∑_k` is within `8 n² B₀ a² c ν(|F|)` of `a³` times the triple term.
-/

@[expose] public section

open MeasureTheory Function

/-- Any two triples of distinct elements of any type are related by a permutation. -/
theorem exists_perm_triple {ι : Type*} {j₀ j₁ j₂ k₀ k₁ k₂ : ι} (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂)
    (hj₁₂ : j₁ ≠ j₂) (hk₀₁ : k₀ ≠ k₁) (hk₀₂ : k₀ ≠ k₂) (hk₁₂ : k₁ ≠ k₂) :
    ∃ π : Equiv.Perm ι, π j₀ = k₀ ∧ π j₁ = k₁ ∧ π j₂ = k₂ := by
  have hinj (a b c : ι) (h₀₁ : a ≠ b) (h₀₂ : a ≠ c) (h₁₂ : b ≠ c) :
      Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj _ _ _ hj₀₁ hj₀₂ hj₁₂)
    (hinj _ _ _ hk₀₁ hk₀₂ hk₁₂)
  exact ⟨π, hπ 0, hπ 1, hπ 2⟩

namespace MeasureTheory

variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [LinearOrder R]
  {M : ℕ}

/-- **Exchangeability of the expected pair averages.** If a measurable equivalence of the
environment preserves its law, a measurable equivalence of the states preserves the base law,
the energy is invariant under both, the observable is invariant under the state equivalence and
the kernels are related by `U (φ ω) (ψ a) (ψ b) = U' ω a b`, then the expected pair averages of
`U` and `U'` coincide. -/
theorem integral_replicaPairAverage_tilted_comp_equiv {μ : Measure α} {E : Ω → α → ℝ}
    {P : Measure Ω} (φ : Ω ≃ᵐ Ω) (ψ : α ≃ᵐ α) (hP : MeasurePreserving φ P P)
    (hμ : MeasurePreserving ψ μ μ) (hE : ∀ ω a, E (φ ω) (ψ a) = E ω a) {F : (R → α) → ℝ}
    (hF : ∀ σ, F (fun r => ψ (σ r)) = F σ) {U U' : Ω → α → α → ℝ}
    (hU : ∀ ω a b, U (φ ω) (ψ a) (ψ b) = U' ω a b) :
    ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U ω) ∂P =
      ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (U' ω) ∂P := by
  simp only [replicaPairAverage_eq]
  refine integral_integral_pi_tilted_comp_equiv φ ψ hP hμ hE fun ω τ => ?_
  have h : replicaPairCombination (U (φ ω)) (fun i => ψ (τ i)) =
      replicaPairCombination (U' ω) τ := by
    simp only [replicaPairCombination_eq, hU]
  rw [h]
  exact congrArg (· * _) (hF _)

/-- **The constraint sum of a derivative kernel, abstract form (5.20).** Let the kernel of the
constraint `k` be `c²` times a double sum over the other constraints of triple terms
`Tr k k₂ k₃`, and let the expected pair averages of the triple terms be invariant under every
permutation of the constraints.  The `M (M-1) (M-2)` terms with three distinct constraints are
then all equal to the term of a fixed triple, and the `M (M-1)` terms with `k₂ = k₃` are bounded
by `2 n² B₀` times the `|F|`-average, so the constraint sum is within `c² M² 2 n² B₀ ν(|F|)` of
`c² M (M-1) (M-2)` times the fixed triple term. -/
theorem abs_sum_integral_replicaPairAverage_sub_le_of_perm {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsFiniteMeasure P]
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (Tr : Fin M → Fin M → Fin M → Ω → α → α → ℝ)
    (hTrm : ∀ k₁ k₂ k₃, Measurable fun p : Ω × (α × α) => Tr k₁ k₂ k₃ p.1 p.2.1 p.2.2)
    {B₀ : ℝ} (hTrb : ∀ k₁ k₂ k₃ ω a b, |Tr k₁ k₂ k₃ ω a b| ≤ B₀)
    (hperm : ∀ (π : Equiv.Perm (Fin M)) (k₁ k₂ k₃ : Fin M),
      ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr k₁ k₂ k₃ ω) ∂P =
        ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr (π k₁) (π k₂) (π k₃) ω) ∂P)
    (Uk : Fin M → Ω → α → α → ℝ) (c : ℝ)
    (hUk : ∀ k ω a b, Uk k ω a b =
      c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k, Tr k k₂ k₃ ω a b)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂) :
    |∑ k, ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) ∂P -
        c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) *
          ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr j₀ j₁ j₂ ω) ∂P| ≤
      c ^ 2 * (M : ℝ) ^ 2 * (2 * (Fintype.card R : ℝ) ^ 2 * B₀ *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P :=
    ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (Fintype.card R : ℝ) ^ 2 * B₀ * A := ⟨_, rfl⟩
  have hT : ∀ k₁ k₂ k₃ : Fin M, Integrable
      (fun ω => replicaPairAverage (μ.tilted (E ω)) F (Tr k₁ k₂ k₃ ω)) P := fun k₁ k₂ k₃ =>
    integrable_replicaPairAverage_tilted_of_bound hE hprob (hTrm k₁ k₂ k₃)
      (fun ω a b => hTrb k₁ k₂ k₃ ω a b) hF hFb
  have hTb : ∀ k₁ k₂ k₃ : Fin M,
      |∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr k₁ k₂ k₃ ω) ∂P| ≤ B := fun k₁ k₂ k₃ => by
    rw [hB, hA]
    exact abs_integral_replicaPairAverage_tilted_le hE hprob (U := Tr k₁ k₂ k₃)
      (fun ω a b => hTrb k₁ k₂ k₃ ω a b) hF hFb
  have hk (k : Fin M) :
      ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) ∂P =
        c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
          ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr k k₂ k₃ ω) ∂P := by
    have hpt (ω : Ω) :
        replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) =
          c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
            replicaPairAverage (μ.tilted (E ω)) F (Tr k k₂ k₃ ω) := by
      have := hprob ω
      have hm (k₂ k₃ : Fin M) : Measurable (uncurry (Tr k k₂ k₃ ω)) :=
        (hTrm k k₂ k₃).comp (measurable_const.prodMk measurable_id)
      rw [show Uk k ω = fun a b => c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k,
          ∑ k₃ ∈ Finset.univ.erase k, Tr k k₂ k₃ ω a b from funext₂ (hUk k ω),
        replicaPairAverage_const_mul,
        replicaPairAverage_finset_sum _ hF hFb _ (K := M * B₀)
          (U := fun k₂ a b => ∑ k₃ ∈ Finset.univ.erase k, Tr k k₂ k₃ ω a b)
          (fun k₂ _ => by exact Finset.measurable_sum _ fun k₃ _ => hm k₂ k₃)
          (fun k₂ _ a b => (abs_sum_erase_le (fun k₃ => hTrb k k₂ k₃ ω a b) k).trans_eq
            (by rw [Fintype.card_fin]))]
      congr 1
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      exact replicaPairAverage_finset_sum _ hF hFb _ (fun k₃ _ => hm k₂ k₃)
        (fun k₃ _ a b => hTrb k k₂ k₃ ω a b)
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun k₃ _ => hT k k₂ k₃]
    congr 1
    exact Finset.sum_congr rfl fun k₂ _ => integral_finsetSum _ fun k₃ _ => hT k k₂ k₃
  have hM : 3 ≤ M := by
    have h := Finset.card_le_univ ({j₀, j₁, j₂} : Finset (Fin M))
    rwa [Finset.card_insert_of_notMem (by simp [h₀₁, h₀₂]), Finset.card_pair h₁₂,
      Fintype.card_fin] at h
  set T : Fin M → Fin M → Fin M → ℝ := fun k₁ k₂ k₃ =>
    ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr k₁ k₂ k₃ ω) ∂P with hTdef
  have hdist (k : Fin M) (_ : k ∈ Finset.univ) (k₂ : Fin M) (hk₂ : k₂ ∈ Finset.univ.erase k)
      (k₃ : Fin M) (hk₃ : k₃ ∈ (Finset.univ.erase k).erase k₂) : T k k₂ k₃ = T j₀ j₁ j₂ := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk₂ hk₃
    obtain ⟨π, h0, h1, h2⟩ := exists_perm_triple h₀₁ h₀₂ h₁₂ (Ne.symm hk₂) (Ne.symm hk₃.2)
      (Ne.symm hk₃.1)
    have hp := hperm π j₀ j₁ j₂
    rw [h0, h1, h2] at hp
    exact hp.symm
  have hsum : ∑ k, ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) ∂P -
        c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T j₀ j₁ j₂ =
      c ^ 2 * ∑ k, ∑ k₂ ∈ Finset.univ.erase k, T k k₂ k₂ := by
    simp only [hk, ← Finset.mul_sum]
    rw [Finset.sum_sum_erase_sum_erase_eq_of_eq_of_distinct _ T _ hdist]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_one,
      Nat.cast_ofNat]
    ring
  rw [hsum, abs_mul, abs_of_nonneg (sq_nonneg c), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg c)
  refine (Finset.sum_le_sum fun k _ => abs_sum_erase_le (fun k₂ => hTb k k₂ k₂) k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hB]
  ring

/-- **The constraint sum of a derivative kernel, normalized (5.22).** With the factor `c` of the
derivative in front of the constraint sum and `a = M c`, the derivative term `c ∑_k ν(F pd(U_k))`
is within `8 n² B₀ a² c ν(|F|)` of `a³` times the fixed triple term.  Here `c ≥ 0` and `M ≥ 3`
(three distinct constraints exist). -/
theorem abs_mul_sum_integral_replicaPairAverage_sub_le_of_perm {μ : Measure α}
    [IsFiniteMeasure μ] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsFiniteMeasure P]
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (Tr : Fin M → Fin M → Fin M → Ω → α → α → ℝ)
    (hTrm : ∀ k₁ k₂ k₃, Measurable fun p : Ω × (α × α) => Tr k₁ k₂ k₃ p.1 p.2.1 p.2.2)
    {B₀ : ℝ} (hTrb : ∀ k₁ k₂ k₃ ω a b, |Tr k₁ k₂ k₃ ω a b| ≤ B₀)
    (hperm : ∀ (π : Equiv.Perm (Fin M)) (k₁ k₂ k₃ : Fin M),
      ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr k₁ k₂ k₃ ω) ∂P =
        ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr (π k₁) (π k₂) (π k₃) ω) ∂P)
    (Uk : Fin M → Ω → α → α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hUk : ∀ k ω a b, Uk k ω a b =
      c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k, Tr k k₂ k₃ ω a b)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂) :
    |c * ∑ k, ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) ∂P -
        ((M : ℝ) * c) ^ 3 * ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr j₀ j₁ j₂ ω) ∂P| ≤
      8 * (Fintype.card R : ℝ) ^ 2 * B₀ * ((M : ℝ) * c) ^ 2 * c *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := by
  have h := abs_sum_integral_replicaPairAverage_sub_le_of_perm hE hprob hF hFb Tr hTrm hTrb hperm
    Uk c hUk h₀₁ h₀₂ h₁₂
  have hT0 := abs_integral_replicaPairAverage_tilted_le hE hprob (P := P) (U := Tr j₀ j₁ j₂)
    (fun ω a b => hTrb j₀ j₁ j₂ ω a b) hF hFb
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ k, ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Uk k ω) ∂P :=
    ⟨_, rfl⟩
  obtain ⟨T0, hT⟩ : ∃ T0 : ℝ,
      T0 = ∫ ω, replicaPairAverage (μ.tilted (E ω)) F (Tr j₀ j₁ j₂ ω) ∂P := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (Fintype.card R : ℝ) ^ 2 * B₀ *
      ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P := ⟨_, rfl⟩
  rw [← hX, ← hT] at h ⊢
  rw [← hT] at hT0
  rw [← hB] at hT0
  have hB' : 8 * (Fintype.card R : ℝ) ^ 2 * B₀ * ((M : ℝ) * c) ^ 2 * c *
      ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
        4 * (M : ℝ) ^ 2 * c ^ 3 * B := by
    rw [hB]; ring
  rw [hB']
  rw [show c ^ 2 * (M : ℝ) ^ 2 * (2 * (Fintype.card R : ℝ) ^ 2 * B₀ *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P) =
      c ^ 2 * (M : ℝ) ^ 2 * B by rw [hB]] at h
  have hM : (3 : ℝ) ≤ M := by
    have h3 := Finset.card_le_univ ({j₀, j₁, j₂} : Finset (Fin M))
    rw [Finset.card_insert_of_notMem (by simp [h₀₁, h₀₂]), Finset.card_pair h₁₂,
      Fintype.card_fin] at h3
    exact_mod_cast h3
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsplit : c * X - (M * c) ^ 3 * T0 =
      c * (X - c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T0) -
        c ^ 3 * (3 * (M : ℝ) ^ 2 - 2 * M) * T0 := by ring
  rw [hsplit]
  calc |c * (X - c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T0) -
        c ^ 3 * (3 * (M : ℝ) ^ 2 - 2 * M) * T0|
      ≤ c * (c ^ 2 * (M : ℝ) ^ 2 * B) + c ^ 3 * (3 * (M : ℝ) ^ 2) * B := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left h hc
        · rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by nlinarith))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hT0
            (abs_nonneg _) (by positivity)
    _ = _ := by ring

end MeasureTheory
