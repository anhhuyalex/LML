/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative

/-!
# The triple sum of the derivative and the last three constraints

Talagrand, Section 5.3, (5.20)--(5.22). The constraint sum `∑_k ν_t(f pd(U_k))` in the derivative
of the smart path (Proposition 5.2.2) is a triple sum `c² ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁}` of the
triple terms `ε ε' w(S_{k₁}, S_{k₂}) w(S'_{k₁}, S'_{k₃})` (`smartPathFieldKernel_pairFieldPartial`).
The `M (M - 1)` terms with `k₂ = k₃` are bounded by `D²` each. When the law of the old rows is
exchangeable, a permutation of the constraints carrying `(k₁, k₂, k₃)` to a fixed triple of
distinct constraints leaves every expected replica average unchanged, so the `M (M - 1) (M - 2)`
remaining terms are all equal to the term `C` of the fixed triple, the book's `C_{1,2}` (5.21).

* `exists_perm_triple`: any two triples of distinct constraints are related by a permutation;
* `integral_replicaPairAverage_pairTripleKernel_perm`: the exchangeability of the triple terms;
* `abs_sum_integral_replicaPairAverage_pairFieldPartial_sub_le`: (5.20) and the count of the
  distinct triples, for any coefficient `c`;
* `abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le`: (5.22), the book's
  `|A_{1,2} − α³ C_{1,2}| ≤ (K/N) ν_t(|f|)` at `c = 1/(N+1)`, with `K = 8 n² D² α²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

/-- Any two triples of distinct constraints are related by a permutation. -/
theorem exists_perm_triple {j₀ j₁ j₂ k₀ k₁ k₂ : Fin M} (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂)
    (hj₁₂ : j₁ ≠ j₂) (hk₀₁ : k₀ ≠ k₁) (hk₀₂ : k₀ ≠ k₂) (hk₁₂ : k₁ ≠ k₂) :
    ∃ π : Equiv.Perm (Fin M), π j₀ = k₀ ∧ π j₁ = k₁ ∧ π j₂ = k₂ := by
  have hinj (a b c : Fin M) (h₀₁ : a ≠ b) (h₀₂ : a ≠ c) (h₁₂ : b ≠ c) :
      Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ (hinj _ _ _ hj₀₁ hj₀₂ hj₁₂)
    (hinj _ _ _ hk₀₁ hk₀₂ hk₁₂)
  exact ⟨π, hπ 0, hπ 1, hπ 2⟩

/-- **Exchangeability of the triple terms.** For a field energy invariant under a permutation `π`
of the constraints and a law of the old rows invariant under `π`, the expected pair average of
the triple term of `(k₁, k₂, k₃)` equals that of `(π k₁, π k₂, π k₃)`. -/
theorem integral_replicaPairAverage_pairTripleKernel_perm {t : ℝ} {V : (Fin M → ℝ) → ℝ}
    (w : ℝ → ℝ → ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (π : Equiv.Perm (Fin M)) (hV : ∀ S, V (S ∘ π) = V S)
    (hP : Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    (f : (R → PerceptronSpin N) → ℝ) (k₁ k₂ k₃ : Fin M) :
    ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω k₁ k₂ k₃) ∂smartPathDisorder Pold v =
      ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f fun r => (σ r).1)
        (pairTripleKernel w t ω (π k₁) (π k₂) (π k₃)) ∂smartPathDisorder Pold v :=
  integral_replicaPairAverage_smartPathPerm π (measurePreserving_smartPathDisorderPerm v π hP)
    (measurePreserving_smartPathStatePerm π) (smartPathFieldEnergy_perm π hV t)
    (fun ω a b => pairTripleKernel_perm w t π ω k₁ k₂ k₃ a b) f

/-- **(5.20) and the count of the distinct triples.** For a two-body potential, any coefficient
`c`, exchangeable old rows and three distinct constraints `j₀, j₁, j₂`, the constraint sum of
the derivative differs from `c² M (M - 1) (M - 2)` times the expected pair average `C` of the
triple term of `(j₀, j₁, j₂)` by at most `c² M² · 2 n² D² ν_t(|f|)`. -/
theorem abs_sum_integral_replicaPairAverage_pairFieldPartial_sub_le {t : ℝ}
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    let ν (ω : SmartPathDisorder N M) :=
      (smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω)
    let F (σ : R → SmartPathState N M) := f fun r => (σ r).1
    let P := smartPathDisorder Pold v
    |∑ k, ∫ ω, replicaPairAverage (ν ω) F (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂P -
        c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) *
          ∫ ω, replicaPairAverage (ν ω) F (pairTripleKernel w t ω j₀ j₁ j₂) ∂P| ≤
      c ^ 2 * (M : ℝ) ^ 2 * (2 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν ω) ∂P) := by
  intro ν F P
  have hprob (ω : SmartPathDisorder N M) : IsProbabilityMeasure (ν ω) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy (hu.toField (M := M) c).measurable
      (hu.toField c).le ω t
  have hE := measurable_smartPathFieldEnergy (N := N) (hu.toField (M := M) c).measurable t
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFm : Measurable F := measurable_spin_only f
  have hFb (σ : R → SmartPathState N M) : |F σ| ≤ C := hC _
  set A := ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν ω) ∂P
  set B := 2 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 * A
  set T : Fin M → Fin M → Fin M → ℝ := fun k₁ k₂ k₃ =>
    ∫ ω, replicaPairAverage (ν ω) F (pairTripleKernel w t ω k₁ k₂ k₃) ∂P with hT
  have hTint (k₁ k₂ k₃ : Fin M) : Integrable
      (fun ω => replicaPairAverage (ν ω) F (pairTripleKernel w t ω k₁ k₂ k₃)) P :=
    integrable_replicaPairAverage_tilted_of_bound hE hprob
      (U := fun ω a b => pairTripleKernel w t ω k₁ k₂ k₃ a b)
      (measurable_pairTripleKernel_joint hu.measurable_partial t k₁ k₂ k₃)
      (fun ω a b => abs_pairTripleKernel_le hu.abs_partial_le t ω k₁ k₂ k₃ a b) hFm hFb
  have hTb (k₁ k₂ k₃ : Fin M) : |T k₁ k₂ k₃| ≤ B :=
    abs_integral_replicaPairAverage_tilted_le hE hprob
      (U := fun ω a b => pairTripleKernel w t ω k₁ k₂ k₃ a b)
      (fun ω a b => abs_pairTripleKernel_le hu.abs_partial_le t ω k₁ k₂ k₃ a b) hFm hFb
  have hM : 3 ≤ M := by
    have h := Finset.card_le_univ ({j₀, j₁, j₂} : Finset (Fin M))
    rwa [Finset.card_insert_of_notMem (by simp [h₀₁, h₀₂]), Finset.card_pair h₁₂,
      Fintype.card_fin] at h
  -- The kernel `U_k` is `c²` times the double sum of the triple terms.
  have hk (k : Fin M) :
      ∫ ω, replicaPairAverage (ν ω) F (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂P =
        c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k, T k k₂ k₃ := by
    have hpt (ω : SmartPathDisorder N M) :
        replicaPairAverage (ν ω) F (smartPathFieldKernel (pairFieldPartial c w) t ω k) =
          c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
            replicaPairAverage (ν ω) F (pairTripleKernel w t ω k k₂ k₃) := by
      have := hprob ω
      have hm (k₂ k₃ : Fin M) : Measurable (uncurry (pairTripleKernel (N := N) w t ω k k₂ k₃)) :=
        (measurable_pairTripleKernel_joint hu.measurable_partial t k k₂ k₃).comp
          (measurable_const.prodMk measurable_id)
      have hb (k₂ k₃ : Fin M) (a b : SmartPathState N M) :=
        abs_pairTripleKernel_le hu.abs_partial_le t ω k k₂ k₃ a b
      rw [show smartPathFieldKernel (pairFieldPartial c w) t ω k = fun a b =>
          c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
            pairTripleKernel w t ω k k₂ k₃ a b from
          funext₂ (smartPathFieldKernel_pairFieldPartial c w t ω k),
        replicaPairAverage_const_mul,
        replicaPairAverage_finset_sum _ hFm hFb _ (K := M * D ^ 2)
          (U := fun k₂ a b => ∑ k₃ ∈ Finset.univ.erase k, pairTripleKernel w t ω k k₂ k₃ a b)
          (fun k₂ _ => by exact Finset.measurable_sum _ fun k₃ _ => hm k₂ k₃)
          (fun k₂ _ a b => (abs_sum_erase_le (fun k₃ => hb k₂ k₃ a b) k).trans_eq
            (by rw [Fintype.card_fin]))]
      congr 1
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      exact replicaPairAverage_finset_sum _ hFm hFb _ (fun k₃ _ => hm k₂ k₃)
        (fun k₃ _ a b => hb k₂ k₃ a b)
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun k₃ _ => hTint k k₂ k₃]
    congr 1
    exact Finset.sum_congr rfl fun k₂ _ => integral_finsetSum _ fun k₃ _ => hTint k k₂ k₃
  -- The terms with three distinct indices all equal the term of `(j₀, j₁, j₂)`.
  have hinner (k k₂ : Fin M) (hk₂ : k₂ ∈ Finset.univ.erase k) :
      ∑ k₃ ∈ Finset.univ.erase k, T k k₂ k₃ = T k k₂ k₂ + ((M : ℝ) - 2) * T j₀ j₁ j₂ := by
    rw [← Finset.add_sum_erase _ _ hk₂]
    congr 1
    have hdist (k₃ : Fin M) (hk₃ : k₃ ∈ (Finset.univ.erase k).erase k₂) :
        T k k₂ k₃ = T j₀ j₁ j₂ := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk₂ hk₃
      obtain ⟨π, h0, h1, h2⟩ := exists_perm_triple h₀₁ h₀₂ h₁₂ (Ne.symm hk₂) (Ne.symm hk₃.2)
        (Ne.symm hk₃.1)
      have := integral_replicaPairAverage_pairTripleKernel_perm (t := t) w v π
        (pairFieldEnergy_comp_perm c u π) (hP π) f j₀ j₁ j₂
      rw [h0, h1, h2] at this
      exact this.symm
    rw [Finset.sum_congr rfl hdist, Finset.sum_const, Finset.card_erase_of_mem hk₂,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega)]
    norm_num
  have hsum : ∑ k, ∫ ω, replicaPairAverage (ν ω) F
      (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂P -
        c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T j₀ j₁ j₂ =
      c ^ 2 * ∑ k, ∑ k₂ ∈ Finset.univ.erase k, T k k₂ k₂ := by
    simp only [hk, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (hinner k)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast
    ring
  rw [hsum, abs_mul, abs_of_nonneg (sq_nonneg c), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg c)
  refine (Finset.sum_le_sum fun k _ => abs_sum_erase_le (fun k₂ => hTb k k₂ k₂) k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **(5.22).** For a two-body potential, exchangeable old rows and three distinct constraints,
the derivative term `I = (1/N) ∑_k ν_t(f pd(U_k))` of the V-statistics smart path at the book's
`c = 1/N` (the repository's `1/(N + 1)`) differs from `α³ C`, `α = M/N` and `C` the expected
pair average of the triple term of `(j₀, j₁, j₂)` (the book's `C_{1,2}` (5.21)), by at most
`(K/N) ν_t(|f|)` with `K = 8 n² D² α²`. -/
theorem abs_inv_mul_sum_integral_replicaPairAverage_pairFieldPartial_sub_le {t : ℝ}
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hP : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {j₀ j₁ j₂ : Fin M} (h₀₁ : j₀ ≠ j₁) (h₀₂ : j₀ ≠ j₂) (h₁₂ : j₁ ≠ j₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    let ν (ω : SmartPathDisorder N M) := (smartPathBase N M).tilted
      (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω)
    let F (σ : R → SmartPathState N M) := f fun r => (σ r).1
    let P := smartPathDisorder Pold v
    |1 / ((N : ℝ) + 1) * ∑ k, ∫ ω, replicaPairAverage (ν ω) F
          (smartPathFieldKernel (pairFieldPartial (1 / ((N : ℝ) + 1)) w) t ω k) ∂P -
        ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 *
          ∫ ω, replicaPairAverage (ν ω) F (pairTripleKernel w t ω j₀ j₁ j₂) ∂P| ≤
      8 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
        ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν ω) ∂P := by
  intro ν F P
  have h := abs_sum_integral_replicaPairAverage_pairFieldPartial_sub_le (t := t) hu
    (1 / ((N : ℝ) + 1)) v hP h₀₁ h₀₂ h₁₂ f
  have hprob (ω : SmartPathDisorder N M) : IsProbabilityMeasure (ν ω) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy
      (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable (hu.toField _).le ω t
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hT0 := abs_integral_replicaPairAverage_tilted_le
    (measurable_smartPathFieldEnergy (N := N)
      (hu.toField (M := M) (1 / ((N : ℝ) + 1))).measurable t)
    hprob (P := P) (U := fun ω a b => pairTripleKernel w t ω j₀ j₁ j₂ a b)
    (fun ω a b => abs_pairTripleKernel_le hu.abs_partial_le t ω j₀ j₁ j₂ a b)
    (measurable_spin_only f) (C := C) fun σ => hC _
  dsimp only at h
  set c := 1 / ((N : ℝ) + 1) with hc
  set X := ∑ k, ∫ ω, replicaPairAverage (ν ω) F
    (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂P
  set T0 := ∫ ω, replicaPairAverage (ν ω) F (pairTripleKernel w t ω j₀ j₁ j₂) ∂P
  set B := 2 * (Fintype.card R : ℝ) ^ 2 * D ^ 2 *
    ∫ ω, ∫ σ, |F σ| ∂(Measure.pi fun _ : R => ν ω) ∂P
  have hc0 : 0 ≤ c := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM : (3 : ℝ) ≤ M := by
    have h := Finset.card_le_univ ({j₀, j₁, j₂} : Finset (Fin M))
    rw [Finset.card_insert_of_notMem (by simp [h₀₁, h₀₂]), Finset.card_pair h₁₂,
      Fintype.card_fin] at h
    exact_mod_cast h
  have hMc : (M : ℝ) / ((N : ℝ) + 1) = M * c := by rw [hc, mul_one_div]
  have hsplit : c * X - (M * c) ^ 3 * T0 =
      c * (X - c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T0) -
        c ^ 3 * (3 * (M : ℝ) ^ 2 - 2 * M) * T0 := by ring
  rw [hMc, hsplit]
  calc |c * (X - c ^ 2 * ((M : ℝ) * (M - 1) * (M - 2)) * T0) -
        c ^ 3 * (3 * (M : ℝ) ^ 2 - 2 * M) * T0|
      ≤ c * (c ^ 2 * (M : ℝ) ^ 2 * B) + c ^ 3 * (3 * (M : ℝ) ^ 2) * B := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hc0]
          exact mul_le_mul_of_nonneg_left h hc0
        · rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by nlinarith))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hT0
            (abs_nonneg _) (by positivity)
    _ = _ := by ring

end SpinGlasses
