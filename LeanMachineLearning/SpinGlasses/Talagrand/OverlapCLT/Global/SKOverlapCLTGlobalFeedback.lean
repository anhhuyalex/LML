/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalClassify
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalCounting
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalInterface
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Perturbation

/-!
# The feedback term of the global recurrence (Talagrand, Eqs. (1.327)-(1.328))

Lemma 1.10.2 expresses the leading cavity term as a signed sum over the replica pairs `j` of the
averages `ν₂(F⁻ (R⁻_j - q))` of the product `F⁻` of the truncated block overlaps against one
truncated overlap. This file replaces the truncated overlaps by full overlaps (`O(k+1)`),
classifies each average with `SKOverlapCLTGlobalClassify.lean` and sums the classification with the
counts of `SKOverlapCLTGlobalCounting.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Truncated to full overlaps for a product of blocks and one more overlap.** The average of
the product of the block overlaps against the overlap `(x, y)`, computed with the first `N` sites,
differs from the full average by `O(m+2)` for `m` blocks. -/
theorem sk_global_trunc_to_full_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R B : Type*} [Fintype R] [Fintype B] (ca da : B → R) (hca : ∀ u, ca u ≠ da u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ (N : ℕ) (x y : R), x ≠ y →
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let ν₂ : ((R → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ ∂(Measure.pi fun _ : R => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    |ν₂ (fun σ => (∏ u : B, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
          (σ (ca u) v.castSucc : ℝ) * (σ (da u) v.castSucc : ℝ) - q)) *
        ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N, (σ x v.castSucc : ℝ) * (σ y v.castSucc : ℝ) - q)) -
      ν₂ (fun σ => (∏ u : B, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (ca u) v : ℝ) * (σ (da u) v : ℝ) - q)) *
        ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1), (σ x v : ℝ) * (σ y v : ℝ) - q))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card B + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_overlap_prod_full_sub_truncated_uniform hΘ (κ := B ⊕ Unit)
    (ι := fun _ => Unit) (fun _ _ => (1 : ℝ))
  refine ⟨C, hC0, fun β h q hx N x y hxy => ?_⟩
  intro Esk ν₂
  have key := hC β h q hx N R (fun j _ => Sum.elim ca (fun _ => x) j)
    (fun j _ => Sum.elim da (fun _ => y) j)
    (fun j _ => by cases j <;> simp [hca, hxy]) _ rfl _ _ (fun _ _ => rfl) fun _ _ => rfl
  rw [abs_sub_comm]
  simpa only [Fintype.prod_sum_type, univ_unique, prod_singleton, sum_singleton, one_mul,
    Sum.elim_inl, Sum.elim_inr, Fintype.card_sum, Fintype.card_unit, add_assoc,
    one_add_one_eq_two] using key

/-- **The classification of `𝔼 ∏_u (R⁻_{ca u, da u} - q) (R⁻_{xy} - q)`** for the overlaps `R⁻` of
the first `N` sites. Let `t` be the indicator of the replicas of the blocks `{ca u, da u}` and `s`
the indicator of the blocks, as a function of two replicas. The average is
`ν_{m+1} + ((t x + t y) B² + s x y A²) ν_{m-1} / (N+1) + O(m+2)`, where `m` is the number of blocks;
this is the classification of the full overlaps, `sk_overlap_blocks_uniform`. -/
theorem sk_truncated_overlap_blocks_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) {R B : Type*} [Fintype R] [Fintype B] (ca da : B → R)
    (hinj : Function.Injective (Sum.elim ca da)) {x y : R} (hxy : x ≠ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ) (t : R → ℝ) (s : R → R → ℝ),
      (∀ u, t (ca u) = 1 ∧ t (da u) = 1) → (∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0) →
      (∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1) →
      (∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0) →
      ∀ (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = skEnergy% N β h →
      ∀ (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ),
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ (ν : ℕ → ℝ), (∀ j, ν j = ∫ g, (((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q) ^ j
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ qh α A2 B2 : ℝ, qh = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 →
      α = qh - 2 * q + 1 → A2 = α / (1 - β ^ 2 * α) / (N + 1 : ℝ) →
      B2 = (q - qh) * (1 + β ^ 2 * (α / (1 - β ^ 2 * α))) /
        (1 - β ^ 2 * (1 - 4 * q + 3 * qh)) / (N + 1 : ℝ) →
      |(∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, (∏ u : B, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
            (σ (ca u) v.castSucc : ℝ) * (σ (da u) v.castSucc : ℝ) - q)) *
          ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N, (σ x v.castSucc : ℝ) * (σ y v.castSucc : ℝ) - q)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        (ν (Fintype.card B + 1) + ((t x + t y) * B2 + s x y * A2) * ν (Fintype.card B - 1))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card B + 2 : ℕ) : ℝ) / 2) := by
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_global_trunc_to_full_uniform hΘ ca da
    fun u => (Sum.elim_injective.1 hinj).2.2 u u
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_overlap_blocks_uniform hΘ ca da hinj hxy
  refine ⟨C₁ + C₂, add_pos hC₁0 hC₂0, fun β h q hx N t s ht1 ht0 hs1 hs0 E hE bmean hb ν hν qh α
    A2 B2 hqh hα hA hB => ?_⟩
  have ht z : (if ∃ u, z = ca u ∨ z = da u then (1 : ℝ) else 0) = t z := by
    split_ifs with hz
    · obtain ⟨u, rfl | rfl⟩ := hz
      exacts [(ht1 u).1.symm, (ht1 u).2.symm]
    · exact (ht0 z fun u => not_or.1 fun hu => hz ⟨u, hu⟩).symm
  have hs : (if ∃ u, (x = ca u ∧ y = da u) ∨ (x = da u ∧ y = ca u) then (1 : ℝ) else 0) =
      s x y := by
    split_ifs with hz
    · obtain ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hz
      exacts [(hs1 u).1.symm, (hs1 u).2.symm]
    · exact (hs0 x y fun u => not_or.1 fun hu => hz ⟨u, hu⟩).symm
  obtain rfl := funext fun g => funext (hb g)
  obtain rfl := funext hν
  subst hE hB hA hα hqh
  have h1 := hC₁ β h q hx N x y hxy
  have h2 := hC₂ β h q hx N
  simp only [ht, hs] at h2
  simp only [mul_comm (∏ u : B, _)] at h1 ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (add_div _ _ _).symm)

/-- **The feedback sum of the global recurrence** (Eqs. (1.327)-(1.328)): the signed sum over the
replica pairs of Lemma 1.10.2 equals
`β²(1-4q+3q̂) ν_k + (k-1)(β²(q̂-q²) A² + 2β²(2q+q²-3q̂) B²) ν_{k-2}/(N+1)` up to `O(k+1)`, where
`ν_j = 𝔼 T^j`. -/
theorem sk_global_feedback_eval_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ⊕ V ≃ Fin n) (p : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    let bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun g i =>
      ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (Esk g))
    let Tg : (FinPairs (N + 1) → ℝ) → ℝ := fun g =>
      ((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q
    let qh : ℝ := ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1
    let α : ℝ := qh - 2 * q + 1
    let ν₂ : ((Option (Option (Fin n)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f =>
      ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : Option (Option (Fin n)) => Measure.count.tilted (Esk g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let ν : ℕ → ℝ := fun j =>
      ∫ g, Tg g ^ j ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
    let B2 : ℝ := (q - qh) * (1 + β ^ 2 * (α / (1 - β ^ 2 * α))) /
      (1 - β ^ 2 * (1 - 4 * q + 3 * qh)) / (N + 1 : ℝ)
    let A2 : ℝ := α / (1 - β ^ 2 * α) / (N + 1 : ℝ)
    |∑ j : SKCavityReplicaPair n, skCavityReplicaPairWeight n j *
        (skCavityBCoef β q qh (skCavityReplicaPairCoincidences (e (.inl p)) (e (.inr p)) j) *
          ν₂ (fun σ => (∏ u : {u // u ≠ p}, ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
              (σ (some (some (e (.inl u.val)))) v.castSucc : ℝ) *
                (σ (some (some (e (.inr u.val)))) v.castSucc : ℝ) - q)) *
            ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
              (σ (skCavityReplicaPairMap j).1 v.castSucc : ℝ) *
                (σ (skCavityReplicaPairMap j).2 v.castSucc : ℝ) - q))) -
      (β ^ 2 * (1 - 4 * q + 3 * qh) * ν (Fintype.card V) +
        ((Fintype.card V - 1 : ℕ) : ℝ) * (β ^ 2 * (qh - q ^ 2) * A2 +
          2 * β ^ 2 * (2 * q + q ^ 2 - 3 * qh) * B2) * ν (Fintype.card V - 2))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2) := by
  have hinj : Function.Injective fun r => some (some (e r)) :=
    (Option.some_injective _).comp ((Option.some_injective _).comp e.injective)
  choose C hC0 hC using fun j : SKCavityReplicaPair n => sk_truncated_overlap_blocks_uniform hΘ
    (fun u : {u // u ≠ p} => some (some (e (.inl u.val)))) (fun u => some (some (e (.inr u.val))))
    (injective_sumElim_subtype hinj _) (skCavityReplicaPair_ne j)
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  refine ⟨(∑ j, |skCavityReplicaPairWeight n j| * (A₀ * C j)) + 1, add_pos_of_nonneg_of_pos
    (sum_nonneg fun j _ => by have := hC0 j; positivity) one_pos, fun β h q hx N => ?_⟩
  intro Esk bmean Tg qh α ν₂ ν B2 A2
  let t : Option (Option (Fin n)) → ℝ := fun z => match z with
    | some (some r) => 1 - (if r = e (.inl p) ∨ r = e (.inr p) then 1 else 0)
    | _ => 0
  let s : Option (Option (Fin n)) → Option (Option (Fin n)) → ℝ := fun z z' => match z, z' with
    | some (some r), some (some r') =>
        if r ≠ e (.inl p) ∧ r ≠ e (.inr p) ∧ r' = blockPartner e r then 1 else 0
    | _, _ => 0
  have hj j := hC j β h q hx N t s (fun u => by simp [t, u.property])
    (fun z hz => by
      rcases z with _ | _ | r
      · rfl
      · rfl
      · have hr := (exists_block_iff e p r).not.1 (by simpa [not_or] using hz)
        simp only [t, ite_eq_left (not_not.1 hr), sub_self])
    (fun u => by simp [s, u.property, blockPartner])
    (fun z z' hz => by
      rcases z with _ | _ | r <;> rcases z' with _ | _ | r' <;> try rfl
      exact ite_eq_right ((exists_block_pair_iff e p r r').not.1 (by
        simpa [not_or] using hz)))
    _ rfl bmean (fun _ _ => rfl) ν (fun _ => rfl) qh α A2 B2 rfl rfl rfl rfl
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨p⟩
  have hcard : Fintype.card {u : V // u ≠ p} = Fintype.card V - 1 := Set.card_ne_eq p
  rw [hcard, Nat.sub_add_cancel hV, Nat.sub_sub, one_add_one_eq_two,
    show Fintype.card V - 1 + 2 = Fintype.card V + 1 by omega] at hj
  have hcount := sk_count_feedback (by simpa [two_mul] using (Fintype.card_congr e).symm) hV
    (e.injective.ne Sum.inl_ne_inr) β q qh _ (blockPartner_spec e p) t (fun _ => rfl) rfl rfl s
    (fun _ _ => rfl) (fun _ => rfl) rfl (ν (Fintype.card V)) (ν (Fintype.card V - 2)) A2 B2
  have hb c : |skCavityBCoef β q qh c| ≤ A₀ := by
    rw [skCavityBCoef_def, abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact (mul_le_of_le_one_right (sq_nonneg β) (abs_skCavityBUnscaled_le (fixedPoint_mem_Icc
      (hΘ.fixedPoint hx)) (integral_tanh_pow_mem_Icc (by decide) _) c)).trans (hbd hx).1
  have key := abs_sum_mul_le_div univ (skCavityReplicaPairWeight n) _ (fun j => A₀ * C j)
    (D := ((N : ℝ) + 1) ^ (((Fintype.card V + 1 : ℕ) : ℝ) / 2)) fun j _ => by
      rw [mul_div_assoc]
      exact (abs_mul _ _).trans_le (mul_le_mul
        (hb (skCavityReplicaPairCoincidences (e (.inl p)) (e (.inr p)) j)) (hj j) (abs_nonneg _)
        hA₀0.le)
  rw [← hcount, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact key.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end SpinGlasses
