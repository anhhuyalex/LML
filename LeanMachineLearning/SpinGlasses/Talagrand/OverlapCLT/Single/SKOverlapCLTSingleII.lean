/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTLiveMoments
import LeanMachineLearning.ForMathlib.Data.Sym.Sym2
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductExpansion
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# The evaluation of the term II (Talagrand, Eq. (1.319))

The truncated increment against the truncated product is replaced by the full increment against
the full product (the book's "as usual" step), and the full average is then evaluated by the
live-replica `T`-expansion: unmatched replicas contribute `O(k+1)` and each replica that is the
last fresh replica of a single factor with the label of the leading one contributes
`A²/(N+1)` times the product of the other factors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Truncated versus full increment against a product.** Adding the increment as one more
factor of `sk_overlap_prod_sub_truncated_le`: the full average of `Inc · ∏ U_b` and the truncated
one differ by `O(k+1)`, uniformly in the temperature range. -/
theorem sk_inc_prod_full_trunc_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {B : Type*} [Fintype B] (c : B → Bool × Bool → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ (N n : ℕ) (A Bb : B → Bool × Bool → Fin n) (X Y : Bool → Fin n),
      (∀ b i, A b i ≠ Bb b i) → (∀ i₁ i₂, X i₁ ≠ Y i₂) →
      ∀ (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
        (∀ Φ, ν Φ = ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, Φ σ
          ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      |ν (fun σ => (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
          ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1), (σ (X i.1) v : ℝ) * (σ (Y i.2) v : ℝ) - q)) *
        ∏ b, ∑ i, c b i * ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
          (σ (A b i) v : ℝ) * (σ (Bb b i) v : ℝ) - q)) -
      ν (fun σ => (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
          ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N, (σ (X i.1) v.castSucc : ℝ) * (σ (Y i.2) v.castSucc : ℝ) -
            q)) *
        ∏ b, ∑ i, c b i * ((N + 1 : ℝ)⁻¹ * ∑ v : Fin N,
          (σ (A b i) v.castSucc : ℝ) * (σ (Bb b i) v.castSucc : ℝ) - q))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card B + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_overlap_prod_full_sub_truncated_uniform hΘ
    (κ := Option B) (ι := fun _ => Bool × Bool)
    (fun j i => j.elim ((if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1)) (c · i))
  refine ⟨C, hC0, fun β h q hx N n A Bb X Y hAB hXY ν hν => ?_⟩
  have h1 := hC β h q hx N (Fin n) (fun j i => j.elim (X i.1) (A · i))
    (fun j i => j.elim (Y i.2) (Bb · i)) (by rintro (_ | b) i; exacts [hXY _ _, hAB b i])
    _ rfl _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Fintype.prod_option, Option.elim, Fintype.card_option] at h1
  rw [hν, hν]
  exact h1

/-- **Summing the per-replica statements of (1.319).** Suppose that `Y ℓ` is within `e` of `c` times
the sum of `D u` over the `u ∈ M` with `f u = ℓ`, that `f` maps `M` into `L`, and that each `D u` is
within `δ` of `D'`. Then the sum of `Y` over `L` is within `|L| e + |M| |c| δ` of `|M| c D'`. -/
private theorem abs_sum_sub_card_mul_le_of_fiberwise {ι κ : Type*} [DecidableEq ι] {L : Finset ι}
    {M : Finset κ} {f : κ → ι} (hf : ∀ u ∈ M, f u ∈ L) {Y : ι → ℝ} {D : κ → ℝ} {c D' e δ : ℝ}
    (hY : ∀ ℓ ∈ L, |Y ℓ - c * ∑ u ∈ M with f u = ℓ, D u| ≤ e) (hD : ∀ u ∈ M, |D u - D'| ≤ δ) :
    |∑ ℓ ∈ L, Y ℓ - M.card * (c * D')| ≤ L.card * e + M.card * (|c| * δ) := by
  have h1 : ∑ ℓ ∈ L, Y ℓ - M.card * (c * D') =
      ∑ ℓ ∈ L, (Y ℓ - c * ∑ u ∈ M with f u = ℓ, D u) + ∑ u ∈ M, c * (D u - D') := by
    simp only [sum_sub_distrib, ← mul_sum, sum_fiberwise_of_maps_to hf, sum_const, nsmul_eq_mul]
    ring
  rw [h1, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ hY)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun u hu => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg c)

/-- **An increment against the other factors: which replicas contribute.** Let `p` be a leading
single factor and all factors single or global. For a replica `ℓ` other than the two replicas of
`p`, the average of the increment
`(R(a p, ℓ) - R(p₁, ℓ)) - (R(a p, *) - R(p₁, *))` times `∏_{j ≠ p} U j` equals the limiting
variance `A²` of the pair component, divided by `N+1`, times the average of `∏_{j ≠ p, u} U j`,
summed over the single factors `u ≠ p` with the label of `p` whose last fresh replica is `ℓ`, up to
`O(k+1)`. There is at most one such `u`. The replicas are embedded by `e` in an arbitrary finite
index type `T`; the increment uses `e none` for `*`. -/
theorem sk_single_inc_mul_prod_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J T : Type*} [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype T]
    (L S : J → Bool) (hnp : ∀ j, S j = false) (p : J)
    (a b : J → R) {e : Option (R ⊕ (J ⊕ J)) → T} (he : Function.Injective e) (ℓ : R ⊕ (J ⊕ J))
    (hℓ1 : ℓ ≠ .inl (a p)) (hℓ2 : ℓ ≠ .inr (.inl p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ) (qhat : ℝ)
      (U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ), E = skEnergy% N β h →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
      U = skReplicaOverlapStat% (N + 1) N q L S a b →
      |(∫ g, ∫ σ : T → Fin (N + 1) → ℤˣ,
          (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
            ((N + 1 : ℝ)⁻¹ * ∑ v,
              (σ (e (if i.1 then some (.inl (a p)) else some (.inr (.inl p)))) v : ℝ) *
              (σ (e (if i.2 then some ℓ else none)) v : ℝ) - q)) *
          ∏ j ∈ univ.erase p, U j (fun r => σ (e (some r)))
          ∂(Measure.pi fun _ : T => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        skPairLimitVariance β q qhat / (N + 1 : ℝ) *
          ∑ u ∈ univ.erase p with (L u = true ∧ a u = a p) ∧ .inr (.inr u) = ℓ,
            ∫ g, ∫ σ : T → Fin (N + 1) → ℤˣ,
              ∏ j ∈ (univ.erase p).erase u, U j (fun r => σ (e (some r)))
              ∂(Measure.pi fun _ : T => Measure.count.tilted (E g))
              ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
        C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let _ : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Equiv.injective _)
  let c : J → Bool × Bool → ℝ := fun j i =>
    (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
    (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  let A : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if L j && i.1 then .inl (a j) else .inr (.inl j)
  let B : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if S j && i.2 then .inl (b j) else .inr (.inr j)
  obtain ⟨C, hC0, hC⟩ := sk_live_inc_mul_prod_uniform hΘ (K := ↥(univ.erase p))
    (fun k => c k) (fun k i => e (some (A k i))) (fun k i => e (some (B k i)))
    (fun t => e (if t then some (.inl (a p)) else some (.inr (.inl p))))
    (fun t => e (if t then some ℓ else none))
    (fun k i => he.ne ((Option.some_injective _).ne
      (flagged_pair_ne (a k) (b k) k.val (L k) (S k) (fun _ hs => by simp [hnp] at hs) i)))
    (fun i₁ i₂ => he.ne (by cases i₁ <;> cases i₂ <;> simp [hℓ1.symm, hℓ2.symm]))
    (fun k => if (L k = true ∧ a k = a p) ∧ .inr (.inr k.val) = ℓ then 1 else 0) (fun k => by
      have hk := ne_of_mem_erase k.property
      cases hL : L k <;> simp [he.eq_iff, Fintype.sum_prod_type, A, B, c, hnp, hL, hk,
        eq_comm (b := ℓ), and_comm])
  refine ⟨C, hC0, fun β h q hx N E qhat U hE hqhat hU => ?_⟩
  have hU' : ∀ (j : J) (σ : T → Fin (N + 1) → ℤˣ), ∑ i, c j i * ((N + 1 : ℝ)⁻¹ *
      ∑ v, (σ (e (some (A j i))) v : ℝ) * (σ (e (some (B j i))) v : ℝ) - q) =
      U j fun r => σ (e (some r)) := fun j σ => by
    rw [hU]
    exact sum_centered_pairs_eq_fresh_overlap (fun (s : Fin (N + 1) → ℤˣ) v => (s v : ℝ))
      (fun r => σ (e (some r))) (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have h1 := hC β h q hx N E qhat hE hqhat
  have hcard : Fintype.card ↥(univ.erase p) + 2 = Fintype.card J + 1 := by
    rw [Fintype.card_coe, ← card_univ, ← card_erase_add_one (mem_univ p)]
  simp only [hU', hcard, fun σ : T → Fin (N + 1) → ℤˣ =>
      prod_coe_sort (univ.erase p) fun j => U j fun r => σ (e (some r)),
    fun (k : ↥(univ.erase p)) (σ : T → Fin (N + 1) → ℤˣ) =>
      prod_univ_erase_coe (univ.erase p) k fun j => U j fun r => σ (e (some r))] at h1
  rw [sum_filter]
  refine le_trans (le_of_eq ?_) h1
  congr 3
  exact (sum_coe_sort (univ.erase p) _).symm.trans (sum_congr rfl fun k _ => (boole_mul _ _).symm)

/-- **A double difference of overlap averages as one average.** Let `J x y` be the average of
`F · O(σ x, σ y)` over the replicas `Option P`, where `F` uses the replicas `some r` only. The
double difference of `J` over two pairs of labels in `P` is the average of the signed sum of the
four values of `O`, times `F`, over replicas indexed by `Fin n`, for any enumeration `e` of `P`. -/
theorem sk_double_difference_eq_replica_average (N : ℕ) (β h : ℝ) {P : Type*} [Fintype P] {n : ℕ}
    (e : P ≃ Fin n) (F : (P → Fin (N + 1) → ℤˣ) → ℝ)
    (O : (Fin (N + 1) → ℤˣ) → (Fin (N + 1) → ℤˣ) → ℝ) (X Y : Bool → P)
    (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ) (hE : E = skEnergy% N β h)
    (J : Option P → Option P → ℝ)
    (hJ : ∀ x y, J x y = ∫ g, ∫ σ, F (fun r => σ (some r)) * O (σ x) (σ y)
      ∂(Measure.pi fun _ : Option P => Measure.count.tilted (E g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) :
    J (some (X true)) (some (Y true)) - J (some (X false)) (some (Y true)) -
        (J (some (X true)) (some (Y false)) - J (some (X false)) (some (Y false))) =
      ∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
        (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
          O (σ (e (X i.1))) (σ (e (Y i.2)))) * F (fun r => σ (e r))
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted (E g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  subst hE
  let ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun Φ =>
    ∫ g, ∫ σ, Φ σ ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have hJ' : ∀ x y : P, J (some x) (some y) =
      ν fun σ => F (fun r => σ (e r)) * O (σ (e x)) (σ (e y)) := fun x y => by
    rw [hJ]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    exact (integral_pi_comp_injective _ (Option.some_injective _)
      (fun ρ : P → Fin (N + 1) → ℤˣ => F ρ * O (ρ x) (ρ y))
      (measurable_of_finite _).aestronglyMeasurable).trans (integral_pi_comp_equiv e _)
  obtain ⟨hadd, hsmul, -, -⟩ := sk_replica_avg_calculus N n β h ν fun _ => rfl
  let Λ : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) →ₗ[ℝ] ℝ := ⟨⟨ν, hadd⟩, hsmul⟩
  have hcomb (A B C D) : ν A - ν B - (ν C - ν D) = ν (A - B - (C - D)) :=
    (by simp only [map_sub] : Λ A - Λ B - (Λ C - Λ D) = Λ (A - B - (C - D)))
  simp only [hJ', hcomb]
  refine congrArg ν (funext fun σ => ?_)
  simp only [Pi.sub_apply, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false]
  ring

/-- **The truncated term II summand is the full one, up to `O(k+1)`.** For a replica `ℓ` other
than the leading label and its fresh partner, the fresh-language increment of the feedback
theorem equals the average over `Fin n` live replicas of the truncated increment against the
truncated product, and differs from the full-site version by `O(k+1)`. -/
theorem sk_single_Y_conv_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hnp : ∀ j, S j = false) (p : J)
    (a b : J → R) (n : ℕ) (e : Option (R ⊕ (J ⊕ J)) ≃ Fin n) (ℓ : R ⊕ (J ⊕ J))
    (hℓ1 : ℓ ≠ .inl (a p)) (hℓ2 : ℓ ≠ .inr (.inl p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ I : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ,
      (∀ x y, I x y = ∫ g, ∫ σ : Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ,
        (∏ j ∈ univ.erase p,
            (skReplicaOverlapStat% N N q L S a b) j fun r v => σ (some (some r)) v.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ y v.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) =>
          Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |(I (some (some (.inl (a p)))) (some (some ℓ)) -
        I (some (some (.inr (.inl p)))) (some (some ℓ)) -
        (I (some (some (.inl (a p)))) (some none) -
          I (some (some (.inr (.inl p)))) (some none))) -
      ∫ g, ∫ σ : Fin n → Fin (N + 1) → ℤˣ,
        (∑ i : Bool × Bool, (if i.1 then (1 : ℝ) else -1) * (if i.2 then 1 else -1) *
          ((N + 1 : ℝ)⁻¹ * ∑ v : Fin (N + 1),
            (σ (e (if i.1 then some (.inl (a p)) else some (.inr (.inl p)))) v : ℝ) *
            (σ (e (if i.2 then some ℓ else none)) v : ℝ) - q)) *
        ∏ j ∈ univ.erase p, (skReplicaOverlapStat% (N + 1) N q L S a b) j (fun r => σ (e (some r)))
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let c : J → Bool × Bool → ℝ := fun j i =>
    (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
    (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  let A : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if L j && i.1 then .inl (a j) else .inr (.inl j)
  let B : J → Bool × Bool → R ⊕ (J ⊕ J) := fun j i =>
    if S j && i.2 then .inl (b j) else .inr (.inr j)
  let X : Bool → Option (R ⊕ (J ⊕ J)) := fun t =>
    if t then some (.inl (a p)) else some (.inr (.inl p))
  let Y : Bool → Option (R ⊕ (J ⊕ J)) := fun t => if t then some ℓ else none
  obtain ⟨C, hC0, hC⟩ := sk_inc_prod_full_trunc_uniform hΘ fun k : ↥(univ.erase p) => c k
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  intro I hI
  let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
  let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
  have hU : ∀ (j : J) (σ : Fin n → Fin (N + 1) → ℤˣ), ∑ i, c j i * ((N + 1 : ℝ)⁻¹ *
      ∑ v, (σ (e (some (A j i))) v : ℝ) * (σ (e (some (B j i))) v : ℝ) - q) =
      U j fun r => σ (e (some r)) := fun j σ =>
    sum_centered_pairs_eq_fresh_overlap (fun (s : Fin (N + 1) → ℤˣ) v => (s v : ℝ))
      (fun r => σ (e (some r))) (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have hV : ∀ (j : J) (σ : Fin n → Fin (N + 1) → ℤˣ), ∑ i, c j i * ((N + 1 : ℝ)⁻¹ *
      ∑ v : Fin N, (σ (e (some (A j i))) v.castSucc : ℝ) *
        (σ (e (some (B j i))) v.castSucc : ℝ) - q) =
      V j fun r v => σ (e (some r)) v.castSucc := fun j σ =>
    sum_centered_pairs_eq_fresh_overlap (fun (s : Fin N → ℤˣ) v => (s v : ℝ))
      (fun r v => σ (e (some r)) v.castSucc) (a j) (b j) j (L j) (S j) (N + 1 : ℝ)⁻¹ q
  have h1 := hC β h q hx N n (fun k i => e (some (A k i))) (fun k i => e (some (B k i)))
    (fun t => e (X t)) (fun t => e (Y t))
    (fun k i => e.injective.ne ((Option.some_injective _).ne
      (flagged_pair_ne (a k) (b k) k.val (L k) (S k) (fun _ hs => by simp [hnp] at hs) i)))
    (fun i₁ i₂ => e.injective.ne (by
      cases i₁ <;> cases i₂ <;> simp [X, Y, hℓ1.symm, hℓ2.symm])) _ fun _ => rfl
  have hcard : Fintype.card ↥(univ.erase p) + 2 = Fintype.card J + 1 := by
    rw [Fintype.card_coe, ← card_univ, ← card_erase_add_one (mem_univ p)]
  simp only [hU, hV, hcard, fun σ : Fin n → Fin (N + 1) → ℤˣ =>
      prod_coe_sort (univ.erase p) fun j => U j fun r => σ (e (some r)),
    fun σ : Fin n → Fin (N + 1) → ℤˣ =>
      prod_coe_sort (univ.erase p) fun j => V j fun r v => σ (e (some r)) v.castSucc] at h1
  rw [abs_sub_comm] at h1
  refine (congrArg (fun x => |x - _|) ?_).trans_le h1
  exact sk_double_difference_eq_replica_average N β h e
    (fun ρ => ∏ j ∈ univ.erase p, V j fun r v => ρ (some r) v.castSucc)
    (fun s t => (N + 1 : ℝ)⁻¹ * ∑ v : Fin N, (s v.castSucc : ℝ) * (t v.castSucc : ℝ) - q)
    X Y _ rfl I hI

/-- **One summand of the term II.** The double difference of the truncated averages for a
replica `ℓ` other than the leading label and its fresh partner is the limiting
variance `A²` of the pair component, divided by `N + 1`, times
the average of the full product without `p` and `u`, summed over the single factors `u ≠ p` with
the label of `p` whose last fresh replica is `ℓ`, up to `O(k+1)`. -/
private theorem sk_single_Y_eval_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hnp : ∀ j, S j = false) (p : J) (a b : J → R) (ℓ : R ⊕ (J ⊕ J))
    (hℓ1 : ℓ ≠ .inl (a p)) (hℓ2 : ℓ ≠ .inr (.inl p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ I : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ,
      (∀ x y, I x y = ∫ g, ∫ σ : Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ,
        (∏ j ∈ univ.erase p,
            (skReplicaOverlapStat% N N q L S a b) j fun r v => σ (some (some r)) v.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ y v.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) =>
          Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ qhat : ℝ,
        ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
    |(I (some (some (.inl (a p)))) (some (some ℓ)) -
        I (some (some (.inr (.inl p)))) (some (some ℓ)) -
        (I (some (some (.inl (a p)))) (some none) -
          I (some (some (.inr (.inl p)))) (some none))) -
      skPairLimitVariance β q qhat / (N + 1 : ℝ) *
        ∑ u ∈ univ.erase p with (L u = true ∧ a u = a p) ∧ .inr (.inr u) = ℓ,
          ν fun σ => ∏ j ∈ (univ.erase p).erase u,
            (skReplicaOverlapStat% (N + 1) N q L S a b) j σ| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let e := Fintype.equivFin (Option (R ⊕ (J ⊕ J)))
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_single_Y_conv_uniform hΘ L S hnp p a b _ e ℓ hℓ1 hℓ2
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_single_inc_mul_prod_uniform hΘ L S hnp p a b e.injective ℓ hℓ1 hℓ2
  refine ⟨C₁ + C₂, add_pos hC₁0 hC₂0, fun β h q hx N I hI ν hν qhat hqhat => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hC₁ β h q hx N I hI) ?_).trans_eq
    (add_div _ _ _).symm)
  convert hC₂ β h q hx N _ qhat _ rfl hqhat rfl using 5
  exact (hν _).trans (integral_congr_ae (ae_of_all _ fun g =>
    (integral_pi_comp_injective _ (e.injective.comp (Option.some_injective _)) _
      (measurable_of_finite _).aestronglyMeasurable).symm))

/-- Combining the two error terms of the hard step (1.319) over the common denominator `Dd`:
`l (E / Dd) + m (c (C₁ / κ)) ≤ (l E + A m C₁ + 1) / Dd` when `c ≤ A / N'` and
`Dd = N' κ` (needed only when `m ≠ 0`). -/
private theorem mul_div_add_mul_mul_div_le {A : ℝ} (l m E C1 c N' Dd κ : ℝ) (hm : 0 ≤ m)
    (hC1 : 0 ≤ C1) (hDd : 0 < Dd) (hκ : 0 < κ) (hN : 0 < N')
    (hDdκ : m ≠ 0 → Dd = N' * κ) (hc : c ≤ A / N') :
    l * (E / Dd) + m * (c * (C1 / κ)) ≤ (l * E + A * m * C1 + 1) / Dd := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [zero_mul, add_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hDd.le
  · have h1 : c * (C1 / κ) ≤ A / N' * (C1 / κ) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hC1 hκ.le)
    have h2 : m * (c * (C1 / κ)) ≤ A * m * C1 / Dd := by
      calc _ ≤ m * (A / N' * (C1 / κ)) := mul_le_mul_of_nonneg_left h1 hm
        _ = _ := by
          rw [hDdκ hm0]
          field_simp
    calc l * (E / Dd) + _ ≤ l * (E / Dd) + A * m * C1 / Dd := add_le_add le_rfl h2
      _ ≤ _ := by
        rw [← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hDd.le

/-- **The hard step (1.319).** The term II of the single-factor feedback equals
`(|cls| - 1)` times `A²/(N+1)` times the truncated product over the factors other than the
leading one and a reference member `u₀` of its class, up to `O(k+1)`; here
`A²` is `skPairLimitVariance`. The constant is chosen before the temperature, the
field and the site count. -/
theorem sk_cavity_single_II_eval_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hnp : ∀ j, S j = false) (p : J) (hLp : L p = true)
    (a b : J → R) (u₀ : J)
    (href : ((Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ, V = skReplicaOverlapStat% N N q L S a b →
      ∀ I : Option (Option (R ⊕ (J ⊕ J))) → Option (Option (R ⊕ (J ⊕ J))) → ℝ,
      (∀ x y, I x y = ∫ g, ∫ σ : Option (Option (R ⊕ (J ⊕ J))) → Fin (N + 1) → ℤˣ,
        (∏ j ∈ univ.erase p, V j fun r v => σ (some (some r)) v.castSucc) *
          ((N + 1 : ℝ)⁻¹ * ((fun v : Fin N => (σ x v.castSucc : ℝ)) ⬝ᵥ
            fun v : Fin N => (σ y v.castSucc : ℝ)) - q)
        ∂(Measure.pi fun _ : Option (Option (R ⊕ (J ⊕ J))) =>
          Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ qhat : ℝ,
        ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat →
    |∑ l ∈ univ.filter (fun l : R ⊕ (J ⊕ J) =>
          l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)),
        (I (some (some (.inl (a p)))) (some (some l)) -
          I (some (some (.inr (.inl p)))) (some (some l)) -
          (I (some (some (.inl (a p)))) (some none) -
            I (some (some (.inr (.inl p)))) (some none))) -
      (((univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1 : ℕ) : ℝ) *
        (skPairLimitVariance β q qhat / (N + 1 : ℝ)) *
        ∫ g, ∫ σ : R ⊕ (J ⊕ J) → Fin (N + 1) → ℤˣ,
          ∏ j ∈ (univ.erase p).erase u₀, V j (fun r v => σ r v.castSucc)
          ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let Q := R ⊕ (J ⊕ J)
  let Lset : Finset Q := univ.filter fun l => l ≠ .inl (a p) ∧ l ≠ .inr (.inl p) ∧ l ≠ .inr (.inr p)
  let M : Finset J := {u ∈ univ.erase p | L u = true ∧ a u = a p}
  have hM : M = (univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p := by
    simp only [M, hnp, true_and, filter_erase]
  choose E hE0 hE using fun l : {l : Q // l ≠ .inl (a p) ∧ l ≠ .inr (.inl p)} =>
    sk_single_Y_eval_uniform hΘ L S hnp p a b l.val l.property.1 l.property.2
  obtain ⟨C1, hC10, hC1⟩ := sk_fresh_prod_full_trunc_uniform hΘ L S a b
    (fun j _ hs => by simp [hnp j] at hs) ((univ.erase p).erase u₀)
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hE1 : 0 ≤ ∑ l, E l := sum_nonneg fun l _ => (hE0 l).le
  refine ⟨Lset.card * ∑ l, E l + A₀ * M.card * C1 + 1, by positivity, ?_⟩
  rintro β h q hx N V rfl I hI qhat hqhat
  let ν : ((Q → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun f => ∫ g, ∫ σ, f σ
    ∂(Measure.pi fun _ : Q => Measure.count.tilted ((skEnergy% N β h) g))
    ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  let U : J → (Q → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
  have hc := div_one_sub_sq_mul_div_bounds (N := N) (one_pos.trans_le hA₀)
    (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint (hΘ.fixedPoint hx)) (hbd hx).2
  rw [hqhat, ← skPairLimitVariance_def] at hc
  have hmem : ∀ u ∈ M, u ≠ p ∧ L u = true ∧ a u = a p := fun u hu => by simpa [M] using hu
  have hsum := abs_sum_sub_card_mul_le_of_fiberwise (L := Lset) (M := M)
    (f := fun u => (.inr (.inr u) : Q)) (fun u hu => mem_filter.2 ⟨mem_univ _, Sum.inr_ne_inl,
      fun h => Sum.inr_ne_inl (Sum.inr.inj h),
      fun h => (hmem u hu).1 (Sum.inr.inj (Sum.inr.inj h))⟩)
    (D := fun u => ν fun σ => ∏ j ∈ (univ.erase p).erase u, U j σ)
    (c := skPairLimitVariance β q qhat / (N + 1 : ℝ))
    (fun l hl => by
      obtain ⟨h1, h2, -⟩ := (mem_filter.1 hl).2
      have h3 := (hE ⟨l, h1, h2⟩ β h q hx N I hI ν (fun _ => rfl) qhat hqhat).trans
        (div_le_div_of_nonneg_right (single_le_sum (fun l _ => (hE0 l).le) (mem_univ _))
          (by positivity))
      dsimp only at h3
      rwa [← filter_filter] at h3)
    (fun u hu => by
      have hu₀ := hmem u₀ (hM ▸ href ⟨u, hM ▸ hu⟩)
      obtain ⟨hup, hLu, hau⟩ := hmem u hu
      exact (congrArg (|· - _|) (integral_congr_ae (ae_of_all _ fun g =>
        integral_fresh_overlap_prod_erase_eq _ (fun (s : Fin (N + 1) → ℤˣ) v => (s v : ℝ))
        (N + 1 : ℝ)⁻¹ q a b L S _ (mem_erase.2 ⟨hup, mem_univ u⟩) (mem_erase.2
          ⟨hu₀.1, mem_univ u₀⟩) (hLu.trans hu₀.2.1.symm) (by rw [hnp, hnp])
        (fun _ => hau.trans hu₀.2.2.symm) fun hs => by simp [hnp u] at hs))).trans_le
          (hC1 β h q hx N))
  rw [abs_of_nonneg hc.1] at hsum
  rw [show (univ.filter _).card - 1 = M.card by
    rw [hM, card_erase_of_mem (by simp [hLp, hnp])], mul_assoc]
  exact hsum.trans <| mul_div_add_mul_mul_div_le _ _ _ C1 _ ((N : ℝ) + 1) _ _ (Nat.cast_nonneg _)
    hC10.le (by positivity) (by positivity) (by positivity) (fun hm => by
      obtain ⟨u, hu⟩ := card_ne_zero.1 (Nat.cast_ne_zero.1 hm)
      exact rpow_card_erase_erase p u₀ (hmem u₀ (hM ▸ href ⟨u, hM ▸ hu⟩)).1 N) hc.2

end SpinGlasses
