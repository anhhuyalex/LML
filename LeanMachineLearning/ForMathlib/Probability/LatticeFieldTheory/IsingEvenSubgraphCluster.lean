/-
Copyright (c) 2026 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingEvenSubgraphLimit
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.LogTranscendental

/-!
# The free energy per site of the even subgraphs of the periodic lattice

The sum `E_L` of `z ^ #B` over the even subgraphs `B` of the torus `(ℤ/L)^d` is the high
temperature series of the zero field Ising model. There is one series `G` with integer
coefficients such that `E_L = G ^ (L ^ d)` up to order `N` for all `L > 2 N`.

## Main results

* `Ising.exists_torus_free_energy`: the series `G`.
* `Ising.sq_map_torus_free_energy`: modulo two, `G ^ 2 = (1 + z ^ 2) ^ d Φ (z / (1 + z ^ 2))` for
  the walk exponential `Φ` of the lattice.
* `Ising.transcendental_log_torus_free_energy`: in dimension at least two, the logarithm of `G`
  is transcendental over `ℚ(z)`.
* `Ising.transcendental_finitelyManyDenominators_log_torus_free_energy`: it is even transcendental
  over the series with finitely many denominator primes.
* `Ising.trdeg_adjoin_insert_log_torus_free_energy`: adjoining it to its derivatives raises the
  transcendence degree by one.
* `Ising.eval_log_torus_free_energy_ne_zero_of_coeff_mem_compositum`: and over the compositum of
  those series with any field of constants.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma C.1 and Proposition 4.2. The proof here
  uses periodic boundary conditions and holds in every dimension.
-/

public section

open Finset PowerSeries
open scoped LaurentSeries RatFunc

namespace Ising

-- the Möbius transform of a set function
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

-- the vertices met by a set of edges `(a, i)` from `a` to `a + s i`
local macro "𝕍[" s:term ", " B:term "]" : term =>
  `(Finset.image Prod.fst $B ∪ Finset.image (fun e ↦ e.1 + $s e.2) $B)

-- the weight of a set of edges: one if it is even and zero otherwise
local macro "𝕨[" s:term "]" : term =>
  `(fun B : Finset (_ × _) ↦
    @ite ℚ (∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + $s e.2 = v}))
      (Classical.propDecidable _) 1 0)

-- the sum of the weights of the subsets
local macro "𝔼[" s:term ", " W:term "]" : term =>
  `(∑ S ∈ Finset.powerset $W, PowerSeries.monomial (Finset.card S) (𝕨[$s] S))

-- `z` times the logarithmic derivative of that sum
local macro "ℍ[" s:term ", " W:term "]" : term =>
  `(PowerSeries.X * PowerSeries.derivative (R := ℚ) 𝔼[$s, $W] *
    PowerSeries.invOfUnit 𝔼[$s, $W] 1)

-- a set of edges which does not split into two sets without common vertices
local macro "ℂ[" s:term ", " U:term "]" : term =>
  `(∀ A B, A ∪ B = $U → Disjoint 𝕍[$s, A] 𝕍[$s, B] → A = ∅ ∨ B = ∅)

-- the connected sets of at most `m` edges through the origin
local macro "𝕆[" s:term ", " m:term "]" : term =>
  `(@Finset.filter _ (fun U : Finset (_ × _) ↦ U.Nonempty ∧ ℂ[$s, U] ∧ Finset.card U ≤ $m ∧
    (0 : _) ∈ 𝕍[$s, U]) (Classical.decPred _) Finset.univ)

section Cayley

variable {Γ Γ' ι : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Γ'] [DecidableEq Γ']
  [DecidableEq ι] (s : ι → Γ) (s' : ι → Γ')

omit [DecidableEq ι] in
private lemma constantCoeff_sum (W : Finset (Γ × ι)) : constantCoeff 𝔼[s, W] = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, map_sum, sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [coeff_monomial, ite_eq_right]
    exact fun h ↦ hS (card_eq_zero.1 h.symm)
  · simp

omit [DecidableEq ι] in
private lemma X_mul_derivative_eq (W : Finset (Γ × ι)) :
    X * derivative (R := ℚ) 𝔼[s, W] = 𝔼[s, W] * ℍ[s, W] := by
  rw [mul_left_comm, mul_invOfUnit _ 1 (by rw [constantCoeff_sum, Units.val_one]), mul_one]

omit [DecidableEq ι] in
/-- A vertex which no edge of the set meets has degree zero. -/
private lemma degree_eq_zero {B : Finset (Γ × ι)} {v : Γ} (hv : v ∉ 𝕍[s, B]) :
    #{e ∈ B | e.1 = v} = 0 ∧ #{e ∈ B | e.1 + s e.2 = v} = 0 := by
  rw [mem_union, not_or, mem_image, mem_image] at hv
  exact ⟨card_eq_zero.2 (filter_eq_empty_iff.2 fun e he h ↦ hv.1 ⟨e, he, h⟩),
    card_eq_zero.2 (filter_eq_empty_iff.2 fun e he h ↦ hv.2 ⟨e, he, h⟩)⟩

/-- The weight is multiplicative over sets without common vertices. -/
private lemma weight_union {A B : Finset (Γ × ι)} (h : Disjoint 𝕍[s, A] 𝕍[s, B]) :
    𝕨[s] (A ∪ B) = 𝕨[s] A * 𝕨[s] B := by
  classical
  have hAB : Disjoint A B := disjoint_left.2 fun e hA hB ↦
    disjoint_left.1 h (mem_union_left _ (mem_image_of_mem _ hA))
      (mem_union_left _ (mem_image_of_mem _ hB))
  have hdeg (v : Γ) : #{e ∈ A ∪ B | e.1 = v} + #{e ∈ A ∪ B | e.1 + s e.2 = v} =
      (#{e ∈ A | e.1 = v} + #{e ∈ A | e.1 + s e.2 = v}) +
        (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v}) := by
    rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hAB),
      card_union_of_disjoint (disjoint_filter_filter hAB)]
    ring
  have hiff : (∀ v, Even (#{e ∈ A ∪ B | e.1 = v} + #{e ∈ A ∪ B | e.1 + s e.2 = v})) ↔
      (∀ v, Even (#{e ∈ A | e.1 = v} + #{e ∈ A | e.1 + s e.2 = v})) ∧
        ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v}) := by
    rw [← forall_and]
    refine forall_congr' fun v ↦ ?_
    rw [hdeg]
    by_cases hv : v ∈ 𝕍[s, A]
    · have hB := degree_eq_zero s (disjoint_left.1 h hv)
      simp [hB.1, hB.2]
    · have hA := degree_eq_zero s hv
      simp [hA.1, hA.2]
  refine (if_congr hiff rfl rfl).trans ?_
  by_cases h1 : ∀ v, Even (#{e ∈ A | e.1 = v} + #{e ∈ A | e.1 + s e.2 = v}) <;>
    by_cases h2 : ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + s e.2 = v}) <;>
    simp only [h1, h2, implies_true, and_self, and_false, false_and, ite_true, ite_false, mul_one,
      mul_zero]

/-- **Only small connected sets of edges contribute** to the `m`-th coefficient. -/
private lemma moebius_eq_zero (m : ℕ) {U : Finset (Γ × ι)}
    (hU : ¬(U.Nonempty ∧ ℂ[s, U] ∧ #U ≤ m)) : μ̂[fun W ↦ coeff m ℍ[s, W], U] = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hm : #U ≤ m
  swap
  · refine moebius_coeff_eq_zero_of_lt_card (w := 𝕨[s]) (by simp)
      (X_mul_derivative_eq s) (not_le.1 hm)
  obtain ⟨A, B, rfl, hAB, hA, hB⟩ : ∃ A B, A ∪ B = U ∧ Disjoint 𝕍[s, A] 𝕍[s, B] ∧
      A.Nonempty ∧ B.Nonempty := by
    have hc : ¬ℂ[s, U] := fun hc ↦ hU ⟨hne, hc, hm⟩
    push Not at hc
    exact hc
  have hdis : Disjoint A B := disjoint_left.2 fun e h1 h2 ↦
    disjoint_left.1 hAB (mem_union_left _ (mem_image_of_mem _ h1))
      (mem_union_left _ (mem_image_of_mem _ h2))
  refine moebius_eq_zero_of_union hdis hA hB fun S hS T hT ↦ ?_
  have hsub {S A : Finset (Γ × ι)} (h : S ⊆ A) : 𝕍[s, S] ⊆ 𝕍[s, A] :=
    union_subset_union (image_subset_image h) (image_subset_image h)
  rw [← map_add]
  refine congrArg _ (coeff_logDeriv_union (w := 𝕨[s]) (by simp) (X_mul_derivative_eq s)
    (hdis.mono hS hT) fun S' hS' T' hT' ↦ ?_)
  exact weight_union s (hAB.mono (hsub (hS'.trans hS)) (hsub (hT'.trans hT)))

/-- The weight is unchanged by a map of vertices which preserves the steps and is injective on the
vertices of the set. -/
private lemma weight_image {U S : Finset (Γ × ι)} (τ : Γ → Γ')
    (hinj : ∀ x ∈ 𝕍[s, U], ∀ y ∈ 𝕍[s, U], τ x = τ y → x = y)
    (hstep : ∀ e ∈ U, τ (e.1 + s e.2) = τ e.1 + s' e.2) (hS : S ⊆ U) :
    𝕨[s'] (S.image (Prod.map τ id)) = 𝕨[s] S := by
  classical
  have hmem₁ {e : Γ × ι} (he : e ∈ S) : e.1 ∈ 𝕍[s, U] :=
    mem_union_left _ (mem_image_of_mem _ (hS he))
  have hmem₂ {e : Γ × ι} (he : e ∈ S) : e.1 + s e.2 ∈ 𝕍[s, U] :=
    mem_union_right _ (mem_image_of_mem (fun e ↦ e.1 + s e.2) (hS he))
  have hinjE : Set.InjOn (Prod.map τ (id : ι → ι)) S := fun a ha b hb h ↦
    Prod.ext (hinj _ (hmem₁ ha) _ (hmem₁ hb) (congrArg Prod.fst h)) (congrArg (fun x ↦ x.2) h)
  have hsub : 𝕍[s, S] ⊆ 𝕍[s, U] :=
    union_subset_union (image_subset_image hS) (image_subset_image hS)
  have hdeg (v : Γ) (hv : v ∈ 𝕍[s, U]) :
      #{e ∈ S.image (Prod.map τ id) | e.1 = τ v} +
        #{e ∈ S.image (Prod.map τ id) | e.1 + s' e.2 = τ v} =
        #{e ∈ S | e.1 = v} + #{e ∈ S | e.1 + s e.2 = v} := by
    rw [filter_image, filter_image, card_image_of_injOn, card_image_of_injOn]
    · refine congrArg₂ _ (congrArg _ (filter_congr fun e he ↦ ?_))
        (congrArg _ (filter_congr fun e he ↦ ?_))
      · exact ⟨hinj _ (hmem₁ he) _ hv, fun h ↦ congrArg τ h⟩
      · rw [Prod.map_fst, Prod.map_snd, id_eq, ← hstep e (hS he)]
        exact ⟨hinj _ (hmem₂ he) _ hv, fun h ↦ congrArg τ h⟩
    all_goals exact hinjE.mono fun e he ↦ (mem_filter.1 he).1
  refine if_congr ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩ rfl rfl
  · by_cases hv : v ∈ 𝕍[s, U]
    · exact hdeg v hv ▸ h (τ v)
    · have h0 := degree_eq_zero s (B := S) fun hS' ↦ hv (hsub hS')
      simp [h0.1, h0.2]
  · by_cases hv : v ∈ 𝕍[s', S.image (Prod.map τ id)]
    · have hV : 𝕍[s', S.image (Prod.map τ id)] = 𝕍[s, S].image τ := by
        rw [image_union, image_image, image_image, image_image, image_image]
        exact congrArg₂ _ rfl (image_congr fun e he ↦ (hstep e (hS he)).symm)
      rw [hV, mem_image] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [hdeg x (hsub hx)]
      exact h x
    · have h0 := degree_eq_zero s' hv
      simp [h0.1, h0.2]

/-- **Transport of the contributions** along a map of vertices which preserves the steps and is
injective on the vertices of the set. -/
private lemma transport {U : Finset (Γ × ι)} (τ : Γ → Γ') (hinj : ∀ x ∈ 𝕍[s, U], ∀ y ∈ 𝕍[s, U], τ
  x = τ y → x = y)
    (hstep : ∀ e ∈ U, τ (e.1 + s e.2) = τ e.1 + s' e.2) (m : ℕ) :
    #(U.image (Prod.map τ id)) = #U ∧ 𝕍[s', U.image (Prod.map τ id)] = 𝕍[s, U].image τ ∧
      (ℂ[s, U] → ℂ[s', U.image (Prod.map τ id)]) ∧
      μ̂[fun W ↦ coeff m ℍ[s', W], U.image (Prod.map τ id)] =
        μ̂[fun W ↦ coeff m ℍ[s, W], U] := by
  classical
  have hV {S : Finset (Γ × ι)} (hS : S ⊆ U) :
      𝕍[s', S.image (Prod.map τ id)] = 𝕍[s, S].image τ := by
    rw [image_union, image_image, image_image, image_image, image_image]
    exact congrArg₂ _ rfl (image_congr fun e he ↦ (hstep e (hS he)).symm)
  have hmem₁ {e : Γ × ι} (he : e ∈ U) : e.1 ∈ 𝕍[s, U] :=
    mem_union_left _ (mem_image_of_mem _ he)
  have hmem₂ {e : Γ × ι} (he : e ∈ U) : e.1 + s e.2 ∈ 𝕍[s, U] :=
    mem_union_right _ (mem_image_of_mem (fun e ↦ e.1 + s e.2) he)
  have hinjE : Set.InjOn (Prod.map τ (id : ι → ι)) U := fun a ha b hb h ↦
    Prod.ext (hinj _ (hmem₁ ha) _ (hmem₁ hb) (congrArg Prod.fst h)) (congrArg (fun x ↦ x.2) h)
  have hw : ∀ S ⊆ U, 𝕨[s'] (S.image (Prod.map τ id)) = 𝕨[s] S :=
    fun S hS ↦ weight_image s s' τ hinj hstep hS
  refine ⟨card_image_of_injOn hinjE, hV subset_rfl, fun hc A B hAB hdis ↦ ?_,
    moebius_image hinjE fun S hS ↦ ?_⟩
  · have hA : {e ∈ U | Prod.map τ id e ∈ A}.image (Prod.map τ id) = A := by
      rw [← filter_image (p := fun x ↦ x ∈ A), filter_mem_eq_inter, inter_eq_right, ← hAB]
      exact subset_union_left
    have hB : {e ∈ U | Prod.map τ id e ∈ B}.image (Prod.map τ id) = B := by
      rw [← filter_image (p := fun x ↦ x ∈ B), filter_mem_eq_inter, inter_eq_right, ← hAB]
      exact subset_union_right
    have hU : {e ∈ U | Prod.map τ id e ∈ A} ∪ {e ∈ U | Prod.map τ id e ∈ B} = U := by
      rw [← filter_or, filter_true_of_mem]
      exact fun e he ↦ mem_union.1 (hAB ▸ mem_image_of_mem _ he)
    have h := hc _ _ hU (disjoint_left.2 fun x hxA hxB ↦ by
      refine disjoint_left.1 hdis (?_ : τ x ∈ 𝕍[s', A]) (?_ : τ x ∈ 𝕍[s', B])
      · rw [← hA, hV (filter_subset _ _)]
        exact mem_image_of_mem _ hxA
      · rw [← hB, hV (filter_subset _ _)]
        exact mem_image_of_mem _ hxB)
    refine h.imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [← hA, h, image_empty]
    · rw [← hB, h, image_empty]
  · have hE : 𝔼[s', S.image (Prod.map τ id)] = 𝔼[s, S] :=
      partition_image (hinjE.mono (coe_subset.2 hS)) fun T hT ↦ hw T (hT.trans hS)
    rw [hE]

/-- The `m`-th coefficient of a finite Cayley multigraph is its order times the sum over the
connected sets of edges at the origin. -/
private lemma coeff_eq_card_mul [Fintype Γ] [Fintype ι] (m : ℕ) :
    coeff m ℍ[s, (univ : Finset (Γ × ι))] = Fintype.card Γ *
      ∑ U ∈ 𝕆[s, m],
        μ̂[fun W ↦ coeff m ℍ[s, W], U] / (#(𝕍[s, U]) : ℚ) := by
  classical
  set T : Finset (Finset (Γ × ι)) := {U | U.Nonempty ∧ ℂ[s, U] ∧ #U ≤ m} with hT
  set f : Finset (Γ × ι) → ℚ := fun U ↦ μ̂[fun W ↦ coeff m ℍ[s, W], U] / (#(𝕍[s, U]) : ℚ) with hf
  have h1 : coeff m ℍ[s, (univ : Finset (Γ × ι))] = ∑ U ∈ T, ∑ v ∈ 𝕍[s, U], f U := by
    rw [eq_sum_moebius (fun W ↦ coeff m ℍ[s, W]) univ, powerset_univ, hT, sum_filter]
    refine sum_congr rfl fun U _ ↦ ?_
    split_ifs with h
    · have hV : #(𝕍[s, U]) ≠ 0 := card_ne_zero.2 ((h.1.image _).mono subset_union_left)
      rw [sum_const, nsmul_eq_mul, hf, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hV)]
    · exact moebius_eq_zero s m h
  -- translations carry the sets at the origin to the sets at `v`
  have h2 (v : Γ) : ∑ U ∈ T with v ∈ 𝕍[s, U], f U = ∑ U ∈ T with (0 : Γ) ∈ 𝕍[s, U], f U := by
    have key (u : Γ) (U : Finset (Γ × ι)) (hU : U ∈ T) :
        U.image (Prod.map (· + u) id) ∈ T ∧
          𝕍[s, U.image (Prod.map (· + u) id)] = 𝕍[s, U].image (· + u) ∧
          f (U.image (Prod.map (· + u) id)) = f U := by
      have h := transport s s (U := U) (· + u) (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun e _ ↦ add_right_comm _ _ _) m
      rw [hT, mem_filter] at hU ⊢
      refine ⟨⟨mem_univ _, hU.2.1.image _, h.2.2.1 hU.2.2.1, h.1 ▸ hU.2.2.2⟩, h.2.1, ?_⟩
      rw [hf]
      simp only [h.2.1, h.2.2.2, card_image_of_injective _ (add_left_injective u)]
    have hinv (u u' : Γ) (huu : u + u' = 0) (U : Finset (Γ × ι)) :
        (U.image (Prod.map (· + u) id)).image (Prod.map (· + u') id) = U := by
      have h : Set.EqOn (Prod.map (· + u') id ∘ Prod.map (· + u) id) (fun e : Γ × ι ↦ e) U :=
        fun e _ ↦ Prod.ext (show e.1 + u + u' = e.1 by rw [add_assoc, huu, add_zero]) rfl
      rw [image_image, image_congr h, image_id']
    refine sum_nbij' (fun U ↦ U.image (Prod.map (· + -v) id))
      (fun U ↦ U.image (Prod.map (· + v) id)) (fun U hU ↦ ?_) (fun U hU ↦ ?_)
      (fun U _ ↦ hinv _ _ (neg_add_cancel v) U) (fun U _ ↦ hinv _ _ (add_neg_cancel v) U)
      (fun U hU ↦ (key _ U (mem_filter.1 hU).1).2.2.symm)
    · rw [mem_filter] at hU ⊢
      refine ⟨(key _ U hU.1).1, ?_⟩
      rw [(key _ U hU.1).2.1]
      exact mem_image.2 ⟨v, hU.2, add_neg_cancel v⟩
    · rw [mem_filter] at hU ⊢
      refine ⟨(key _ U hU.1).1, ?_⟩
      rw [(key _ U hU.1).2.1]
      exact mem_image.2 ⟨0, hU.2, zero_add v⟩
  rw [h1, sum_comm' (t' := univ) (s' := fun v ↦ {U ∈ T | v ∈ 𝕍[s, U]}) (by simp)]
  rw [sum_congr rfl fun v _ ↦ h2 v, sum_const, card_univ, nsmul_eq_mul, hT, filter_filter]
  refine congrArg _ (sum_congr (Finset.ext fun U ↦ ?_) fun _ _ ↦ rfl)
  simp only [mem_filter, mem_univ, true_and, and_assoc]

/-- A map of vertices which preserves the steps and fixes the origin, and can be undone on the
vertices of a set at the origin, carries it to a set at the origin with the same contribution. -/
private lemma image_mem_origin [Fintype Γ] [Fintype Γ'] [Fintype ι] {m : ℕ} {U : Finset (Γ × ι)}
    (hU : U ∈ 𝕆[s, m]) (τ : Γ → Γ') (τ' : Γ' → Γ) (h0 : τ 0 = 0)
    (hback : ∀ x ∈ 𝕍[s, U], τ' (τ x) = x) (hstep : ∀ e ∈ U, τ (e.1 + s e.2) = τ e.1 + s' e.2) :
    U.image (Prod.map τ id) ∈ 𝕆[s', m] ∧
      μ̂[fun W ↦ coeff m ℍ[s', W], U.image (Prod.map τ id)] /
          (#(𝕍[s', U.image (Prod.map τ id)]) : ℚ) =
        μ̂[fun W ↦ coeff m ℍ[s, W], U] / (#(𝕍[s, U]) : ℚ) ∧
      (U.image (Prod.map τ id)).image (Prod.map τ' id) = U := by
  simp only [mem_filter, mem_univ, true_and] at hU ⊢
  obtain ⟨hne, hc, hm, hmem⟩ := hU
  have hinj : ∀ x ∈ 𝕍[s, U], ∀ y ∈ 𝕍[s, U], τ x = τ y → x = y :=
    fun x hx y hy h ↦ by rw [← hback x hx, ← hback y hy, h]
  have h := transport s s' τ hinj hstep m
  have hcard : #(𝕍[s', U.image (Prod.map τ id)]) = #(𝕍[s, U]) :=
    (congrArg Finset.card h.2.1).trans (card_image_of_injOn fun x hx y hy e ↦
      hinj x (mem_coe.1 hx) y (mem_coe.1 hy) e)
  refine ⟨⟨hne.image _, h.2.2.1 hc, h.1.le.trans hm, h.2.1 ▸ mem_image.2 ⟨0, hmem, h0⟩⟩,
    congrArg₂ (fun (x : ℚ) (n : ℕ) ↦ x / n) h.2.2.2 hcard, ?_⟩
  have hEq : Set.EqOn (Prod.map τ' id ∘ Prod.map τ id) (fun e : Γ × ι ↦ e) U := fun e he ↦
    Prod.ext (hback _ (mem_union_left _ (mem_image_of_mem _ he))) rfl
  rw [image_image, image_congr hEq, image_id']

end Cayley
section Torus

variable {d : ℕ}

-- the unit steps of the torus of side `L`
local macro "𝕖[" d:term ", " L:term "]" : term =>
  `(fun i ↦ (Pi.single i 1 : Fin $d → ZMod $L))

-- the even subgraph series of the torus of side `L`, with coefficients in `R`
local macro "𝔈[" d:term ", " L:term ", " R:term "]" : term =>
  `(∑ B : Finset ((Fin $d → ZMod $L) × Fin $d) with
      ∀ v, Even (#{e ∈ B | e.1 = v} + #{e ∈ B | e.1 + Pi.single e.2 1 = v}),
    (PowerSeries.X : PowerSeries $R) ^ #B)

-- the closed walks of length `k` of the lattice `ℤ ^ d`
local macro "𝔚[" d:term ", " k:term "]" : term =>
  `(Finset.card (Finset.filter (fun w : Fin $k → Fin $d × Bool ↦
    ∑ j, (fun p : Fin $d × Bool ↦ if p.2 then -(Pi.single p.1 1 : Fin $d → ℤ)
      else Pi.single p.1 1) (w j) = 0) Finset.univ))

/-- The vertex `v` is within distance `k` of the origin, coordinatewise. -/
local macro "ℕear[" k:term ", " v:term "]" : term =>
  `(∃ w : _ → ℤ, (∀ j, (w j).natAbs ≤ $k) ∧ $v = fun j ↦ (w j : ZMod _))

/-- An edge with a vertex within distance `k` of the origin has both of its vertices within
distance `k + 1`. -/
private lemma near_succ {L : ℕ} (k : ℕ) (e : (Fin d → ZMod L) × Fin d)
    (h : ℕear[k, e.1] ∨ ℕear[k, e.1 + Pi.single e.2 1]) :
    ℕear[k + 1, e.1] ∧ ℕear[k + 1, e.1 + Pi.single e.2 1] := by
  have hcast (t : ℤ) : (fun j ↦ ((Pi.single e.2 t : Fin d → ℤ) j : ZMod L)) =
      Pi.single e.2 (t : ZMod L) := by
    funext j
    simp [Pi.single_apply, apply_ite (Int.cast (R := ZMod L))]
  have hb (w : Fin d → ℤ) (hw : ∀ j, (w j).natAbs ≤ k) (t : ℤ) (ht : t.natAbs ≤ 1) (j) :
      ((w + Pi.single e.2 t : Fin d → ℤ) j).natAbs ≤ k + 1 := by
    have : ((Pi.single e.2 t : Fin d → ℤ) j).natAbs ≤ 1 := by
      rw [Pi.single_apply]; split_ifs <;> simp [ht]
    exact (Int.natAbs_add_le _ _).trans (add_le_add (hw j) this)
  have hadd (w : Fin d → ℤ) (t : ℤ) :
      (fun j ↦ ((w + Pi.single e.2 t : Fin d → ℤ) j : ZMod L)) =
        (fun j ↦ (w j : ZMod L)) + Pi.single e.2 (t : ZMod L) := by
    rw [← hcast]
    funext j
    simp
  rcases h with ⟨w, hw, h⟩ | ⟨w, hw, h⟩
  · refine ⟨⟨w, fun j ↦ (hw j).trans k.le_succ, h⟩, _, hb w hw 1 le_rfl, ?_⟩
    rw [hadd, h, Int.cast_one]
  · refine ⟨⟨_, hb w hw (-1) le_rfl, ?_⟩, w, fun j ↦ (hw j).trans k.le_succ, h⟩
    rw [hadd, ← h, Int.cast_neg, Int.cast_one, Pi.single_neg, add_neg_cancel_right]

/-- The vertices of a connected set of edges through the origin are close to the origin. -/
private lemma near_of_connected {L : ℕ} {U : Finset ((Fin d → ZMod L) × Fin d)}
    (hc : ℂ[𝕖[d, L], U]) (h0 : (0 : Fin d → ZMod L) ∈ 𝕍[𝕖[d, L], U]) :
    ∀ x ∈ 𝕍[𝕖[d, L], U], ℕear[#U, x] := by
  have hgrow : ∀ k ≤ #U, ∃ A ⊆ U, #A = k ∧ ∀ e ∈ A,
      ℕear[k, e.1] ∧ ℕear[k, e.1 + Pi.single e.2 1] := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, hA, hcard, hnear⟩ := ih (by lia)
      have hmono {v : Fin d → ZMod L} : ℕear[k, v] → ℕear[k + 1, v] :=
        fun ⟨w, hw, h⟩ ↦ ⟨w, fun j ↦ (hw j).trans k.le_succ, h⟩
      obtain ⟨e, heU, heA, he⟩ : ∃ e ∈ U, e ∉ A ∧
          (ℕear[k, e.1] ∨ ℕear[k, e.1 + Pi.single e.2 1]) := by
        have hzero : ℕear[k, (0 : Fin d → ZMod L)] := ⟨0, by simp, by funext j; simp⟩
        have hne : (U \ A).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset hA]; lia
        rcases A.eq_empty_or_nonempty with rfl | hAne
        · simp only [mem_union, mem_image] at h0
          rcases h0 with ⟨e, he, h⟩ | ⟨e, he, h⟩
          exacts [⟨e, he, notMem_empty _, Or.inl (h ▸ hzero)⟩,
            ⟨e, he, notMem_empty _, Or.inr (h ▸ hzero)⟩]
        have hmeet : ¬Disjoint 𝕍[𝕖[d, L], A] 𝕍[𝕖[d, L], U \ A] := fun h ↦
          (hc A (U \ A) (union_sdiff_of_subset hA) h).elim hAne.ne_empty hne.ne_empty
        obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.1 hmeet
        have hx : ℕear[k, x] := by
          simp only [mem_union, mem_image] at hxA
          rcases hxA with ⟨e, he, h⟩ | ⟨e, he, h⟩
          exacts [h ▸ (hnear e he).1, h ▸ (hnear e he).2]
        simp only [mem_union, mem_image, mem_sdiff] at hxB
        rcases hxB with ⟨e, he, h⟩ | ⟨e, he, h⟩
        exacts [⟨e, he.1, he.2, Or.inl (h ▸ hx)⟩, ⟨e, he.1, he.2, Or.inr (h ▸ hx)⟩]
      refine ⟨insert e A, insert_subset heU hA, by rw [card_insert_of_notMem heA, hcard], ?_⟩
      intro e' he'
      rcases mem_insert.1 he' with rfl | he'
      exacts [near_succ k _ he, ⟨hmono (hnear e' he').1, hmono (hnear e' he').2⟩]
  obtain ⟨A, hA, hcard, hnear⟩ := hgrow _ le_rfl
  obtain rfl := eq_of_subset_of_card_le hA hcard.ge
  intro x hx
  simp only [mem_union, mem_image] at hx
  rcases hx with ⟨e, he, h⟩ | ⟨e, he, h⟩
  exacts [h ▸ (hnear e he).1, h ▸ (hnear e he).2]

/-- The smallest representative recovers a small integer. -/
private lemma valMinAbs_intCast {L : ℕ} [NeZero L] {t : ℤ} (ht : 2 * t.natAbs < L) :
    (t : ZMod L).valMinAbs = t := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by constructor <;> lia⟩

-- the change of side through the smallest representatives
local macro "τ[" L:term ", " M:term "]" : term =>
  `(fun (a : _ → ZMod $L) j ↦ ((a j).valMinAbs : ZMod $M))

/-- On the vertices of a small connected set through the origin, the change of side is injective,
preserves the steps and can be undone. -/
private lemma change_side {L M : ℕ} [NeZero L] [NeZero M] {m : ℕ} (hL : 2 * m + 1 < L)
    (hM : 2 * m + 1 < M) {U : Finset ((Fin d → ZMod L) × Fin d)} (hc : ℂ[𝕖[d, L], U])
    (hm : #U ≤ m) (h0 : (0 : Fin d → ZMod L) ∈ 𝕍[𝕖[d, L], U]) :
    (∀ x ∈ 𝕍[𝕖[d, L], U], τ[M, L] (τ[L, M] x) = x) ∧
      ∀ e ∈ U, τ[L, M] (e.1 + Pi.single e.2 1) = τ[L, M] e.1 + Pi.single e.2 1 := by
  have hnear := near_of_connected hc h0
  have hτ (w : Fin d → ℤ) (hw : ∀ j, (w j).natAbs ≤ m) :
      τ[L, M] (fun j ↦ (w j : ZMod L)) = fun j ↦ (w j : ZMod M) := by
    funext j
    dsimp only
    rw [valMinAbs_intCast (by have := hw j; lia)]
  refine ⟨fun x hx ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hnear x hx
    rw [hτ w fun j ↦ (hw j).trans hm]
    funext j
    dsimp only
    rw [valMinAbs_intCast (by have := (hw j).trans hm; lia)]
  obtain ⟨w, hw, h⟩ := hnear e.1 (mem_union_left _ (mem_image_of_mem _ he))
  obtain ⟨w', hw', h'⟩ := hnear (e.1 + Pi.single e.2 1) (mem_union_right _
    (mem_image_of_mem (fun e ↦ e.1 + Pi.single e.2 1) he))
  have hww : w' = w + Pi.single e.2 1 := by
    funext j
    have h1 : ((w' j : ℤ) : ZMod L) =
        ((w j + (Pi.single e.2 1 : Fin d → ℤ) j : ℤ) : ZMod L) := by
      have := congrFun (h'.symm.trans (congrArg (· + Pi.single e.2 1) h)) j
      simpa [Pi.single_apply, apply_ite (Int.cast (R := ZMod L))] using this
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    have h3 : ((Pi.single e.2 1 : Fin d → ℤ) j).natAbs ≤ 1 := by
      rw [Pi.single_apply]; split_ifs <;> simp
    have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2
      (by have := hw j; have := hw' j; lia)
    rw [Pi.add_apply]
    lia
  rw [h', h, hτ w' fun j ↦ (hw' j).trans hm, hτ w fun j ↦ (hw j).trans hm, hww]
  funext j
  simp [Pi.single_apply, apply_ite (Int.cast (R := ZMod M))]

/-- The change of side carries the sets at the origin, with their contributions, to the sets at
the origin. -/
private lemma change_side_mem {L M : ℕ} [NeZero L] [NeZero M] {m : ℕ} (hL : 2 * m + 1 < L)
    (hM : 2 * m + 1 < M) {U : Finset ((Fin d → ZMod L) × Fin d)} (hU : U ∈ 𝕆[𝕖[d, L], m]) :
    U.image (Prod.map τ[L, M] id) ∈ 𝕆[𝕖[d, M], m] ∧
      μ̂[fun W ↦ coeff m ℍ[𝕖[d, M], W], U.image (Prod.map τ[L, M] id)] /
          (#(𝕍[𝕖[d, M], U.image (Prod.map τ[L, M] id)]) : ℚ) =
        μ̂[fun W ↦ coeff m ℍ[𝕖[d, L], W], U] / (#(𝕍[𝕖[d, L], U]) : ℚ) ∧
      (U.image (Prod.map τ[L, M] id)).image (Prod.map τ[M, L] id) = U := by
  have h := hU
  simp only [mem_filter, mem_univ, true_and] at h
  obtain ⟨hback, hstep⟩ := change_side hL hM h.2.1 h.2.2.1 h.2.2.2
  exact image_mem_origin 𝕖[d, L] 𝕖[d, M] hU (τ[L, M]) (τ[M, L]) (by funext j; simp) hback hstep

/-- The contributions of the connected sets at the origin do not depend on the side. -/
private lemma sum_origin_eq {L M : ℕ} [NeZero L] [NeZero M] {m : ℕ} (hL : 2 * m + 1 < L)
    (hM : 2 * m + 1 < M) :
    ∑ U ∈ 𝕆[𝕖[d, L], m], μ̂[fun W ↦ coeff m ℍ[𝕖[d, L], W], U] / (#(𝕍[𝕖[d, L], U]) : ℚ) =
      ∑ U ∈ 𝕆[𝕖[d, M], m], μ̂[fun W ↦ coeff m ℍ[𝕖[d, M], W], U] / (#(𝕍[𝕖[d, M], U]) : ℚ) :=
  sum_bij' (fun U _ ↦ U.image (Prod.map τ[L, M] id)) (fun U _ ↦ U.image (Prod.map τ[M, L] id))
    (fun _ hU ↦ (change_side_mem hL hM hU).1) (fun _ hU ↦ (change_side_mem hM hL hU).1)
    (fun _ hU ↦ (change_side_mem hL hM hU).2.2) (fun _ hU ↦ (change_side_mem hM hL hU).2.2)
    (fun _ hU ↦ (change_side_mem hL hM hU).2.1.symm)

/-- The sum of the weights of the subsets of all edges is the even subgraph series. -/
private lemma sum_weight_univ_eq (L : ℕ) [NeZero L] :
    𝔼[𝕖[d, L], (univ : Finset ((Fin d → ZMod L) × Fin d))] = 𝔈[d, L, ℚ] := by
  classical
  rw [powerset_univ, sum_filter]
  refine sum_congr rfl fun B _ ↦ ?_
  dsimp only
  split_ifs <;> simp [monomial_eq_C_mul_X_pow]

/-- The `m`-th coefficient of the torus of side `L > 2 m + 1` is `L ^ d` times a number which does
not depend on `L`. -/
private lemma exists_coeff_torus_eq (d : ℕ) : ∃ c : ℕ → ℚ, ∀ (m L : ℕ) [NeZero L],
    2 * m + 1 < L →
      coeff m ℍ[𝕖[d, L], (univ : Finset ((Fin d → ZMod L) × Fin d))] = (L ^ d : ℕ) * c m := by
  have (m : ℕ) : NeZero (2 * m + 3) := ⟨by lia⟩
  refine ⟨fun m ↦ ∑ U ∈ 𝕆[𝕖[d, 2 * m + 3], m],
    μ̂[fun W ↦ coeff m ℍ[𝕖[d, 2 * m + 3], W], U] / (#(𝕍[𝕖[d, 2 * m + 3], U]) : ℚ),
    fun m L _ hL ↦ ?_⟩
  refine (coeff_eq_card_mul 𝕖[d, L] m).trans ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact congrArg _ (sum_origin_eq hL (by lia))

/-- The free energy per site, with rational coefficients. -/
private lemma exists_torus_free_energy_rat (d : ℕ) : ∃ F : ℚ⟦X⟧, constantCoeff F = 1 ∧
    ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℚ] - F ^ (L ^ d) := by
  obtain ⟨c, hc⟩ := exists_coeff_torus_eq d
  set g : ℚ⟦X⟧ := mk fun k ↦ c k / k with hg
  have hg0 : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hg, coeff_mk, Nat.cast_zero, div_zero]
  have hF0 : constantCoeff ((exp ℚ).subst g) = 1 :=
    (constantCoeff_subst_of_constantCoeff_zero hg0 _).trans (by simp)
  have hF : derivative (R := ℚ) ((exp ℚ).subst g) =
      (exp ℚ).subst g * mk fun k ↦ c (k + 1) := by
    have hdg : derivative (R := ℚ) g = mk fun k ↦ c (k + 1) := by
      refine PowerSeries.ext fun k ↦ ?_
      rw [hg, coeff_derivative, coeff_mk, coeff_mk, Nat.cast_add_one,
        div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero k)]
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hg0), derivative_exp, hdg]
  refine ⟨(exp ℚ).subst g, hF0, fun N L _ hN ↦ ?_⟩
  rw [← sum_weight_univ_eq]
  set E : ℚ⟦X⟧ := 𝔼[𝕖[d, L], (univ : Finset ((Fin d → ZMod L) × Fin d))] with hE
  have hE0 : constantCoeff E = 1 := constantCoeff_sum 𝕖[d, L] _
  set a : ℚ⟦X⟧ := derivative (R := ℚ) E * invOfUnit E 1 with ha
  have hEa : derivative (R := ℚ) E = E * a := by
    rw [ha, mul_left_comm, mul_invOfUnit E 1 (by rw [hE0, Units.val_one]), mul_one]
  have hpow : derivative (R := ℚ) ((exp ℚ).subst g ^ (L ^ d)) =
      (exp ℚ).subst g ^ (L ^ d) * ((L ^ d : ℕ) * mk fun k ↦ c (k + 1)) := by
    rw [derivative_pow, hF, ← pow_sub_one_mul (pow_ne_zero d (NeZero.ne L))
      ((exp ℚ).subst g)]
    ring
  refine X_pow_dvd_sub_of_derivative_eq_mul (by rw [map_pow, hE0, hF0, one_pow]) hEa hpow
    fun k hk ↦ ?_
  have h : coeff k a = coeff (k + 1) (X * a) := (coeff_succ_X_mul _ _).symm
  rw [h, ha, ← mul_assoc, ← map_natCast (C (R := ℚ)), coeff_C_mul, coeff_mk]
  exact hc (k + 1) L (by lia)

/-- **The free energy per site** (Li–Li–Qi–Sun, Lemma C.1, for periodic boundary conditions and
in every dimension): there is one series `G` with integer coefficients such that the even subgraph
series of the torus `(ℤ/L)^d` is `G ^ (L ^ d)` up to order `N` for all `L > 2 N`. -/
theorem exists_torus_free_energy (d : ℕ) : ∃ G : ℤ⟦X⟧, constantCoeff G = 1 ∧
    ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d) := by
  obtain ⟨F, hF0, hF⟩ := exists_torus_free_energy_rat d
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := Int.cast_injective
  have hmap (L : ℕ) [NeZero L] : PowerSeries.map φ 𝔈[d, L, ℤ] = 𝔈[d, L, ℚ] := by
    simp only [map_sum, map_pow, PowerSeries.map_X]
  have hcoeff (k : ℕ) : ∃ z : ℤ, φ z = coeff k F := by
    have : NeZero (2 * k + 3) := ⟨by lia⟩
    have : NeZero (2 * k + 3 + 2) := ⟨by lia⟩
    obtain ⟨a, b, hab⟩ := exists_mul_eq_mul_add_one d k
    have hD1 : constantCoeff 𝔈[d, 2 * k + 3 + 2, ℤ] = 1 := hinj <| by
      rw [map_one, ← coeff_zero_eq_constantCoeff_apply, ← coeff_map, hmap,
        coeff_zero_eq_constantCoeff_apply, ← sum_weight_univ_eq]
      exact constantCoeff_sum 𝕖[d, 2 * k + 3 + 2] _
    obtain ⟨E, hE⟩ := exists_X_pow_dvd_map_sub_of_pow φ (f := F) (D := 𝔈[d, 2 * k + 3, ℤ])
      (E := 𝔈[d, 2 * k + 3 + 2, ℤ]) (N := k + 1) hab hD1
      (by rw [hmap]; exact hF (k + 1) (2 * k + 3) (by lia))
      (by rw [hmap]; exact hF (k + 1) (2 * k + 3 + 2) (by lia))
    have h := X_pow_dvd_iff.1 hE k (by lia)
    rw [map_sub, sub_eq_zero, coeff_map] at h
    exact ⟨coeff k E, h⟩
  choose z hz using hcoeff
  have hG : PowerSeries.map φ (mk z) = F := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [coeff_map, coeff_mk, hz]
  refine ⟨mk z, hinj ?_, fun N L _ hN ↦ ?_⟩
  · rw [map_one, ← hF0, ← hG, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map]
  refine X_pow_dvd_iff.2 fun k hk ↦ hinj ?_
  have h : X ^ N ∣ PowerSeries.map φ (𝔈[d, L, ℤ] - mk z ^ (L ^ d)) := by
    rw [map_sub, map_pow, hG, hmap]
    exact hF N L hN
  rw [map_zero, ← coeff_map]
  exact X_pow_dvd_iff.1 h k hk

/-- **The free energy per site modulo two** (Li–Li–Qi–Sun, Proposition 4.2): the reduction of the
series of `Ising.exists_torus_free_energy` satisfies
`G ^ 2 = (1 + z ^ 2) ^ d Φ (z / (1 + z ^ 2))` for the walk exponential `Φ` of the lattice. -/
theorem sq_map_torus_free_energy {d : ℕ} {G Φ : ℤ⟦X⟧} (hG0 : constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d))
    (hΦ0 : constantCoeff Φ = 1)
    (hΦ : derivative (R := ℤ) Φ = -(Φ * mk fun k ↦ (𝔚[d, k + 1] : ℤ))) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) G) ^ 2 =
      (1 + X ^ 2) ^ d * (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
        (X * invOfUnit (1 + X ^ 2) 1 : (ZMod 2)⟦X⟧) := by
  obtain ⟨G₂, hG₂0, hsq, htor⟩ := exists_sq_eq_walk_exponential d hΦ0 hΦ
  suffices h : PowerSeries.map (Int.castRingHom (ZMod 2)) G = G₂ by rw [h, hsq]
  refine PowerSeries.ext fun n ↦ ?_
  set ψ := Int.castRingHom (ZMod 2)
  have : NeZero (2 * n + 3) := ⟨by lia⟩
  have h1 := map_dvd (PowerSeries.map ψ) (hG (n + 1) (2 * n + 3) (by lia))
  have h2 := htor (n + 1) (2 * n + 3) ⟨n + 1, by lia⟩ (by lia)
  simp only [map_sub, map_pow, map_sum, PowerSeries.map_X] at h1
  have h3 := dvd_sub h2 h1
  rw [sub_sub_sub_cancel_left] at h3
  have hu : IsUnit (((2 * n + 3) ^ d : ℕ) : ZMod 2) := by
    obtain ⟨j, hj⟩ : Odd ((2 * n + 3) ^ d) := Odd.pow ⟨n + 1, by lia⟩
    simp [hj, CharTwo.two_eq_zero]
  have h4 := X_pow_dvd_sub_of_pow hu
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hG0, map_one]) hG₂0 h3
  have h5 := X_pow_dvd_iff.1 h4 n (by lia)
  rwa [map_sub, sub_eq_zero] at h5

/-- In dimension at least two the series of `Ising.exists_torus_free_energy` is not `1`: the
torus has plaquettes. -/
private lemma torus_free_energy_ne_one {d : ℕ} (hd : 2 ≤ d) {G : ℤ⟦X⟧}
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d)) : G ≠ 1 := by
  rintro rfl
  have h := X_pow_dvd_iff.1 (hG 5 11 (by lia)) 4 (by lia)
  rw [one_pow, map_sub, coeff_one, ite_eq_right (by lia : (4 : ℕ) ≠ 0), sub_zero, map_sum] at h
  simp only [coeff_X_pow] at h
  rw [sum_boole, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at h
  set e₀ : Fin d := ⟨0, by lia⟩ with he₀
  set e₁ : Fin d := ⟨1, by lia⟩ with he₁
  have h01 : e₀ ≠ e₁ := by simp [he₀, he₁, Fin.ext_iff]
  set x : Fin d → ZMod 11 := Pi.single e₀ 1 with hx
  set y : Fin d → ZMod 11 := Pi.single e₁ 1 with hy
  have hx0 : x ≠ 0 := fun h ↦ by
    have : (1 : ZMod 11) = 0 := by simpa [hx] using congrFun h e₀
    exact absurd this (by decide)
  have hy0 : y ≠ 0 := fun h ↦ by
    have : (1 : ZMod 11) = 0 := by simpa [hy] using congrFun h e₁
    exact absurd this (by decide)
  have hxy : x ≠ y := fun h ↦ by
    have : (1 : ZMod 11) = 0 := by simpa [hx, hy, h01] using congrFun h e₀
    exact absurd this (by decide)
  -- the four edges of a plaquette
  set B : Finset ((Fin d → ZMod 11) × Fin d) := {(0, e₀), (x, e₁), (y, e₀), (0, e₁)} with hB
  refine h (x := B) (mem_filter.2 ⟨mem_univ _, fun v ↦ ?_⟩) ?_
  · have hsum (f : (Fin d → ZMod 11) × Fin d → Fin d → ZMod 11) :
        #{e ∈ B | f e = v} = (if f (0, e₀) = v then 1 else 0) + (if f (x, e₁) = v then 1 else 0) +
          (if f (y, e₀) = v then 1 else 0) + if f (0, e₁) = v then 1 else 0 := by
      rw [card_filter, hB, sum_insert, sum_insert, sum_insert, sum_singleton]
      · ring
      all_goals simp [Prod.ext_iff, hx0, hy0, hxy, h01, h01.symm, hx0.symm, hy0.symm]
    have h2 := hsum fun e ↦ e.1 + Pi.single e.2 1
    dsimp only at h2
    rw [hsum Prod.fst, h2]
    simp only [zero_add, ← hx, ← hy, add_comm y x]
    refine ⟨(if 0 = v then 1 else 0) + (if x = v then 1 else 0) + (if y = v then 1 else 0) +
      (if x + y = v then 1 else 0), ?_⟩
    ring
  · rw [hB, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp [Prod.ext_iff, hx0, hy0, hxy, h01, h01.symm, hx0.symm, hy0.symm]

/-- **The logarithm of the free energy per site is transcendental** over `ℚ(z)` in every dimension
at least two: `log G` satisfies no polynomial equation with rational function coefficients. -/
theorem transcendental_log_torus_free_energy {d : ℕ} (hd : 2 ≤ d) {G : ℤ⟦X⟧}
    (hG0 : constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d)) {f : ℚ⟦X⟧}
    (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * derivative (R := ℚ) f) :
    Transcendental ℚ⟮X⟯ (f : ℚ⸨X⸩) :=
  transcendental_of_derivative_eq_mul hG0 (torus_free_energy_ne_one hd hG) hf0 hf

/-- **The logarithm of the free energy per site is transcendental over the series with finitely many
denominator primes** in dimension at least two. -/
theorem transcendental_finitelyManyDenominators_log_torus_free_energy {d : ℕ} (hd : 2 ≤ d)
    {G : ℤ⟦X⟧} (hG0 : constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d)) {f : ℚ⟦X⟧}
    (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * derivative (R := ℚ) f) :
    Transcendental PowerSeries.finitelyManyDenominators f :=
  transcendental_finitelyManyDenominators_of_derivative_eq_mul hG0
    (torus_free_energy_ne_one hd hG) hf0 hf

/-- **The transcendence degree of the jets of the free energy** (Li–Li–Qi–Sun, Theorem 4.4, in every
dimension at least two): over `ℚ[z]`, adjoining `F = log G` to any set `s` of its derivatives raises
the transcendence degree by one. For instance `trdeg (F, F', F'') = trdeg (F', F'') + 1`. -/
theorem trdeg_adjoin_insert_log_torus_free_energy {d : ℕ} (hd : 2 ≤ d) {G : ℤ⟦X⟧}
    (hG0 : constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d)) {f : ℚ⟦X⟧}
    (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * derivative (R := ℚ) f)
    {s : Set ℚ⟦X⟧} (hs : s ⊆ Set.range fun n ↦ (derivative (R := ℚ))^[n + 1] f) :
    Algebra.trdeg (Polynomial ℚ) (Algebra.adjoin (Polynomial ℚ) (insert f s)) =
      Algebra.trdeg (Polynomial ℚ) (Algebra.adjoin (Polynomial ℚ) s) + 1 := by
  refine trdeg_adjoin_insert_of_derivative_eq_mul hG0 (torus_free_energy_ne_one hd hG) hf0 hf
    fun a ha ↦ ?_
  obtain ⟨n, rfl⟩ := hs ha
  exact iterate_derivative_mem_finitelyManyDenominators_of_derivative_eq_mul hG0 hf n

/-- **The logarithm of the free energy per site is transcendental over the compositum** of any
field of
constants, such as `ℂ`, and the Laurent series with finitely many denominator primes, in dimension
at
least two. -/
theorem eval_log_torus_free_energy_ne_zero_of_coeff_mem_compositum {d : ℕ} (hd : 2 ≤ d)
    {G : ℤ⟦X⟧} (hG0 : constantCoeff G = 1)
    (hG : ∀ (N L : ℕ) [NeZero L], 2 * N < L → X ^ N ∣ 𝔈[d, L, ℤ] - G ^ (L ^ d)) {f : ℚ⟦X⟧}
    (hf0 : constantCoeff f = 0)
    (hf : derivative (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) G) =
      PowerSeries.map (Int.castRingHom ℚ) G * derivative (R := ℚ) f)
    {K : Type*} [Field K] [Algebra ℚ K] {P : Polynomial K⸨X⸩} (hP : P ≠ 0)
    (hPK : ∀ i, P.coeff i ∈ Subfield.closure (Set.range (HahnSeries.C : K →+* K⸨X⸩) ∪
      HahnSeries.mapRingHom (algebraMap ℚ K) '' LaurentSeries.finitelyManyDenominators)) :
    P.eval (HahnSeries.mapRingHom (algebraMap ℚ K) (f : ℚ⸨X⸩)) ≠ 0 :=
  eval_ne_zero_of_coeff_mem_compositum hG0 (torus_free_energy_ne_one hd hG) hf0 hf hP hPK

end Torus
end Ising
