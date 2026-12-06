/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The SK coupling index set

The Sherrington-Kirkpatrick Hamiltonian couples every pair of sites `i < j`, so its disorder is
indexed by `FinPairs N`.  This file collects the combinatorics of that index set used throughout
Talagrand's Chapter 1.

## Main declarations

* `SpinGlasses.FinPairs`, `SpinGlasses.card_finPairs`, `SpinGlasses.cast_card_finPairs`: the pairs
  `i < j` in `Fin N`, of which there are `N.choose 2 = N (N - 1) / 2`.
* `SpinGlasses.sum_fin_symm_eq_diag_add_two_sum_finPairs`,
  `SpinGlasses.sum_finPairs_mul_eq_sub_sum_sq_div_two`: symmetric double sums and squares of sums
  in terms of sums over pairs.
* `SpinGlasses.finPairsSuccEquiv`: a pair of sites in `Fin (N + 1)` is either a pair of old sites
  or an edge to the last site.
* `SpinGlasses.sum_finPairs_succ_cavity`: the corresponding split of a pair interaction.
* `SpinGlasses.skCavityDisorderEquiv`, `SpinGlasses.measurePreserving_skCavityDisorderEquiv`: the
  i.i.d. Gaussian disorder of `N + 1` spins is the product of the old disorder and the `N` new
  couplings; this is the probabilistic input of the cavity method (Section 1.6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The type of ordered pairs `i < j` in `Fin N`. -/
abbrev FinPairs (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 < p.2}

/-- The cardinality of `FinPairs N` is `N.choose 2`. -/
@[simp]
theorem card_finPairs (N : ℕ) : Fintype.card (FinPairs N) = N.choose 2 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ : Finset (Fin N × Fin N)) =
      (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)) :=
    Finset.univ_product_univ.symm
  rw [h]
  rw [Finset.card_product_filter_lt (α := Fin N) (s := Finset.univ)]
  simp only [Finset.card_univ, Fintype.card_fin]

/-- The real cardinality of `FinPairs N` is `N * (N - 1) / 2`. -/
theorem cast_card_finPairs (N : ℕ) :
    (Fintype.card (FinPairs N) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  rw [card_finPairs]
  exact Nat.cast_choose_two (K := ℝ) N

/-- A symmetric double sum is the diagonal plus twice the sum over pairs `ℓ < ℓ'`. -/
theorem sum_fin_symm_eq_diag_add_two_sum_finPairs (n : ℕ) (f : Fin n → Fin n → ℝ)
    (hf : ∀ l l', f l l' = f l' l) :
    ∑ l, ∑ l', f l l' = ∑ l, f l l + 2 * ∑ p : FinPairs n, f p.val.1 p.val.2 := by
  have h1 : ∑ l, ∑ l', f l l' = ∑ l, ∑ l', ((if l = l' then f l l' else 0) +
      (if l = l' then 0 else f l l')) :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by
      by_cases h : l = l' <;> simp [h]
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_sum_offDiag_eq_two_sum_lt f hf,
    ← sum_filter_lt_eq_sum_subtype fun p : Fin n × Fin n => f p.1 p.2]

/-- The off-diagonal part of a quadratic sum is half the difference between the square of
the full sum and the sum of squares. -/
theorem sum_finPairs_mul_eq_sub_sum_sq_div_two (N : ℕ) (x : Fin N → ℝ) :
    ∑ p : FinPairs N, x p.val.1 * x p.val.2 =
      ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) / 2 := by
  have h := sum_fin_symm_eq_diag_add_two_sum_finPairs N (fun l l' => x l * x l')
    fun l l' => mul_comm _ _
  simp only [← Finset.sum_mul_sum, ← sq] at h
  linarith

private theorem oldPair_injective (N : ℕ) : Function.Injective (fun p : FinPairs N =>
    (⟨(p.val.1.castSucc, p.val.2.castSucc),
      Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ : FinPairs (N + 1))) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (Fin.castSucc_injective N (congrArg (fun x => x.val.1) h))
    (Fin.castSucc_injective N (congrArg (fun x => x.val.2) h))

private theorem lastPair_injective (N : ℕ) : Function.Injective (fun i : Fin N =>
    (⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ : FinPairs (N + 1))) := by
  intro i j h
  exact Fin.castSucc_injective N (congrArg (fun x => x.val.1) h)

/-- Every pair of sites in `Fin (N+1)` is either an old pair or an edge to the last site.
This is the combinatorial split used for the disorder coordinates. -/
noncomputable def finPairsSuccEquiv (N : ℕ) : FinPairs N ⊕ Fin N ≃ FinPairs (N + 1) :=
  Equiv.ofBijective (Sum.elim
    (fun p : FinPairs N =>
      (⟨(p.val.1.castSucc, p.val.2.castSucc),
        Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ : FinPairs (N + 1)))
    (fun i : Fin N =>
      (⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ : FinPairs (N + 1)))) (by
    constructor
    · intro x y h
      cases x with
      | inl p =>
        cases y with
        | inl q => exact congrArg Sum.inl (oldPair_injective N h)
        | inr j =>
          exfalso
          have he := congrArg (fun p : FinPairs (N + 1) => p.val.2) h
          exact (Fin.castSucc_ne_last _ he)
      | inr i =>
        cases y with
        | inl q =>
          exfalso
          have he := congrArg (fun p : FinPairs (N + 1) => p.val.2) h.symm
          exact (Fin.castSucc_ne_last _ he)
        | inr j => exact congrArg Sum.inr (lastPair_injective N h)
    · intro p
      by_cases h : p.val.2 = Fin.last N
      · have hp : p.val.1 ≠ Fin.last N := ne_of_lt (by simpa only [h] using p.property)
        rcases Fin.exists_castSucc_eq.mpr hp with ⟨i, hi⟩
        exact ⟨Sum.inr i, Subtype.ext (Prod.ext hi h.symm)⟩
      · rcases Fin.exists_castSucc_eq.mpr h with ⟨j, hj⟩
        have hiLast : p.val.1 ≠ Fin.last N := ne_of_lt (lt_of_lt_of_le p.property (Fin.le_last _))
        rcases Fin.exists_castSucc_eq.mpr hiLast with ⟨i, hi⟩
        have hij : i < j := by
          apply Fin.castSucc_lt_castSucc_iff.mp
          simpa only [hi, hj] using p.property
        exact ⟨Sum.inl ⟨(i, j), hij⟩, Subtype.ext (Prod.ext hi hj)⟩)

/-- A pair interaction on `N + 1` sites splits into the old interactions and the `N` new edges.
The statement holds in any commutative semiring. -/
theorem sum_finPairs_succ_cavity {R : Type*} [CommSemiring R] (N : ℕ)
    (g : FinPairs (N + 1) → R) (s : Fin (N + 1) → R) :
    (∑ p : FinPairs (N + 1), g p * s p.val.1 * s p.val.2) =
      (∑ p : FinPairs N, g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * s p.val.1.castSucc *
        s p.val.2.castSucc) +
      s (Fin.last N) * ∑ i : Fin N,
        g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ * s i.castSucc := by
  rw [← (finPairsSuccEquiv N).sum_comp]
  simp only [Fintype.sum_sum_type, finPairsSuccEquiv, Equiv.ofBijective_apply,
    Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The same decomposition in the Hamiltonian's Ising-spin notation. -/
theorem sum_sk_pairs_succ_cavity (N : ℕ) (g : FinPairs (N + 1) → ℝ)
    (σ : Fin (N + 1) → ℤˣ) :
    (∑ p : FinPairs (N + 1),
      g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) =
      (∑ p : FinPairs N,
        g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * (σ p.val.1.castSucc : ℝ) *
          (σ p.val.2.castSucc : ℝ)) +
        (σ (Fin.last N) : ℝ) *
          ∑ i : Fin N, g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ *
            (σ i.castSucc : ℝ) :=
  sum_finPairs_succ_cavity N g fun i => (σ i : ℝ)

/-- The measurable equivalence splitting the disorder of the `(N+1)`-spin SK model into the
couplings of the old pairs and the `N` couplings of the new spin. -/
noncomputable def skCavityDisorderEquiv (N : ℕ) :
    (FinPairs (N + 1) → ℝ) ≃ᵐ (FinPairs N → ℝ) × (Fin N → ℝ) :=
  (MeasurableEquiv.arrowCongr' (finPairsSuccEquiv N).symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : FinPairs N ⊕ Fin N => ℝ)

theorem skCavityDisorderEquiv_apply (N : ℕ) (g : FinPairs (N + 1) → ℝ) :
    skCavityDisorderEquiv N g =
      (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
        fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩) := by
  apply Prod.ext
  · funext p
    simp [skCavityDisorderEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr',
      Equiv.arrowCongr, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      finPairsSuccEquiv]
  · funext i
    simp [skCavityDisorderEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr',
      Equiv.arrowCongr, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      finPairsSuccEquiv]

theorem measurePreserving_skCavityDisorderEquiv (N : ℕ) :
    MeasurePreserving (skCavityDisorderEquiv N)
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : FinPairs N ⊕ Fin N => gaussianReal 0 1)).comp
    (measurePreserving_arrowCongr' (fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      (fun _ : FinPairs N ⊕ Fin N => gaussianReal 0 1) (finPairsSuccEquiv N).symm
      (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _))

/-- Independence of the old couplings and the new edges of an i.i.d. Gaussian SK disorder. -/
theorem measurePreserving_sk_cavity_disorder (N : ℕ) :
    MeasurePreserving
      (fun g : FinPairs (N + 1) → ℝ =>
        (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
            Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
          fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩))
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  convert measurePreserving_skCavityDisorderEquiv N using 1
  funext g
  exact (skCavityDisorderEquiv_apply N g).symm

/-- **Integration over the split SK disorder.**  An integral over the `(N+1)`-spin disorder of a
function of (old couplings, new edges) is the integral over the product of the two Gaussian
disorders.  No measurability or integrability is needed since the split is an equivalence. -/
theorem integral_comp_sk_cavity_disorder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : (FinPairs N → ℝ) × (Fin N → ℝ) → E) :
    ∫ g : FinPairs (N + 1) → ℝ,
      F (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
        fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩)
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      ∫ w, F w ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  have := (measurePreserving_skCavityDisorderEquiv N).integral_comp' F
  simpa only [skCavityDisorderEquiv_apply] using this

end SpinGlasses
