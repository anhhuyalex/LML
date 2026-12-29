/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Laws on arrays, and arrays of Gram type

If `σ¹, σ², …` is an i.i.d. sample from a random probability measure and `c` is a positive
semidefinite kernel, then the law of the array `c (σˡ) (σˡ')` is exchangeable and is carried by the
positive semidefinite arrays.  If moreover the diagonal entries `c a a` lie in a compact set, then
so do the diagonal entries of the array, and the set of all such arrays is compact
(`Matrix.isCompact_setOf_posSemidef_diag_mem`).  Hence a sequence of such laws has a convergent
subsequence, and the limit is again an exchangeable law on such arrays.

An array `A : T → T → ℝ` is called positive semidefinite if the (possibly infinite) matrix
`Matrix.of A` is, that is, if all its finite principal submatrices are
(`Matrix.posSemidef_iff_submatrix_finset`).  Such an array is symmetric, and if its diagonal is `1`,
its entries lie in `[-1, 1]`.

## Main declarations

* `ProbabilityTheory.annealed_array`: the law of the array `c (σˡ) (σˡ')` of an i.i.d. sample from
  a random measure, for any kernel `c`, is exchangeable and carried by every measurable set of
  arrays that contains all the arrays of the kernel.
* `ProbabilityTheory.annealed_gram_array`: the law of `(c (σˡ) (σˡ'))` is a probability measure,
  concentrated on positive semidefinite arrays, and exchangeable.
* `ProbabilityTheory.isCompact_setOf_exchangeable_arrays`: the laws of exchangeable arrays with
  values in a compact set form a compact set.
* `ProbabilityTheory.isCompact_setOf_posSemidef_pair_diag_mem`: the arrays of pairs with positive
  semidefinite components and diagonals in compact sets form a compact set.
* `ProbabilityTheory.exists_tendsto_exchangeable_arrays`: a sequence of exchangeable laws on a
  compact set of arrays has a weakly convergent subsequence, with an exchangeable limit on the same
  set.
* `ProbabilityTheory.eq_map_ite_of_identDistrib`: if an array has constant diagonal, its law does
  not change when the diagonal of a representation of it is replaced by this constant.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.74).
-/

@[expose] public section

open MeasureTheory Filter Set Matrix Function
open scoped Matrix Topology

namespace ProbabilityTheory

section Annealed

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **The annealed law of the array of a sample.** Let `ν ω` be a measurable family of probability
measures on `α` (random Gibbs measures, with disorder `ω ~ P`) and `c` a measurable kernel on `α`
with values in any measurable space `E`. Then the law `Λ` of the array `(c (σˡ) (σˡ'))_{l,l'}` of
i.i.d. replicas `σˡ ~ ν ω`, averaged over `ω`, is a probability measure on arrays, carried by every
measurable set `S` of arrays that contains all the arrays `(c (σ l) (σ l'))`, and invariant under
every injective re-indexing of the replicas. The index type `T` of the replicas is arbitrary. -/
theorem annealed_array {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {E : Type*} [MeasurableSpace E]
    {c : α → α → E} (hc : Measurable fun p : α × α => c p.1 p.2) {T : Type*}
    {S : Set (T → T → E)} (hS : MeasurableSet S)
    (hcS : ∀ σ : T → α, (fun l l' => c (σ l) (σ l')) ∈ S) {Λ : Measure (T → T → E)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : T => ν ω).map
      fun σ l l' => c (σ l) (σ l')) :
    IsProbabilityMeasure Λ ∧ (∀ᵐ A ∂Λ, A ∈ S) ∧
      ∀ e : T → T, Injective e → Λ.map (fun A l l' => A (e l) (e l')) = Λ := by
  have hR : Measurable fun (σ : T → α) (l l' : T) => c (σ l) (σ l') :=
    measurable_array_of_uncurry hc
  have hbind : IsProbabilityMeasure (P.bind fun ω => Measure.infinitePi fun _ : T => ν ω) :=
    isProbabilityMeasure_bind (Measure.measurable_infinitePi_const hν).aemeasurable
      (ae_of_all _ fun ω => inferInstance)
  subst hΛ
  exact ⟨inferInstance, (ae_map_iff hR.aemeasurable hS).2 (ae_of_all _ hcS), fun e he =>
    (Measure.measurePreserving_array_comp (Measure.measurePreserving_comp_bind_infinitePi hν he) hR
      hR fun _ _ _ => rfl).map_eq⟩

/-- **The annealed law of the overlap array** (Panchenko Eq. (1.74)).  Let `ν ω` be a measurable
family of probability measures on `α` (random Gibbs measures, with disorder `ω ~ P`) and `c` a
measurable positive semidefinite kernel on `α` whose diagonal has values in a measurable set `B`.
Then the law `Λ` of the overlap array `(c (σˡ) (σˡ'))_{l,l'}` of i.i.d. replicas `σˡ ~ ν ω`,
averaged over `ω`, is a probability measure on arrays, concentrated on the positive semidefinite
arrays with diagonal entries in `B`, and invariant under every injective re-indexing of the
replicas, in particular under every permutation.  For the normalized overlaps `B = {1}`; then the
entries of the array also lie in `[-1, 1]`
(`Matrix.PosSemidef.norm_le_one_of_apply_self_eq_one`, from Tau Ceti).  The index type `T` of the
replicas is any
countable type. -/
theorem annealed_gram_array {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {c : α → α → ℝ}
    (hc : Measurable fun p : α × α => c p.1 p.2) (hpsd : (Matrix.of c).PosSemidef) {B : Set ℝ}
    (hB : MeasurableSet B) (hdiag : ∀ a, c a a ∈ B) {T : Type*} [Countable T]
    {Λ : Measure (T → T → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : T => ν ω).map
      fun σ l l' => c (σ l) (σ l')) :
    IsProbabilityMeasure Λ ∧ (∀ᵐ A ∂Λ, (Matrix.of A).PosSemidef ∧ ∀ l, A l l ∈ B) ∧
      ∀ e : T → T, Injective e → Λ.map (fun A l l' => A (e l) (e l')) = Λ :=
  annealed_array hν hc (S := {A | (Matrix.of A).PosSemidef ∧ ∀ l, A l l ∈ B}) (by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_setOfPred_posSemidef.preimage
        (continuous_id : Continuous fun A : T → T → ℝ => A)).measurableSet.inter
        (MeasurableSet.iInter fun l => hB.preimage (by fun_prop)))
    (fun σ => ⟨hpsd.submatrix σ, fun l => hdiag _⟩) hΛ

end Annealed

section Limit

/-- **Subsequential limits of exchangeable arrays.**  Let every `Λ n` be a probability measure on
arrays which is concentrated on a compact set `K` of arrays and invariant under the permutations of
finitely many indices.  Then a subsequence converges weakly to a probability measure which is
concentrated on `K` and invariant under all injective re-indexings. -/
theorem exists_tendsto_exchangeable_arrays {T E : Type*} [Countable T] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set (T → T → E)} (hKc : IsCompact K)
    (Λ : ℕ → ProbabilityMeasure (T → T → E))
    (hK : ∀ n, ∀ᵐ A ∂(Λ n : Measure (T → T → E)), A ∈ K)
    (hexch : ∀ (n : ℕ) (e : Equiv.Perm T), {l | e l ≠ l}.Finite →
      (Λ n : Measure (T → T → E)).map (fun A l l' => A (e l) (e l')) = Λ n) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (T → T → E)), StrictMono φ ∧
      Tendsto (Λ ∘ φ) atTop (𝓝 μ) ∧ (∀ᵐ A ∂(μ : Measure (T → T → E)), A ∈ K) ∧
      ∀ e : T → T, Injective e →
        (μ : Measure (T → T → E)).map (fun A l l' => A (e l) (e l')) = μ := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨φ, μ, hφ, hμK, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hKc Λ
    fun n => (mem_ae_iff_prob_eq_one hKm).1 (hK n)
  refine ⟨φ, μ, hφ, hlim, (mem_ae_iff_prob_eq_one hKm).2 hμK, fun e he => ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (ProbabilityMeasure.map_eq_of_tendsto (μ := Λ ∘ φ)
    (by fun_prop : Continuous fun (A : T → T → E) (l l' : T) => A (e l) (e l'))
    (.of_forall fun n => ProbabilityMeasure.toMeasure_injective
      (map_diag_eq_self_of_finite_perm (hexch (φ n)) he)) hlim)

/-- The laws of the arrays that are concentrated on a compact set `K` of arrays and invariant under
all injective re-indexings form a compact set. -/
theorem isCompact_setOf_exchangeable_arrays {T E : Type*} [Countable T] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set (T → T → E)} (hK : IsCompact K) :
    IsCompact {Λ : ProbabilityMeasure (T → T → E) | (∀ᵐ A ∂(Λ : Measure (T → T → E)), A ∈ K) ∧
      ∀ e : T → T, Function.Injective e → Λ.map (fun A l l' => A (e l) (e l')) = Λ} := by
  have h1 := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) tendsto_const_nhds (fun _ => hK) (.inr monotone_const)
  have h2 : {Λ : ProbabilityMeasure (T → T → E) | ∀ᵐ A ∂(Λ : Measure (T → T → E)), A ∈ K} =
      {Λ | ∀ _ : ℕ, Λ Kᶜ ≤ 0} := Set.ext fun Λ => by
    simp only [Set.mem_ofPred_eq, forall_const, nonpos_iff_eq_zero,
      ProbabilityMeasure.null_iff_toMeasure_null]
    exact mem_ae_iff
  rw [← h2] at h1
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact h1.inter_right (isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq
    (ProbabilityMeasure.continuous_map (by fun_prop)) continuous_id)

/-- The arrays of pairs whose two component arrays are positive semidefinite, with diagonal entries
in given compact sets, form a compact set. -/
theorem isCompact_setOf_posSemidef_pair_diag_mem {T : Type*} {B₁ B₂ : T → Set ℝ}
    (h₁ : ∀ l, IsCompact (B₁ l)) (h₂ : ∀ l, IsCompact (B₂ l)) :
    IsCompact {A : T → T → ℝ × ℝ | (Matrix.of fun l l' => (A l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (A l l').2).PosSemidef ∧
      ∀ l, (A l l).1 ∈ B₁ l ∧ (A l l).2 ∈ B₂ l} := by
  convert ((Matrix.isCompact_setOf_posSemidef_diag_mem h₁).prod
    (Matrix.isCompact_setOf_posSemidef_diag_mem h₂)).image
    (f := fun M : Matrix T T ℝ × Matrix T T ℝ => fun l l' => (M.1 l l', M.2 l l')) (by fun_prop)
    using 1
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨h1, h2, hd⟩
    exact ⟨Matrix.of fun l l' => (A l l').1, Matrix.of fun l l' => (A l l').2,
      ⟨⟨h1, fun l => (hd l).1⟩, h2, fun l => (hd l).2⟩, rfl⟩
  · rintro ⟨M₁, M₂, ⟨⟨h1, hd1⟩, h2, hd2⟩, rfl⟩
    exact ⟨h1, h2, fun l => ⟨hd1 l, hd2 l⟩⟩

/-- **Limits of exchangeable arrays.** If the laws of exchangeable arrays with values in a compact
set `K` of arrays converge weakly, then the limit gives mass one to `K`, and it is invariant under
all injective re-indexings. -/
theorem exchangeable_array_of_tendsto {T E : Type*} [Countable T] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set (T → T → E)} (hKc : IsCompact K)
    {ι : Type*} {l : Filter ι} [l.NeBot] {Λ : ι → ProbabilityMeasure (T → T → E)}
    {Λ' : ProbabilityMeasure (T → T → E)} (hlim : Tendsto Λ l (𝓝 Λ')) (h : ∀ᶠ i in l,
      (∀ᵐ A ∂(Λ i : Measure (T → T → E)), A ∈ K) ∧
      ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
        (Λ i : Measure (T → T → E)).map (fun A l l' => A (e l) (e l')) = Λ i) :
    (∀ᵐ A ∂(Λ' : Measure (T → T → E)), A ∈ K) ∧ ∀ e : T → T, Injective e →
      (Λ' : Measure (T → T → E)).map (fun A l l' => A (e l) (e l')) = Λ' := by
  obtain ⟨h1, h2⟩ := (isCompact_setOf_exchangeable_arrays hKc).isClosed.mem_of_tendsto hlim
    (h.mono fun i hi => ⟨hi.1, fun e he => ProbabilityMeasure.toMeasure_injective
      (map_diag_eq_self_of_finite_perm hi.2 he)⟩)
  exact ⟨h1, fun e he => congrArg ProbabilityMeasure.toMeasure (h2 e he)⟩

end Limit

section Diagonal

/-- **Arrays with constant diagonal.**  Let the law `Λ` of an array be carried by the arrays with
diagonal entries `c`, and let the random family `X`, indexed by pairs, have the law `Λ`.  Then `Λ`
is also the law of the array which is `c` on the diagonal and agrees with `X` off the diagonal. -/
theorem eq_map_ite_of_identDistrib {T E Ω' : Type*} [Countable T] [DecidableEq T]
    [MeasurableSpace E] [MeasurableSingletonClass E] {Λ : Measure (T → T → E)}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {c : E} {X : Ω' → T × T → E}
    (hdiag : ∀ᵐ A ∂Λ, ∀ l, A l l = c)
    (hid : IdentDistrib (fun A (p : T × T) => A p.1 p.2) X Λ Q) :
    Λ = Q.map fun η l l' => if l = l' then c else X η (l, l') := by
  have hc : Measurable fun (x : T × T → E) (l l' : T) => x (l, l') := by fun_prop
  have hm : MeasurableSet {x : T × T → E | ∀ l, x (l, l) = c} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_singleton c).preimage (measurable_pi_apply (l, l))
  calc Λ = (Λ.map fun A p => A p.1 p.2).map fun x l l' => x (l, l') :=
        ((MeasurableEquiv.curry T T E).map_map_symm (ν := Λ)).symm
    _ = _ := by
        rw [hid.map_eq, AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hid.aemeasurable_snd]
        refine Measure.map_congr ?_
        filter_upwards [hid.ae_snd hm hdiag] with η hη
        funext l l'
        by_cases hl : l = l'
        · subst hl
          simpa using hη l
        · simp [hl]

end Diagonal

end ProbabilityTheory
