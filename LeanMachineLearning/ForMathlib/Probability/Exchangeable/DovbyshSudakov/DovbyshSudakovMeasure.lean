/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Kernel.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Probability.Exchangeability.Arrays.DovbyshSudakov

/-!
# The Dovbysh–Sudakov theorem for every infinite index set (Panchenko §1.5, Theorem 1.7)

Every weakly exchangeable positive semidefinite random array `R`, indexed by pairs of elements of an
infinite type `T`, has the law of `(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where the pairs
`(h_l, a_l)` are i.i.d. from a random probability measure `η` on `H × [0, ∞)`. In the book
`T = ℕ` and `H = L²(0, 1)`. Here `H` is any separable Hilbert space of infinite dimension.

For `T = ℕ` this is the theorem
`TauCeti.Probability.exists_isMarkovKernel_eq_bind_map_gram_of_not_finiteDimensional` of Tau Ceti.
This file adds three things. The index set is arbitrary, because the law of an exchangeable array is
determined by its restriction to a copy of `ℕ`
(`ProbabilityTheory.identDistrib_of_identDistrib_comp`). The law is assumed to be invariant under
permutations of finitely many indices only. And a property of the diagonal entries of `R` passes to
the random measure.

The converse, that such arrays are weakly exchangeable and positive semidefinite, is in
`ProbabilityTheory.map_gramArray_bind_comp_injective` and
`ProbabilityTheory.ae_posSemidef_map_gramArray_bind`. The proof with which this library first proved
the theorem is recorded in
`LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.StrongLawProof`.

## Main declarations

* `ProbabilityTheory.exists_dovbysh_sudakov_measure`: Theorem 1.7.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure_of_diag`: any almost sure property of the
  diagonal entries of `R` holds for `‖h_l‖² + a_l`.
* `ProbabilityTheory.exists_kernel_map_inner_offDiag_eq`: the entries off the diagonal are the
  scalar products of a sample from a random measure on `H`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.5, Theorem 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function TauCeti.Probability
open scoped unitInterval RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Dovbysh–Sudakov theorem for arrays indexed by `ℕ`, which is a theorem of Tau Ceti.
`exists_dovbysh_sudakov_measure` is the statement for every infinite index type. -/
private theorem exists_dovbysh_sudakov_measure_nat {R : Ω → ℕ → ℕ → ℝ}
    (hH : ¬ FiniteDimensional ℝ H) (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, (Matrix.of (R ω)).PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w) := by
  have hRm : Measurable fun ω (p : ℕ × ℕ) => R ω p.1 p.2 := by fun_prop
  have hunc : Measurable fun (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) => A p.1 p.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hRm.aemeasurable).2 inferInstance
  obtain ⟨η, hη, hρ⟩ := exists_isMarkovKernel_eq_bind_map_gram_of_not_finiteDimensional hH
    (P.map fun ω (p : ℕ × ℕ) => R ω p.1 p.2)
    (jointlyExchangeable_iff.2 fun e => by
      rw [Measure.map_map (by fun_prop) hRm, Measure.map_map (by fun_prop) hRm]
      exact ((hexch e).comp hunc).map_eq)
    ((ae_map_iff hRm.aemeasurable
      (isClosed_setOfPred_posSemidef.preimage (by fun_prop)).measurableSet).2 hpsd)
  let T : H × ℝ≥0 → H × ℝ := Prod.map id (↑)
  have hT : Measurable T := by fun_prop
  have hTs : Measurable fun (x : ℕ → H × ℝ≥0) l => T (x l) := by fun_prop
  refine ⟨η.map T, Kernel.IsMarkovKernel.map _ hT, fun w => ?_, by fun_prop,
    measurable_gramArray.aemeasurable, ?_⟩
  · rw [Kernel.map_apply _ hT]
    exact (ae_map_iff hT.aemeasurable (measurableSet_le measurable_const measurable_snd)).2
      (ae_of_all _ fun q => q.2.val_nonneg)
  have hbind : ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η.map T w) =
      ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w).map
        fun x l => T (x l) := by
    rw [Measure.map_bind (Measure.measurable_infinitePi_const η.measurable).aemeasurable
      hTs.aemeasurable]
    refine congrArg _ (funext fun w => ?_)
    rw [Kernel.map_apply _ hT]
    exact (Measure.infinitePi_map_pi (fun _ => η w) fun _ => hT).symm
  have hcur : Measurable fun (A : ℕ × ℕ → ℝ) l l' => A (l, l') := by fun_prop
  have hgram : Measurable fun (x : ℕ → H × ℝ≥0) => GramArray[fun l => T (x l)] :=
    measurable_gramArray.comp hTs
  have h := congrArg (Measure.map fun (A : ℕ × ℕ → ℝ) l l' => A (l, l')) hρ
  rw [Measure.map_map hcur hRm, Measure.map_bind (by
    exact (Measure.measurable_map _ (hunc.comp hgram)).comp_aemeasurable
      (Measure.measurable_infinitePi_const η.measurable).aemeasurable) hcur.aemeasurable] at h
  rw [hbind, Measure.map_map measurable_gramArray hTs, Measure.map_bind
    (Measure.measurable_infinitePi_const η.measurable).aemeasurable
    (measurable_gramArray.comp hTs).aemeasurable]
  refine h.trans (congrArg _ (funext fun w => ?_))
  exact Measure.map_map hcur (hunc.comp hgram)

variable {T : Type*} [Infinite T] [DecidableEq T] {R : Ω → T → T → ℝ}

/-- **Theorem 1.7 (Dovbysh–Sudakov).** Let `R` be a random array, indexed by pairs of elements of an
infinite type `T`, whose finite principal submatrices are almost surely positive semidefinite and
whose law is invariant under simultaneous permutations of finitely many rows and columns. Let `H` be
a separable Hilbert space of infinite dimension. There is a random probability measure `η` on
`H × ℝ`, a Markov kernel `w ↦ η w` on `[0, 1]` with `a ≥ 0` almost surely, such that `R` has the
law of `(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where `w` is uniform and, given `w`, the pairs
`(h_l, a_l)` are i.i.d. with law `η w`. The book has `T = ℕ` and `H = L²(0, 1)`. -/
theorem exists_dovbysh_sudakov_measure (hH : ¬ FiniteDimensional ℝ H)
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ J : Finset T, ∀ᵐ ω ∂P, (Matrix.of fun l l' : J => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : T => η w) := by
  let a := Infinite.natEmbedding T
  have ha : (range a).Infinite := infinite_range_of_injective a.injective
  obtain ⟨η, hη, ha0, hid⟩ := exists_dovbysh_sudakov_measure_nat hH
    (R := fun ω l l' => R ω (a l) (a l')) (fun l l' => hR _ _)
    (by
      have h : ∀ᵐ ω ∂P, ∀ k : Finset ℕ, (Matrix.of fun l l' : k => R ω (a l) (a l')).PosSemidef :=
        ae_all_iff.2 fun k => by
          filter_upwards [hpsd (k.image a)] with ω h
          exact h.submatrix fun i : k => ⟨a i, Finset.mem_image_of_mem _ i.property⟩
      filter_upwards [h] with ω h
      exact Matrix.posSemidef_iff_submatrix_finset.2 h)
    fun e => by
      obtain ⟨e', he'⟩ := TauCeti.exists_perm_apply_eq a.injective e
      have h := (identDistrib_diag_injective_of_finite_perm hR hexch e'.injective).comp
        (u := fun (x : T → T → ℝ) (l l' : ℕ) => x (a l) (a l')) (by fun_prop)
      simpa only [Function.comp_def, he'] using h
  refine ⟨η, hη, ha0, ?_⟩
  have hG (p : T × T) : Measurable fun x : T → H × ℝ => (fun l l' => GramArray[x] l l') p.1 p.2 :=
    (show Measurable fun y : T → T → ℝ => y p.1 p.2 by fun_prop).comp measurable_gramArray
  refine (identDistrib_of_identDistrib_comp (X := fun (p : T × T) ω => R ω p.1 p.2)
    (Y := fun p (x : T → H × ℝ) => (fun l l' => GramArray[x] l l') p.1 p.2)
    (A := fun p : ℕ × ℕ => (a p.1, a p.2)) (fun p => hR _ _) hG
    ((hid.trans (identDistrib_gramArray_comp_injective η.measurable a.injective).symm).comp
      (u := fun (y : ℕ → ℕ → ℝ) (p : ℕ × ℕ) => y p.1 p.2) (by fun_prop)) fun J => ?_).comp
    (u := fun (y : T × T → ℝ) l l' => y (l, l')) (by fun_prop)
  obtain ⟨e, he, hJ⟩ := ha.exists_perm_finite_mapsTo (J.image Prod.fst ∪ J.image Prod.snd)
  refine ⟨fun p => (e p.1, e p.2), fun p hp => ?_, (hexch e he).comp
    (u := fun (x : T → T → ℝ) (p : T × T) => x p.1 p.2) (by fun_prop),
    (identDistrib_gramArray_comp_injective η.measurable e.injective).comp
      (u := fun (x : T → T → ℝ) (p : T × T) => x p.1 p.2) (by fun_prop)⟩
  obtain ⟨m, hm⟩ := hJ p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  obtain ⟨n, hn⟩ := hJ p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  exact ⟨(m, n), Prod.ext hm hn⟩

/-- **Theorem 1.7 (Dovbysh–Sudakov) with a condition on the diagonal.** In the situation of
`exists_dovbysh_sudakov_measure`, suppose that a diagonal entry of `R` is almost surely in a
measurable set `B`. Then `‖h‖² + a ∈ B` for almost every pair `(h, a)` in the law `η w`, for almost
every `w`. With `B = {1}` this is the case of arrays with unit diagonal, and with `B = Set.Iic D` it
gives `‖h‖² ≤ D`. -/
theorem exists_dovbysh_sudakov_measure_of_diag (hH : ¬ FiniteDimensional ℝ H)
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ J : Finset T, ∀ᵐ ω ∂P, (Matrix.of fun l l' : J => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P)
    {B : Set ℝ} (hB : MeasurableSet B) {l₀ : T} (hdiag : ∀ᵐ ω ∂P, R ω l₀ l₀ ∈ B) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      (∀ᵐ w, ∀ᵐ q ∂η w, ‖q.1‖ ^ 2 + q.2 ∈ B) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : T => η w) := by
  obtain ⟨η, hη, ha, hid⟩ := exists_dovbysh_sudakov_measure hH hR hpsd hexch
  refine ⟨η, hη, ha, ?_, hid⟩
  have h := hid.ae_snd (p := fun A => A l₀ l₀ ∈ B) (hB.preimage (by fun_prop)) hdiag
  filter_upwards [Measure.ae_ae_of_ae_bind
    (Measure.measurable_infinitePi_const η.measurable).aemeasurable h] with w hw
  rw [← (measurePreserving_eval_infinitePi (fun _ : T => η w) l₀).map_eq]
  exact (ae_map_iff (measurable_pi_apply l₀).aemeasurable (hB.preimage (by fun_prop))).2
    (by simpa [real_inner_self_eq_norm_sq] using hw)

/-- **The Dovbysh–Sudakov theorem off the diagonal.**  Let `μ` be the law of an exchangeable
positive semidefinite array whose diagonal is at most `C`. Then the entries off the diagonal have
the law of the scalar products of an i.i.d. sample from a random measure `G` on the ball of radius
`√C` of a separable Hilbert space `H` of infinite dimension. -/
theorem exists_kernel_map_inner_offDiag_eq {μ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hH : ¬ FiniteDimensional ℝ H)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C) :
    ∃ G : Kernel I H, IsMarkovKernel G ∧ (∀ᵐ w, ∀ᵐ s ∂G w, ‖s‖ ^ 2 ≤ C) ∧
      (((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => G w).map
        fun s l l' => ⟪s l, s l'⟫).map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2) =
      μ.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2 := by
  obtain ⟨η, hη, ha, hηC, hid⟩ := exists_dovbysh_sudakov_measure_of_diag (P := μ)
    hH (R := id) (fun l l' => by fun_prop)
    (fun J => hpsd.mono fun R hR => hR.submatrix Subtype.val)
    (fun e he => MeasurePreserving.identDistrib ⟨by fun_prop, hexch e he⟩)
    measurableSet_Iic hC
  have hmap := hid.map_eq
  rw [show id = fun R : ℕ → ℕ → ℝ => R from rfl, Measure.map_id'] at hmap
  have hfst : Measurable (Prod.fst : H × ℝ → H) := measurable_fst
  have hoff : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) =>
      R p.val.1 p.val.2 := by
    fun_prop
  have hfsts : Measurable fun (x : ℕ → H × ℝ) l => (x l).1 := by fun_prop
  have harr : Measurable fun (s : ℕ → H) l l' => ⟪s l, s l'⟫ := by fun_prop
  refine ⟨η.map Prod.fst, Kernel.IsMarkovKernel.map η hfst, ?_, ?_⟩
  · filter_upwards [hηC] with w hw
    rw [Kernel.map_apply _ hfst]
    refine (ae_map_iff hfst.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 ?_
    filter_upwards [hw, ha w] with q hq hq'
    have : ‖q.1‖ ^ 2 + q.2 ≤ C := hq
    linarith
  · have hG : (volume : Measure I).bind (fun w => Measure.infinitePi fun _ : ℕ =>
        η.map Prod.fst w) = ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ =>
          η w).map fun x l => (x l).1 := by
      rw [Measure.map_bind (Measure.measurable_infinitePi_const η.measurable).aemeasurable
        hfsts.aemeasurable]
      refine congrArg _ (funext fun w => ?_)
      rw [Kernel.map_apply _ hfst]
      exact (Measure.infinitePi_map_pi (fun _ => η w) fun _ => hfst).symm
    rw [hG, Measure.map_map harr hfsts, hmap, Measure.map_map hoff measurable_gramArray]
    refine (Measure.map_map hoff (harr.comp hfsts)).trans ?_
    congr 1
    funext x p
    simp [p.property]

end ProbabilityTheory
