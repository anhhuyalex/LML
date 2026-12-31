/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SeparableIsometry
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L2SectionInner
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakov
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.GroupTheory.Perm.Basic

/-!
# The Dovbysh–Sudakov theorem with a random measure (Panchenko §1.5, Theorem 1.7)

Every weakly exchangeable positive semidefinite random array `R`, indexed by pairs of elements of an
infinite type `T`, has the law of
`(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where the pairs `(h_l, a_l)` are i.i.d. from a random
probability measure `η` on `H × [0, ∞)`. In the book `H = L²(0, 1)`. Here `H` is any separable inner
product space with a linear isometry `L : L²(0, 1) → H`: take `L = LinearIsometry.id` for the
statement of the book; a separable Hilbert space with an infinite orthonormal sequence is covered by
`ProbabilityTheory.exists_dovbysh_sudakov_measure_of_orthonormal`. The theorem follows from the form
with functions, `ProbabilityTheory.exists_dovbysh_sudakov_representation`: `η w` is the law of
`(L (h (w, u, ·)), a (w, u))` for `u` uniform.  This gives the theorem for `T = ℕ`, and the general
case follows because the law of an exchangeable array is determined by its restriction to a copy of
`ℕ` (`ProbabilityTheory.identDistrib_of_identDistrib_comp`).

The converse, that every such array is weakly exchangeable and positive semidefinite, is
`ProbabilityTheory.map_gramArray_bind_comp_injective` and
`ProbabilityTheory.ae_posSemidef_map_gramArray_bind`.

## Main declarations

* `ProbabilityTheory.exists_measurable_section_unitInterval`: the sections `h (w, u, ·)` as a
  measurable map into `H`.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure`: Theorem 1.7.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure_of_diag`: any almost sure property of the
  diagonal entries of `R` holds for `‖h_l‖² + a_l`.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure_of_orthonormal`: the same for every separable
  Hilbert space with an infinite orthonormal sequence.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.5, Theorem 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped unitInterval RealInnerProductSpace ENNReal

namespace ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H]

/-- The sections `h (w, u, ·)` of a measurable function on `[0, 1]³`, if square-integrable, form a
measurable map `Φ` into every space `H` that contains an isometric copy of `L²(0, 1)`; the inner
products are `⟪Φ (w, u), Φ (w', u')⟫ = ∫ h (w, u, v) h (w', u', v) dv`. -/
theorem exists_measurable_section_unitInterval (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    {h : I × I × I → ℝ} (hm : Measurable h)
    (hint : ∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) :
    ∃ Φ : I × I → H, Measurable Φ ∧
      ∀ q q', ⟪Φ q, Φ q'⟫ = ∫ v, h (q.1, q.2, v) * h (q'.1, q'.2, v) := by
  borelize ↥(Lp ℝ 2 (volume : Measure I))
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hF : Measurable fun p : (I × I) × I => h (p.1.1, p.1.2, p.2) := hm.comp (by fun_prop)
  obtain ⟨Φ, hΦ, -, hinner⟩ := exists_measurable_forall_inner_eq_integral (ν := volume) hF fun q =>
    (memLp_two_iff_integrable_sq (hF.comp measurable_prodMk_left).aestronglyMeasurable).2 (hint q)
  refine ⟨L ∘ Φ, L.continuous.measurable.comp hΦ, fun q q' => ?_⟩
  simp [L.inner_map_map, hinner, mul_comm]

variable [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The Dovbysh–Sudakov theorem for arrays indexed by `ℕ`; `exists_dovbysh_sudakov_measure` is the
statement for every infinite index type. -/
private theorem exists_dovbysh_sudakov_measure_nat {R : Ω → ℕ → ℕ → ℝ}
    (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H) (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w) := by
  obtain ⟨h, a, hhm, ham, ha0, hint, hid⟩ := exists_dovbysh_sudakov_representation hR hpsd hexch
  obtain ⟨Φ, hΦ, hinner⟩ := exists_measurable_section_unitInterval L hhm hint
  have hg : Measurable fun q : I × I => (Φ q, a q) := hΦ.prodMk ham
  refine ⟨⟨fun w => (volume : Measure I).map fun u => (Φ (w, u), a (w, u)),
    Measure.measurable_map_curry hg _⟩, ⟨fun w => by dsimp; infer_instance⟩, fun w => ?_, ?_⟩
  · exact (ae_map_iff (hg.comp measurable_prodMk_left).aemeasurable
      (measurableSet_le measurable_const measurable_snd)).2 (ae_of_all _ fun u => ha0 _)
  have hcurry := hid.comp (u := fun (A : ℕ × ℕ → ℝ) l l' => A (l, l')) (by fun_prop)
  refine hcurry.trans ⟨hcurry.aemeasurable_snd, measurable_gramArray.aemeasurable, ?_⟩
  dsimp only [Kernel.coe_mk]
  rw [← Measure.map_prod_infinitePi_eq_bind hg,
    Measure.map_map measurable_gramArray (by fun_prop)]
  congr 1
  ext p l l'
  simp [hinner]

variable {T : Type*} [Infinite T] [DecidableEq T] {R : Ω → T → T → ℝ}

/-- **Theorem 1.7 (Dovbysh–Sudakov).** Let `R` be a random array, indexed by pairs of elements of an
infinite type `T`, whose finite principal submatrices are almost surely positive semidefinite and
whose law is invariant under simultaneous permutations of finitely many rows and columns. Let `H` be
a separable inner product space that contains an isometric copy of `L²(0, 1)`, for example `L²(0,
1)` itself (`L = LinearIsometry.id`). There is a random probability measure `η` on `H × ℝ`, a Markov
kernel `w ↦ η w` on `[0, 1]` with `a ≥ 0` almost surely, such that `R` has the law of `(⟪h_l, h_l'⟫
+ δ_{l,l'} a_l)_{l, l'}`, where `w` is uniform and, given `w`, the pairs `(h_l, a_l)` are i.i.d.
with law `η w`. The book has `T = ℕ`. -/
theorem exists_dovbysh_sudakov_measure (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ J : Finset T, ∀ᵐ ω ∂P, (Matrix.of fun l l' : J => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : T => η w) := by
  let a := Infinite.natEmbedding T
  have ha : (range a).Infinite := infinite_range_of_injective a.injective
  obtain ⟨η, hη, ha0, hid⟩ := exists_dovbysh_sudakov_measure_nat L
    (R := fun ω l l' => R ω (a l) (a l')) (fun l l' => hR _ _) (ae_all_iff.2 fun k => by
      filter_upwards [hpsd (Finset.univ.image fun i : Fin k => a i)] with ω h
      exact h.submatrix fun i : Fin k => ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    fun e _ => by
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
theorem exists_dovbysh_sudakov_measure_of_diag (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ J : Finset T, ∀ᵐ ω ∂P, (Matrix.of fun l l' : J => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P)
    {B : Set ℝ} (hB : MeasurableSet B) {l₀ : T} (hdiag : ∀ᵐ ω ∂P, R ω l₀ l₀ ∈ B) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      (∀ᵐ w, ∀ᵐ q ∂η w, ‖q.1‖ ^ 2 + q.2 ∈ B) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : T => η w) := by
  obtain ⟨η, hη, ha, hid⟩ := exists_dovbysh_sudakov_measure L hR hpsd hexch
  refine ⟨η, hη, ha, ?_, hid⟩
  have h := hid.ae_snd (p := fun A => A l₀ l₀ ∈ B) (hB.preimage (by fun_prop)) hdiag
  filter_upwards [Measure.ae_ae_of_ae_bind
    (Measure.measurable_infinitePi_const η.measurable).aemeasurable h] with w hw
  rw [← (measurePreserving_eval_infinitePi (fun _ : T => η w) l₀).map_eq]
  exact (ae_map_iff (measurable_pi_apply l₀).aemeasurable (hB.preimage (by fun_prop))).2
    (by simpa [real_inner_self_eq_norm_sq] using hw)

/-- **Theorem 1.7 (Dovbysh–Sudakov) in an arbitrary Hilbert space.**  The space `L²(0, 1)` of
`exists_dovbysh_sudakov_measure` can be replaced by every separable Hilbert space that contains an
infinite orthonormal sequence. -/
theorem exists_dovbysh_sudakov_measure_of_orthonormal [CompleteSpace H] {ε : ℕ → H}
    (hε : Orthonormal ℝ ε) (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ J : Finset T, ∀ᵐ ω ∂P, (Matrix.of fun l l' : J => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : T => η w) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨L⟩ := hε.exists_linearIsometry_of_separableSpace (E := Lp ℝ 2 (volume : Measure I))
  exact exists_dovbysh_sudakov_measure L hR hpsd hexch

end ProbabilityTheory
