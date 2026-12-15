/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SeparableIsometry
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L2SectionInner
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakov
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.Basic

/-!
# The Dovbysh–Sudakov theorem with a random measure (Panchenko §1.5, Theorem 1.7)

Every weakly exchangeable positive semidefinite random array `R` has the law of
`(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where the pairs `(h_l, a_l)` are i.i.d. from a random
probability measure `η` on `H × [0, ∞)`. In the book `H = L²(0, 1)`. Here `H` is any separable inner
product space with a linear isometry `T : L²(0, 1) → H`: take `T = LinearIsometry.id` for the
statement of the book; a separable Hilbert space with an infinite orthonormal sequence is covered by
`ProbabilityTheory.exists_dovbysh_sudakov_measure_of_orthonormal`. The theorem follows from the form
with functions, `ProbabilityTheory.exists_dovbysh_sudakov_representation`: `η w` is the law of
`(T (h (w, u, ·)), a (w, u))` for `u` uniform.

The converse, that every such array is weakly exchangeable and positive semidefinite, is
`ProbabilityTheory.map_gramArray_bind_comp_equiv` and
`ProbabilityTheory.ae_posSemidef_map_gramArray_bind`.

## Main declarations

* `ProbabilityTheory.exists_measurable_section_unitInterval`: the sections `h (w, u, ·)` as a
  measurable map into `H`.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure`: Theorem 1.7.
* `ProbabilityTheory.exists_dovbysh_sudakov_measure_of_orthonormal`: the same for every separable
  Hilbert space with an infinite orthonormal sequence.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.5, Theorem 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval RealInnerProductSpace ENNReal

namespace ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H]

/-- The sections `h (w, u, ·)` of a measurable function on `[0, 1]³`, if square-integrable, form a
measurable map `Φ` into every space `H` that contains an isometric copy of `L²(0, 1)`; the inner
products are `⟪Φ (w, u), Φ (w', u')⟫ = ∫ h (w, u, v) h (w', u', v) dv`. -/
theorem exists_measurable_section_unitInterval (T : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    {h : I × I × I → ℝ} (hm : Measurable h)
    (hint : ∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) :
    ∃ Φ : I × I → H, Measurable Φ ∧
      ∀ q q', ⟪Φ q, Φ q'⟫ = ∫ v, h (q.1, q.2, v) * h (q'.1, q'.2, v) := by
  borelize ↥(Lp ℝ 2 (volume : Measure I))
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hF : Measurable fun p : (I × I) × I => h (p.1.1, p.1.2, p.2) := hm.comp (by fun_prop)
  obtain ⟨Φ, hΦ, -, hinner⟩ := exists_measurable_forall_inner_eq_integral (ν := volume) hF fun q =>
    (memLp_two_iff_integrable_sq (hF.comp measurable_prodMk_left).aestronglyMeasurable).2 (hint q)
  refine ⟨T ∘ Φ, T.continuous.measurable.comp hΦ, fun q q' => ?_⟩
  simp [T.inner_map_map, hinner, mul_comm]

variable [SecondCountableTopology H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : Ω → ℕ → ℕ → ℝ}

/-- **Theorem 1.7 (Dovbysh–Sudakov).**  Let `R` be a random array whose finite principal
submatrices are almost surely positive semidefinite and whose law is invariant under simultaneous
permutations of finitely many rows and columns.  Let `H` be a separable inner product space that
contains an isometric copy of `L²(0, 1)`, for example `L²(0, 1)` itself (`T = LinearIsometry.id`).
There is a random probability measure `η` on `H × ℝ`, a Markov kernel `w ↦ η w` on `[0, 1]` with
`a ≥ 0` almost surely, such that `R` has the law of `(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where
`w` is uniform and, given `w`, the pairs `(h_l, a_l)` are i.i.d. with law `η w`. -/
theorem exists_dovbysh_sudakov_measure (T : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w) := by
  obtain ⟨h, a, hhm, ham, ha0, hint, hid⟩ := exists_dovbysh_sudakov_representation hR hpsd hexch
  obtain ⟨Φ, hΦ, hinner⟩ := exists_measurable_section_unitInterval T hhm hint
  have hg : Measurable fun q : I × I => (Φ q, a q) := hΦ.prodMk ham
  refine ⟨⟨fun w => (volume : Measure I).map fun u => (Φ (w, u), a (w, u)),
    Measure.measurable_map_curry hg _⟩, ⟨fun w => by dsimp; infer_instance⟩, fun w => ?_, ?_⟩
  · exact (ae_map_iff (hg.comp measurable_prodMk_left).aemeasurable
      (measurableSet_le measurable_const measurable_snd)).2 (ae_of_all _ fun u => ha0 _)
  have hcurry := hid.comp (u := fun (A : ℕ × ℕ → ℝ) l l' => A (l, l')) (by fun_prop)
  refine hcurry.trans ⟨hcurry.aemeasurable_snd, measurable_gramArray.aemeasurable, ?_⟩
  dsimp only [Kernel.coe_mk]
  rw [← Measure.map_prod_infinitePi_eq_bind hg,
    Measure.map_map measurable_gramArray (Measure.measurable_pi_curry hg)]
  congr 1
  ext p l l'
  simp [hinner]

/-- **Theorem 1.7 (Dovbysh–Sudakov) in an arbitrary Hilbert space.**  The space `L²(0, 1)` of
`exists_dovbysh_sudakov_measure` can be replaced by every separable Hilbert space that contains an
infinite orthonormal sequence. -/
theorem exists_dovbysh_sudakov_measure_of_orthonormal [CompleteSpace H] {ε : ℕ → H}
    (hε : Orthonormal ℝ ε) (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ η : Kernel I (H × ℝ), IsMarkovKernel η ∧ (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧
      IdentDistrib R (fun x => GramArray[x]) P
        ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨T⟩ := hε.exists_linearIsometry_of_separableSpace (E := Lp ℝ 2 (volume : Measure I))
  exact exists_dovbysh_sudakov_measure T hR hpsd hexch

end ProbabilityTheory
