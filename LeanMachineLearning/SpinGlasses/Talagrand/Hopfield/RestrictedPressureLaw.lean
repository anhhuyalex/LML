/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressure

/-!
# The restricted pressures `S(k, τ)` have a common law

Talagrand, Section 4.4, proof of Lemma 4.4.5: the pressure over the set `C_{k,τ}` of (4.120)
has the same law for every column `k` and sign `τ`, so that one pivot computation controls all
`2 M` of them.

* `SpinGlasses.hopfieldRestrictedPressure`: `N⁻¹ log ∑_{σ ∈ C_{k,τ}} exp (β N ‖S_k (m σ)‖² / 2)`,
  where `S_k` fixes `e_k` and multiplies the other coordinates by `s`. For `s = 1` the exponent is
  `-H⁰ σ`.
* `SpinGlasses.arrayColumnEquiv`: the bijection of sign arrays that permutes the columns and
  multiplies column `j` by the sign `s j`; it preserves the uniform law.
* `SpinGlasses.measureReal_pivot_mem_eq_of_columnEquiv`: for the pivot array `ζ` and an event `E`
  invariant under multiplying rows by signs, `ℙ(ζ ∈ E) = ℙ(arrayColumnEquiv e s ζ ∈ E)`.
* `SpinGlasses.measureReal_pivot_mem_eq_of_columnEquiv_of_fix`,
  `SpinGlasses.integral_comp_arrayColumnEquiv_eq_of_pivot`: if the column map fixes the pivot
  column, `arrayColumnEquiv e s ζ` has the law of `ζ` (any event, any expectation); used for the
  sign symmetry `E ⟨z_j⟩' = 0` of Proposition 4.5.12.
* `SpinGlasses.measureReal_hopfieldRestrictedPressure_mem_eq`: the pressure of `(k, τ)` has the
  law of the pressure of `(k₀, 1)`.
* `SpinGlasses.exists_const_measureReal_abs_hopfieldRestrictedPressure_sub_ge_le`: Lemma 4.4.5 in
  the form (4.122), for all `(k, τ)` with one common center.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The restricted pressure** `N⁻¹ log ∑_{σ ∈ C_{k,τ}} exp (β N ‖S_k (m σ)‖² / 2)` of the Hopfield
model without field, over the spins whose signed `k`-th magnetization is at least `t` (Talagrand
(4.120)). The linear map `S_k = axisScaling e_k s` fixes `e_k` and multiplies the other coordinates
by `s`, so the pattern `k` has the coupling `β` and every other pattern has the coupling `β s²`. The
book has `s = 1`, where the exponent is `-H⁰ σ` (`neg_hopfieldHamiltonian_zero_eq`). -/
noncomputable def hopfieldRestrictedPressure [DecidableEq κ] (β s t : ℝ) (η : ι → κ → ℤˣ) (k : κ)
    (τ : ℤˣ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ hopfieldCoordinateSet η t k τ,
    Real.exp (β * Fintype.card ι / 2 *
      ‖axisScaling (EuclideanSpace.single k (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2))

/-- The defining formula of `hopfieldRestrictedPressure`, for rewriting. -/
theorem hopfieldRestrictedPressure_def [DecidableEq κ] (β s t : ℝ) (η : ι → κ → ℤˣ) (k : κ)
    (τ : ℤˣ) :
    hopfieldRestrictedPressure β s t η k τ = (Fintype.card ι : ℝ)⁻¹ *
      Real.log (∑ σ ∈ hopfieldCoordinateSet η t k τ, Real.exp (β * Fintype.card ι / 2 *
        ‖axisScaling (EuclideanSpace.single k (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2)) := rfl

/-! ### Symmetries of the restricted pressure -/

section Symmetry

omit [Fintype κ] in
/-- Multiplying the rows of the pattern matrix by signs `r i` and the spins by the same signs
leaves the `k`-th magnetization unchanged. -/
theorem hopfieldMagnetization_rowFlip (η : ι → κ → ℤˣ) (r σ : ι → ℤˣ) (k : κ) :
    hopfieldMagnetization (fun i k => r i * η i k) σ k =
      hopfieldMagnetization η (fun i => r i * σ i) k := by
  rw [hopfieldMagnetization_apply, hopfieldMagnetization_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Units.val_mul, Int.cast_mul]
  ring

/-- Multiplying the rows of the pattern matrix by signs `r i` and the spins by the same signs
leaves the Hamiltonian unchanged. -/
theorem hopfieldHamiltonian_rowFlip (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ) (r σ : ι → ℤˣ) :
    hopfieldHamiltonian β (fun i => h i * ((r i : ℤ) : ℝ)) (fun i k => r i * η i k) σ =
      hopfieldHamiltonian β h η (fun i => r i * σ i) := by
  rw [hopfieldHamiltonian_def, hopfieldHamiltonian_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Units.val_mul, Int.cast_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Units.val_mul, Int.cast_mul, mul_assoc]

/-- Multiplying the rows by signs `r i` does not change the restricted pressure. -/
theorem hopfieldRestrictedPressure_rowFlip [DecidableEq κ] (β s t : ℝ) (η : ι → κ → ℤˣ)
    (r : ι → ℤˣ) (k : κ) (τ : ℤˣ) :
    hopfieldRestrictedPressure β s t (fun i k => r i * η i k) k τ =
      hopfieldRestrictedPressure β s t η k τ := by
  rw [hopfieldRestrictedPressure_def, hopfieldRestrictedPressure_def]
  congr 2
  refine Finset.sum_equiv (Equiv.piCongrRight fun i => Equiv.mulLeft (r i)) (fun σ => ?_)
    (fun σ _ => ?_)
  · simp only [mem_hopfieldCoordinateSet, hopfieldMagnetization_rowFlip]
    rfl
  · have : hopfieldMagnetization (fun i k => r i * η i k) σ =
        hopfieldMagnetization η fun i => r i * σ i :=
      PiLp.ext fun k => hopfieldMagnetization_rowFlip η r σ k
    rw [this]
    rfl

end Symmetry

section ColumnSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A sign `s` common to every term factors out of `∑ i, (s η i) σ i`. -/
private theorem sum_units_mul_mul_eq_mul_sum (s : ℤˣ) (η σ : ι → ℤˣ) :
    ∑ i, (((s * η i : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) =
      ((s : ℤ) : ℝ) * ∑ i, (((η i : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Units.val_mul, Int.cast_mul]
  ring

omit [Fintype κ] in
/-- Permuting the columns by `e` and multiplying column `k` by the sign `s k` multiplies the
`k`-th magnetization by `s k` and moves it to the column `e k`. -/
theorem hopfieldMagnetization_columnMap (e : κ ≃ κ) (s : κ → ℤˣ) (η : ι → κ → ℤˣ) (σ : ι → ℤˣ)
    (k : κ) :
    hopfieldMagnetization (fun i k => s k * η i (e k)) σ k =
      ((s k : ℤ) : ℝ) * hopfieldMagnetization η σ (e k) := by
  rw [hopfieldMagnetization_apply, hopfieldMagnetization_apply]
  have := sum_units_mul_mul_eq_mul_sum (s k) (fun i => η i (e k)) σ
  rw [this]
  ring

/-- Permuting the columns and multiplying them by signs does not change the Hamiltonian. -/
theorem hopfieldHamiltonian_columnMap (β : ℝ) (h : ι → ℝ) (e : κ ≃ κ) (s : κ → ℤˣ)
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    hopfieldHamiltonian β h (fun i k => s k * η i (e k)) σ = hopfieldHamiltonian β h η σ := by
  rw [hopfieldHamiltonian_def, hopfieldHamiltonian_def]
  congr 2
  rw [← Equiv.sum_comp e (fun k => (∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := sum_units_mul_mul_eq_mul_sum (s k) (fun i => η i (e k)) σ
  rw [this, mul_pow, sq (((s k : ℤ) : ℝ)), Int.cast_units_mul_self, one_mul]

omit [Fintype κ] in
/-- The set `C_{j,ν}` of the transformed pattern matrix is the set `C_{e j, s j ν}`. -/
theorem hopfieldCoordinateSet_columnMap (e : κ ≃ κ) (s : κ → ℤˣ) (η : ι → κ → ℤˣ) (t : ℝ) (j : κ)
    (ν : ℤˣ) :
    hopfieldCoordinateSet (fun i k => s k * η i (e k)) t j ν =
      hopfieldCoordinateSet η t (e j) (s j * ν) := by
  ext σ
  simp only [mem_hopfieldCoordinateSet, hopfieldMagnetization_columnMap, Units.val_mul,
    Int.cast_mul, mul_assoc]
  rw [mul_left_comm]

/-- **Column symmetry of the restricted pressure.** -/
theorem hopfieldRestrictedPressure_columnMap [DecidableEq κ] (β s' t : ℝ) (e : κ ≃ κ) (s : κ → ℤˣ)
    (η : ι → κ → ℤˣ) (j : κ) (ν : ℤˣ) :
    hopfieldRestrictedPressure β s' t (fun i k => s k * η i (e k)) j ν =
      hopfieldRestrictedPressure β s' t η (e j) (s j * ν) := by
  have hs : ∀ k, ((s k : ℤ) : ℝ) ^ 2 = 1 := fun k => by rw [sq, Int.cast_units_mul_self]
  have hnorm : ∀ σ, ‖hopfieldMagnetization (fun i k => s k * η i (e k)) σ‖ ^ 2 =
      ‖hopfieldMagnetization η σ‖ ^ 2 := fun σ => by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hopfieldMagnetization_columnMap,
      mul_pow, hs, one_mul]
    exact Equiv.sum_comp e fun k => hopfieldMagnetization η σ k ^ 2
  rw [hopfieldRestrictedPressure_def, hopfieldRestrictedPressure_def,
    hopfieldCoordinateSet_columnMap]
  simp only [norm_sq_axisScaling_single, hnorm, hopfieldMagnetization_columnMap, mul_pow, hs,
    one_mul]

/-- **The column bijection of sign arrays:** permute the columns by `e` and multiply the column
`j` by the sign `s j`. -/
def arrayColumnEquiv (e : κ ≃ κ) (s : κ → ℤˣ) : (ι × κ → ℤˣ) ≃ (ι × κ → ℤˣ) where
  toFun a p := s p.2 * a (p.1, e p.2)
  invFun b p := s (e.symm p.2) * b (p.1, e.symm p.2)
  left_inv a := by
    funext ⟨i, l⟩
    simp [← mul_assoc, Int.units_mul_self]
  right_inv b := by
    funext ⟨i, j⟩
    simp [← mul_assoc, Int.units_mul_self]

omit [Fintype ι] [Fintype κ] in
/-- The defining formula of `arrayColumnEquiv`, for rewriting. -/
theorem arrayColumnEquiv_apply (e : κ ≃ κ) (s : κ → ℤˣ) (a : ι × κ → ℤˣ) (p : ι × κ) :
    arrayColumnEquiv e s a p = s p.2 * a (p.1, e p.2) := rfl

omit [Fintype ι] [Fintype κ] in
/-- Multiplying the rows by signs commutes with the column bijection. -/
theorem arrayColumnEquiv_rowFlip (e : κ ≃ κ) (s : κ → ℤˣ) (a : ι × κ → ℤˣ) (r : ι → ℤˣ) :
    arrayColumnEquiv e s (fun p => r p.1 * a p) = fun p => r p.1 * arrayColumnEquiv e s a p := by
  funext p
  simp only [arrayColumnEquiv_apply]
  rw [mul_left_comm]

omit [Fintype ι] [Fintype κ] [IsProbabilityMeasure P] in
/-- **Column symmetry of the pivot array.** Let `ζ` have the pivot column `k₀` equal to `1` and
independent uniform signs elsewhere, and let `E` be a set of arrays invariant under multiplying
rows by signs. Permuting and sign-changing the columns of `ζ` does not change `ℙ(ζ ∈ E)`. -/
theorem measureReal_pivot_mem_eq_of_columnEquiv [Finite ι] [Finite κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (e : κ ≃ κ) (s : κ → ℤˣ) (E : Set (ι × κ → ℤˣ))
    (hE : ∀ (a : ι × κ → ℤˣ) (r : ι → ℤˣ), (fun p => r p.1 * a p) ∈ E ↔ a ∈ E) :
    P.real {ω | (fun p => ζ p ω) ∈ E} =
      P.real {ω | arrayColumnEquiv e s (fun p => ζ p ω) ∈ E} := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set P₀ : Measure (ι × κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ) with hP₀
  have h1 := measureReal_array_mem_eq_of_pivot k₀ hpiv hind hlaw E
  have h2 := measureReal_array_mem_eq_of_pivot k₀ hpiv hind hlaw (arrayColumnEquiv e s ⁻¹' E)
  have hflip : {a : ι × κ → ℤˣ | (fun p => a (p.1, k₀) * a p) ∈ E} = E :=
    Set.ext fun a => hE a fun i => a (i, k₀)
  have hflip' : {a : ι × κ → ℤˣ | (fun p => a (p.1, k₀) * a p) ∈ arrayColumnEquiv e s ⁻¹' E} =
      arrayColumnEquiv e s ⁻¹' E := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [arrayColumnEquiv_rowFlip e s a fun i => a (i, k₀)]
    exact hE _ fun i => a (i, k₀)
  rw [hflip] at h1
  rw [hflip'] at h2
  rw [h1]
  refine Eq.trans ?_ h2.symm
  exact (measurePreserving_pi_uniformOn_univ_equiv (arrayColumnEquiv e s)).measureReal_preimage
    (MeasurableSet.of_discrete.nullMeasurableSet) |>.symm

omit [Fintype ι] [Fintype κ] [IsProbabilityMeasure P] in
/-- **Symmetries of the pivot array.** Let `ζ` have the pivot column `k₀` equal to `1` and
independent uniform signs elsewhere. If a bijection `T` of sign arrays (which automatically
preserves the uniform law) commutes with multiplying each row by its pivot entry, then `T ζ` has
the law of `ζ`:
`ℙ(T ζ ∈ E) = ℙ(ζ ∈ E)` for every set `E`. Column maps fixing the pivot column and row
permutations are such bijections. -/
theorem measureReal_pivot_mem_eq_of_equiv [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (T : (ι × κ → ℤˣ) ≃ (ι × κ → ℤˣ))
    (hcomm : ∀ a, T (fun p => a (p.1, k₀) * a p) = fun p => T a (p.1, k₀) * T a p)
    (E : Set (ι × κ → ℤˣ)) :
    P.real {ω | T (fun p => ζ p ω) ∈ E} = P.real {ω | (fun p => ζ p ω) ∈ E} := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have h1 := measureReal_array_mem_eq_of_pivot k₀ hpiv hind hlaw (T ⁻¹' E)
  have h2 := measureReal_array_mem_eq_of_pivot k₀ hpiv hind hlaw E
  have hc : {a : ι × κ → ℤˣ | (fun p => a (p.1, k₀) * a p) ∈ T ⁻¹' E} =
      T ⁻¹' {a | (fun p => a (p.1, k₀) * a p) ∈ E} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hcomm]
  change P.real {ω | (fun p => ζ p ω) ∈ T ⁻¹' E} = _
  rw [h1, h2, hc]
  exact (measurePreserving_pi_uniformOn_univ_equiv T).measureReal_preimage
    (MeasurableSet.of_discrete.nullMeasurableSet)

omit [Fintype ι] [Fintype κ] in
/-- **Symmetries of the pivot array, for expectations.** Under the hypotheses of
`measureReal_pivot_mem_eq_of_equiv`, `E Φ(T ζ) = E Φ(ζ)` for every function
`Φ` of the array. -/
theorem integral_comp_equiv_eq_of_pivot [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (T : (ι × κ → ℤˣ) ≃ (ι × κ → ℤˣ))
    (hcomm : ∀ a, T (fun p => a (p.1, k₀) * a p) = fun p => T a (p.1, k₀) * T a p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : (ι × κ → ℤˣ) → E) :
    ∫ ω, Φ (T (fun p => ζ p ω)) ∂P = ∫ ω, Φ (fun p => ζ p ω) ∂P := by
  have hA := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hcA : AEMeasurable (fun ω => T (fun p => ζ p ω)) P :=
    Measurable.of_discrete.comp_aemeasurable hA
  have hmap : P.map (fun ω => T (fun p => ζ p ω)) = P.map fun ω p => ζ p ω := by
    ext S hS
    rw [Measure.map_apply_of_aemeasurable hcA hS, Measure.map_apply_of_aemeasurable hA hS]
    have h := measureReal_pivot_mem_eq_of_equiv k₀ hpiv hind hlaw T hcomm S
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  rw [← integral_map hcA AEStronglyMeasurable.of_discrete,
    ← integral_map hA AEStronglyMeasurable.of_discrete, hmap]

omit [Fintype ι] [Fintype κ] in
/-- Multiplying the rows by their pivot entry commutes with a column map fixing the pivot
column. -/
theorem arrayColumnEquiv_pivotFlip (k₀ : κ) (e : κ ≃ κ) (s : κ → ℤˣ) (he : e k₀ = k₀)
    (hs : s k₀ = 1) (a : ι × κ → ℤˣ) :
    arrayColumnEquiv e s (fun p => a (p.1, k₀) * a p) =
      fun p => arrayColumnEquiv e s a (p.1, k₀) * arrayColumnEquiv e s a p := by
  funext p
  simp only [arrayColumnEquiv_apply, he, hs, one_mul]
  rw [mul_left_comm]

omit [Fintype ι] [Fintype κ] [IsProbabilityMeasure P] in
/-- **Column symmetry of the pivot array, column maps fixing the pivot.** Let `ζ` have the pivot
column `k₀` equal to `1` and independent uniform signs elsewhere. If the column map fixes the pivot
column (`e k₀ = k₀`, `s k₀ = 1`), then `arrayColumnEquiv e s ζ` has the law of `ζ`:
`ℙ(arrayColumnEquiv e s ζ ∈ E) = ℙ(ζ ∈ E)` for every set `E`, with no invariance of `E` needed. -/
theorem measureReal_pivot_mem_eq_of_columnEquiv_of_fix [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (e : κ ≃ κ) (s : κ → ℤˣ) (he : e k₀ = k₀) (hs : s k₀ = 1) (E : Set (ι × κ → ℤˣ)) :
    P.real {ω | arrayColumnEquiv e s (fun p => ζ p ω) ∈ E} =
      P.real {ω | (fun p => ζ p ω) ∈ E} := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact measureReal_pivot_mem_eq_of_equiv k₀ hpiv hind hlaw (arrayColumnEquiv e s)
    (arrayColumnEquiv_pivotFlip k₀ e s he hs) E

omit [Fintype ι] [Fintype κ] in
/-- **Column symmetry of the pivot array, for expectations.** Under the hypotheses of
`measureReal_pivot_mem_eq_of_columnEquiv_of_fix` (a column map fixing the pivot column),
`E Φ(arrayColumnEquiv e s ζ) = E Φ(ζ)` for every function `Φ` of the array. -/
theorem integral_comp_arrayColumnEquiv_eq_of_pivot [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (e : κ ≃ κ) (s : κ → ℤˣ) (he : e k₀ = k₀) (hs : s k₀ = 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : (ι × κ → ℤˣ) → E) :
    ∫ ω, Φ (arrayColumnEquiv e s (fun p => ζ p ω)) ∂P = ∫ ω, Φ (fun p => ζ p ω) ∂P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact integral_comp_equiv_eq_of_pivot k₀ hpiv hind hlaw (arrayColumnEquiv e s)
    (arrayColumnEquiv_pivotFlip k₀ e s he hs) Φ

omit [Fintype ι] [Fintype κ] in
/-- **Row (site) symmetry of the pivot array.** For a permutation `π` of the
rows, `E Φ(ζ (π ·, ·)) = E Φ(ζ)` for every function `Φ` of the array: the pivot column is constant
and the other entries are independent and identically distributed. -/
theorem integral_comp_rowPerm_eq_of_pivot [Finite ι] [Finite κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (π : Equiv.Perm ι) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (ι × κ → ℤˣ) → E) :
    ∫ ω, Φ (fun p => ζ (π p.1, p.2) ω) ∂P = ∫ ω, Φ (fun p => ζ p ω) ∂P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let T : (ι × κ → ℤˣ) ≃ (ι × κ → ℤˣ) :=
    (Equiv.prodCongr π (Equiv.refl κ)).symm.arrowCongr (Equiv.refl ℤˣ)
  have hT : ∀ a p, T a p = a (π p.1, p.2) := fun a p => rfl
  exact integral_comp_equiv_eq_of_pivot k₀ hpiv hind hlaw T
    (fun a => funext fun p => by simp only [hT]) Φ

omit [IsProbabilityMeasure P] in
/-- **The restricted pressures of all `(k, τ)` have the law of the one of `(k₀, 1)`.** Let `ζ` be
the pattern matrix with the pivot column `k₀` equal to `1` and independent uniform signs elsewhere.
For every `(k, τ)` and every set `F` of reals,
`ℙ(S(k, τ) ∈ F) = ℙ(S(k₀, 1) ∈ F)`. -/
theorem measureReal_hopfieldRestrictedPressure_mem_eq [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β s t : ℝ) (k : κ) (τ : ℤˣ) (F : Set ℝ) :
    P.real {ω | hopfieldRestrictedPressure β s t (fun i j => ζ (i, j) ω) k τ ∈ F} =
      P.real {ω | hopfieldRestrictedPressure β s t (fun i j => ζ (i, j) ω) k₀ 1 ∈ F} := by
  have h := measureReal_pivot_mem_eq_of_columnEquiv k₀ hpiv hind hlaw (Equiv.swap k₀ k)
    (fun j => if j = k₀ then τ else 1)
    {a | hopfieldRestrictedPressure β s t (fun i j => a (i, j)) k₀ 1 ∈ F} (fun a r => by
      simp only [Set.mem_ofPred_eq]
      rw [← hopfieldRestrictedPressure_rowFlip β s t (fun i j => a (i, j)) r k₀ 1])
  refine Eq.trans ?_ h.symm
  have hc : ∀ ω, hopfieldRestrictedPressure β s t
      (fun i j => arrayColumnEquiv (Equiv.swap k₀ k) (fun j => if j = k₀ then τ else 1)
        (fun p => ζ p ω) (i, j)) k₀ 1 =
        hopfieldRestrictedPressure β s t (fun i j => ζ (i, j) ω) k τ :=
    fun ω =>
      (hopfieldRestrictedPressure_columnMap β s t (Equiv.swap k₀ k)
        (fun j => if j = k₀ then τ else 1) (fun i j => ζ (i, j) ω) k₀ 1).trans (by simp)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, hc]

end ColumnSymmetry

section Pivot

/-- **The exponent without field is the squared magnetization.** For `N > 0`,
`-H⁰ σ = (β N / 2) ‖m σ‖²`. -/
theorem neg_hopfieldHamiltonian_zero_eq (β : ℝ) (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι)
    (σ : ι → ℤˣ) :
    -hopfieldHamiltonian β (fun _ => 0) η σ =
      β * Fintype.card ι / 2 * ‖hopfieldMagnetization η σ‖ ^ 2 := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [EuclideanSpace.norm_sq_eq, hopfieldHamiltonian_def]
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, Real.norm_eq_abs, sq_abs,
    hopfieldMagnetization_apply, mul_pow, ← Finset.mul_sum]
  field_simp

omit [Fintype κ] in
/-- With the pivot column equal to `1`, the set `C_{k₀,1}` is the same for every pattern matrix:
it is the set of spins whose mean is at least `t`. -/
theorem hopfieldCoordinateSet_pivot (η : ι → κ → ℤˣ) (k₀ : κ) (hη : ∀ i, η i k₀ = 1) (t : ℝ) :
    hopfieldCoordinateSet η t k₀ 1 = hopfieldCoordinateSet (fun _ _ => 1) t k₀ 1 := by
  ext σ
  simp only [mem_hopfieldCoordinateSet, hopfieldMagnetization_apply, hη, Units.val_one,
    Int.cast_one]

/-- **Lemma 4.4.5 in the form (4.122), for every column `k` and sign `τ`.** For `β > 0` there is a
constant `K`, depending on `β` only, such that for all `s ∈ [0, 1]` and `t` the restricted pressures
`N⁻¹ log ∑_{σ ∈ C_{k,τ}} exp (β N ‖S_k (m σ)‖² / 2)` with `M ≤ N` share one center `m` and satisfy
`ℙ (u ≤ |S(k, τ) - m|) ≤ K exp (-N u² / K)` for `0 ≤ u ≤ 1`. -/
theorem exists_const_measureReal_abs_hopfieldRestrictedPressure_sub_ge_le {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      Fintype.card κ ≤ Fintype.card ι → 0 < Fintype.card ι → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ t : ℝ,
      ∃ m : ℝ, ∀ (k : κ) (τ : ℤˣ) (u : ℝ), 0 ≤ u → u ≤ 1 →
        P.real {ω | u ≤ |hopfieldRestrictedPressure β s t (fun i j => ζ (i, j) ω) k τ - m|} ≤
          K * Real.exp (-(Fintype.card ι * u ^ 2 / K)) := by
  obtain ⟨K, hK, H⟩ := exists_const_measureReal_abs_pressure_sub_ge_le_of_load hβ le_rfl
  refine ⟨K, hK, fun {Ω _ P _ ι κ _ _ _} k₀ {ζ} hpiv hind hlaw hload hι {s} hs0 hs1 t => ?_⟩
  obtain ⟨m, hm⟩ := H k₀ hpiv hind hlaw (by simpa using (Nat.cast_le (α := ℝ)).2 hload) hι
    (norm_axisScaling_le (e := EuclideanSpace.single k₀ (1 : ℝ)) (by simp)
      (abs_le.2 ⟨by linarith, hs1⟩)) (hopfieldCoordinateSet (fun _ _ => 1) t k₀ 1)
  refine ⟨m, fun k τ u hu hu1 => ?_⟩
  have h1 := measureReal_hopfieldRestrictedPressure_mem_eq k₀ hpiv hind hlaw β s t k τ
    {x | u ≤ |x - m|}
  refine h1.trans_le ((le_of_eq ?_).trans (hm u hu hu1))
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [hopfieldRestrictedPressure_def, hopfieldCoordinateSet_pivot _ k₀ (fun i => hpiv i ω) t]
  simp only [hopfieldMagnetization_def]

end Pivot

end SpinGlasses
